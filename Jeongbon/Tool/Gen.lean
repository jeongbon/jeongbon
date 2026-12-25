import Jeongbon.Tool.Split
import Jeongbon.Tool.Ix
import Jeongbon.Assemble.Verify
import Jeongbon.Tool.Fn
import Jeongbon.Tool.Use

/-! # 함수 단위 본문 모듈 생성기 (무신뢰, design.md 단계 5)

`#jb_gen "<파일.wasm>" <Ns> "<출력 폴더>"`는 모듈을 디코드해서 함수마다 `<출력>/Fn/<이름>/Body.lean`을 쓰고,
실제 번호를 담은 `<출력>/Fn/Index.lean`을 쓴다.

- 본문 모듈은 모듈 수준 번호를 지역 번호 `ι.<공간> j`로 바꾼 항이다. 어느 자리가 어느 번호 공간인지는
  생성자의 인자 타입 이름(`funcidx`, `globalidx`, …)으로 정한다(명령마다 표를 두지 않는다).
- 이름은 export 이름, 없으면 name 섹션의 함수 이름(러스트 옛 맹글링은 해시를 떼고 경로를 `_`로 잇는다),
  둘 다 없으면 `f<번호>`.
- 파일은 내용이 같으면 다시 쓰지 않는다(lake가 원본 해시를 보지만 시각도 남긴다).
- `<출력>/Asm.lean`: 디코드·검증 분할(`#jb_split`), 인스턴스화 계산, 함수마다 `FnFacts`(`fn_<이름>`).
- 무신뢰: 조립 모듈이 `body ι₀ = 디코드 결과`를 커널 계산으로 확인한다.
-/

namespace Jeongbon.Tool.Gen
open Lean Elab Command Meta Jeongbon.Wasm Jeongbon.Decode

/-- 번호 공간: 생성자 인자 타입 이름 → `Ix`의 필드 -/
def spaces : List (Name × String) :=
  [(``funcidx, "f"), (``globalidx, "g"), (``typeidx, "t"), (``tableidx, "tab"), (``memidx, "mem"),
   (``elemidx, "elem"), (``dataidx, "data"), (``tagidx, "tag")]

/-- 공간마다 지역 번호 → 실제 번호 -/
abbrev Norm := Std.HashMap String (Array Nat)

def natOf? (e : Expr) : Option Nat :=
  match e.rawNatLit? with
  | some n => some n
  | none => e.nat?

/-- `uN.«%» k`의 `k` -/
def idxLit? (e : Expr) : Option Nat :=
  if e.isAppOfArity ``uN.«%» 2 then natOf? e.appArg! else none

def localOf (sp : String) (k : Nat) : StateT Norm MetaM Nat := do
  let a := (← get).getD sp #[]
  match a.idxOf? k with
  | some j => return j
  | none => modify (·.insert sp (a.push k)); return a.size

def lvlStr (l : Level) : String := toString l

def strLit (s : String) : String := s.quote

/-- 닫힌 항을 Lean 원본으로. 번호 공간 자리는 `(ι.<공간> j)`로 쓴다. -/
partial def pr (e : Expr) : StateT Norm MetaM String := do
  match e with
  | .lit (.natVal n) => return s!"(nat_lit {n})"
  | .lit (.strVal s) => return strLit s
  | .sort l => return s!"(Sort {lvlStr l})"
  | .mdata _ b => pr b
  | _ =>
  -- 수
  if e.isAppOfArity ``OfNat.ofNat 3 then
    if let some n := natOf? (e.getArg! 1) then
      if (e.getArg! 0).isConstOf ``Nat then return s!"({n} : Nat)"
  -- 정수의 비트 폭은 기대 타입에서 추론하게 둔다: 손으로 쓴 항과 같은 꼴(`num_ .I32`를 펼친 폭 식)이 되어야 규칙이 맞는다
  if e.isAppOfArity ``uN.«%» 2 then
    return s!"(@Jeongbon.Wasm.uN.«%» _ {← pr e.appArg!})"
  -- 목록은 대괄호로(깊은 중첩을 피한다)
  if e.isAppOfArity ``List.cons 3 then
    let mut xs : Array String := #[]
    let mut cur := e
    while cur.isAppOfArity ``List.cons 3 do
      xs := xs.push (← pr (cur.getArg! 1))
      cur := cur.getArg! 2
    if cur.isAppOfArity ``List.nil 1 then
      return "[" ++ ", ".intercalate xs.toList ++ "]"
    else
      return s!"({" ++ ".intercalate (xs.toList ++ [← pr cur])})"
  let fn := e.getAppFn
  let args := e.getAppArgs
  let .const c ls := fn | throwError "jb_gen: 닫힌 생성자 항이 아님: {e}"
  let info ← getConstInfo c
  let mut ty := info.type.instantiateLevelParams info.levelParams ls
  let mut out : Array String := #[]
  for a in args do
    ty ← whnfR ty
    let .forallE _ bt body _ := ty | throwError "jb_gen: 인자가 너무 많음: {c}"
    let mut done := false
    if let .const bn [] := bt then
      if let some (_, sp) := spaces.find? (·.1 == bn) then
        if let some k := idxLit? a then
          let j ← localOf sp k
          out := out.push s!"(ι.{sp} {j})"
          done := true
    unless done do out := out.push (← pr a)
    ty := body.instantiate1 a
  let lv := if ls.isEmpty then "" else ".{" ++ ", ".intercalate (ls.map lvlStr) ++ "}"
  let head := s!"@{c}{lv}"
  if out.isEmpty then return s!"({head})"
  return "(" ++ " ".intercalate (head :: out.toList) ++ ")"

/-! ## 이름 -/

/-- 바이트에서 LEB128 -/
partial def leb (b : Array Nat) (i : Nat) (r s : Nat := 0) : Nat × Nat :=
  let x := b[i]!
  let r := r ||| ((x &&& 0x7f) <<< s)
  if x < 0x80 then (r, i + 1) else leb b (i + 1) r (s + 7)

def strAt (b : Array Nat) (i : Nat) : String × Nat :=
  let (n, j) := leb b i
  (String.fromUTF8! (ByteArray.mk ((b.extract j (j + n)).map (·.toUInt8))), j + n)

/-- name 섹션의 함수 이름(번호 → 이름) -/
partial def nameSection (b : Array Nat) : Std.HashMap Nat String := Id.run do
  let mut i := 8
  let mut out : Std.HashMap Nat String := {}
  while i < b.size do
    let id := b[i]!
    let (sz, j) := leb b (i + 1)
    if id == 0 then
      let (nm, k) := strAt b j
      if nm == "name" then
        let mut p := k
        while p < j + sz do
          let sid := b[p]!
          let (ssz, q) := leb b (p + 1)
          if sid == 1 then
            let (cnt, r0) := leb b q
            let mut r := r0
            for _ in [0:cnt] do
              let (fi, r1) := leb b r
              let (s, r2) := strAt b r1
              out := out.insert fi s
              r := r2
          p := q + ssz
    i := j + sz
  return out

/-- 러스트 옛 맹글링 `_ZN…E`: 경로 조각을 `_`로 잇고 끝의 해시 `h…`를 뗀다 -/
partial def demangle (s : String) : String := Id.run do
  unless s.startsWith "_ZN" && s.endsWith "E" do return s
  let cs := (s.toList.drop 3).dropLast
  let mut parts : Array String := #[]
  let mut i := 0
  while i < cs.length do
    let mut n := 0
    while i < cs.length && cs[i]!.isDigit do
      n := n * 10 + (cs[i]!.toNat - '0'.toNat); i := i + 1
    if n == 0 then break
    parts := parts.push (String.ofList (cs.extract i (i + n)))
    i := i + n
  if let some l := parts.back? then
    if l.startsWith "h" && l.length == 17 then parts := parts.pop
  return "_".intercalate parts.toList

def sanitize (s : String) : String :=
  let t := String.ofList (s.toList.map fun c => if c.isAlphanum then c else '_')
  if t.isEmpty || t.front.isDigit then "f" ++ t else t

/-- 러스트 v0 맹글링 `_R…`: 길이 붙은 식별자만 모은다(구별자 `s…_`, 역참조 `B…_`, 그 밖의 태그 글자는 건너뜀) -/
partial def demangleV0 (s : String) : String := Id.run do
  unless s.startsWith "_R" do return s
  let cs := (s.toList.drop 2).toArray
  let isB62 (c : Char) := c.isAlphanum
  let mut parts : Array String := #[]
  let mut i := 0
  while i < cs.size do
    let c := cs[i]!
    if c.isDigit then
      let mut n := 0
      while i < cs.size && cs[i]!.isDigit do
        n := n * 10 + (cs[i]!.toNat - '0'.toNat); i := i + 1
      if i < cs.size && cs[i]! == '_' then i := i + 1
      parts := parts.push (String.ofList (cs.extract i (i + n)).toList)
      i := i + n
    else if (c == 's' || c == 'B') && i + 1 < cs.size then
      let mut j := i + 1
      while j < cs.size && isB62 cs[j]! do j := j + 1
      if j < cs.size && cs[j]! == '_' then i := j + 1 else i := i + 1
    else i := i + 1
  return "_".intercalate parts.toList

/-- export 이름(함수 번호 → 이름) -/
def exportNames (M : module) : Std.HashMap Nat String :=
  match M with
  | .MODULE _ _ _ _ _ _ _ _ _ _ (.«%» exs) => exs.foldl (init := {}) fun m x =>
    match x with
    | .EXPORT (.«%» cs) (.FUNC (.«%» k)) =>
      if m.contains k then m else m.insert k (String.ofList (cs.map fun | .«%» i => Char.ofNat i))
    | _ => m

/-- 내보낸 함수 전부: 이름과 번호 -/
def exportList (M : module) : List (String × Nat) :=
  match M with
  | .MODULE _ _ _ _ _ _ _ _ _ _ (.«%» exs) => exs.filterMap fun x =>
    match x with
    | .EXPORT (.«%» cs) (.FUNC (.«%» k)) => some (String.ofList (cs.map fun | .«%» i => Char.ofNat i), k)
    | _ => none

/-! ## 명령 -/

def writeIfChanged (p : System.FilePath) (s : String) : IO Bool := do
  if ← p.pathExists then
    if (← IO.FS.readFile p) == s then return false
  if let some d := p.parent then IO.FS.createDirAll d
  IO.FS.writeFile p s
  return true

def numImportedFuncs (M : module) : Nat :=
  match M with
  | .MODULE _ (.«%» ims) _ _ _ _ _ _ _ _ _ => ims.foldl (init := 0) fun n im =>
    match im with
    | .IMPORT _ _ (.FUNC _) => n + 1
    | _ => n

/-- 닫힌 항을 번호를 바꾸지 않고 Lean 원본으로 -/
partial def pr0 (e : Expr) : MetaM String := do
  if e.isAppOfArity ``uN.«%» 2 then return s!"(@Jeongbon.Wasm.uN.«%» _ {← pr0 e.appArg!})"
  if let some n := natOf? e then return toString n
  if e.isAppOfArity ``List.cons 3 then
    let mut xs : Array String := #[]
    let mut cur := e
    while cur.isAppOfArity ``List.cons 3 do
      xs := xs.push (← pr0 (cur.getArg! 1))
      cur := cur.getArg! 2
    return "[" ++ ", ".intercalate xs.toList ++ "]"
  if e.isAppOfArity ``List.nil 1 then return "[]"
  let .const c _ := e.getAppFn | throwError "jb_gen: 닫힌 생성자 항이 아님: {e}"
  let as ← e.getAppArgs.mapM pr0Arg
  return "(" ++ " ".intercalate (s!"@{c}" :: as.toList) ++ ")"
where
  pr0Arg (a : Expr) : MetaM String := do
    if (← inferType a).isSort then return "_" else pr0 a

def prOpts (ds : List (Option val)) : MetaM String := do
  let xs ← ds.mapM fun
    | none => pure "none"
    | some v => return s!"some {← pr0 (toExpr v)}"
  return "[" ++ ", ".intercalate xs ++ "]"

/-- import가 메모리 하나뿐이면 그 타입: 스레드마다 인스턴스를 만드는 모듈이다 (`Assemble/ParInst.lean`) -/
def memImport? : module → Option memtype
  | .MODULE _ (.«%» [.IMPORT _ _ (.MEM mt)]) _ _ _ _ _ _ _ _ _ => some mt
  | _ => none

/-- 조립 파일(`Asm.lean`): 디코드·검증 분할, 인스턴스화 계산, 함수마다 `FnFacts` -/
def asmText (nsN : Name) (b : Array Nat) (nImp : Nat) (fs : Array (String × Nat)) (M : module) : CommandElabM String := do
  let .MODULE _ _ _ _ _ _ (.«%» funcs) _ _ _ _ := M
  let mut tys : Array String := #[]
  let mut facts : Array String := #[]
  let fcs := funcs.toArray
  let mut tyl : Array (List valtype × List valtype) := #[]
  for fi in (Jeongbon.Assemble.cS M).FUNCS do
    let some (.«FUNC%->%» (.«%» a) (.«%» c)) := Jeongbon.Valid.expF fi.TYPE | throwError "jb_gen: 함수 타입이 아님"
    tyl := tyl.push (a, c)
  tys ← tyl.mapM fun (a, c) => liftTermElabM do return s!"({← pr0 (toExpr a)}, {← pr0 (toExpr c)})"
  for (nm, k) in fs do
    let .FUNC _ lcs _ := fcs[k]!
    let vts := lcs.map fun | .LOCAL t => t
    let some ds := vts.mapM Jeongbon.Assemble.cdflt | throwError "jb_gen: 기본값 없는 지역 변수"
    let (v, d) ← liftTermElabM do return (← pr0 (toExpr vts), ← prOpts ds)
    if (memImport? M).isSome then
      facts := facts.push <|
        s!"theorem fn_{nm} \{mi : moduleinst} \{V : store} (hi : IsI M mi V) (hw : store.wf V) :\n" ++
        s!"    ∃ a fi, mi.FUNCS[{k}]? = some a ∧ V.FUNCS[a]? = some fi ∧ fi.MODULE = mi ∧ FnFacts fi (Fn.{nm}.ty Fn.Index.{nm}) {v}\n" ++
        s!"      (Fn.{nm}.body Fn.Index.{nm}) {tys[nImp + k]!.drop 1 |>.dropEnd 1 |>.toString |> split2} {d} :=\n" ++
        s!"  fnFacts_at (k := {k}) tysOk (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) hi hw"
      continue
    facts := facts.push <|
      s!"theorem fn_{nm} \{S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :\n" ++
      s!"    ∃ fi, S.FUNCS[{nImp + k}]? = some fi ∧ fi.MODULE = cM M ∧ FnFacts fi (Fn.{nm}.ty Fn.Index.{nm}) {v}\n" ++
      s!"      (Fn.{nm}.body Fn.Index.{nm}) {tys[nImp + k]!.drop 1 |>.dropEnd 1 |>.toString |> split2} {d} :=\n" ++
      s!"  fnFacts_of (k := {k}) (cshape inst) tysOk (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) hS hw"
  -- 바깥 함수마다의 사실
  let .MODULE _ (.«%» ims) _ _ _ _ _ _ _ _ _ := M
  let inms := (ims.map fun i => String.ofList ((Jeongbon.Wasm.importName i).map Char.ofNat)).toArray
  for i in [0:nImp] do
    let nm := sanitize ((inms[i]!.splitOn ".").getLastD "")
    facts := facts.push <|
      s!"/-- `{inms[i]!}` -/\ntheorem imp_{nm} \{S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :\n" ++
      s!"    ∃ fi, S.FUNCS[{i}]? = some fi ∧ HostFacts fi {i} {tys[i]!.drop 1 |>.dropEnd 1 |>.toString |> split2} :=\n" ++
      s!"  hostFacts_of tysOk (by kernel_rfl) (by kernel_rfl) hS hw"
  if nImp > 0 then
    facts := facts.push s!"/-- 바깥 함수들의 이름 (번호 순서) -/\ndef imps : List String := {inms.toList.map fun s => s.quote}"
  if (Jeongbon.Assemble.cM M).MEMS[0]? == some 0 then
    facts := facts.push "theorem mem0 : (cM M).MEMS[0]? = some 0 := by kernel_rfl"
  -- 공유 메모리 모듈은 시작 코드가 스레드로 돈다(`Assemble/ParMod.lean`): 순차 부팅 검사 대신 시작 코드의 꼴만
  let boot := if (Jeongbon.Assemble.cS M).MEMS.any Jeongbon.Wasm.isShared
    then "theorem codeP : cI M = startInstrs (startOf M) := by kernel_rfl"
    else "theorem bootOk : bootB M = true := by kernel_rfl"
  let imps := "\n".intercalate (fs.map fun (nm, _) => s!"import {nsN}.Fn.{nm}.Body").toList
  let mut checks := s!"theorem inst : (cinst (S0 M) (ixOf M) M).isSome = true := by kernel_rfl
theorem code : cI M = (itemsOf M).flatMap Item.code ++ startInstrs (startOf M) := by kernel_rfl
{boot}
theorem tysOk : tysB M tys = true := by kernel_rfl
theorem linkOk : linkTB bytes.MT M = true := by kernel_rfl"
  if let some mt := memImport? M then
    let .MODULE _ _ _ _ _ _ _ (.«%» ds) (.«%» es) st _ := M
    let some ie := Jeongbon.Assemble.elemInstrs es | throwError "jb_gen: 원소 세그먼트"
    let some id := Jeongbon.Assemble.dataInstrs ds | throwError "jb_gen: 데이터 세그먼트"
    let is0 ← liftTermElabM do pr0 (toExpr (ie ++ (id ++ Jeongbon.Assemble.startInstrs st)))
    checks := s!"/-- import하는 공유 메모리의 타입 -/
def mt : memtype := {← liftTermElabM do pr0 (toExpr mt)}
/-- 인스턴스화가 도는 코드 -/
def is0 : List instr := {is0}

/-! 저장소 `A`(다른 인스턴스가 얼마나 있는지)를 기호로 둔 계산 -/
theorem inst : ∀ A, (cinst A ix1 M).isSome = true := by kernel_rfl_all
theorem code : ∀ A, iI A M = is0 := by kernel_rfl_all
theorem linkOk : ∀ A, linkI mt bytes.MT M A = true := by kernel_rfl_all
theorem sepOk : sepB M = true := by kernel_rfl
theorem tysOk : tysI M tys = true := by kernel_rfl"
  return s!"-- 자동 생성: Jeongbon.Tool.Gen(#jb_gen). 고치지 않는다.
import Jeongbon.Assemble.{if (memImport? M).isSome then "InstAt" else "Verify"}
import Jeongbon.Tool.Fn
import Jeongbon.Tool.Split
import {nsN}.Lock
import {nsN}.Fn.Index
{imps}

/-! # 모듈의 조립: 바이트의 디코드·검증, 인스턴스화 계산, 함수마다의 사실 -/

set_option maxRecDepth 1000000

namespace {nsN}.Asm
open Jeongbon Jeongbon.Wasm Jeongbon.Rules Jeongbon.Assemble Jeongbon.Decode

def bytes : List Nat := {b.toList}
#jb_split bytes

noncomputable abbrev M : module := bytes.M

/-- 함수의 이름과 번호 -/
def fnames : List (String × Nat) := {(fs.map fun (nm, k) => (nm, nImp + k)).toList.map fun (n, k) => (n.quote, k)}

/-- 내보낸 함수: 이름과 번호 -/
def exports : List (String × Nat) := {(exportList M).map fun (n, k) => (n.quote, k)}

theorem bytes_eq : (Bytes.toList Lock.bytes).map (·.toNat) = bytes := by kernel_rfl

/-- 함수마다 매개변수와 결과 타입 -/
def tys : List (List valtype × List valtype) := [
  {",\n  ".intercalate tys.toList}]

{checks}

{"\n\n".intercalate facts.toList}

end {nsN}.Asm
"
where
  split2 (s : String) : String := s.replace "], [" "] ["

/-! ## 뼈대: 할당자의 자리, 부르는 함수의 import, 라이브러리 함수의 계약, 남은 함수의 계약 뼈대 -/

/-- 메모리의 정적 자리: 할당자의 빈 목록 머리와 끝 자리, 스택 포인터의 처음 값 -/
structure LayoutInfo where
  fb : Nat
  ta : Nat
  sp? : Option Nat

/-- 함수 코드가 할당자의 `alloc`이면 그 정적 자리를 읽는다 -/
def findLayout (M : module) : CommandElabM (Option LayoutInfo) := do
  let .MODULE _ _ _ (.«%» gs) _ _ (.«%» fs) _ _ _ _ := M
  let sp? := match gs.head? with
    | some (.GLOBAL _ [.CONST .I32 (.«%» k)]) => some k
    | _ => none
  for f in fs do
    let .FUNC _ _ body := f
    let r ← liftTermElabM do
      let fb ← mkFreshExprMVar (mkConst ``Nat); let ta ← mkFreshExprMVar (mkConst ``Nat)
      if ← isDefEq (toExpr body) (← unfoldDefinition (mkApp2 (mkConst ``Jeongbon.Lib.allocCode) fb ta)) then
        let fb ← instantiateMVars fb; let ta ← instantiateMVars ta
        return (natOf? fb).bind fun a => (natOf? ta).map fun b => (a, b)
      else return none
    if let some (fb, ta) := r then return some ⟨fb, ta, sp?⟩
  return none

/-- 자동 생성 파일인가 (사람이 손댄 파일은 덮어쓰지 않는다) -/
def ours (p : System.FilePath) : IO Bool := do
  if ← p.pathExists then return (← IO.FS.readFile p).startsWith "-- 자동 생성" else return true

/-- 호출 그래프에서 `a`에서 `b`로 가는 길이 있는가 -/
partial def reaches (calls : Array (List Nat)) (nImp a b : Nat) : Bool := Id.run do
  let mut seen : List Nat := []
  let mut todo := [a]
  while !todo.isEmpty do
    let x := todo.head!; todo := todo.tail!
    if seen.contains x then continue
    seen := x :: seen
    if x < nImp then continue
    for y in calls[x - nImp]! do
      if y == b then return true
      todo := y :: todo
  return false

/-- 끝나지 않는 함수: 몸통이 제자리 루프뿐이거나, 돌아오는 길 없이 그런 함수를 부르고 끝난다 (`panic = loop {}`) -/
partial def divs (fs : List func) (texts : Array String) (nImp : Nat) : Array Bool := Id.run do
  let mut d : Array Bool := fs.toArray.map fun _ => false
  let mut go := true
  while go do
    go := false
    for (f, i) in fs.zipIdx do
      if d[i]! then continue
      let .FUNC _ _ body := f
      let last := (body.reverse.dropWhile fun | .UNREACHABLE => true | _ => false).head?
      let r := match last with
        | some (.LOOP _ [.BR (.«%» 0)]) => true
        | some (.CALL (.«%» k)) => k ≥ nImp && d.getD (k - nImp) false
        | _ => false
      if r && !((texts[i]!.splitOn "instr.RETURN").length > 1) then d := d.set! i true; go := true
  return d

/-- 불리면 안 되는 함수: 끝나지 않는 함수와, 그것을 거쳐야만 닿는 함수 (패닉 문구를 만드는 함수들).
닿는 코드가 표나 참조로 함수를 부르면 무엇이 불릴지 여기서는 알 수 없으므로 끝나지 않는 함수만 고른다. -/
def deads (fs : List func) (texts : Array String) (nImp : Nat) (roots : List Nat) (calls : Array (List Nat)) : Array Bool := Id.run do
  let d := divs fs texts nImp
  if !d.any id then return d
  let mut seen : Array Bool := fs.toArray.map fun _ => false
  let mut todo := roots
  while !todo.isEmpty do
    let k := todo.head!; todo := todo.tail!
    if k < nImp || seen.getD (k - nImp) true || d[k - nImp]! then continue
    seen := seen.set! (k - nImp) true
    if ["CALL_INDIRECT", "CALL_REF", "REF.FUNC"].any fun w => (texts[k - nImp]!.splitOn w).length > 1 then return d
    todo := calls[k - nImp]! ++ todo
  return seen.map (!·)

def valPat (t : valtype) (x : String) : String × String × String :=
  match t with
  | .I32 => (s!"i32c {x}", s!"({x} : Nat)", s!"{x} < 2 ^ 32")
  | .I64 => (s!".CONST .I64 (.«%» {x})", s!"({x} : Nat)", s!"{x} < 2 ^ 64")
  | .F32 => (s!".CONST .F32 {x}", s!"({x} : num_ .F32)", s!"num_.wf .F32 {x}")
  | .F64 => (s!".CONST .F64 {x}", s!"({x} : num_ .F64)", s!"num_.wf .F64 {x}")
  | .V128 => (s!".VCONST .V128 {x}", s!"({x} : vec_ .V128)", s!"(val.VCONST .V128 {x}).wf")
  | .REF .. => (s!"ref.to_val {x}", s!"({x} : ref)", s!"ref.wf {x}")
  | _ => (x, s!"({x} : val)", s!"val.wf {x}")

/-! ## 증명된 라이브러리에서 같은 함수 찾기

`Libs/<이름>/`은 `scripts/lib.py`가 명세의 `deps`(해시)대로 놓은, 이미 증명된 프로젝트다. 본문 모듈은 같은 생성기가 쓴 글이고
모듈 수준 번호가 빠져 있으므로, 부르는 함수의 이름만 지우면 글이 같은 것이 곧 본문이 같은 것이다. -/

structure LibFn where
  ns : String
  name : String
  hash : String
  key : String
  callees : List String
  proof : String
  /-- 할당자 자리(`Layout.lean`의 정의들) -/
  layout : String

/-- `Layout.lean`에서 자리를 정한 줄들 -/
def layoutKey (txt : String) : String := "\n".intercalate ((txt.splitOn "\n").filter fun l => l.startsWith "def H" || l.startsWith "abbrev G")

/-- 글에 정적 주소일 수 있는 수가 나오는가 (`Jeongbon.Tool.staticNum`과 같은 기준) -/
def hasStatic (t : String) : Bool :=
  (t.split fun c => !(c.isAlphanum || c == '_')).any fun w => match w.toNat? with | some n => Jeongbon.Tool.isStaticNum n | none => false

/-- 본문 모듈의 글에서 이름을 지운 열쇠와, 부르는 함수의 이름들 -/
def bodyKey (txt : String) : String × List String := Id.run do
  let mut out : Array String := #[]
  let mut cs : List String := []
  for l in txt.splitOn "\n" do
    if l.startsWith "namespace " || l.startsWith "end " || l.startsWith "--" then continue
    if l.startsWith "  callees := " then
      let ps := (l.splitOn "(\"").drop 1
      cs := ps.map fun p => (p.splitOn "\"").head!
      out := out.push ("callees" ++ String.join (ps.map fun p => String.join ((p.splitOn "\"").drop 1)))
    else out := out.push l
  return ("\n".intercalate out.toList, cs)

/-- 수를 지운 열쇠: 정적 자리의 주소만 다른 본문을 알아본다 -/
def looseKey (k : String) : String := Id.run do
  let mut out := ""
  let mut inNum := false
  for c in k.toList do
    if c.isDigit then
      if !inNum then out := out.push '#'
      inNum := true
    else out := out.push c; inNum := false
  return out

/-- `Libs` 아래의 함수 전부 -/
def loadLibs : IO (Array LibFn) := do
  let root : System.FilePath := "Libs"
  unless ← root.pathExists do return #[]
  let mut out : Array LibFn := #[]
  for d in (← root.readDir).qsort (·.fileName < ·.fileName) do
    unless ← (d.path / "lakefile.toml").pathExists do continue
    let lf ← IO.FS.readFile (d.path / "lakefile.toml")
    let some after := (lf.splitOn "[[lean_lib]]")[1]? | continue
    let some (ns : String) := (after.splitOn "\"")[1]? | continue
    let hash ← if ← (d.path / "hash").pathExists then IO.FS.readFile (d.path / "hash") else pure ""
    let fdir := d.path / ns / "Fn"
    let lp := d.path / ns / "Layout.lean"
    let layout ← if ← lp.pathExists then layoutKey <$> IO.FS.readFile lp else pure ""
    unless ← fdir.pathExists do continue
    for f in (← fdir.readDir).qsort (·.fileName < ·.fileName) do
      unless ← (f.path / "Body.lean").pathExists do continue
      let (key, callees) := bodyKey (← IO.FS.readFile (f.path / "Body.lean"))
      out := out.push { ns, name := f.fileName, hash := hash.trimAscii.toString, key, callees, layout, proof := ← IO.FS.readFile (f.path / "Proof.lean") }
  return out

/-- `jb_fn … calls a b`나 `jb_use … calls a b`에 적힌 이름 -/
def callsOf (proof : String) : List String :=
  match (proof.splitOn "\njb_")[1]? with
  | none => []
  | some r =>
    let r := (r.splitOn "requires").head!
    match (r.splitOn " calls ")[1]? with
    | none => []
    | some c => ((c.splitOn "\n").head!.splitOn " ").filter (· != "")

def scaffold (nsN : Name) (outDir : System.FilePath) (nImp : Nat) (names : Array String)
    (tyl : Array (List valtype × List valtype)) (calls : Array (List Nat)) (layout? : Option LayoutInfo) (M : module) : CommandElabM Unit := do
  let .MODULE _ _ _ _ _ _ (.«%» fs) _ _ _ _ := M
  let auto := "-- 자동 생성: Jeongbon.Tool.Gen(#jb_gen). 고치지 않는다.\n"
  if let some l := layout? then
    let sp := match l.sp? with
      | some k => s!"\n/-- 스택 포인터의 처음 값 -/\nabbrev G : Option val := some (i32c {k})\n"
      | none => "\n/-- 스택 포인터가 없는 모듈 -/\nabbrev G : Option val := none\n"
    discard <| writeIfChanged (outDir / "Layout.lean") (auto ++
      s!"import Jeongbon.Lib.World\n\nnamespace {nsN}\nopen Jeongbon.Wasm Jeongbon.Lib\n\n" ++
      s!"/-- 할당자의 정적 자리 -/\ndef H : HL := ⟨{l.fb}, {l.ta}, {l.fb + 128}, by decide, by decide⟩\n{sp}\nend {nsN}\n")
  -- 라이브러리 정리(`jb_recipe`)로 끝나는 함수
  let mut recipe : Array Bool := #[]
  for i in [0:fs.length] do
    let fi := nImp + i
    let .FUNC _ lcs body := fs[i]!
    let lib ← liftTermElabM do
      let vts := lcs.map fun | .LOCAL t => t
      let some ds := vts.mapM Jeongbon.Assemble.cdflt | return false
      let H? ← match layout? with
        | none => pure none
        | some l => do
          let f := mkApp3 (mkConst ``Jeongbon.Lib.HL.mk) (mkNatLit l.fb) (mkNatLit l.ta) (mkNatLit (l.fb + 128))
          let (ms, _, _) ← forallMetaTelescope (← inferType f)
          pure (some (mkAppN f ms))
      Jeongbon.Tool.withImpls fun _ => do
        for r in ← Jeongbon.Tool.allRecipes do
          let known := match H? with | some H => [(`H, H)] | none => []
          let s ← Meta.saveState
          if (← Jeongbon.Tool.matchRecipe r known (toExpr body) (toExpr vts) (toExpr ds) (toExpr tyl[fi]!.1) (toExpr tyl[fi]!.2)).isSome then
            return true
          s.restore
        return false
    recipe := recipe.push lib
  -- 증명된 라이브러리의 같은 함수: 본문이 같고 부르는 함수끼리도 짝이 맞아야 한다
  let libs ← loadLibs
  let mut keys : Array String := #[]
  unless libs.isEmpty do
    for i in [0:fs.length] do
      keys := keys.push (bodyKey (← IO.FS.readFile (outDir / "Fn" / names[nImp + i]! / "Body.lean"))).1
  let texts ← fs.toArray.zipIdx.mapM fun (_, i) => do return ← IO.FS.readFile (outDir / "Fn" / names[nImp + i]! / "Body.lean")
  let start := match M with | .MODULE _ _ _ _ _ _ _ _ _ (some (.START (.«%» k))) _ => [k] | _ => []
  let dead := deads fs texts nImp (start ++ (exportList M).map (·.2)) calls
  let layP := outDir / "Layout.lean"
  let lay0 ← if layout?.isSome && (← layP.pathExists) then layoutKey <$> IO.FS.readFile layP else pure ""
  -- 자리가 다른 모듈로 옮길 수 있는 증명: 함수와 바로 부르는 함수들의 글에 정적 주소가 없다
  let movable := fun (g : LibFn) => g.layout == lay0 ||
    (!hasStatic g.key && !hasStatic g.proof && g.callees.all fun c => libs.all fun h => !(h.ns == g.ns && h.name == c) || !hasStatic h.proof)
  let isRecipe := fun (g : LibFn) => (g.proof.splitOn "\njb_lib ").length > 1
  let rec same (fuel : Nat) (seen : List (Nat × String)) (i : Nat) (g : LibFn) : Bool :=
    match fuel with
    | 0 => false
    | fuel + 1 =>
      if seen.contains (i, g.ns ++ "." ++ g.name) then true else
      if recipe[i]! && isRecipe g then true else
      keys[i]! == g.key && calls[i]!.length == g.callees.length &&
        (calls[i]!.zip g.callees).all fun (k, c) =>
          k ≥ nImp && match libs.find? (fun h => h.ns == g.ns && h.name == c) with
            | some h => same fuel ((i, g.ns ++ "." ++ g.name) :: seen) (k - nImp) h
            | none => false
  let mut links : Array String := #[]
  let mut reused : Array String := #[]
  for i in [0:fs.length] do
    let fi := nImp + i
    let nm := names[fi]!
    let dir := outDir / "Fn" / nm
    let x := s!"{nsN}.Fn.{nm}"
    let deps := calls[i]!.filter fun k => k ≥ nImp && !reaches calls nImp k fi
    let lay := if layout?.isSome then s!"import {nsN}.Layout\n" else ""
    discard <| writeIfChanged (dir / "Deps.lean") (auto ++ s!"import Jeongbon.Tool.Fn\nimport {x}.Body\n{lay}" ++
      String.join (deps.map fun k => s!"import {nsN}.Fn.{names[k]!}.Proof\n"))
    discard <| writeIfChanged (dir / "No.lean") (auto ++ s!"import Jeongbon.Tool.FnExt\n\n/-- `{nm}`의 함수 번호: 이 함수를 표나 참조로 부르는 쪽만 import한다 (번호가 바뀌면 그쪽만 다시 검증한다) -/\n@[reducible] def {x}.no : Nat := {fi}\n")
    links := links.push s!"import {x}.Proof\n"
    let pf := dir / "Proof.lean"
    let use? := if recipe[i]! then none else libs.find? fun g => !isRecipe g && movable g && same 100 [] i g
    if recipe[i]! then
      if ← ours pf then
        discard <| writeIfChanged pf (auto ++ s!"import {x}.Deps\n\njb_lib {x}\n")
    else if let some g := use? then
      -- 표나 참조로 부르는 함수(`calls`)의 짝
      let ls := (callsOf g.proof).filterMap fun c => (libs.find? fun h => h.ns == g.ns && h.name == c).bind fun h =>
        ((List.range fs.length).find? fun j => same 100 [] j h).map fun j => names[nImp + j]!
      if ← ours pf then
        let c := if ls.isEmpty then "" else " calls " ++ " ".intercalate ls
        discard <| writeIfChanged pf (auto ++ s!"-- 증명된 라이브러리 {g.ns} (해시 {g.hash})\nimport {x}.Deps\nimport Jeongbon.Tool.Use\nimport {g.ns}.Fn.{g.name}.Proof\n" ++
          String.join (ls.map fun l => s!"import {nsN}.Fn.{l}.Proof\nimport {nsN}.Fn.{l}.No\n") ++
          s!"\njb_use {x} from {g.ns}.Fn.{g.name}{c}\n")
        reused := reused.push nm
    else if !(← pf.pathExists) && (libs.any fun g => g.name == nm && looseKey g.key == looseKey keys[i]!) then
      -- 정적 자리의 주소만 다른 함수: 라이브러리의 증명 글을 옮겨 와 이 모듈의 자리로 다시 돌린다
      let some g := libs.find? fun g => g.name == nm && looseKey g.key == looseKey keys[i]! | pure ()
      let t := g.proof.replace s!"{g.ns}.Fn.{nm}" x |>.replace s!"namespace {g.ns}\n" s!"namespace {nsN}\nopen {g.ns}\n"
        |>.replace s!"end {g.ns}\n" s!"end {nsN}\n"
      IO.FS.writeFile pf t
    else if (← ours pf) || !(← pf.pathExists) then
      let ps := tyl[fi]!.1.zipIdx.map fun (t, j) => valPat t s!"a{j}"
      let bs := String.join (ps.map fun p => " " ++ p.2.1)
      let args := ", ".intercalate (ps.map (·.1))
      let rng := String.join (ps.map fun p => " ∧ " ++ p.2.2)
      let (w, w', L) := if layout?.isSome then
          (" ∧ World H fs m S L G", " ∧ World H fs m S' L G", " (L : List (Nat × Nat))")
        else (" ∧ S.FUNCS = fs", " ∧ S'.FUNCS = fs", "")
      if dead[i]! then
        IO.FS.writeFile pf (s!"import {x}.Deps\n\n/-! # `{nm}`: 불리지 않는다 (끝나지 않는 패닉이거나 그 안에서만 쓰인다) -/\n\nnamespace {nsN}\n" ++
          s!"open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib\n\n" ++
          s!"jb_fn {x}{bs}\n  requires False\n  ensures True\n\nend {nsN}\n")
        continue
      IO.FS.writeFile pf (s!"import {x}.Deps\n\n/-! # `{nm}`: 계약을 채운다 -/\n\nnamespace {nsN}\n" ++
        s!"open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib\n\n" ++
        s!"jb_fn {x}{bs}{L} may_trap\n  requires args = [{args}]{w}{rng}\n" ++
        s!"  ensures vs.length = {tyl[fi]!.2.length}{w'}\n\nend {nsN}\n")
  discard <| writeIfChanged (outDir / "Link.lean") (auto ++ s!"import Jeongbon.Tool.Link\nimport {nsN}.Asm\n{String.join links.toList}\n#jb_link {nsN}\n")
  unless reused.isEmpty do logInfo m!"jb_gen: 증명된 라이브러리에서 가져온 함수 {reused.size}개: {reused.toList}"

elab "#jb_gen " path:str ns:ident out:str : command => do
  let bs ← IO.FS.readBinFile path.getString
  let b : Array Nat := bs.data.map (·.toNat)
  let some M := decodeModule b.toList | throwError "디코드 실패"
  let fs := match M with | .MODULE _ _ _ _ _ _ (.«%» fs) _ _ _ _ => fs.toArray
  let nImp := numImportedFuncs M
  let names := nameSection b
  let exps := exportNames M
  let nsN := ns.getId
  let outDir : System.FilePath := out.getString
  let mut used : Std.HashSet String := {}
  let mut index : Array String := #[]
  let mut fnames : Array (String × Nat) := #[]
  let mut written := 0
  -- 이름을 먼저 모두 정한다 (부르는 함수의 이름을 본문 모듈에 적으므로)
  let .MODULE _ (.«%» ims) _ _ _ _ _ _ _ _ _ := M
  let mut allNames : Array String := #[]
  for im in ims do
    if let .IMPORT _ _ (.FUNC _) := im then
      let w := String.ofList ((Jeongbon.Wasm.importName im).map Char.ofNat)
      allNames := allNames.push ("imp_" ++ sanitize ((w.splitOn ".").getLastD ""))
  for i in [0:fs.size] do
    let fi := nImp + i
    let raw := (exps.get? fi).getD ((names.get? fi).map (fun n => demangleV0 (demangle n)) |>.getD s!"f{fi}")
    let nm := sanitize raw
    allNames := allNames.push (if allNames.contains nm then s!"{nm}_{fi}" else nm)
  let mut tyl : Array (List valtype × List valtype) := #[]
  for fi in (Jeongbon.Assemble.cS M).FUNCS do
    let some (.«FUNC%->%» (.«%» a) (.«%» c)) := Jeongbon.Valid.expF fi.TYPE | throwError "jb_gen: 함수 타입이 아님"
    tyl := tyl.push (a, c)
  let layout? ← findLayout M
  let mut calls : Array (List Nat) := #[]
  for i in [0:fs.size] do
    let fi := nImp + i
    let raw := (exps.get? fi).getD ((names.get? fi).map (fun n => demangleV0 (demangle n)) |>.getD s!"f{fi}")
    let nm := allNames[fi]!
    used := used.insert nm
    fnames := fnames.push (nm, i)
    let .FUNC tx lcs body := fs[i]!
    let ((fS, lS, bS), norm) ← liftTermElabM do
      (do
        let .«%» tk := tx
        let t := s!"(ι.t {← localOf "t" tk})"
        let l ← pr (toExpr lcs)
        let bb ← pr (toExpr body)
        return (t, l, bb)).run {}
    let modN := nsN ++ `Fn ++ Name.mkSimple nm
    let vts := lcs.map fun | .LOCAL t => t
    let some ds := vts.mapM Jeongbon.Assemble.cdflt | throwError "jb_gen: 기본값 없는 지역 변수"
    let (sigA, sigR, sigE, sigD) ← liftTermElabM do
      return (← pr0 (toExpr tyl[fi]!.1), ← pr0 (toExpr tyl[fi]!.2), ← pr0 (toExpr vts), ← prOpts ds)
    let cs := (norm.getD "f" #[]).toList
    calls := calls.push cs
    let sigC := "[" ++ ", ".intercalate (cs.map fun k => s!"({allNames[k]!.quote}, {tyl[k]!.1.length}, {tyl[k]!.2.length})") ++ "]"
    let sigN := "[" ++ ", ".intercalate ((spaces.filter fun p => p.2 != "f").filterMap fun (_, sp) =>
      let ks := (norm.getD sp #[]).toList
      -- 함수 타입 번호는 본문에 나올 때만 (타입을 쓰는 명령)
      let ks := if sp == "t" && !(bS.splitOn "ι.t ").length > 1 then [] else ks
      if ks.isEmpty then none else some s!"({sp.quote}, {ks})") ++ "]"
    let txt :=
      s!"-- 자동 생성: Jeongbon.Tool.Gen(#jb_gen). 고치지 않는다.\n" ++
      "import Jeongbon.Tool.Ix\n\n" ++
      "set_option linter.unusedVariables false\n\n" ++
      s!"namespace {modN}\nopen Jeongbon.Wasm Jeongbon.Tool\n\n" ++
      s!"/-- 함수 타입 번호 -/\ndef ty (ι : Ix) : typeidx := {fS}\n\n" ++
      s!"/-- 지역 변수 -/\ndef locals (ι : Ix) : List «local» := {lS}\n\n" ++
      s!"/-- 본문 -/\ndef body (ι : Ix) : List instr := {bS}\n\n" ++
      s!"/-- 겉모양과 부르는 함수들 -/\ndef sig : Sig where\n  params := {sigA}\n  results := {sigR}\n  extra := {sigE}\n  defaults := {sigD}\n  callees := {sigC}\n  nums := {sigN}\n\n" ++
      s!"def func (ι : Ix) : Jeongbon.Wasm.func := .FUNC (ty ι) (locals ι) (body ι)\n\n" ++
      s!"end {modN}\n"
    let p := outDir / "Fn" / nm / "Body.lean"
    if ← writeIfChanged p txt then written := written + 1
    let lst (sp : String) := toString ((norm.getD sp #[]).toList)
    index := index.push s!"/-- `{raw}` (함수 {fi}) -/\ndef «{nm}» : Ix := Ix.ofLists {lst "f"} {lst "g"} {lst "t"} {lst "tab"} {lst "mem"} {lst "elem"} {lst "data"} {lst "tag"}"
  let idx :=
    s!"-- 자동 생성: Jeongbon.Tool.Gen(#jb_gen). 고치지 않는다.\nimport Jeongbon.Tool.Ix\n\n" ++
    s!"/-! 함수마다 실제 번호 (조립 모듈만 import한다) -/\n\nnamespace {nsN}.Fn.Index\nopen Jeongbon.Tool\n\n" ++
    "\n\n".intercalate index.toList ++ s!"\n\nend {nsN}.Fn.Index\n"
  discard <| writeIfChanged (outDir / "Fn" / "Index.lean") idx
  discard <| writeIfChanged (outDir / "Asm.lean") (← asmText nsN b nImp fnames M)
  scaffold nsN outDir nImp allNames tyl calls layout? M
  logInfo (toString s!"jb_gen: 함수 {toString fs.size}개, 새로 쓴 본문 {toString written}개")

end Jeongbon.Tool.Gen
