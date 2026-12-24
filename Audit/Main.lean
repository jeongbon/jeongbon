import Lean
import Audit.Export

/-!
# 감사기 (design.md 2절 4번)

소스 텍스트가 아니라 빌드된 커널 환경(.olean)을 완전한 상수 이름으로 읽는다.

    audit record <Ns> <spec.lock>             명세 단계: 신뢰 대상과 명세의 해시를 적는다
    audit check  <Ns> <file.wasm> <spec.lock> 구현 단계: 여섯 가지를 확인한다
    audit modules <Ns …>                      둘째 커널용: 모듈마다 `이름 파일 import…`
    audit export <확인할 목록> <아는 목록> <쓴 이름 파일> <Ns …>  확인할 모듈만 내보낸다

`<Ns>`는 사용자 프로젝트의 이름공간이자 최상위 모듈이다. 정해진 이름:
`<Ns>.spec`(명세), `<Ns>.Lock.bytes`(바이트), `<Ns>.verified`(최종 정리).
명세 폴더는 `<Ns>.spec`을 선언한 모듈과 그 아래 모듈이다.

`lake env`로 실행해서 `LEAN_PATH`가 사용자 프로젝트의 빌드 결과를 가리키게 한다.
-/
open Lean

namespace Audit

/-! ## SHA-256 (FIPS 180-4) -/

def kTab : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

@[inline] def rotr (x : UInt32) (n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))

def sha256 (msg : ByteArray) : String := Id.run do
  let bitLen : UInt64 := msg.size.toUInt64 * 8
  let mut m := msg.push 0x80
  while m.size % 64 != 56 do
    m := m.push 0
  for i in [0:8] do
    m := m.push (bitLen >>> (8 * (7 - i)).toUInt64).toUInt8
  let mut h : Array UInt32 := #[0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
    0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]
  for blk in [0:m.size / 64] do
    let mut w : Array UInt32 := Array.mkEmpty 64
    for t in [0:16] do
      let o := blk * 64 + t * 4
      w := w.push ((m[o]!.toUInt32 <<< 24) ||| (m[o+1]!.toUInt32 <<< 16) |||
        (m[o+2]!.toUInt32 <<< 8) ||| m[o+3]!.toUInt32)
    for t in [16:64] do
      let s0 := rotr w[t-15]! 7 ^^^ rotr w[t-15]! 18 ^^^ (w[t-15]! >>> 3)
      let s1 := rotr w[t-2]! 17 ^^^ rotr w[t-2]! 19 ^^^ (w[t-2]! >>> 10)
      w := w.push (w[t-16]! + s0 + w[t-7]! + s1)
    let mut a := h[0]!; let mut b := h[1]!; let mut c := h[2]!; let mut d := h[3]!
    let mut e := h[4]!; let mut f := h[5]!; let mut g := h[6]!; let mut hh := h[7]!
    for t in [0:64] do
      let S1 := rotr e 6 ^^^ rotr e 11 ^^^ rotr e 25
      let ch := (e &&& f) ^^^ ((~~~ e) &&& g)
      let t1 := hh + S1 + ch + kTab[t]! + w[t]!
      let S0 := rotr a 2 ^^^ rotr a 13 ^^^ rotr a 22
      let mj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
      let t2 := S0 + mj
      hh := g; g := f; f := e; e := d + t1; d := c; c := b; b := a; a := t1 + t2
    h := #[h[0]! + a, h[1]! + b, h[2]! + c, h[3]! + d, h[4]! + e, h[5]! + f, h[6]! + g, h[7]! + hh]
  let hex (x : UInt32) : String :=
    let s := (Nat.toDigits 16 x.toNat).asString
    "".pushn '0' (8 - s.length) ++ s
  return h.foldl (fun acc x => acc ++ hex x) ""

/-! ## 상수 닫힘과 정규 직렬화 -/

/-- 명세 폴더의 `allow` 조항 본문을 지운다. 그 본문만 구현 단계에서 바뀔 수 있다. -/
def eraseAllow (e : Expr) : Expr :=
  e.replace fun s =>
    if s.isAppOfArity `Jeongbon.Clause.allow 2 then
      some (mkApp2 (mkConst `Jeongbon.Clause.allow) s.appFn!.appArg! (mkConst `«_allow»))
    else none

/-- 해시에 들어가는 상수의 몸체. 정리는 문장만 넣는다(증명은 무엇이든 같다). -/
def parts (inSpec : Name → Bool) (ci : ConstantInfo) : List Expr :=
  let er (e : Expr) := if inSpec ci.name then eraseAllow e else e
  match ci with
  | .defnInfo v => [er v.type, er v.value]
  | .opaqueInfo v => [er v.type, er v.value]
  | _ => [ci.type]

/-- 함께 따라가야 하는 상수 (귀납형의 생성자와 재귀자, 생성자의 귀납형). -/
def extra (ci : ConstantInfo) : List Name :=
  match ci with
  | .inductInfo v => v.all ++ v.ctors ++ v.all.map (· ++ `rec)
  | .ctorInfo v => [v.induct]
  | .recInfo v => v.all
  | _ => []

partial def closure (env : Environment) (inSpec : Name → Bool) (proofs : Bool) (roots : List Name) :
    Except String (Array Name) := do
  let mut seen : NameSet := {}
  let mut out : Array Name := #[]
  let mut todo := roots
  while true do
    match todo with
    | [] => break
    | n :: rest =>
      todo := rest
      if seen.contains n then continue
      seen := seen.insert n
      let some ci := env.find? n | throw s!"상수가 없다: {n}"
      out := out.push n
      let es := match ci, proofs with
        | .thmInfo v, true => [v.type, v.value]
        | _, _ => parts inSpec ci
      for e in es do
        todo := e.getUsedConstants.toList ++ todo
      todo := extra ci ++ todo
  return out

structure Ser where
  ids : Std.HashMap Expr Nat := {}
  out : Array String := #[]

def lvl : Level → String
  | .zero => "0"
  | .succ l => s!"(s {lvl l})"
  | .max a b => s!"(m {lvl a} {lvl b})"
  | .imax a b => s!"(i {lvl a} {lvl b})"
  | .param n => s!"(p {repr n})"
  | .mvar _ => "?"

partial def ser (e : Expr) : StateM Ser Nat := do
  if let some i := (← get).ids.get? e then return i
  let line ← match e with
    | .bvar i => pure s!"B {i}"
    | .fvar _ | .mvar _ => pure "?"
    | .sort l => pure s!"S {lvl l}"
    | .const n ls => pure s!"C {repr n} {ls.map lvl}"
    | .app f a => do pure s!"A {← ser f} {← ser a}"
    | .lam _ t b _ => do pure s!"L {← ser t} {← ser b}"
    | .forallE _ t b _ => do pure s!"P {← ser t} {← ser b}"
    | .letE _ t v b nd => do pure s!"T {← ser t} {← ser v} {← ser b} {nd}"
    | .lit (.natVal n) => pure s!"N {n}"
    | .lit (.strVal s) => pure s!"X {repr s}"
    | .mdata _ b => do return (← ser b)
    | .proj s i b => do pure s!"J {repr s} {i} {← ser b}"
  modifyGet fun st =>
    let i := st.out.size
    (i, { ids := st.ids.insert e i, out := st.out.push line })

def serConst (inSpec : Name → Bool) (ci : ConstantInfo) : StateM Ser String := do
  let head := match ci with
    | .axiomInfo _ => "axiom" | .defnInfo _ => "def" | .thmInfo _ => "thm"
    | .opaqueInfo _ => "opaque" | .quotInfo _ => "quot"
    | .inductInfo v => s!"ind {v.numParams} {v.numIndices} {v.all} {v.ctors} {v.isUnsafe}"
    | .ctorInfo v => s!"ctor {v.induct} {v.cidx} {v.numParams} {v.numFields}"
    | .recInfo _ => "rec"
  let ids ← (parts inSpec ci).mapM ser
  return s!"{head} {repr ci.name} {ci.levelParams} {ids} {ci.isUnsafe}"

/-! ## 확인 -/

def die (msg : String) : IO α := throw <| IO.userError s!"감사 실패: {msg}"

def ok (msg : String) : IO Unit := IO.println s!"  ✓ {msg}"

/-- 명세 폴더 모듈인가. -/
def specModules (env : Environment) (ns : Name) : IO (Name → Bool) := do
  let some idx := env.getModuleIdxFor? (ns ++ `spec) | die s!"{ns ++ `spec}이 없다"
  let specMod := env.header.moduleNames[idx.toNat]!
  return fun m => specMod.isPrefixOf m

def inSpecFn (env : Environment) (isSpecMod : Name → Bool) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some i => isSpecMod env.header.moduleNames[i.toNat]!
  | none => false

def specHash (env : Environment) (ns : Name) : IO String := do
  let isSpecMod ← specModules env ns
  let inSpec := inSpecFn env isSpecMod
  let names ← match closure env inSpec false [`Jeongbon.Wasm.Verified, ns ++ `spec] with
    | .ok a => pure a
    | .error e => die e
  let names := names.qsort (fun a b => a.toString < b.toString)
  let (lines, st) := (names.mapM fun n => serConst inSpec (env.find? n).get!).run {}
  let text := String.intercalate "\n" (st.out.toList ++ ["--"] ++ lines.toList)
  IO.println s!"  신뢰 대상 + 명세: 상수 {names.size}개, 식 노드 {st.out.size}개"
  return sha256 text.toUTF8

def load (mod : Name) : IO Environment := do
  initSearchPath (← findSysroot)
  importModules #[{ module := mod }] {} (loadExts := false)

/-- `Lock.bytes`의 값을 커널 식에서 직접 읽는다 (컴파일된 코드는 쓰지 않는다). -/
partial def readNat : Expr → Option Nat
  | .lit (.natVal n) => some n
  | .mdata _ e => readNat e
  | e => if e.isAppOfArity ``OfNat.ofNat 3 && e.appFn!.appFn!.appArg! == mkConst ``Nat then
      readNat e.appFn!.appArg! else none

partial def readChunks : Expr → Option (List (Nat × Nat))
  | .mdata _ e => readChunks e
  | e =>
    if e.isAppOfArity ``List.nil 1 then some []
    else if e.isAppOfArity ``List.cons 3 then do
      let c := e.appFn!.appArg!
      unless c.isAppOfArity `Jeongbon.Chunk.mk 2 do none
      let v ← readNat c.appFn!.appArg!
      let l ← readNat c.appArg!
      let rest ← readChunks e.appArg!
      some ((v, l) :: rest)
    else none

def chunkBytes (cs : List (Nat × Nat)) : ByteArray :=
  cs.foldl (init := .empty) fun acc (v, l) =>
    (List.range l).foldl (init := acc) fun acc i => acc.push (v / 256 ^ i % 256).toUInt8

/-- Lean이 귀납 타입 `I`마다 스스로 만드는 `I.ctorIdx`의 실행용 짝 `I.ctorIdx._impl := fun … x => getObjTagNat x`인가.
사람이 붙인 `implemented_by`는 이 모양이 아니므로 그대로 거부된다. -/
def isAutoCtorIdx (env : Environment) (n i : Name) : Bool :=
  match n, env.find? n.getPrefix, env.find? i with
  | .str ind "ctorIdx", some (.inductInfo _), some c =>
    i == .str (.str ind "ctorIdx") "_impl" && match c.value? (allowOpaque := true) with
      | some v => lam v
      | none => false
  | _, _, _ => false
where lam : Expr → Bool
  | .lam _ _ b _ => lam b
  | .app (.app (.const f _) _) (.bvar 0) => f == ``getObjTagNat
  | _ => false

def checkAll (ns : Name) (wasm lockFile : System.FilePath) : IO Unit := do
  let env ← load ns
  let isSpecMod ← specModules env ns
  let inSpec := inSpecFn env isSpecMod
  -- 1. 바이트
  let some (.defnInfo b) := env.find? (ns ++ `Lock.bytes) | die "Lock.bytes 정의가 없다"
  unless b.type == mkConst `Jeongbon.Bytes && b.levelParams.isEmpty do die "Lock.bytes의 타입이 Bytes가 아니다"
  let some cs := readChunks b.value | die "Lock.bytes가 청크 목록 리터럴이 아니다"
  let file ← IO.FS.readBinFile wasm
  unless (chunkBytes cs).data == file.data do die s!"{wasm}의 바이트가 Lock.bytes와 다르다"
  ok s!"바이트: {wasm} ({file.size}바이트) = Lock.bytes"
  -- 2. 최종 정리의 타입
  let thm := ns ++ `verified
  let some (.thmInfo t) := env.find? thm | die s!"정리 {thm}이 없다"
  let want := mkApp2 (mkConst `Jeongbon.Wasm.Verified) (mkConst (ns ++ `Lock.bytes)) (mkConst (ns ++ `spec))
  unless t.type == want && t.levelParams.isEmpty do die s!"{thm}의 타입이 {want}가 아니다"
  ok s!"최종 정리: {thm} : {want}"
  -- 3. 해시
  let h ← specHash env ns
  let rec_ ← IO.FS.readFile lockFile
  unless (rec_.splitOn "\n").head! == h do die s!"신뢰 대상이나 명세가 명세 단계와 다르다 ({h} ≠ {(rec_.splitOn "\n").head!})"
  ok s!"해시: {h}"
  -- 4. 명세 폴더의 import
  for i in [0:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    if isSpecMod m then
      for imp in env.header.moduleData[i]!.imports do
        let n := imp.module
        unless n == `Init || (`Jeongbon).isPrefixOf n || (`Mathlib).isPrefixOf n || isSpecMod n ||
            n.components.contains `Spec do
          die s!"명세 모듈 {m}이 {n}을 가져온다"
  ok "명세 폴더의 import"
  -- 5. 명세의 금지 구문
  for (n, ci) in env.constants.toList do
    if inSpec n then
      match ci with
      | .axiomInfo _ => die s!"명세에 axiom {n}"
      | .opaqueInfo _ => die s!"명세에 opaque/partial {n}"
      | _ => pure ()
      if let some i := Compiler.getImplementedBy? env n then
        unless isAutoCtorIdx env n i do die s!"명세에 implemented_by {n}"
      if isExtern env n then die s!"명세에 extern {n}"
  ok "명세의 금지 구문 (partial, opaque, axiom, implemented_by, extern, sorry)"
  -- 6. 공리
  let all ← match closure env inSpec true [thm] with
    | .ok a => pure a
    | .error e => die e
  let std := [``propext, ``Quot.sound, ``Classical.choice]
  let axs := all.filter fun n => match env.find? n with
    | some (.axiomInfo _) => true
    | _ => false
  for a in axs do
    unless std.contains a do die s!"표준이 아닌 공리 {a}"
  ok s!"공리: {axs.toList} (증명이 쓰는 상수 {all.size}개)"

/-! ## 명세의 빌드 지시 (언어·버전, 라이브러리, 파일): 대조하지 않고 빌드가 따른다 -/

def litStr (e : Expr) : Option String :=
  match e with
  | .lit (.strVal s) => some s
  | _ => none

partial def strList (e : Expr) : Option (List String) :=
  match e with
  | .mdata _ b => strList b
  | e =>
    if e.isAppOfArity ``List.nil 1 then some []
    else if e.isAppOfArity ``List.cons 3 then do
      let x ← litStr e.appFn!.appArg!
      (x :: ·) <$> strList e.appArg!
    else none

/-- `Build`의 `lang`/`deps`/`files` 필드 값을 `Build.mk` 항에서 찾는다 -/
structure BuildInfo where
  lang : String
  ver : String
  deps : List (String × String × String)
  files : List String

def buildInfo (env : Environment) (ns : Name) : IO BuildInfo := do
  let some (.defnInfo v) := env.find? (ns ++ `spec) | die s!"{ns ++ `spec} 정의가 없다"
  let found := v.value.find? fun e => e.isAppOfArity `Jeongbon.Build.mk 3
  let some b := found | die "명세에 빌드 지시(Build)가 없다"
  let langE := b.getArg! 0
  let depsE := b.getArg! 1
  let filesE := b.getArg! 2
  let mkLang : Expr → IO (String × String) := fun e => do
    let some ver := litStr e.appArg! | die "빌드 지시의 언어·버전이 문자열 리터럴이 아니다"
    let name ← match e.getAppFn.constName! with
      | `Jeongbon.Lang.rust => pure "rust"
      | `Jeongbon.Lang.c => pure "c"
      | _ => pure ((litStr (e.getArg! 0)).getD "")
    return (name, ver)
  let (lang, ver) ← mkLang langE
  let some files := strList filesE | die "files가 문자열 목록 리터럴이 아니다"
  -- deps: [{ name := …, version := …, hash := … }, …]
  let mut deps : List (String × String × String) := []
  let mut cur := depsE
  let mut okDeps := true
  while cur.isAppOfArity ``List.cons 3 do
    let d := cur.appFn!.appArg!
    unless d.isAppOfArity `Jeongbon.Dep.mk 3 do okDeps := false; break
    match litStr (d.getArg! 0), litStr (d.getArg! 1), litStr (d.getArg! 2) with
    | some n, some vv, some h => deps := deps ++ [(n, vv, h)]
    | _, _, _ => okDeps := false; break
    cur := cur.appArg!
  unless okDeps && cur.isAppOfArity ``List.nil 1 do die "deps가 Dep 목록 리터럴이 아니다"
  return { lang, ver, deps, files }

def jsonStr (s : String) : String :=
  "\"" ++ String.ofList (s.toList.flatMap (fun c => if c == '"' then ['\\', '"'] else if c == '\\' then ['\\', '\\'] else [c])) ++ "\""

def buildJson (b : BuildInfo) : String :=
  let ds := b.deps.map fun (n, v, h) =>
    "{\"name\":" ++ jsonStr n ++ ",\"version\":" ++ jsonStr v ++ ",\"hash\":" ++ jsonStr h ++ "}"
  "{\"lang\":" ++ jsonStr b.lang ++ ",\"version\":" ++ jsonStr b.ver ++
    ",\"deps\":[" ++ String.intercalate "," ds ++ "],\"files\":[" ++
    String.intercalate "," (b.files.map jsonStr) ++ "]}"

/-! ## 둘째 커널(nanoda)에 줄 것: 바뀐 모듈만 -/

def loadAll (roots : List String) : IO Environment := do
  initSearchPath (← findSysroot)
  importModules (roots.map fun r => { module := r.toName }).toArray {} (loadExts := false)

def modules (roots : List String) : IO Unit := do
  let env ← loadAll roots
  for i in [0:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    let imps := env.header.moduleData[i]!.imports.toList.map (·.module.toString)
    IO.println (String.intercalate "\t" ([m.toString, (← findOLean m).toString] ++ imps))

partial def rawName : Name → String
  | .anonymous => ""
  | .str .anonymous s => s
  | .str p s => rawName p ++ "." ++ s
  | .num .anonymous i => toString i
  | .num p i => rawName p ++ "." ++ toString i

def exportMods (check known used : System.FilePath) (roots : List String) : IO Unit := do
  let env ← loadAll roots
  let byName : Std.HashMap String Name := env.header.moduleNames.foldl (fun m n => m.insert n.toString n) {}
  let read (f : System.FilePath) : IO (Array Name) := do
    return (← IO.FS.lines f).filterMap (byName[·]?)
  let u ← JbExport.dumpModules env (← read check) (← read known)
  IO.FS.writeFile used (String.intercalate "\n" (u.toList.map rawName))

end Audit

def main (args : List String) : IO UInt32 := do
  try
    match args with
    | ["record", ns, lockFile] =>
      let ns := ns.toName
      let env ← Audit.load (ns ++ `Spec)
      let h ← Audit.specHash env ns
      IO.FS.writeFile lockFile (h ++ "\n")
      IO.println s!"기록: {lockFile} = {h}"
    | ["build", ns] =>
      IO.println (Audit.buildJson (← Audit.buildInfo (← Audit.load (ns.toName ++ `Spec)) ns.toName))
    | "modules" :: roots => Audit.modules roots
    | "export" :: check :: known :: used :: roots => Audit.exportMods check known used roots
    | ["check", ns, wasm, lockFile] =>
      Audit.checkAll ns.toName wasm lockFile
      IO.println "감사 통과"
    | _ =>
      IO.eprintln "사용법: audit record <Ns> <spec.lock> | audit check <Ns> <file.wasm> <spec.lock>"
      return 2
    return 0
  catch e =>
    IO.eprintln e
    return 1
