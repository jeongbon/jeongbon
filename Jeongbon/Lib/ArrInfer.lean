import Jeongbon.Lib.Arr

/-!
# 메모리를 읽고 쓰는 루프의 불변식 추론 (무신뢰, design.md 8.13)

1. 훑기(`scan`): 루프 몸체를 지역 변수의 일차식으로만 한 번 따라가, 도는 동안 일정하게 느는 변수의 걸음과
   계속 도는 조건을 읽는다. 거기서 도는 횟수 `T`를 셈한다.
2. 절단점: 매개변수는 저장소 `X`(쓰기가 있을 때), 돈 횟수 `q`(유령), 바뀌는 지역 변수. 불변식은
   `보이는 부분 ∧ ?I`이다. 보이는 부분은 훑기로 정해지는 사실이다: `q < T`, `변수 = 처음 + 걸음·q`, 메모리 길이.
3. 본문을 한 번 돌리면 남는 절에서 쓴 주소, 읽은 주소, 지나온 분기 조건이 보인다. 사후조건의 목록을 "앞 `e`칸"으로
   바꾼 후보를 만들고, 서지 않는 후보를 버려 가며 가장 강한 귀납적 연언을 남긴다.
-/

set_option linter.unusedSectionVars false

namespace Jeongbon.Elab
open Lean Meta Elab Tactic
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Rules Jeongbon.Lib

register_option arr.trace : Bool := { defValue := false, descr := "메모리 루프 추론 추적" }

/-! ## 훑기 -/

/-- 루프 머리의 지역 변수에 대한 일차식 -/
structure SLin where
  ks : List (Nat × Int) := []
  c : Int := 0
deriving BEq, Inhabited

def SLin.add (a b : SLin) : SLin := Id.run do
  let mut ks := a.ks
  for (i, k) in b.ks do
    match ks.findIdx? (·.1 == i) with
    | some j => ks := ks.set j (i, ks[j]!.2 + k)
    | none => ks := ks ++ [(i, k)]
  return { ks := ks.filter (·.2 != 0), c := symMod (a.c + b.c) }
def SLin.scale (a : SLin) (k : Int) : SLin := { ks := (a.ks.map fun (i, j) => (i, j * k)).filter (·.2 != 0), c := symMod (a.c * k) }

/-- 비교 -/
inductive Rel | ne | eq | lt | le
deriving BEq, Inhabited
def Rel.neg : Rel → SLin × SLin → Rel × (SLin × SLin)
  | .ne, p => (.eq, p) | .eq, p => (.ne, p) | .lt, (a, b) => (.le, (b, a)) | .le, (a, b) => (.lt, (b, a))

inductive SV | lin (l : SLin) | cmp (r : Rel) (a b : SLin) | unk
deriving BEq, Inhabited

abbrev Cond := Rel × (SLin × SLin)

/-- 참(0 아님)일 때의 조건 -/
def SV.holds (v : SV) (b : Bool) : List Cond :=
  match v with
  | .lin l => let c : Cond := (.ne, (l, {})); [if b then c else Rel.neg c.1 c.2]
  | .cmp r x y => [if b then (r, (x, y)) else Rel.neg r (x, y)]
  | .unk => []

structure SState where
  ls : Array SV
  st : List SV := []
  conds : List Cond := []
deriving Inhabited

def SState.join (a b : SState) : SState :=
  { ls := a.ls.zipWith (fun x y => if x == y then x else .unk) b.ls
    st := (a.st.zip b.st).map fun (x, y) => if x == y then x else .unk
    conds := a.conds.filter b.conds.contains }

structure Scan where
  backs : Array SState := #[]
  load : Bool := false
  store : Bool := false
  gset : Bool := false
deriving Inhabited

private def idxOf (e : Expr) : MetaM Nat := do
  let e ← whnf e
  unless e.isAppOf ``uN.«%» do throwError "scan: 번호"
  let some k ← (evalNat (← instantiateMVars e.appArg!)).run | throwError "scan: 번호"
  return k

private def pop (s : SState) (n : Nat) : SState := { s with st := s.st.drop n }
private def push (s : SState) (v : SV) : SState := { s with st := v :: s.st }
private def top (s : SState) (i : Nat := 0) : SV := s.st[i]?.getD .unk

/-- 몸체를 따라간다. `lab`은 안쪽부터의 레이블이 모은 상태들, 마지막이 이 루프의 머리이다. 그 바깥은 나가는 길. -/
partial def scan (body : Expr) (s0 : SState) (labs : List (IO.Ref (Array SState))) (r : IO.Ref Scan) : MetaM (Option SState) := do
  let some es ← listElems body | throwError "scan: 몸체"
  let mut s := s0
  let br (k : Nat) (s : SState) : MetaM Unit := do
    if let some l := labs[k]? then l.modify (·.push s)
  for e in es do
    let e ← whnf e
    let some n := e.getAppFn.constName? | throwError "scan: 명령"
    let as := e.getAppArgs
    match n with
    | ``instr.«LOCAL.GET» => s := push s (s.ls[← idxOf as[0]!]?.getD .unk)
    | ``instr.«LOCAL.SET» => s := { pop s 1 with ls := s.ls.set! (← idxOf as[0]!) (top s) }
    | ``instr.«LOCAL.TEE» => s := { s with ls := s.ls.set! (← idxOf as[0]!) (top s) }
    | ``instr.CONST =>
      let v ← if (← whnf as[0]!).isConstOf ``numtype.I32 then
          try let k ← idxOf as[1]!; pure (SV.lin { c := symMod k }) catch _ => pure .unk
        else pure .unk
      s := push s v
    | ``instr.BINOP =>
      let i32 := (← whnf as[0]!).isConstOf ``numtype.I32
      let op := (← whnf as[1]!).getAppFn.constName?.getD .anonymous
      let v : SV := if !i32 then .unk else
        match top s 1, top s with
        | .lin a, .lin b =>
          if op == ``binop_.inst0.ADD then .lin (a.add b)
          else if op == ``binop_.inst0.SUB then .lin (a.add (b.scale (-1)))
          else if op == ``binop_.inst0.MUL then
            if b.ks.isEmpty then .lin (a.scale b.c) else if a.ks.isEmpty then .lin (b.scale a.c) else .unk
          else if op == ``binop_.inst0.SHL && b.ks.isEmpty && 0 ≤ b.c && b.c < 32 then .lin (a.scale (2 ^ b.c.toNat))
          else .unk
        | _, _ => .unk
      s := push (pop s 2) v
    | ``instr.RELOP =>
      let i32 := (← whnf as[0]!).isConstOf ``numtype.I32
      let op := (← whnf as[1]!).getAppFn.constName?.getD .anonymous
      let v : SV := if !i32 then .unk else
        match top s 1, top s with
        | .lin a, .lin b =>
          if op == ``relop_.inst0.EQ then .cmp .eq a b
          else if op == ``relop_.inst0.NE then .cmp .ne a b
          else if op == ``relop_.inst0.LT then .cmp .lt a b
          else if op == ``relop_.inst0.GT then .cmp .lt b a
          else if op == ``relop_.inst0.LE then .cmp .le a b
          else if op == ``relop_.inst0.GE then .cmp .le b a
          else .unk
        | _, _ => .unk
      s := push (pop s 2) v
    | ``instr.TESTOP =>
      let v := match top s with
        | .lin a => if a.ks.isEmpty then .unk else SV.cmp .eq a {}
        | .cmp r a b => let (r, (a, b)) := Rel.neg r (a, b); .cmp r a b
        | .unk => .unk
      s := push (pop s 1) v
    | ``instr.UNOP | ``instr.CVTOP => s := push (pop s 1) .unk
    | ``instr.DROP => s := pop s 1
    | ``instr.NOP => pure ()
    | ``instr.SELECT => s := push (pop s 3) (if top s 1 == top s 2 then top s 1 else .unk)
    | ``instr.LOAD => r.modify ({ · with load := true }); s := push (pop s 1) .unk
    | ``instr.STORE => r.modify ({ · with store := true }); s := pop s 2
    | ``instr.«GLOBAL.GET» => s := push s .unk
    | ``instr.BR => br (← idxOf as[0]!) s; return none
    | ``instr.BR_IF =>
      let v := top s
      s := pop s 1
      br (← idxOf as[0]!) { s with conds := v.holds true ++ s.conds }
      s := { s with conds := v.holds false ++ s.conds }
    | ``instr.BR_TABLE =>
      let some ls ← listElems as[0]! | throwError "scan: br_table"
      s := pop s 1
      for l in ls ++ [as[1]!] do br (← idxOf l) s
      return none
    | ``instr.RETURN | ``instr.UNREACHABLE => return none
    | ``instr.BLOCK =>
      let l ← IO.mkRef #[]
      let f ← scan as.back! s (l :: labs) r
      let outs := (← l.get) ++ f.toArray
      let some o := outs[0]? | return none
      s := outs.foldl SState.join o
    | ``instr.«IF%%ELSE%» =>
      let v := top s
      s := pop s 1
      let l ← IO.mkRef #[]
      let f1 ← scan as[1]! { s with conds := v.holds true ++ s.conds } (l :: labs) r
      let f2 ← scan as[2]! { s with conds := v.holds false ++ s.conds } (l :: labs) r
      let outs := (← l.get) ++ f1.toArray ++ f2.toArray
      let some o := outs[0]? | return none
      s := outs.foldl SState.join o
    | ``instr.LOOP =>
      -- 안쪽 루프: 그 안에서 바뀌는 변수는 모른다
      let ms ← loopModifies as.back!
      let s1 := { s with ls := ms.foldl (fun a i => a.set! i .unk) s.ls }
      let l ← IO.mkRef #[]
      let some o ← scan as.back! s1 (l :: labs) r | return none
      s := o
    | _ => throwError "scan: {n}"
  return some s

/-! ## 도는 횟수와 절단점 -/

/-- 일차식을 수식으로 -/
def linExpr (l : Lin) : MetaM Expr := do
  let mut p : Option Expr := none
  let mut n : Option Expr := none
  let add (o : Option Expr) (e : Expr) : MetaM (Option Expr) := match o with
    | none => pure (some e)
    | some x => do return some (← mkAppM ``HAdd.hAdd #[x, e])
  for (e, k) in l.terms do
    let t ← mkMul (natLit k.natAbs) e
    if k > 0 then p ← add p t else n ← add n t
  if l.c > 0 then p ← match p with | none => pure (some (natLit l.c.toNat)) | some x => do pure (some (← mkAdd x (natLit l.c.toNat)))
  if l.c < 0 then n ← add n (natLit l.c.natAbs)
  match n with
  | none => return p.getD (natLit 0)
  | some n' => mkSub (p.getD (natLit 0)) n'

def Lin.div? (l : Lin) (g : Int) : Option Lin :=
  if l.c % g == 0 && l.terms.all (·.2 % g == 0) then some { terms := l.terms.map fun (e, k) => (e, k / g), c := l.c / g } else none

def Lin.isConst (l : Lin) : Bool := l.terms.isEmpty

private def two32 : Int := 4294967296

/-- 조건 하나가 정하는 머리 방문 횟수: `D0 + β·q`가 그 조건을 처음 어기는 `q` 다음 -/
def tripOf (r : Rel) (D0 : Lin) (β : Int) : MetaM (Option Expr) := do
  if β == 0 then return none
  let g := β.natAbs
  match r with
  | .ne =>
    let num := if β > 0 then D0.scale (-1) else D0
    if num.isConst then
      let d := num.c % two32
      return if d % g == 0 then some (natLit ((d / g).toNat + 1)) else none
    let num := { num with c := symMod num.c + g }
    match num.div? g with
    | some l => return some (← linExpr l)
    | none => return some (← mkDiv (← linExpr num) (natLit g))
  | .lt | .le =>
    -- `D = B - A`가 양수인 동안
    if β > 0 then return none
    let D0 := if r == .le then { D0 with c := D0.c + 1 } else D0
    if D0.isConst then return if D0.c ≤ 0 then some (natLit 1) else some (natLit ((D0.c.toNat + g - 1) / g + 1))
    let num := { D0 with c := D0.c + 2 * g - 1 }
    if g == 1 then return some (← linExpr num)
    return some (← mkDiv (← linExpr num) (natLit g))
  | .eq => return none

/-- 넘침 없이 `I + c·q` (또는 `I - c·q`), 넘치면 나머지 -/
def ivExpr (I : Expr) (c : Int) (q : Expr) (T : Expr) : MetaM Expr := do
  let cq ← mkMul (natLit c.natAbs) q
  if c > 0 then
    let e ← mkAdd I cq
    if let (some i, some t) := (← (evalNat I).run, ← (evalNat T).run) then
      if i + c.toNat * (t - 1) ≥ 4294967296 then return ← mkMod e (natLit 4294967296)
    return e
  mkSub I cq

/-- 문맥과 목표에 나오는, 저장소 `S`에 관한 사실을 `X`로 옮긴 것: 전역의 값, 할당자의 상태 -/
def storeFacts (S X : Expr) : TacticM (Array Expr) := withMainContext do
  let mut out := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    if t.isAppOf ``World && t.getAppArgs.contains S then
      let t' := t.replace fun e => if e == S then some X else none
      unless out.contains t' do out := out.push t'
    if let some (_, a, b) := t.eq? then
      if a.isAppOf ``sgval && a.getAppArgs.contains S then
        out := out.push (← mkEq (a.replace fun e => if e == S then some X else none) b)
  return out

elab_rules : tactic
  | `(tactic| wpe_memcut) => withMainContext do
    let some li ← loopInstr? | throwError "memcut"
    let body := li.getArg! 1
    let k := (← loopIndex? body).getD 0
    let mods := ((← loopModifies body).toArray.qsort (· < ·)).toList
    if mods.isEmpty then throwError "memcut: 바뀌는 변수 없음"
    let t ← instantiateMVars (← getMainTarget)
    let z ← normZ (t.getArg! (t.getAppNumArgs - 2))
    unless z.isAppOfArity ``state.«%;%» 2 do throwError "memcut: 상태"
    let S0 := z.appFn!.appArg!
    let f := z.appArg!
    unless f.isAppOfArity ``frame.mk 2 do throwError "memcut: 틀"
    let m := f.appArg!
    let lsE := f.appFn!.appArg!
    let some ls ← listElems lsE | throwError "memcut: 지역 변수"
    let ls := ls.toArray
    -- 값의 식
    let valOf (j : Nat) : Option Expr := do
      let e ← ls[j]?
      guard (e.isAppOfArity ``Option.some 2)
      let c := e.appArg!
      guard (c.isAppOfArity ``val.CONST 2 && c.appArg!.isAppOf ``uN.«%»)
      return c.appArg!.appArg!
    for j in mods do unless (valOf j).isSome do throwError "memcut: 값"
    -- 훑기
    let r ← IO.mkRef ({} : Scan)
    let head ← IO.mkRef (#[] : Array SState)
    let s0 : SState := { ls := (List.range ls.size).toArray.map fun i => .lin { ks := [(i, 1)] } }
    let _ ← scan body s0 [head] r
    let backs ← head.get
    let sc ← r.get
    unless sc.load || sc.store do throwError "memcut: 메모리를 쓰지 않음"
    if backs.isEmpty then throwError "memcut: 돌아오지 않음"
    -- 걸음
    let mut steps : List (Nat × Int) := []
    for j in mods do
      let ds := backs.map fun b => match b.ls[j]! with
        | .lin l => let d := l.add { ks := [(j, -1)] }; if d.ks.isEmpty then some d.c else none
        | _ => none
      if let some (some c) := ds[0]? then
        if ds.all (· == some c) then steps := steps ++ [(j, c)]
    -- 도는 횟수
    let conds := backs[0]!.conds.filter fun c => backs.all (·.conds.contains c)
    let mut T? : Option Expr := none
    for (r, (a, b)) in conds.reverse do
      let D := if r == .ne then a.add (b.scale (-1)) else b.add (a.scale (-1))
      let mut D0 : Lin := { c := D.c }
      let mut β : Int := 0
      let mut ok := true
      for (i, c) in D.ks do
        let some v := valOf i | ok := false; break
        if mods.contains i then
          match steps.find? (·.1 == i) with
          | some (_, s) => β := β + c * s
          | none => ok := false
        D0 := D0.add ((← linOf v).scale c)
      if ok then
        if let some T ← tripOf r D0 β then
          -- 여럿이면 가장 작은 상수, 없으면 처음 것
          match T?, ← (evalNat T).run with
          | none, _ => T? := some T
          | some T0, some n => if (← (evalNat T0).run).all (n < ·) then T? := some T
          | _, none => pure ()
    let some T := T? | throwError "memcut: 도는 횟수를 모름"
    -- 절단점
    let n := mods.length
    let hasX := sc.store
    let stT := mkConst ``store
    let nat := mkConst ``Nat
    let tys := (if hasX then [stT] else []) ++ [nat] ++ mods.map fun _ => nat
    let rec prod : List Expr → Expr
      | [] => nat | [a] => a | a :: as => mkApp2 (mkConst ``Prod [levelZero, levelZero]) a (prod as)
    let α := prod tys
    let ys := mods.filter fun j => !(steps.any (·.1 == j))
    let βT := prod ((if hasX then [stT] else []) ++ [nat] ++ ys.map fun _ => nat)
    let elemTy := (← whnf (← inferType lsE)).appArg!
    let mut lctx ← getLCtx
    let mut keep : Lean.FVarIdSet := {}
    for d in lctx do
      if d.isImplementationDetail then continue
      unless ← Meta.isProp d.type do
        for f in (collectFVars (collectFVars {} (← instantiateMVars d.type)) (← instantiateMVars (d.value?.getD (mkNatLit 0)))).fvarIds do
          keep := keep.insert f
    for d in ← getLCtx do
      if d.isImplementationDetail || keep.contains d.fvarId then continue
      if ← Meta.isProp d.type then lctx := lctx.erase d.fvarId
    let iv ← mkFreshExprMVarAt lctx (← getLocalInstances) (← mkArrow βT (mkSort 0)) .syntheticOpaque `inv
    let x0c := mkConst ``x0
    let comps (x : Expr) : MetaM (Option Expr × Expr × List Expr) := do
      let ps ← natProjs x tys.length
      if hasX then return (ps[0]?, ps[1]!, ps.drop 2) else return (none, ps[0]!, ps.drop 1)
    let zf ← withLocalDeclD `x α fun x => do
      let (X, _, ps) ← comps x
      let mut ls' := ls
      for (j, p) in mods.zip ps do
        let e := ls[j]!
        let c := e.appArg!
        ls' := ls'.set! j (mkApp e.appFn! (mkApp c.appFn! (mkApp c.appArg!.appFn! p)))
      mkLambdaFVars #[x] (mkApp2 z.getAppFn (X.getD S0) (mkApp2 (mkConst ``frame.mk) (← mkListLit elemTy ls'.toList) m))
    let inv ← withLocalDeclD `x α fun x => do
      let (X, q, ps) ← comps x
      let mut vis : Array Expr := #[]
      vis := vis.push (← mkLt q T)
      for (j, p) in mods.zip ps do
        if let some (_, c) := steps.find? (·.1 == j) then
          let some I := valOf j | throwError "memcut"
          vis := vis.push (← mkEq p (← if c == 0 then pure I else ivExpr I c q T))
      if let some X := X then
        let len (S : Expr) : MetaM Expr := do mkAppM ``List.length #[← mkAppM ``smbytes #[S, m, x0c]]
        vis := vis ++ #[← mkEq (← mkAppM ``store.FUNCS #[X]) (← mkAppM ``store.FUNCS #[S0]), ← mkAppM ``MemOk #[X, m, x0c], ← mkEq (← len X) (← len S0)]
        vis := vis ++ (← storeFacts S0 X)
      let xs := (if let some X := X then [X] else []) ++ [q] ++ ((mods.zip ps).filter fun (j, _) => ys.contains j).map (·.2)
      let unk := mkApp iv (← mkNatTuple xs)
      let v := vis.pop.foldr (fun a b => mkApp2 (mkConst ``And) a b) vis.back!
      mkLambdaFVars #[x] (mkApp2 (mkConst ``And) v unk)
    let mu ← withLocalDeclD `x α fun x => do
      let (_, q, _) ← comps x
      mkLambdaFVars #[x] (← mkAppM ``HSub.hSub #[T, q])
    let c ← mkAppM ``Cut.mk #[zf, inv, mu]
    if ← getBoolOption `arr.trace then vlog s!"memcut {k}: T = {← ppExpr T}, 걸음 {steps}, 남는 변수 {ys}, 쓰기 {hasX}"
    unless ← applyCut c α (some (iv.mvarId!, iv.mvarId!, (if hasX then 2 else 1) + ys.length, k)) (some hasX) do throwError "memcut: 맞지 않음"
    let _ := n

/-! ## 절에서 읽기 -/

/-- `x`의 저장소에 이어진 쓰기: (주소, 바이트 수) -/
partial def writesOf (e : Expr) (acc : Array (Expr × Nat)) : MetaM (Array (Expr × Nat)) := do
  let as := e.getAppArgs
  if e.isAppOf ``smemSet && as.size ≥ 5 then
    let bs := as.back!
    let n ← if bs.isAppOfArity ``leb 2 then (evalNat bs.appFn!.appArg!).run else pure none
    -- 인자 차례: … S m x ea bs
    let ea := as[as.size - 2]!
    let S := as[as.size - 5]!
    writesOf S (acc.push (ea, n.getD 0))
  else if e.isAppOf ``sgSet then
    writesOf (as.find? (fun a => a.isAppOf ``smemSet || a.isAppOf ``sgSet) |>.getD (mkNatLit 0)) acc
  else return acc

/-- 식 안에서 `p`인 (묶이지 않은) 부분식 -/
partial def subterms (p : Expr → Bool) (e : Expr) (acc : Array Expr) : Array Expr :=
  let acc := if p e && !acc.contains e then acc.push e else acc
  match e with
  | .app f x => subterms p x (subterms p f acc)
  | .lam _ t b _ | .forallE _ t b _ => subterms p b (subterms p t acc)
  | .mdata _ b => subterms p b acc
  | .letE _ t v b _ => subterms p b (subterms p v (subterms p t acc))
  | _ => acc

def isWds (e : Expr) : Bool := e.isAppOfArity ``wds 4 || e.isAppOfArity ``txt 4
/-- 배열 한 칸의 바이트 수 -/
def cellOf (e : Expr) : Nat := if e.isAppOf ``txt then 1 else 4

deriving instance Inhabited for Lin

/-- 주소 한 무리: 매개변수 부분이 같은 것들 -/
structure Grp where
  L : Lin
  lo : Int
  hi : Int
  /-- 한 칸의 바이트 수 -/
  sz : Nat := 4
deriving Inhabited

/-- 같은 배열의 칸인가: 한 바퀴의 걸음 안에 들거나 이어져 있다 -/
def addGrp (gs : Array Grp) (l : Lin) (n : Nat) (stride : Lin → Int := fun _ => 0) (sz : Nat := 4) : Array Grp := Id.run do
  let base := { l with c := 0 }
  for i in [0:gs.size] do
    let d := gs[i]!.L.add (base.scale (-1))
    let w := (stride base).natAbs
    let lo := min gs[i]!.lo l.c
    let hi := max gs[i]!.hi (l.c + n)
    if gs[i]!.sz == sz && d.terms.isEmpty && (hi - lo ≤ w || (l.c ≤ gs[i]!.hi && gs[i]!.lo ≤ l.c + n)) then
      return gs.set! i { gs[i]! with lo := min gs[i]!.lo l.c, hi := max gs[i]!.hi (l.c + n) }
  return gs.push { L := base, lo := l.c, hi := l.c + n, sz }

structure MemLoop where
  al : AutoLoop
  h0 : Option (MVarId × List Expr) := none
  cons : Array (MVarId × List Expr) := #[]
  params : List FVarId := []
  cands : Array Expr := #[]
deriving Inhabited

/-- 메모리 루프의 후보 -/
def memCands (ml : MemLoop) (leaves : Array Expr) (inScope : Expr → Bool) : MetaM (Array Expr) := do
  let some (_, inits) := ml.h0 | return #[]
  let ps := ml.params
  let (X?, q, ys, S0?) := if ml.al.hasX then (some (mkFVar ps[0]!), mkFVar ps[1]!, ps.drop 2, inits[0]?) else (none, mkFVar ps[0]!, ps.drop 1, none)
  let y0s := if ml.al.hasX then inits.drop 2 else inits.drop 1
  let isPar (e : Expr) : Bool := ps.any fun p => e == mkFVar p
  let atInit (l : Lin) : MetaM Lin := do
    let mut r : Lin := { c := l.c }
    for (e, k) in l.terms do
      if e == q then continue
      match (ys.zip y0s).find? (fun (y, _) => e == mkFVar y) with
      | some (_, v) => r := r.add ((← linOf v).scale k)
      | none => r := r.add { terms := [(e, k)] }
    return r
  let mut cs : Array Expr := #[]
  -- `2^32`와 `4294967296`은 같은 후보다
  let plain (e : Expr) : Expr := e.replace fun a =>
    if a.isAppOfArity ``HPow.hPow 6 && a.appArg!.nat? == some 32 && a.appFn!.appArg!.nat? == some 2 then some (natLit 4294967296) else none
  let push (cs : Array Expr) (e : Expr) : Array Expr := let e' := plain e; if cs.any (plain · == e') then cs else cs.push e
  -- 쓰기와 읽기의 무리
  let mut ws : Array Grp := #[]
  let stride (l : Lin) : Int := l.coeff q
  let mut lds : Array (Expr × Lin × Nat) := #[]
  let mut known := true
  for (g, args) in ml.cons do
    if X?.isSome then
      for (ea, n) in ← writesOf args[0]! #[] do
        let l ← linOf ea
        if n == 0 || l.terms.any (fun (e, _) => !isPar e && (fvarsOf e).any ps.contains) then known := false
        ws := addGrp ws l n stride
    lds ← g.withContext do
      let mut acc := lds
      let mut srcs := args.toArray
      for d in ← getLCtx do
        if d.isImplementationDetail then continue
        if ← Meta.isProp d.type then
          let t ← instantiateMVars d.type
          unless t.isForall || t.isAppOf ``Hid do srcs := srcs.push t
      for t in srcs do
        for a in subterms isLd t #[] do
          if a.hasLooseBVars then continue
          let l ← linOf a.appArg!
          if l.coeff q != 0 && !(acc.any fun (e, _, k) => e == a.appArg! && k == ldSize a) then acc := acc.push (a.appArg!, l, ldSize a)
      return acc
  let mut rs : Array Grp := #[]
  for (_, l, k) in lds do rs := addGrp rs l k stride k
  -- 쓴 자리 밖은 처음 그대로
  let dir (g : Grp) : Int := ((g.L.terms.find? fun (e, _) => isPar e).map (·.2)).getD 0
  if let (some X, some S0) := (X?, S0?) then
    if known then
      let P ← withLocalDeclD `a (mkConst ``Nat) fun a => do
        let mut ps : Array Expr := #[]
        for g in ws do
          let I ← atInit g.L
          let k : Int := dir g
          let (A, B) ← if k > 0 then pure (← linExpr { I with c := I.c + g.lo }, ← linExpr { g.L with c := g.lo })
            else if k < 0 then pure (← linExpr { g.L with c := g.lo - k }, ← linExpr { I with c := I.c + g.hi })
            else pure (← linExpr { g.L with c := g.lo }, ← linExpr { g.L with c := g.hi })
          ps := ps.push (mkApp2 (mkConst ``Or) (← mkLt a A) (← mkLe B a))
        let b := if ps.isEmpty then mkConst ``True else ps.pop.foldr (fun a b => mkApp2 (mkConst ``And) a b) ps.back!
        mkLambdaFVars #[a] b
      -- 조건부로만 쓰는 루프도 있다: 쓰기가 보이는 바퀴에서 메모리 이름을 읽는다
      if let some sm := ml.cons.findSome? fun (_, args) => (subterms (·.isAppOf ``smemSet) args[0]! #[])[0]? then
          let as := sm.getAppArgs
          cs := cs.push (← mkAppM ``Eff #[as[as.size - 4]!, S0, X, P])
  -- 처리한 칸 수: 무리의 주소와 배열의 처음 `p`의 차이 / 4
  let progress (g : Grp) (p : Expr) (u : Nat) : MetaM (Option (Expr × Bool)) := do
    let k : Int := dir g
    if k == 0 then return none
    let l := ({ g.L with c := if k > 0 then g.lo else g.lo - k } : Lin).add ((← linOf p).scale (-1))
    unless l.terms.all (isPar ·.1) || l.terms.any (isPar ·.1) do return none
    -- 배열의 처음과 견줄 수 있어야 한다: 매개변수 아닌 항은 모두 없어진다
    if (← atInit l).terms.isEmpty || l.terms.all (isPar ·.1) then
      match l.div? u with
      | some l => return some (← linExpr l, decide (0 < k))
      | none => return none
    -- 배열 중간에서 시작하는 루프 (펼친 루프 다음의 나머지 루프): 시작 자리가 바깥 변수로 정해진다.
    -- 배열의 처음이 주소에서 모두 지워지고, 남은 시작 자리는 `칸 크기`로 나눈 몫으로 적는다.
    let lp ← linOf p
    if lp.isConst && lp.c == 0 then return none
    unless 0 < k && lp.terms.all (fun (e, _) => l.coeff e == 0) && 0 ≤ l.c && l.c < 4096 && l.c % u == 0 do return none
    unless l.terms.all (fun (e, c) => 0 < c && (!isPar e || c % u == 0)) do return none
    -- 시작 자리의 항이 모두 칸 크기로 나누어떨어지면 몫이 일차식이다
    if let some l := l.div? u then return some (← linExpr l, true)
    let start : Lin := { terms := l.terms.filter (!isPar ·.1) }
    let move : Lin := { terms := (l.terms.filter (isPar ·.1)).map fun (e, c) => (e, c / u), c := l.c / u }
    return some (← mkAdd (← mkDiv (← linExpr start) (natLit u)) (← linExpr move), true)
  -- 목록 `A`에서 읽은 만큼
  let readOf (A : Expr) : MetaM (Option (Expr × Bool)) := do
    let u := cellOf A
    for g in rs do
      if g.sz != u then continue
      if let some r ← progress g (A.getArg! 2) u then
        -- 배열 안에서 시작하는가 (앞뒤로 견주어 0 이상, 길이 안)
        let i ← atInit (({ g.L with c := g.lo } : Lin).add ((← linOf (A.getArg! 2)).scale (-1)))
        if !i.isConst || 0 ≤ i.c then
          if let some n ← (evalNat (A.getArg! 3)).run then
            unless !i.isConst || i.c < u * n do continue
          return some r
    return none
  let take (A e : Expr) : MetaM Expr := mkAppM ``List.take #[e, A]
  let prog (T : Expr) : MetaM (Option Expr) := do
    let mut T' := T
    let mut any := false
    for A in subterms isWds T #[] do
      if A.hasLooseBVars then continue
      let some (e, true) ← readOf A | continue
      let A' ← take A e
      let rep := T'.replace fun x =>
        if x == A then some A'
        else if x.isAppOfArity ``List.take 3 && x.appArg! == A then some A'
        else none
      if rep != T' then any := true; T' := rep
    return if any then some T' else none
  let consider (e : Expr) : Bool := !e.hasLooseBVars && !e.hasMVar && inScope e
  -- 내용
  for lf in leaves do
    let some (_, a, F) := lf.eq? | continue
    unless isWds a && consider F && consider (a.getArg! 2) do continue
    let some X := X? | continue
    let m := a.getArg! 1
    let p := a.getArg! 2
    let up := if a.isAppOf ``txt then ``UptoB else ``Upto
    for g in ws do
      let i ← atInit (({ g.L with c := g.lo } : Lin).add ((← linOf p).scale (-1)))
      -- 배열 중간에서 시작하면(펼친 루프 다음의 나머지 루프) 앞부분은 앞 루프가 써 두었다: `progress`가 시작 자리를 센다
      unless 0 ≤ i.c && i.terms.all (0 < ·.2) do continue
      if let some n ← (evalNat (a.getArg! 3)).run then unless i.c < cellOf a * n do continue
      let some (e, inc) ← progress g p (cellOf a) | continue
      if inc then
        let mut F1 := F
        while F1.isAppOfArity ``HAppend.hAppend 6 do F1 := F1.appFn!.appArg!
        let F' ← prog F1
        -- `앞 ++ 뒤`는 앞이 자라는 목록이면 자란 만큼만 말한다
        unless F1 != F && F'.isSome do cs := push cs (← mkAppM up #[X, m, p, F, e])
        if let some F' := F' then
          if consider F' then cs := push cs (← mkAppM up #[X, m, p, F', e])
  -- 누적 변수
  let mut es : Array Expr := #[]
  for g in rs do
    let i ← atInit g.L
    if i.isConst || g.L.terms.any (·.1 == q) then
      let k := g.L.coeff q
      if k % g.sz == 0 && k != 0 then es := push es (← mkMul (natLit (k.natAbs / g.sz)) q)
  let isNat (e : Expr) : MetaM Bool := do try return (← whnfR (← inferType e)).isConstOf ``Nat catch _ => return false
  let mut Ts : Array Expr := #[]
  for lf in leaves do
    let sides := match lf.eq? with | some (_, a, F) => if isWds a then #[F] else #[F, a] | none => #[lf]
    for s in sides do
      -- 묶인 변수가 든 `take`도 앞부분으로 바꾸면 열린 식이 된다
      for T in subterms (fun e => e.isApp && (e.find? isWds).isSome) s #[] do
        let some T' ← prog T | continue
        unless consider T' do continue
        unless ← isNat T' do continue
        Ts := push Ts T'
  -- 다음 바퀴가 읽는 지역 변수만: 옛 값이 어디에도 안 나오면 임시 변수다
  for y in ys do
    let used ← ml.cons.anyM fun (g, args) => g.withContext do
      if args.any (fun a => (fvarsOf a).contains y) then return true
      for d in ← getLCtx do
        if d.isImplementationDetail then continue
        let t ← instantiateMVars d.type
        if t.isAppOf ``Hid || t.isForall then continue
        if isArith t && (fvarsOf t).contains y && (fvarsOf t).size > 1 then return true
      return false
    unless used do continue
    let y := mkFVar y
    for T in Ts do
      cs := push cs (← mkEq y T)
      -- 길이나 개수는 목록 길이보다 작으므로 나머지 꼴이 필요 없다
      unless T.isAppOfArity ``HMod.hMod 6 || T.isAppOf ``List.length || T.isAppOf ``List.countP || T.isAppOf ``List.findIdx do cs := push cs (← mkEq y (← mkMod T (natLit 4294967296)))
    for e in es do cs := push cs (← mkLe y e)
  -- 지나온 조건: 지금까지 읽은 칸마다 그랬다
  if let some (g, _) := ml.cons[0]? then
    let hyps ← g.withContext do
      let mut acc : Array Expr := #[]
      for d in ← getLCtx do
        if d.isImplementationDetail then continue
        unless ← Meta.isProp d.type do continue
        let t ← instantiateMVars d.type
        if t.isForall && !t.isArrow then continue
        if t.isAppOf ``Hid then continue
        let ds := subterms isLd t #[]
        if ds.isEmpty || !consider t || !isArith t || t.isArrow then continue
        if (fvarsOf t).any (fun v => ys.contains v) then continue
        let ok ← ds.allM fun a => do return (← linOf a.appArg!).coeff q > 0
        if ok then acc := acc.push t
      return acc
    -- 모양이 같은 것끼리 (주소의 상수만 다르다)
    let shape (t : Expr) : MetaM (Expr × Int × Int) := do
      let ds := subterms isLd t #[]
      let l0 ← linOf ds[0]!.appArg!
      let mut t' := t
      for a in ds do
        let l ← linOf a.appArg!
        let l' := l.add { c := -l0.c }
-- 자리 표시: 상수를 뺀 주소 (올바른 식일 필요는 없고 견줄 수만 있으면 된다)
        let mk := l'.terms.foldl (fun x (e, k) => mkApp3 (mkConst `_shape) x (mkRawNatLit k.toNat) e) (mkRawNatLit l'.c.toNat)
        t' := t'.replace fun e => if e == a then some (mkApp (mkConst `_ld) mk) else none
      return (t', l0.c, l0.coeff q)
    let mut groups : Array (Expr × Array (Int × Expr) × Int) := #[]
    for h in hyps do
      let (s, c, k) ← shape h
      match groups.findIdx? (·.1 == s) with
      | some i => let (a, b, k) := groups[i]!; groups := groups.set! i (a, b.push (c, h), k)
      | none => groups := groups.push (s, #[(c, h)], k)
    for (_, hs, k) in groups do
      let u := hs.size
      if k % u != 0 then continue
      let w := k / u
      let sorted := hs.qsort (·.1 < ·.1)
      let (_, h) := sorted[0]!
      let P ← withLocalDeclD `j (mkConst ``Nat) fun j => do
        let mut t := h
        for a in subterms isLd h #[] do
          let l ← linOf a.appArg!
          let l' : Lin := { terms := (l.terms.filter (·.1 != q)) ++ [(j, w)], c := l.c }
          let ea ← linExpr l'
          t := t.replace fun e => if e == a then some (mkApp a.appFn! ea) else none
        mkForallFVars #[j] (← mkArrow (← mkLt j (← mkMul (natLit u) q)) t)
      cs := push cs P
  return cs

/-! ## 풀기 -/

/-- 가정들의 자리를 채운다 -/
def _root_.Lean.MVarId.instantiateMVarsInCtx (g : MVarId) : MetaM MVarId := g.withContext do
  let mut g := g
  for d in ← getLCtx do
    if d.isImplementationDetail || !d.type.hasExprMVar then continue
    unless ← Meta.isProp d.type do continue
    let t ← instantiateMVars d.type
    if t.isAppOfArity ``And 2 then g ← g.replaceLocalDeclDefEq d.fvarId t
  return g

/-- 가려 둔 불변식이 정해진 뒤, 가정에 풀어 놓는다 -/
def openUnk (g : MVarId) : TacticM MVarId := do
  let mut g ← cleanGoal g
  for d in (← g.getDecl).lctx do
    if d.isImplementationDetail then continue
    if d.userName.eraseMacroScopes == `_cunk then
      let nm ← mkFreshUserName `_unk
      g ← g.rename d.fvarId nm
      setGoals [g]
      withMainContext do
        let some d' := (← getLCtx).find? d.fvarId | return
        let t ← instantiateMVars d'.type
        if t.hasExprMVar then return
      postHyp0 nm
      -- 후보가 하나뿐이면 `x = 식`이 그대로 남는다: 대입한다
      let mut g1 ← getMainGoal
      for d in (← g1.getDecl).lctx do
        if d.isImplementationDetail then continue
        let some d := (← g1.getDecl).lctx.find? d.fvarId | continue
        let some (_, a, _) := (← instantiateMVars d.type).eq? | continue
        unless a.isFVar && (d.userName.eraseMacroScopes == `_unk || d.userName.eraseMacroScopes == `_post0) do continue
        try g1 ← subst g1 d.fvarId catch _ => pure ()
      setGoals [g1]
      let some g' := (← getGoals).head? | throwError "openUnk"
      g := g'
  -- 앞 루프의 불변식은 이미 풀린 자리에 묶인 채로 들어와 있다
  let packed ← g.withContext do
    return (← getLCtx).any fun d => !d.isImplementationDetail && d.type.getAppFn.isMVar || d.type.isAppOfArity ``And 2
  if packed then g ← (← g.instantiateMVarsInCtx).casesAnd
  return g

/-- 목표 하나를 배열 풀이기로 닫아 본다 -/
def tryLeaf (g : MVarId) : TacticM Bool := do
  let s ← saveState
  let sb ← vcBudget.get' (30000, 200000)
  let nmsg := (← getThe Core.State).messages.toList.length
  let ok ← tryCatchRuntimeEx (do
      setGoals [g]
      evalTacStr (← `(tactic| (arr_fin; done)))
      return true)
    (fun e => do
      if ← getBoolOption `arr.trace then
        let nm ← match e with
          | .internal id _ => (do return toString (← id.getName) : IO String)
          | _ => pure ""
        vlog s!"arr_solve: 못 닫음 {nm} {((← e.toMessageData.toString).take 1500)}"
        let ms := (← getThe Core.State).messages.toList.drop nmsg
        for x in ms.take 6 do
          let t ← x.data.toString
          vlog s!"arr_solve: 기록된 오류 {t.take 1500}"
      return false)
  vcBudget.set' sb
  if ok then return true
  s.restore
  -- 앞의 갈래들이 합쳐진 자리: 갈래마다 본다
  let joined ← g.withContext do
    return (← getLCtx).any fun d => !d.isImplementationDetail && (d.type.getAppFn.isConstOf ``JoinFact)
  unless joined do return false
  let ok ← tryCatchRuntimeEx (do
      setGoals [g]
      evalTacStr (← `(tactic| (wpe_cases; all_goals (arr_fin; done))))
      return true)
    (fun _ => return false)
  vcBudget.set' sb
  unless ok do s.restore
  return ok

partial def leavesOf (e : Expr) (acc : Array Expr) : Array Expr :=
  match e.and? with
  | some (a, b) => leavesOf b (leavesOf a acc)
  | none => if acc.contains e then acc else acc.push e

elab "arr_solve" : tactic => do
  let tr ← getBoolOption `arr.trace
  let als ← autoLoops.get' #[]
  let mctx ← getMCtx
  let mems := als.filter fun al => al.mem && (mctx.findDecl? al.inv).isSome
  autoLoops.set' (als.filter (!·.mem))
  if mems.isEmpty then return
  let mut mls : Array MemLoop := mems.map ({ al := · })
  let heads ← mems.mapM fun al => do return mkMVar (← resolveUnknown al.inv).1
  -- `보이는 부분 ∧ ?I y`를 나눈다
  let mut vcs : Array MVarId := #[]
  for g in ← getGoals do
    if ← g.isAssigned then continue
    let t ← instantiateMVars (← g.getType)
    let hd? := heads.findIdx? fun h => (t.find? fun e => e.isApp && e.getAppFn == h).isSome
    let some i := (if t.isAppOfArity ``And 2 then hd? else none) | vcs := vcs.push g; continue
    let some (a, b) := t.and? | vcs := vcs.push g; continue
    let (ga, gb) ← g.withContext do
      let ga ← mkFreshExprSyntheticOpaqueMVar a
      let gb ← mkFreshExprSyntheticOpaqueMVar b
      g.assign (mkApp4 (mkConst ``And.intro) a b ga gb)
      return (ga.mvarId!, gb.mvarId!)
    vcs := vcs.push ga
    let some args ← gb.withContext (tupleComps b.appArg! mls[i]!.al.n) | throwError "arr_solve: 성분"
    let args ← args.mapM fun a => cleanExpr a
    let own ← gb.withContext do
      for d in ← getLCtx do
        let t ← instantiateMVars d.type
        if t.isAppOfArity ``Hid 1 && t.appArg!.getAppFn == heads[i]! then
          if let some xs ← tupleComps t.appArg!.appArg! mls[i]!.al.n then
            if xs.all Expr.isFVar then return some (xs.map Expr.fvarId!)
      return none
    match own with
    | some ps => mls := mls.set! i { mls[i]! with cons := mls[i]!.cons.push (gb, args), params := ps }
    | none => mls := mls.set! i { mls[i]! with h0 := some (gb, args) }
  -- 검증 조건의 조각들
  let mut leaves : Array Expr := #[]
  for g in vcs do
    let t ← cleanExpr (← g.getType)
    let r ← g.withContext do Simp.Result.expr <$> (do
      let thms ← (← (← getSimpExtension? `wpe_unfold).get!.getTheorems).addConst ``wsum_eq
      return (← simp t (← Simp.mkContext (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems))).1)
    leaves := leavesOf r leaves
  for i in [0:mls.size] do
    let ml := mls[i]!
    let some (g, _) := ml.cons[0]? | continue
    let decl ← ml.al.inv.getDecl
    let inScope (e : Expr) : Bool := (fvarsOf e).all fun f => decl.lctx.contains f || ml.params.contains f
    let cs ← g.withContext (memCands ml leaves inScope)
    mls := mls.set! i { ml with cands := cs }
    if tr then vlog s!"arr_solve: 루프 {ml.al.k} 후보 {← g.withContext (cs.mapM fun c => do return toString (← ppExpr c))}"
  -- 캐시
  let key ← declKey
  let path : System.FilePath := System.FilePath.mk ".jeongbon" / "inv" / s!"{key}.mem.txt"
  let ppOf (ml : MemLoop) : TacticM (Array String) := do
    let some (g, _) := ml.cons[0]? | return #[]
    g.withContext do ml.cands.mapM fun p => do return (toString (← ppExpr p)).replace "\n" " "
  let full := mls
  let start ← saveState
  let mut warm := false
  if ← path.pathExists then
    warm := true
    let ls ← IO.FS.lines path
    for i in [0:mls.size] do
      let ss ← ppOf mls[i]!
      let keep := (mls[i]!.cands.zip ss).filter (fun (_, t) => ls.contains s!"{i}\t{t}") |>.map (·.1)
      unless keep.isEmpty do mls := mls.set! i { mls[i]! with cands := keep }
  let mut rest : List MVarId := []
  let mut again := true
  while again do
    again := false
    -- 후디니
    let mut done := false
    let mut round := 0
    while !done && round < 12 do
      round := round + 1
      let saved ← saveState
      for ml in mls do
        if ml.params.isEmpty then continue
        let li : LoopInfo := { al := ml.al, params := ml.params }
        assignInv li ml.cands
      let mut fails : Array (Nat × Nat) := #[]
      for i in [0:mls.size] do
        let ml := mls[i]!
        for (g, _) in ml.h0.toArray ++ ml.cons do
          let g ← openUnk g
          if ml.cands.isEmpty then
            g.assign (mkConst ``True.intro)
            continue
          -- 연언을 후보마다
          let mut cur := g
          let n := ml.cands.size
          for j in [0:n] do
            let this ← if j + 1 == n then pure cur else do
              let t ← instantiateMVars (← cur.getType)
              -- 왼쪽으로 겹친 연언: 마지막 것부터 떼어 낸다
              let some (a, b) := t.and? | throwError "arr_solve: 연언"
              let (ga, gb) ← cur.withContext do
                let ga ← mkFreshExprSyntheticOpaqueMVar a
                let gb ← mkFreshExprSyntheticOpaqueMVar b
                cur.assign (mkApp4 (mkConst ``And.intro) a b ga gb)
                return (ga.mvarId!, gb.mvarId!)
              cur := ga
              pure gb
            let idx := n - 1 - j
            if fails.contains (i, idx) then continue
            unless ← tryLeaf this do
              fails := fails.push (i, idx)
              if tr then do
                vlog s!"arr_solve: 버림 {← this.withContext do ppExpr (← this.getType)}"
                vlog s!"arr_solve: 버린 자리 {← this.withContext do return toString (← ppGoal this)}"
      if fails.isEmpty then done := true
      else
        saved.restore
        for i in [0:mls.size] do
          let ml := mls[i]!
          let keep := (ml.cands.zipIdx.filter fun (_, j) => !fails.contains (i, j)).map (·.1)
          mls := mls.set! i { ml with cands := keep }
    if tr then
      for ml in mls do vlog s!"arr_solve: 남은 후보 {← ppOf ml}"
    rest := []
    for g in vcs do
      if ← g.isAssigned then continue
      let g ← openUnk g
      setGoals [g]
      evalTactic (← `(tactic| (wpe_cases; all_goals arr_fin)))
      rest := rest ++ (← getGoals)
    if tr then
      for g in rest do vlog s!"arr_solve: 남은 목표 {← g.withContext do return toString (← ppGoal g)}"
    -- 캐시에서 고른 후보로 안 되면 처음부터 다시 한다
    if warm && !rest.isEmpty then
      if tr then vlog "arr_solve: 캐시 실패, 처음부터"
      warm := false; again := true
      start.restore
      mls := full
  if rest.isEmpty then
    let mut out := ""
    for i in [0:mls.size] do
      for t in ← ppOf mls[i]! do out := out ++ s!"{i}\t{t}\n"
    try
      IO.FS.createDirAll (System.FilePath.mk ".jeongbon" / "inv")
      IO.FS.writeFile path out
    catch _ => pure ()
  setGoals rest

/-- 메모리 루프를 배열 추론에 맡기거나(`wpe.memcut`) 맡기지 않고 한 번. 메모리 루프가 있었는가를 답한다 -/
def runArr : TacticM Bool := do
  evalTactic (← `(tactic| wpe))
  let had := (← autoLoops.get' #[]).any (·.mem)
  if had then evalTactic (← `(tactic| arr_solve))
  evalTactic (← `(tactic| (wpe_solve_loops; all_goals wpe_cases)))
  if had then evalTactic (← `(tactic| all_goals arr_fin))
  evalTactic (← `(tactic| all_goals wpe_fin))
  unless (← getUnsolvedGoals).isEmpty || had do evalTactic (← `(tactic| all_goals arr_fin))
  return had

/-- 기본 증명: 실행하고, (메모리 루프면) 불변식을 찾고, 갈래를 정리하고, 사후조건을 조각마다 닫는다.
배열 추론으로 안 되는 메모리 루프는 보통 루프의 추론으로 한 번 더 해 본다. -/
elab "wpe_arr" : tactic => do
  let start ← saveState
  let loops ← autoLoops.get' #[]
  let had ← runArr
  if !had || (← getUnsolvedGoals).isEmpty then return
  let first ← saveState
  start.restore
  autoLoops.set' loops
  try
    withOptions (·.setBool `wpe.memcut false) do let _ ← runArr
    if (← getUnsolvedGoals).isEmpty then return
  catch _ => pure ()
  first.restore

macro_rules
  | `(tactic| wpe_run) => `(tactic| wpe_arr)

end Jeongbon.Elab
