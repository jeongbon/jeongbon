import Lean
import Std.Data.HashSet
import Jeongbon.Logic.Footprint
import Jeongbon.Logic.MemMono

/-!
# 스텝의 국소성 (무신뢰, design.md 8.6 "가상 저장소")

메모리 내용만 다른 두 저장소에서, 발자국이 가리키는 바이트가 같으면 한쪽의 스텝이 다른 쪽에서도 된다
(`Local.lean`). 결과 저장소도 메모리만 다르고, 메모리는 둘 다 그대로거나 같은 자리에 같은 바이트를 쓴 것이다.
-/

namespace Jeongbon.Logic
open Jeongbon.Wasm Lean Meta Elab Tactic

/-- 메모리만 `M`으로 바꾼 저장소 -/
@[reducible] def pm (M : List meminst) (s : store) : store := { s with MEMS := M }

/-- 메모리의 모양이 같다: 개수, 타입 -/
def SimM (M1 M2 : List meminst) : Prop :=
  M1.length = M2.length ∧ ∀ (a : Nat) (m1 m2 : meminst), M1[a]? = some m1 → M2[a]? = some m2 → m1.TYPE = m2.TYPE

/-- 메모리 `x`의 길이가 같다 -/
def LnEq (M1 M2 : List meminst) (x : Option Nat) : Prop :=
  ∀ (a : Nat) (m1 m2 : meminst), x = some a → M1[a]? = some m1 → M2[a]? = some m2 → m1.BYTES.length = m2.BYTES.length

/-- redex 명령이 길이를 읽는 메모리들 -/
def lnP (F : frame) : instr → List (Option Nat)
  | .LOAD _ _ x _ | .STORE _ _ x _ | .«ATOMIC.LOAD» _ _ x _ | .«ATOMIC.STORE» _ _ x _ | .«ATOMIC.RMW» _ _ _ x _
  | .«ATOMIC.CMPXCHG» _ _ x _ | .«MEMORY.SIZE» x | .«MEMORY.FILL» x | .«MEMORY.INIT» x _ => [maddr F x]
  | .«MEMORY.COPY» x y => [maddr F x, maddr F y]
  | _ => []

/-- 명령 목록의 redex가 길이를 읽는 메모리들. 이것이 없는 스텝은 길이도 보지 않는다. -/
def lnF (F : frame) (l : List instr) : List (Option Nat) :=
  match foc F [] l with
  | some (g, _, i) => lnP g i
  | none => []

/-- 읽는 항목에서 두 메모리의 내용이 같다 -/
def Agr (M1 M2 : List meminst) : Fp → Prop
  | .wild => False
  | .mem (some a) (some ea) n false => ∀ (m1 m2 : meminst), M1[a]? = some m1 → M2[a]? = some m2 →
      ea + n ≤ m1.BYTES.length → ea + n ≤ m2.BYTES.length → (m1.BYTES.drop ea).take n = (m2.BYTES.drop ea).take n
  | .mem _ _ _ _ | .al _ _ | .cx _ => True

/-- `cases`가 낸 가지에서 그 생성자를 다시 쓴다. 전제는 차례로 짝지어 `s1`을 `s2`로 바꾸고, 정의로 같은 것은
바로 채우고 나머지는 `전제1 → 전제2` 꼴의 목표로 남긴다. -/
elab "same_ctor " s1:ident s2:term " with " mark:ident hs2:ident hz2:ident : tactic => withMainContext do
  let g ← getMainGoal
  let tag ← g.getTag
  let .const indN _ := (← instantiateMVars (← g.getType)).consumeMData.getAppFn | throwError "귀납형 아님"
  let .inductInfo ii ← getConstInfo indN | throwError "귀납형 아님"
  let some cn := ii.ctors.find? fun c => c.componentsRev.head? == tag.eraseMacroScopes.componentsRev.head? | throwError "생성자 못 찾음: {tag}"
  let lctx ← getLCtx
  let s1f ← getFVarId s1
  let s2e ← elabTerm s2 none
  let markD ← getLocalDeclFromUserName mark.getId
  let hs2D ← getLocalDeclFromUserName hs2.getId
  let hz2D ← getLocalDeclFromUserName hz2.getId
  let mut props := #[]
  for d in lctx do
    if d.index > markD.index && !d.isImplementationDetail then
      if ← isProp d.type then props := props.push d
  let c := mkConst cn (← mkFreshLevelMVars ii.levelParams.length)
  let (ms, _, concl) ← forallMetaTelescopeReducing (← inferType c)
  unless ← isDefEq concl (← g.getType) do throwError "결론이 안 맞음 {cn}"
  let mut pm := #[]
  for m in ms do
    if ← isProp (← inferType m) then pm := pm.push m
  let mut rest := #[]
  let mut used : Std.HashSet FVarId := {}
  for m in pm do
    if ← m.mvarId!.isAssigned then continue
    let mt ← instantiateMVars (← inferType m)
    if mt.isAppOf ``state.wf then
      if ← isDefEq mt hz2D.type then m.mvarId!.assign hz2D.toExpr; continue
    if mt.isAppOf ``store.wf then
      if ← isDefEq mt hs2D.type then m.mvarId!.assign hs2D.toExpr; continue
    let mut done := false
    for d in props do
      if used.contains d.fvarId then continue
      let ty1 ← instantiateMVars d.type
      let ty := ty1.replaceFVar (mkFVar s1f) s2e
      unless ← withReducible (isDefEq mt ty) do continue
      used := used.insert d.fvarId
      done := true
      if !ty1.containsFVar s1f then m.mvarId!.assign d.toExpr
      else
        let safe := !(ty1.find? fun e => e.isConstOf ``«$mem» || e.isConstOf ``Ref_ok || e.isConstOf ``«$with_mem»).isSome
        if ← (pure safe <&&> isDefEq ty1 ty) then m.mvarId!.assign d.toExpr
        else
          let ng ← mkFreshExprSyntheticOpaqueMVar (← mkArrow ty1 (← instantiateMVars mt)) (tag := tag)
          m.mvarId!.assign (mkApp ng d.toExpr)
          rest := rest.push ng.mvarId!
      break
    unless done do rest := rest.push m.mvarId!
  g.assign (mkAppN c ms)
  replaceMainGoal rest.toList

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]

theorem ref_ok_pm {s : store} {M : List meminst} (hs2 : store.wf (pm M s)) {r : ref} {rt : reftype}
    (h : Ref_ok s r rt) : Ref_ok (pm M s) r rt := by
  induction h with
  | null => exact .null hs2
  | i31 _ h => exact .i31 hs2 h
  | struct _ h1 h2 h3 => exact .struct hs2 h1 h2 h3
  | array _ h1 h2 h3 => exact .array hs2 h1 h2 h3
  | func _ h1 h2 h3 => exact .func hs2 h1 h2 h3
  | exn _ h1 h2 h3 => exact .exn hs2 h1 h2 h3
  | host _ => exact .host hs2
  | extern _ h1 _ h2 ih => exact .extern hs2 h1 ih h2
  | sub _ h1 h2 h3 _ h4 h5 ih => exact .sub hs2 h1 h2 h3 ih h4 h5

theorem simM_symm {M1 M2 : List meminst} (h : SimM M1 M2) : SimM M2 M1 :=
  ⟨h.1.symm, fun a m1 m2 h1 h2 => (h.2 a m2 m1 h2 h1).symm⟩

theorem lnEq_symm {M1 M2 : List meminst} {x : Option Nat} (h : LnEq M1 M2 x) : LnEq M2 M1 x :=
  fun a m1 m2 e h1 h2 => (h a m2 m1 e h2 h1).symm

theorem foc_val (F : frame) (acc r : List instr) (v : val) :
    foc F acc (v.to_instr :: r) = foc F (acc ++ [v.to_instr]) r :=
  foc_vals (V := [v.to_instr]) (allVal_map [v]) acc r

theorem mem_pm (s : store) (M : List meminst) (f : frame) (x : memidx) :
    «$mem» (.«%;%» (pm M s) f) x = (maddr f x).bind fun a => M[a]? := by
  cases x; simp [«$mem», «$fof», «$sof», «$store», «$frame», maddr, uNval, bind]

theorem mem_s (s : store) (f : frame) (x : memidx) :
    «$mem» (.«%;%» s f) x = (maddr f x).bind fun a => s.MEMS[a]? := mem_pm s s.MEMS f x

theorem simM_get {M1 M2 : List meminst} (h : SimM M1 M2) (a : Nat) :
    (M1[a]? = none ∧ M2[a]? = none) ∨ ∃ m1 m2, M1[a]? = some m1 ∧ M2[a]? = some m2 ∧
      m1.TYPE = m2.TYPE := by
  by_cases hl : a < M1.length
  · have hl2 : a < M2.length := h.1 ▸ hl
    exact .inr ⟨_, _, List.getElem?_eq_getElem hl, List.getElem?_eq_getElem hl2,
      h.2 a _ _ (List.getElem?_eq_getElem hl) (List.getElem?_eq_getElem hl2)⟩
  · exact .inl ⟨by simp; omega, by simp; have := h.1; omega⟩

theorem mem_len {s : store} {M : List meminst} (hS : SimM s.MEMS M) (f : frame) (x : memidx)
    (hL : LnEq s.MEMS M (maddr f x)) :
    ((«$mem» (.«%;%» (pm M s) f) x >>= fun v => some v.BYTES) >>= fun v => some v.length) =
    ((«$mem» (.«%;%» s f) x >>= fun v => some v.BYTES) >>= fun v => some v.length) := by
  rw [mem_pm, mem_s]
  cases hm : maddr f x with
  | none => rfl
  | some a =>
    rcases simM_get hS a with ⟨h1, h2⟩ | ⟨m1, m2, h1, h2, -⟩ <;> simp [h1, h2, bind, Option.bind]
    exact (hL a m1 m2 hm h1 h2).symm

theorem mem_ty {s : store} {M : List meminst} (hS : SimM s.MEMS M) (f : frame) (x : memidx) :
    («$mem» (.«%;%» (pm M s) f) x >>= fun v => some v.TYPE) = («$mem» (.«%;%» s f) x >>= fun v => some v.TYPE) := by
  rw [mem_pm, mem_s]
  cases maddr f x with
  | none => rfl
  | some a => rcases simM_get hS a with ⟨h1, h2⟩ | ⟨m1, m2, h1, h2, h3⟩ <;> simp [h1, h2, bind, Option.bind]; exact h3.symm

theorem rat_div8_inv {N k : Nat} (h : (ratDiv ((N : Nat) : Rat) (((8 : Nat) : Nat) : Rat) >>= fun v => ratToNat v) = some k) :
    N = 8 * k := by
  rw [show ratDiv ((N : Nat) : Rat) (((8 : Nat) : Nat) : Rat) = some ((N : Rat) / 8) by simp [ratDiv]] at h
  replace h : ratToNat ((N : Rat) / 8) = some k := h
  unfold ratToNat ratToInt intToNat at h
  by_cases hd : ((N : Rat) / 8).den = 1
  · by_cases h0 : 0 ≤ ((N : Rat) / 8).num
    · simp only [hd, h0, ite_true, Option.bind_some, Option.some.injEq] at h
      have h3 : ((N : Rat) / 8) = ((k : Nat) : Rat) := by
        rw [← h]; apply Rat.ext
        · simp; omega
        · simp [hd]
      have h4 : (N : Rat) = ((8 * k : Nat) : Rat) := by
        rw [Rat.natCast_mul, ← h3]; grind
      exact Rat.natCast_inj.mp h4
    · simp [hd, h0] at h
  · simp [hd] at h

theorem mem_slice {s : store} {M : List meminst} (hS : SimM s.MEMS M) (f : frame) (x : memidx) (N ea n : Nat)
    (hn : N / 8 = n) (hL : LnEq s.MEMS M (maddr f x)) (hA : Agr s.MEMS M (.mem (maddr f x) (some ea) n false)) :
    ((«$mem» (.«%;%» (pm M s) f) x >>= fun v => some v.BYTES) >>= fun v3 =>
      (ratDiv ((N : Nat) : Rat) (((8 : Nat) : Nat) : Rat) >>= fun v1 => ratToNat v1) >>= fun v4 => listSlice v3 ea v4) =
    ((«$mem» (.«%;%» s f) x >>= fun v => some v.BYTES) >>= fun v3 =>
      (ratDiv ((N : Nat) : Rat) (((8 : Nat) : Nat) : Rat) >>= fun v1 => ratToNat v1) >>= fun v4 => listSlice v3 ea v4) := by
  rw [mem_pm, mem_s]
  cases hk : (ratDiv ((N : Nat) : Rat) (((8 : Nat) : Nat) : Rat) >>= fun v1 => ratToNat v1) with
  | none => cases (maddr f x).bind fun a => M[a]? <;> cases (maddr f x).bind fun a => s.MEMS[a]? <;> rfl
  | some k =>
    have hk' := rat_div8_inv hk
    obtain rfl : n = k := by omega
    cases hm : maddr f x with
    | none => rfl
    | some a =>
      rw [hm] at hA
      rcases simM_get hS a with ⟨h1, h2⟩ | ⟨m1, m2, h1, h2, -⟩
      · simp [h1, h2]
      · have h3 := hL a m1 m2 hm h1 h2
        by_cases hb : ea + n ≤ m2.BYTES.length
        · have := hA m1 m2 h1 h2 (by omega) hb
          simp [h1, h2, listSlice, h3, this]
        · simp [h1, h2, listSlice, h3, hb]

theorem rd1 {α : Type} {X Y : Option α} {g : α → Bool} (e : X = Y)
    (h : ((Y >>= fun v => some v) >>= fun v => some (g v)) = some true) :
    ((X >>= fun v => some v) >>= fun v => some (g v)) = some true := e ▸ h

theorem rd2 {α : Type} {X Y : Option α} {g : α → Bool} (e : X = Y)
    (h : (Y >>= fun v => some (g v)) = some true) : (X >>= fun v => some (g v)) = some true := e ▸ h

theorem bt_pm (s : store) (M : List meminst) (f : frame) (bt : blocktype) :
    «$blocktype_» (.«%;%» (pm M s) f) bt = «$blocktype_» (.«%;%» s f) bt := by cases bt <;> rfl

theorem agr_symm {M1 M2 : List meminst} {x : Fp} (h : Agr M1 M2 x) : Agr M2 M1 x := by
  match x with
  | .wild => exact h
  | .mem (some a) (some ea) n false => exact fun m1 m2 h1 h2 h3 h4 => (h m2 m1 h2 h1 h4 h3).symm
  | .mem (some _) (some _) _ true => trivial
  | .mem none _ _ _ => trivial
  | .mem (some _) none _ _ => trivial
  | .al _ _ => trivial
  | .cx _ => trivial

/-- 같은 명령 목록의 술어 `E`가 두 메모리에서 함께 선다 -/
def Moves (E : config → Prop) : Prop :=
  ∀ (s : store) (f : frame) (l : List instr) (M : List meminst), E (.«%;%» (.«%;%» s f) l) → SimM s.MEMS M →
    store.wf s → state.wf (.«%;%» s f) → store.wf (pm M s) → state.wf (.«%;%» (pm M s) f) → (∀ x ∈ lnF f l, LnEq s.MEMS M x) →
    (∀ x ∈ fpF f l, Agr s.MEMS M x) →
    E (.«%;%» (.«%;%» (pm M s) f) l)

theorem Moves.not {E : config → Prop} (hE : Moves E) {s : store} {f : frame} {l : List instr} {M : List meminst}
    (hS : SimM s.MEMS M) (hs1 : store.wf s) (hz1 : state.wf (.«%;%» s f)) (hs2 : store.wf (pm M s))
    (hz2 : state.wf (.«%;%» (pm M s) f)) (hL : ∀ x ∈ lnF f l, LnEq s.MEMS M x)
    (hA : ∀ x ∈ fpF f l, Agr s.MEMS M x) (hn : ¬ E (.«%;%» (.«%;%» s f) l)) : ¬ E (.«%;%» (.«%;%» (pm M s) f) l) :=
  fun he => hn (hE (pm M s) f l s.MEMS he (simM_symm hS) hs2 hz2 hs1 hz1 (fun x hx => lnEq_symm (hL x hx)) fun x hx => agr_symm (hA x hx))

/-- `¬ elseN …`를 `mv_elseN`으로 옮긴다 -/
elab "else_mv " hS:ident hs1:ident hz1:ident hs2:ident hz2:ident hL:ident hA:ident : tactic => withMainContext do
  let t ← instantiateMVars (← (← getMainGoal).getType)
  let some (_, b) := t.consumeMData.arrow? | throwError "꼴이 다름"
  let some e := b.consumeMData.not? | throwError "꼴이 다름"
  let .const n _ := e.getAppFn | throwError "꼴이 다름"
  let .str _ c := n | throwError "꼴이 다름"
  let lem := mkIdent (`Jeongbon.Logic ++ Name.mkSimple ("mv_" ++ (c.splitOn ".").getLastD ""))
  evalTactic (← `(tactic| exact Moves.not $lem $hS $hs1 $hz1 $hs2 $hz2 $hL $hA))

end
end Jeongbon.Logic
