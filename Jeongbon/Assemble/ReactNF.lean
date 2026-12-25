import Jeongbon.Assemble.ReactNP

/-!
# 퓨처의 두 끝 (무신뢰, design.md 8.12.1의 2)

퓨처는 값 하나가 건너가는 채널이다. 읽는 끝과 쓰는 끝, 성분의 것과 바깥의 것이 같은 규칙을 따르므로 여기서는 가리지 않고 한 번만 증명한다.

- `Ph`: 끝 하나가 하고 있는 일 (쉰다, 버퍼를 걸었다, 끝났다).
- `FS`: 끝의 모습. `gone`: 상대가 버렸는가. `z`: 건너간 값.
- `f_copy`, `f_cancel`, `f_drop`, `f_taken`: 한 끝에서 일이 벌어지면 두 끝이 어떻게 되는가.
- `Xf`: 두 버퍼 사이에서 값이 건너가는 것이 메모리에 하는 일.
-/

set_option linter.unusedSectionVars false

namespace Jeongbon.Assemble.React
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Logic.Conc Jeongbon.Wasm.ScDrf Jeongbon.Rules Jeongbon.Abi Jeongbon.Decode Jeongbon.Assemble Jeongbon.Valid Jeongbon.Lib

/-- 끝 하나가 하고 있는 일 -/
inductive Ph where
  | idle
  /-- 버퍼 `b`를 걸었다. `c`: 취소하는 중 -/
  | busy (b : Buffer) (c : Bool)
  | fin

/-- 퓨처의 끝. 바뀌지 않는 부분은 `Rd`의 `own`, `ix`, `ws`, `sw`로 적는다. -/
def fE (t : Option ValType) (r : Bool) (F : Rd) (oth : Option Nat) (st : EndState) (b : Option Buffer) (pd : Option Pending) (got : List Val) : End :=
  { t := t, stream := false, readable := r, state := st, other := oth, buffer := b, owned := F.own, index := F.ix, got := got, w := { pending := pd, wset := F.ws, hasSyncWaiter := F.sw } }

/-- 바깥의 읽기가 받아 두고 아직 사건으로 알리지 않은 값 -/
def gotOf (r : Bool) (b : Buffer) (v : Val) : List Val := match r, b with
  | true, .host .. => [v]
  | _, _ => []

def cst (c : Bool) : EndState := if c then .CANCELLING_COPY else .COPYING

inductive FS (t : Option ValType) (r : Bool) (F : Rd) (oth : Nat) : Ph → Bool → Option Val → End → Prop
  | idle : FS t r F oth .idle false none (fE t r F (some oth) .IDLE none none [])
  /-- 쉬는 동안 상대가 버렸다 -/
  | shut : FS t r F oth .idle true none (fE t r F none .IDLE none (some (.future 0)) [])
  | wait {b c} : FS t r F oth (.busy b c) false none (fE t r F (some oth) (cst c) (some b) none [])
  /-- 값 없이 끝났다: 취소했거나 상대가 버렸다 -/
  | stop {b c gone bf} : (bf = some b ∨ (gone = true ∧ bf = none)) → (gone = false → c = true) → FS t r F oth (.busy b c) gone none (fE t r F (if gone then none else some oth) (cst c) bf (some (.future 0)) [])
  | sent {b c gone v} : FS t r F oth (.busy b c) gone (some v) (fE t r F (if gone then none else some oth) (cst c) none (some (.future 1)) (gotOf r b v))
  | fin {gone v} : FS t r F oth .fin gone (some v) (fE t r F (if gone then none else some oth) .DONE none none [])
  | over : FS t r F oth .fin true none (fE t r F none .DONE none none [])

theorem FS.fe {t r F oth ph gone z x} (h : FS t r F oth ph gone z x) : ∃ a b c d e, x = fE t r F a b c d e := by cases h <;> exact ⟨_, _, _, _, _, rfl⟩

/-- 버퍼에 값을 적은 뒤의 버퍼 -/
def WrB (br b : Buffer) (v : Val) : Prop := b.progress = 1 ∧ b.remain = 0 ∧ match br with
  | .host .. => ∃ p l, b = .host [v] p l
  | .guest .. => ∃ t c cx q p l, b = .guest t c cx q p l

/-- 쓰는 쪽 버퍼 `bw`의 값 `v`가 읽는 쪽 버퍼 `br`로 건너가면 메모리의 사실이 `M0`에서 `M1`로 바뀐다 -/
structure Xf (K : Contracts) (bw br : Buffer) (v : Val) (M0 M1 : store → Prop) : Prop where
  rw_ : bw.remain = 1
  rr : br.remain = 1
  read : ∀ (cn : Canon) (T : Prop) (tk : Nat → Prop) V s, M0 s → UWP K cn T tk (fun r V' s' => V' = V ∧ s' = s ∧ r.1 = [v] ∧ r.2.progress = 1 ∧ r.2.remain = 0) (bufferRead bw 1) V s
  write : ∀ (cn : Canon) (T : Prop) (tk : Nat → Prop) V s, M0 s → UWP K cn T tk (fun b V' s' => V' = V ∧ M1 s' ∧ WrB br b v) (bufferWrite br [v]) V s

theorem two_comm {V : HV} {a b : Nat} {x y : End} (h : a ≠ b) : two V a b x y = two V b a y x := by
  refine hv_ext (fun _ => rfl) rfl (fun j => ?_) (fun _ => rfl) rfl rfl
  simp only [two, upd]
  by_cases h1 : j = a
  · subst h1; simp [h]
  · simp [h1]

section
variable {K : Contracts} {cn : Canon} {T : Prop} {tk : Nat → Prop} {V : HV} {a b : Nat} {x y : End} {s : store} {t : Option ValType} {r : Bool} {F D : Rd} {pb : Ph} {M : Option Val → store → Prop} {b0 : Buffer} {v : Val}

/-- 두 끝이 이런 모습이다 -/
def FV (t : Option ValType) (r : Bool) (F D : Rd) (V : HV) (a b : Nat) (pa pb : Ph) (z : Option Val) (V' : HV) : Prop :=
  ∃ x y, FS t r F b pa false z x ∧ FS t (!r) D a pb false z y ∧ V' = two V a b x y

/-- **버퍼를 건다**. 상대가 걸어 둔 버퍼가 있으면 값이 건너간다. -/
theorem f_copy (hne : a ≠ b) (hx : FS t r F b .idle false none x) (hy : FS t (!r) D a pb false none y) (hM : M none s) (ho : (∃ bb c, pb = .busy bb c) → F.own = true → D.own = true → noneOrNumberType t = true)
    (hX : ∀ bb c, pb = .busy bb c → if r then Xf K bb b0 v (M none) (M (some v)) else Xf K b0 bb v (M none) (M (some v))) :
    UWP K cn T tk (fun _ V' s' => ∃ z, (z = none ∨ (z = some v ∧ ∃ bb c, pb = .busy bb c)) ∧ FV t r F D V a b (.busy b0 false) pb z V' ∧ M z s') (endCopy a b0) (two V a b x y) s := by
  cases hx
  have nob : y.buffer = none → UWP K cn T tk (fun _ V' s' => ∃ z, (z = none ∨ (z = some v ∧ ∃ bb c, pb = .busy bb c)) ∧ FV t r F D V a b (.busy b0 false) pb z V' ∧ M z s') (endCopy a b0) (two V a b (fE t r F (some b) .IDLE none none []) y) s := by
    intro hb
    unfold endCopy
    refine t_endO hne (t_modO hne (t_endE ?_))
    rw [hb]
    exact u_tail (t_modO hne (.ret ⟨none, .inl rfl, ⟨_, y, .wait, hy, rfl⟩, hM⟩))
  have go : ∀ bb c pd, pb = .busy bb c → y = fE t (!r) D (some a) (cst c) (some bb) pd [] → UWP K cn T tk (fun _ V' s' => ∃ z, (z = none ∨ (z = some v ∧ ∃ bb c, pb = .busy bb c)) ∧ FV t r F D V a b (.busy b0 false) pb z V' ∧ M z s') (endCopy a b0) (two V a b (fE t r F (some b) .IDLE none none []) y) s := by
    rintro bb c pd rfl rfl
    have hX := hX _ _ rfl
    unfold endCopy
    refine t_endO hne (t_modO hne (t_endE ?_))
    show UWP K cn T tk _ (Prog.bind (trapIf _) _) _ s
    refine u_trapIf (by
      show ¬ ((F.own && D.own && !noneOrNumberType t) = true)
      cases h1 : F.own <;> cases h2 : D.own <;> simp
      exact ho ⟨_, _, rfl⟩ h1 h2) ?_
    have hr : b0.remain = 1 ∧ bb.remain = 1 := by
      cases r
      · exact ⟨hX.rw_, hX.rr⟩
      · exact ⟨hX.rr, hX.rw_⟩
    rw [if_pos (by simp [hr.1, hr.2]), show min b0.remain bb.remain = 1 by rw [hr.1, hr.2]; rfl]
    cases r with
    | true =>
      have hX : Xf K bb b0 v (M none) (M (some v)) := hX
      show UWP K cn T tk _ (Prog.bind (bufferRead bb 1) _) _ s
      refine UWP.bind ((hX.read cn T tk _ s hM).mono ?_)
      rintro ⟨vs, bw'⟩ _ _ ⟨rfl, rfl, e1, p1, p2⟩
      dsimp only at e1 p1 p2
      subst e1
      show UWP K cn T tk _ (Prog.bind (bufferWrite b0 [v]) _) _ _
      refine UWP.bind ((hX.write cn T tk _ _ hM).mono ?_)
      rintro br' _ s1 ⟨rfl, hM1, q1, q2, q3⟩
      show UWP K cn T tk _ (Prog.bind (modEnd b _) _) _ s1
      refine t_modE ?_
      have fin : ∀ x1, x1 = fE t true F (some b) .COPYING none none (gotOf true b0 v) →
          UWP K cn T tk (fun _ V' s' => ∃ z, (z = none ∨ (z = some v ∧ ∃ bb' c', Ph.busy bb c = .busy bb' c')) ∧ FV t true F D V a b (.busy b0 false) (.busy bb c) z V' ∧ M z s')
            ((notify a br'.progress).bind fun _ => (notify b bw'.progress).bind fun _ => if bw'.remain = 0 then modEnd b fun x => { x with buffer := none } else pure ()) (two V a b x1 (fE t false D (some a) (cst c) (some bw') pd [])) s1 := by
        rintro _ rfl
        refine t_notO hne (t_notE ?_)
        rw [if_pos p2, q1, p1]
        exact u_tail (t_modE (.ret ⟨some v, .inr ⟨rfl, _, _, rfl⟩, ⟨_, _, .sent (c := false) (gone := false), .sent (gone := false), rfl⟩, hM1⟩))
      cases b0 with
      | host =>
        obtain ⟨p, l, rfl⟩ := q3
        exact t_modO hne (fin _ rfl)
      | guest =>
        obtain ⟨t', c', cx, q, p, l, rfl⟩ := q3
        exact fin _ rfl
    | false =>
      have hX : Xf K b0 bb v (M none) (M (some v)) := hX
      show UWP K cn T tk _ (Prog.bind (bufferRead b0 1) _) _ s
      refine UWP.bind ((hX.read cn T tk _ s hM).mono ?_)
      rintro ⟨vs, bw'⟩ _ _ ⟨rfl, rfl, e1, p1, p2⟩
      dsimp only at e1 p1 p2
      subst e1
      show UWP K cn T tk _ (Prog.bind (bufferWrite bb [v]) _) _ _
      refine UWP.bind ((hX.write cn T tk _ _ hM).mono ?_)
      rintro br' _ s1 ⟨rfl, hM1, q1, q2, q3⟩
      show UWP K cn T tk _ (Prog.bind (modEnd b _) _) _ s1
      refine t_modE ?_
      have fin : ∀ y1, y1 = fE t true D (some a) (cst c) (some br') pd (gotOf true bb v) →
          UWP K cn T tk (fun _ V' s' => ∃ z, (z = none ∨ (z = some v ∧ ∃ bb' c', Ph.busy bb c = .busy bb' c')) ∧ FV t false F D V a b (.busy b0 false) (.busy bb c) z V' ∧ M z s')
            ((notify a bw'.progress).bind fun _ => (notify b br'.progress).bind fun _ => if br'.remain = 0 then modEnd b fun x => { x with buffer := none } else pure ()) (two V a b (fE t false F (some b) .COPYING none none []) y1) s1 := by
        rintro _ rfl
        refine t_notO hne (t_notE ?_)
        rw [if_pos q2, q1, p1]
        exact u_tail (t_modE (.ret ⟨some v, .inr ⟨rfl, _, _, rfl⟩, ⟨_, _, .sent (c := false) (gone := false), .sent (gone := false), rfl⟩, hM1⟩))
      cases bb with
      | host =>
        obtain ⟨p, l, rfl⟩ := q3
        exact t_modE (fin _ rfl)
      | guest =>
        obtain ⟨t', c', cx, q, p, l, rfl⟩ := q3
        exact fin _ rfl
  cases hy with
  | idle => exact nob rfl
  | wait => exact go _ _ _ rfl rfl
  | stop h1 h2 =>
    rcases h1 with rfl | ⟨h, -⟩
    · exact go _ _ _ rfl rfl
    · cases h

/-- 상대가 이미 버린 끝에 버퍼를 건다 -/
theorem f_copy_shut (hne : a ≠ b) (hx : FS t r F b .idle true none x) :
    UWP K cn T tk (fun _ V' s' => s' = s ∧ ∃ x', FS t r F b (.busy b0 false) true none x' ∧ V' = two V a b x' y) (endCopy a b0) (two V a b x y) s := by
  cases hx
  unfold endCopy
  exact t_endO hne (t_modO hne (.ret ⟨rfl, _, .stop (gone := true) (c := false) (bf := none) (.inr ⟨rfl, rfl⟩) (by simp), rfl⟩))

/-- **취소한다** -/
theorem f_cancel (hne : a ≠ b) {gone : Bool} {z : Option Val} (hx : FS t r F b (.busy b0 false) gone z x) :
    UWP K cn T tk (fun _ V' s' => s' = s ∧ ∃ x', FS t r F b (.busy b0 true) gone z x' ∧ V' = two V a b x' y) (endCancel a) (two V a b x y) s := by
  unfold endCancel
  cases hx with
  | stop h1 h2 =>
    refine t_modO hne (u_state fun hs0 hr0 => ?_)
    rw [hs_pend hr0 (two_o hne)]
    exact .ret ⟨rfl, _, .stop (c := true) h1 (fun _ => rfl), rfl⟩
  | sent =>
    refine t_modO hne (u_state fun hs0 hr0 => ?_)
    rw [hs_pend hr0 (two_o hne)]
    exact .ret ⟨rfl, _, .sent (c := true), rfl⟩
  | wait =>
    refine t_modO hne (u_state fun hs0 hr0 => ?_)
    rw [hs_pend hr0 (two_o hne)]
    show UWP K cn T tk _ (Prog.bind (getEnd a) _) _ s
    refine t_endO hne ?_
    show UWP K cn T tk _ (Prog.bind (getEnd b) _) _ s
    refine t_endE ?_
    have fin : ∀ g : Bool, UWP K cn T tk (fun _ V' s' => s' = s ∧ ∃ x', FS t r F b (.busy b0 true) false none x' ∧ V' = two V a b x' y) (if g = true then notify a 0 else pure ()) (two V a b (fE t r F (some b) .CANCELLING_COPY (some b0) none []) y) s := by
      intro g
      cases g
      · exact .ret ⟨rfl, _, .wait (c := true), rfl⟩
      · exact u_tail (t_notO hne (.ret ⟨rfl, _, .stop (gone := false) (c := true) (.inl rfl) (fun _ => rfl), rfl⟩))
    show UWP K cn T tk _ (if (y.owned || hs0.deterministic) = true then _ else _) _ s
    split
    · exact fin true
    · exact .pick fun n _ => fin (decide (n = 1))

/-- 상대가 버렸다는 소식을 들은 뒤에도 하던 일은 그대로다 -/
theorem f_drop (hne : a ≠ b) (hws : F.ws = none) {pa : Ph} {gone : Bool} {z : Option Val} (hx : FS t r F b pa gone z x) (hy : gone = false → FS t (!r) D a pb false z y) :
    UWP K cn T tk (fun _ V' s' => s' = s ∧ ∃ x' y', x'.owned = x.owned ∧ x'.dropped = x.dropped ∧ (if gone then y' = y else FS t (!r) D a pb true z y') ∧ V' = two V a b x' y') (endDrop a) (two V a b x y) s := by
  have lone : x.other = none → gone = true → UWP K cn T tk (fun _ V' s' => s' = s ∧ ∃ x' y', x'.owned = x.owned ∧ x'.dropped = x.dropped ∧ (if gone then y' = y else FS t (!r) D a pb true z y') ∧ V' = two V a b x' y') (endDrop a) (two V a b x y) s := by
    rintro h1 rfl
    unfold endDrop
    refine t_endO hne ?_
    rw [h1]
    exact u_tail (u_unjoin (two_o hne) (by obtain ⟨_, _, _, _, _, rfl⟩ := hx.fe; exact hws) (.ret ⟨rfl, x, y, rfl, rfl, rfl, rfl⟩))
  cases gone with
  | true => exact lone (by cases hx <;> rfl) rfl
  | false =>
    have hy := hy rfl
    have ho : x.other = some b := by cases hx <;> rfl
    have hw : x.w.wset = none := by obtain ⟨_, _, _, _, _, rfl⟩ := hx.fe; exact hws
    unfold endDrop
    refine t_endO hne ?_
    rw [ho]
    refine t_modE (t_endE (u_state fun hs0 hr0 => ?_))
    rw [hs_pend hr0 two_e]
    have fin : ∀ y', FS t (!r) D a pb true z y' → UWP K cn T tk (fun _ V' s' => s' = s ∧ ∃ x' y', x'.owned = x.owned ∧ x'.dropped = x.dropped ∧ (if false = true then y' = y else FS t (!r) D a pb true z y') ∧ V' = two V a b x' y')
        ((modEnd a fun x => { x with other := none }).bind fun _ => waitableJoin a none) (two V a b x y') s := by
      intro y' h
      refine t_modO hne (u_tail (u_unjoin (x := { x with other := none }) (two_o hne) hw ?_))
      exact .ret ⟨rfl, { x with other := none }, y', rfl, rfl, by rw [if_neg (by decide)]; exact h, rfl⟩
    cases hy with
    | idle => exact t_notE (fin _ .shut)
    | @wait b' c =>
      show UWP K cn T tk _ (if (decide (cst c ≠ EndState.DONE) && !false) = true then _ else _) _ s
      rw [if_pos (by cases c <;> rfl)]
      exact t_notE (fin _ (.stop (gone := true) (.inl rfl) (by simp)))
    | stop h1 h2 =>
      show UWP K cn T tk _ (if (_ && false) = true then _ else _) _ s
      rw [Bool.and_false, if_neg (by decide)]
      exact fin _ (.stop (gone := true) (h1.imp id fun h => ⟨rfl, h.2⟩) (by simp))
    | sent =>
      show UWP K cn T tk _ (if (_ && false) = true then _ else _) _ s
      rw [Bool.and_false, if_neg (by decide)]
      exact fin _ (.sent (gone := true))
    | fin => exact fin _ (.fin (gone := true))

/-- 사건의 답 -/
def fcode (r : Bool) : Nat := if r then EventCode.FUTURE_READ else EventCode.FUTURE_WRITE

/-- **사건을 받는다**: 건너갔거나(0), 상대가 버렸거나(1), 취소되었다(2) -/
theorem f_taken {pa : Ph} {gone : Bool} {z : Option Val} {oth : Nat} (hx : FS t r F oth pa gone z x) (hp : x.w.pending.isSome = true) :
    ∃ q x' pa', ({ x with got := [] } : End).taken = some ((fcode r, F.ix.getD 0, q), x') ∧ FS t r F oth pa' gone z x' ∧
      ((q = 0 ∧ pa' = .fin ∧ ∃ v bb c, z = some v ∧ pa = .busy bb c ∧ x.got = gotOf r bb v) ∨ (q = 1 ∧ pa' = .fin ∧ gone = true ∧ z = none ∧ x.got = [] ∧ pa ≠ .fin) ∨ (q = 2 ∧ pa' = .idle ∧ gone = false ∧ z = none ∧ x.got = [] ∧ ∃ bb, pa = .busy bb true)) := by
  cases hx with
  | idle => cases hp
  | wait => cases hp
  | fin => cases hp
  | over => cases hp
  | shut => exact ⟨1, _, .fin, by unfold End.taken; cases r <;> rfl, .over, .inr (.inl ⟨rfl, rfl, rfl, rfl, rfl, by simp⟩)⟩
  | @stop bb c gone bf h1 h2 =>
    cases gone with
    | true => exact ⟨1, _, .fin, by unfold End.taken; cases r <;> rfl, .over, .inr (.inl ⟨rfl, rfl, rfl, rfl, rfl, by simp⟩)⟩
    | false =>
      obtain rfl := h2 rfl
      exact ⟨2, _, .idle, by unfold End.taken; cases r <;> rfl, .idle, .inr (.inr ⟨rfl, rfl, rfl, rfl, rfl, _, rfl⟩)⟩
  | @sent bb c gone v => exact ⟨0, _, .fin, by unfold End.taken; cases r <;> rfl, .fin, .inl ⟨rfl, rfl, v, bb, c, rfl, rfl, rfl⟩⟩
end
end Jeongbon.Assemble.React
