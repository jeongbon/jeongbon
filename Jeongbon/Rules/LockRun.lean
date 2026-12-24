import Jeongbon.Rules.ParRun

/-!
# 락의 걸음과 시작 (무신뢰, design.md 8.6)

- `tw_lock_cas`: `while cas(락, 0, v) ≠ 0 {}` 꼴의 머리에서, 락을 얻은 뒤로 간다. 실패한 뒤 머리로 돌아오는 구간은
  순차 실행기로 증명한다.
- `tw_unlock_store`: 0을 쓰는 원자 쓰기. 불변식을 돌려주고, 이 순간 호출이 일어난 것으로 할 수 있다(`Lin`).
- `splits_lock`: 시작 함수가 끝날 때 가진 것으로 락 하나를 세운다.
-/

namespace Jeongbon.Logic.Conc
open Jeongbon.Wasm Jeongbon.Wasm.ScDrf Relaxed RA Obl Jeongbon.Assemble Jeongbon.Rules Jeongbon.Elab
set_option linter.unusedSectionVars false

theorem zb_iff : ∀ {bs : List byte}, ldv bs = 0 ↔ Zb bs
  | [] => ⟨fun _ _ h => (by cases h), fun _ => rfl⟩
  | b :: bs => by
    have ih := zb_iff (bs := bs)
    have e : ldv (b :: bs) = byteVal b + 256 * ldv bs := by cases b; simp [ldv, byteVal, Rules.bval]
    rw [e]
    constructor
    · intro h x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · omega
      · exact ih.1 (by omega) x hx
    · intro h
      rw [h b (.head _), ih.2 fun x hx => h x (.tail _ hx)]

theorem leb_ldv (k v : Nat) : ldv (leb k v) = v % 2 ^ (8 * k) := by
  induction k generalizing v with
  | zero => simp [leb, ldv, Nat.mod_one]
  | succ k ih =>
    simp only [leb, ldv, ih, Rules.bval]
    rw [show 2 ^ (8 * (k + 1)) = 256 * 2 ^ (8 * k) by rw [show 8 * (k + 1) = 8 + 8 * k by omega, Nat.pow_add], Nat.mod_mul]

theorem byteList_ldv : ∀ {bs : List byte}, (∀ b ∈ bs, byte.wf b) → ldv bs < 2 ^ (8 * bs.length)
  | [], _ => by simp [ldv]
  | b :: bs, h => by
    have ih := byteList_ldv (bs := bs) fun x hx => h x (.tail _ hx)
    have hb : Rules.bval b < 256 := by
      have := h b (.head _)
      cases this with
      | «%» h4 => simp [Rules.bval] at h4 ⊢; omega
    simp only [ldv, List.length_cons]
    rw [show 2 ^ (8 * (bs.length + 1)) = 256 * 2 ^ (8 * bs.length) by rw [show 8 * (bs.length + 1) = 8 + 8 * bs.length by omega, Nat.pow_add]]
    omega

section
variable {S : ConcSpec} {U : Type} [RA U] {I : Impl} {K : Nat → Meaning (GG S.A U)} {busy : Nat → (Nat → Nat) → Prop}
  {kp : Prop} {Φ : TR S.A U → state → List instr → Prop} {c : Option Cls} {r : TR S.A U} {f0 f : frame} {n : Nat} {b : List instr} {S0 S1 : store}
  {g : frame} {V0 : List instr} {t : Inn} {so : Option sz} {x : memidx} {ao : memarg} {k m a : Nat} {k' : List instr → List instr}
  {ι cb : Nat} {D : Nat × Nat → Bool} {Inv : S.A → store → Prop}

theorem sameOut_trans {D : Nat × Nat → Bool} {y : ILoc} {S0 S1 S2 : store} (h : SameOut (fun _ => false) y S0 S1) (h' : SameOut D y S1 S2) : SameOut D y S0 S2 :=
  fun a k h1 h2 => (h' a k h1 h2).trans (h a k rfl h2)

theorem ibytes_zero {dec : DecidableEq byte} {bs : List byte} (hw : wd t = «$size» (Inn.to_numtype t)) (hs : AtS t so ao k m)
    (h : @BEq.beq (List byte) (@List.instBEq byte (@instBEqOfDecidableEq byte dec)) bs («$ibytes_» («$atomsize» (Inn.to_numtype t) so) («$wrap__» («$size» (Inn.to_numtype t)) («$atomsize» (Inn.to_numtype t) so) (uN.«%» 0))) = true) :
    Zb bs := by
  have h := eq_of_beq h
  rw [hs.hsz, ibytes_leb] at h
  refine zb_iff.1 ?_
  rw [h, leb_ldv]
  simp [«$wrap__», mkuN, uval]

/-- **락 얻기** (비교 교환으로 0을 `v`로) -/
theorem tw_lock_cas {v : Nat} {b' : Nat → List instr} (L : LockAt K busy ι ⟨a, m + uval ao.OFFSET, k⟩ D Inv)
    (hz : state.wf (.«%;%» S0 f)) (hf0 : frame.wf f0) (hl : WfL b) (hx : maddr g x = some a) (hs : AtS t so ao k m)
    (hfo : focus f0 [.«FRAME_%{%}%» n f b] = some (g, V0 ++ [.CONST .I32 (uN.«%» m), .CONST (Inn.to_numtype t) (cn t 0), .CONST (Inn.to_numtype t) (cn t v)], .«ATOMIC.CMPXCHG» t so x ao, k'))
    (hk' : ∀ w, k' (V0 ++ [.CONST (Inn.to_numtype t) (cn t w)]) = [.«FRAME_%{%}%» n f (b' w)])
    (hv : v < 2 ^ wd t) (hv0 : v % 2 ^ (8 * k) ≠ 0) (hkn : r.kn ι = some (⟨a, m + uval ao.OFFSET, k⟩, cb))
    (hsh : Shr S0 a) (hb : m + uval ao.OFFSET + k ≤ (smbytes S0 g.MODULE x).length)
    (πy : ∀ i, inY ⟨a, m + uval ao.OFFSET, k⟩ i → r.π (a, i) = none) (πs : ∀ a k q, r.π (a, k) = some q → Shr S0 a)
    (πD : ∀ c, D c = true → r.π c = none) (hho : ∀ i ∈ r.hold, i < ι) (htok : r.tok = none)
    (hDin : ∀ c, D c = true → c.2 < (smbytes S0 g.MODULE x).length) (hd : ∀ w, sdepth (b' w) + 1 ≤ S.depth)
    (ok : ∀ S' s, state.wf (.«%;%» S' f) → Virt S0 S' → SameOut D ⟨a, m + uval ao.OFFSET, k⟩ S0 S' → (smbytes S' g.MODULE x).length = (smbytes S0 g.MODULE x).length → Shr S' a →
      Inv s S' → TW S I K busy kp Φ none (r.lock D s ι) (.«%;%» S' f0) [.«FRAME_%{%}%» n f (b' 0)])
    (no : ∀ S' w, w ≠ 0 → w < 2 ^ (8 * k) → state.wf (.«%;%» S' f) → Virt S0 S' → (smbytes S' g.MODULE x).length = (smbytes S0 g.MODULE x).length →
      WPA I (Rt S kp r (some ⟨ι, fun _ _ => False⟩) S').down (fun z b1 => z = .«%;%» S' f ∧ b1 = b) (.«%;%» S' f) (b' w)) :
    TW S I K busy kp Φ none r (.«%;%» S0 f0) [.«FRAME_%{%}%» n f b] := by
  have hS : store.wf S0 := by cases hz; assumption
  have hf : frame.wf f := by cases hz; assumption
  rw [smbytes_bytesOf hx] at hb hDin
  have hwd : wd t = «$size» (Inn.to_numtype t) := by cases t <;> rfl
  have hW1 : WfL [.«FRAME_%{%}%» n f b] := by simp only [WfL, List.mem_singleton, forall_eq]; exact .«FRAME_%{%}%» hf hl
  have hat := atF_cas (I := I) hf0 hW1 hx hs hfo (Nat.pos_of_ne_zero (by cases t <;> simp [wd])) hv
  have hZ : ∀ bs : List byte, bs.length = k → Zb bs → ¬ Zb (casw k 0 v bs) := fun bs _ h => by
    unfold casw; rw [ite_eq_left (by rw [zb_iff.2 h]; simp), ← zb_iff, leb_ldv]; exact hv0
  have hN : ∀ bs : List byte, ¬ Zb bs → casw k 0 v bs = bs := fun bs h => by
    unfold casw; rw [ite_eq_right (by simpa using fun e => h (zb_iff.1 e))]
  have hlen : ∀ {S'}, Virt S0 S' → (smbytes S' g.MODULE x).length = (smbytes S0 g.MODULE x).length := fun h => by
    rw [smbytes_bytesOf hx, smbytes_bytesOf hx]; exact (virt_len h a).symm
  refine tw_acquire (cb := cb) L hho htok πD (H := fun z l => ∃ S', z = .«%;%» S' f0 ∧ l = [.«FRAME_%{%}%» n f b] ∧ store.wf S' ∧ Virt S0 S' ∧ SameOut (fun _ => false) ⟨a, m + uval ao.OFFSET, k⟩ S0 S')
    ?_ _ _ ⟨S0, rfl, rfl, hS, virt_refl _, fun _ _ _ _ => rfl⟩
  rintro z l ⟨S1, rfl, rfl, hw1, hV1, hO1⟩
  refine ⟨S1, f0, _, _, _, rfl, hat, ⟨hkn, hw1, (shr_virt hV1).2 hsh, by rw [← virt_len hV1]; exact hb, πy, fun a k q h => (shr_virt hV1).2 (πs a k q h)⟩,
    fun c hc => by rw [← virt_len hV1]; exact hDin c hc, hZ, fun bs h1 h2 => ⟨?_, hN bs h2⟩, ?_, ?_⟩
  · exact Bool.eq_false_iff.2 fun h => h2 (ibytes_zero hwd hs h)
  · intro S' bs s h1 h2 h3 h4 h5 h6
    simp only [zb_iff.2 h2, hk']
    have hV := virt_trans hV1 h4
    exact ⟨by simpa [sdepth] using hd 0, ok S' s (.«%;%» h3 hf) hV (sameOut_trans hO1 h5) (hlen hV) ((shr_virt hV).2 hsh) h6⟩
  · intro S' bs h1 h2 hbw h3 h4 h5
    simp only [hk']
    have hV := virt_trans hV1 h4
    refine ⟨by simpa [sdepth] using hd (ldv bs), ?_⟩
    have hlt : ldv bs < 2 ^ (8 * k) := by have := byteList_ldv hbw; rwa [h1] at this
    refine wpa_frame (R := Rt S kp r (some ⟨ι, fun _ _ => False⟩) S') (Ψ := fun z l => ∃ S', z = .«%;%» S' f0 ∧ l = [.«FRAME_%{%}%» n f b] ∧ store.wf S' ∧ Virt S0 S' ∧ SameOut (fun _ => false) ⟨a, m + uval ao.OFFSET, k⟩ S0 S')
      hf0 hf (.inl (show 1 ≤ S.depth by have := hd 0; omega)) ?_
    have := no S' (ldv bs) (fun e => h2 (zb_iff.1 e)) hlt (.«%;%» h3 hf) hV (hlen hV)
    unfold WPA at *
    useI I, noHost
    refine this.mono ?_
    rintro z b1 ⟨rfl, rfl⟩
    exact ⟨.«%;%» h3 hf, S', rfl, rfl, h3, hV, sameOut_trans hO1 h5⟩

/-- **락 놓기** (원자 쓰기로 0) -/
theorem tw_unlock_store {s s' : S.A} {st' : CallSt} {b' : List instr} (L : LockAt K busy ι ⟨a, m + uval ao.OFFSET, k⟩ D Inv)
    (hz : state.wf (.«%;%» S0 f)) (hf0 : frame.wf f0) (hl : WfL b) (hx : maddr g x = some a) (hs : AtS t so ao k m)
    (hfo : focus f0 [.«FRAME_%{%}%» n f b] = some (g, V0 ++ [.CONST .I32 (uN.«%» m), .CONST (Inn.to_numtype t) (cn t 0)], .«ATOMIC.STORE» t so x ao, k'))
    (hk' : k' V0 = [.«FRAME_%{%}%» n f b']) (hkn : r.kn ι = some (⟨a, m + uval ao.OFFSET, k⟩, cb))
    (hsh : Shr S0 a) (hb : m + uval ao.OFFSET + k ≤ (smbytes S0 g.MODULE x).length)
    (πy : ∀ i, inY ⟨a, m + uval ao.OFFSET, k⟩ i → r.π (a, i) = none) (πs : ∀ a k q, r.π (a, k) = some q → Shr S0 a)
    (πD : ∀ c, D c = true → r.π c = some 1) (htok : r.tok = some s)
    (hDin : ∀ c, D c = true → c.2 < (smbytes S0 g.MODULE x).length) (hd : sdepth b' + 1 ≤ S.depth)
    (hlin : Lin S s s' r.st st') (hInv : Inv s' S0)
    (ok : ∀ S', state.wf (.«%;%» S' f) → Virt S0 S' → SameOut (fun _ => false) ⟨a, m + uval ao.OFFSET, k⟩ S0 S' → (smbytes S' g.MODULE x).length = (smbytes S0 g.MODULE x).length → Shr S' a →
      TW S I K busy kp Φ none (r.unlock D st' ι) (.«%;%» S' f0) [.«FRAME_%{%}%» n f b']) :
    TW S I K busy kp Φ c r (.«%;%» S0 f0) [.«FRAME_%{%}%» n f b] := by
  have hS : store.wf S0 := by cases hz; assumption
  have hf : frame.wf f := by cases hz; assumption
  rw [smbytes_bytesOf hx] at hb hDin
  have hW1 : WfL [.«FRAME_%{%}%» n f b] := by simp only [WfL, List.mem_singleton, forall_eq]; exact .«FRAME_%{%}%» hf hl
  have hat := atF_store (I := I) hf0 hW1 hx hs hfo (Nat.pos_of_ne_zero (by cases t <;> simp [wd]))
  refine tw_atom (astep_release (cb := cb) L hat ⟨hkn, hS, hsh, hb, πy, πs⟩ htok πD hDin hlin hInv
    (fun bs _ => by rw [← zb_iff, leb_ldv]; simp) (fun _ => rfl) fun S' bs h1 h2 h3 h4 => ?_)
  simp only [hk']
  exact ⟨by simpa [sdepth] using hd, ok S' (.«%;%» h2 hf) h3 h4 (by rw [smbytes_bytesOf hx, smbytes_bytesOf hx]; exact (virt_len h3 a).symm) ((shr_virt h3).2 hsh)⟩

/-- 시작 함수가 끝날 때 락 하나를 세운다. 남은 칸은 뒤의 불변식들이 쓴다. -/
theorem splits_lock {Ys : List (Nat × ILoc)} {y : ILoc} {π : Perm} {s : S.A} {gg : U} (L : LockAt K busy ι y D Inv) (hS : store.wf S0)
    (hy : ∀ i, inY y i → π (y.a, i) = some 1 ∧ bval S0 y.a i = some 0) (hD : ∀ c, D c = true → π c = some 1 ∧ (bval S0 c.1 c.2).isSome) (hInv : Inv s S0)
    (h : Splits K busy Ys (hp (fun c => open Classical in if D c = true ∨ (c.1 = y.a ∧ inY y c.2) then none else π c) S0) ((.none, gg) : GG S.A U)) :
    Splits K busy ((ι, y) :: Ys) (hp π S0) ((.some s, gg) : GG S.A U) := by
  have hnh : ¬ LHeld y (fun _ => 0) := fun ⟨_, _, h⟩ => h rfl
  refine ⟨fun _ => 0, _, hp (πD D) S0, _, (.some s, RA.unit), fun i hi => hp_some (hy i hi).1 (hy i hi).2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h⟩
  · -- 칸
    refine .trans (b := (hp (fun c => open Classical in if D c = true ∨ (c.1 = y.a ∧ inY y c.2) then none else π c) S0 ⊙ hp (πD D) S0) ⊙
      hp (fun c => open Classical in if c.1 = y.a ∧ inY y c.2 then π c else none) S0) ?_ ?_
    · refine (?_ : hp π S0 = _) ▸ Upd.refl _
      funext ⟨a, i⟩
      show _ = CellR.op (CellR.op (hp _ S0 (a, i)) (hp _ S0 (a, i))) (hp _ S0 (a, i))
      by_cases h1 : D (a, i) = true
      · have h2 : ¬ (a = y.a ∧ inY y i) := fun ⟨e, h2⟩ => by subst e; rw [L.off i h2] at h1; cases h1
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (hD _ h1).2
        rw [hp_some (hD _ h1).1 hv]
        simp [hp, πD, h1, h2, hv, CellR.op]
      · by_cases h2 : a = y.a ∧ inY y i
        · obtain ⟨rfl, h2⟩ := h2
          obtain ⟨h3, h4⟩ := hy i h2
          simp [hp, πD, h1, h2, h3, h4, CellR.op]
        · simp only [hp, πD, h1, h2]
          cases π (a, i) <;> cases bval S0 a i <;> simp [CellR.op]
    · have := Upd.frame (hp (fun c => open Classical in if D c = true ∨ (c.1 = y.a ∧ inY y c.2) then none else π c) S0 ⊙ hp (πD D) S0)
        (Logic.Conc.upd_unit (hp (fun c => open Classical in if c.1 = y.a ∧ inY y c.2 then π c else none) S0))
      rw [unit_op, op_comm] at this
      exact this
  · refine (?_ : ((.some s, gg) : GG S.A U) = _) ▸ Upd.refl _
    show _ = ((ExR.none ⊙ ExR.some s, gg ⊙ RA.unit) : GG S.A U)
    rw [op_unit]; rfl
  · intro a i q v h1
    obtain ⟨h2, h3⟩ := hp_own h1
    split at h2
    · cases h2
    · exact ⟨q, hp_some h2 h3⟩
  · intro a i q v h1
    obtain ⟨h2, h3⟩ := hp_own h1
    unfold πD at h2
    split at h2
    · exact ⟨1, hp_some (hD _ ‹_›).1 h3⟩
    · cases h2
  · intro i hi
    refine ⟨?_, ?_⟩
    · unfold hp; simp [hi]
    · unfold hp; simp [πD, L.off i hi]
  · rw [L.hK]
    exact ⟨rfl, .inl ⟨hnh, s, S0, hS, fun c hc => (hD c hc).2, rfl, rfl, hInv⟩⟩
  · rw [busy_held L]; exact hnh
  · rintro b' (h1 | h1)
    · cases h1
    · exact h1

end
end Jeongbon.Logic.Conc
