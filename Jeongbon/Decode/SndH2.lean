import Jeongbon.Decode.Hand2
import Jeongbon.Decode.SndG1

/-! # 손으로 쓴 파서(Hand2)의 건전성: 결과의 적격과 유도 -/

namespace Jeongbon.Decode
open Jeongbon.Wasm

theorem mkuN_wf (N i : Nat) : uN.wf N (mkuN N i) := (uwf_iff _ _).mpr (Nat.mod_lt _ (Nat.two_pow_pos N))

theorem snd_Blaneidx {f : Nat} {s : List Nat} {v : laneidx} {r : List Nat} (h : planeidx f s = some (v, r)) (hs : AllB s) :
    laneidx.wf v ∧ ∃ b, s = b ++ r ∧ Blaneidx b v := by
  unfold planeidx at h
  split at h
  · rename_i k s1 e
    cases h
    obtain ⟨b, rfl, d⟩ := snd_byte e hs
    obtain ⟨k', rfl, hk', hk⟩ := Bbyte_inv d
    cases hk'
    exact ⟨(uwf_iff _ _).mpr (show k < 2 ^ 8 by omega), [k], rfl, Blaneidx.prod0 (l := .«%» k)
      (uok (show k < 2 ^ 8 by omega)) ((uwf_iff _ _).mpr (show k < 2 ^ 32 by omega)) (byte_ok (show k < 256 by omega)) d⟩
  · cases h

theorem snd_Bheaptype {f : Nat} {s : List Nat} {v : heaptype} {r : List Nat} (h : pheaptype f s = some (v, r))
    (hs : AllB s) : heaptype.wf v ∧ ∃ b, s = b ++ r ∧ Bheaptype b v := by
  cases s with
  | nil => simp [pheaptype] at h
  | cons k t =>
    simp only [pheaptype] at h
    split at h
    · obtain ⟨hw, b, hb, d⟩ := snd_Babsheaptype h hs
      exact ⟨hw, b, hb, Bheaptype.prod0 hw d⟩
    · split at h
      · rename_i x33 s1 e
        split at h
        · rename_i hc
          cases h
          obtain ⟨hx, b, hb, d⟩ := snd_Bs33 e hs
          exact ⟨heaptype.wf._IDX (mkuN_wf _ _), b, hb, Bheaptype.prod1 hx d (by simpa using hc)⟩
        · cases h
      · cases h

theorem snd_Breftype {f : Nat} {s : List Nat} {v : reftype} {r : List Nat} (h : preftype f s = some (v, r))
    (hs : AllB s) : reftype.wf v ∧ ∃ b, s = b ++ r ∧ Breftype b v := by
  unfold preftype at h
  split at h
  · split at h
    · rename_i s1 ht s2 e
      cases h
      obtain ⟨hh, b, rfl, d⟩ := snd_Bheaptype e hs.tail
      exact ⟨reftype.wf.REF hh, [99] ++ b, rfl,
        Breftype.prod0 (v2 := [99]) (v3 := b) (v4 := [99]) (v5 := b) hh rfl rfl rfl rfl d⟩
    · cases h
  · split at h
    · rename_i s1 ht s2 e
      cases h
      obtain ⟨hh, b, rfl, d⟩ := snd_Bheaptype e hs.tail
      exact ⟨reftype.wf.REF hh, [100] ++ b, rfl,
        Breftype.prod1 (v2 := [100]) (v3 := b) (v4 := [100]) (v5 := b) hh rfl rfl rfl rfl d⟩
    · cases h
  · split at h
    · rename_i ht s2 e
      cases h
      obtain ⟨hh, b, hb, d⟩ := snd_Babsheaptype e hs
      exact ⟨reftype.wf.REF hh, b, hb, Breftype.prod2 hh d⟩
    · cases h

theorem snd_Bvaltype {f : Nat} {s : List Nat} {v : valtype} {r : List Nat} (h : pvaltype f s = some (v, r))
    (hs : AllB s) : valtype.wf v ∧ ∃ b, s = b ++ r ∧ Bvaltype b v := by
  cases s with
  | nil => simp [pvaltype] at h
  | cons k t =>
    simp only [pvaltype] at h
    split at h
    · split at h
      · rename_i nt s1 e
        cases h
        obtain ⟨b, hb, d⟩ := snd_numtype e
        exact ⟨by cases nt <;> constructor, b, hb, Bvaltype.prod0 d⟩
      · cases h
    · split at h
      · split at h
        · rename_i vt s1 e
          cases h
          obtain ⟨b, hb, d⟩ := snd_Bvectype e hs
          exact ⟨by cases vt; constructor, b, hb, Bvaltype.prod1 d⟩
        · cases h
      · split at h
        · rename_i rt s1 e
          cases h
          obtain ⟨hr, b, hb, d⟩ := snd_Breftype e hs
          refine ⟨?_, b, hb, Bvaltype.prod2 hr d⟩
          cases hr with | REF hh => exact valtype.wf.REF hh
        · cases h

theorem snd_Bblocktype {f : Nat} {s : List Nat} {v : blocktype} {r : List Nat} (h : pblocktype f s = some (v, r))
    (hs : AllB s) : blocktype.wf v ∧ ∃ b, s = b ++ r ∧ Bblocktype b v := by
  cases s with
  | nil => simp [pblocktype] at h
  | cons k t =>
    simp only [pblocktype] at h
    split at h
    · rename_i hk
      cases h
      subst hk
      exact ⟨blocktype.wf._RESULT (fun _ h => by cases h), [64], rfl, Bblocktype.prod0 rfl⟩
    · split at h
      · split at h
        · rename_i t' s1 e
          cases h
          obtain ⟨ht, b, hb, d⟩ := snd_Bvaltype e hs
          exact ⟨blocktype.wf._RESULT (fun _ h => by cases h; exact ht), b, hb, Bblocktype.prod1 ht d⟩
        · cases h
      · split at h
        · rename_i i s1 e
          split at h
          · rename_i v' hc
            cases h
            obtain ⟨hi, b, hb, d⟩ := snd_Bs33 e hs
            have hge : ((match i with | sN.«%» x0 => x0)) ≥ (((0 : Nat) : Nat) : Int) := by
              cases i with
              | «%» j =>
                simp only [intToNat, Option.bind_eq_bind] at hc
                apply Classical.byContradiction
                intro hn
                rw [if_neg (by omega)] at hc
                simp at hc
            refine ⟨?_, b, hb, Bblocktype.prod2 hc hi d (by simpa using hge)⟩
            simp only [bind_some_eq] at hc
            destr
            exact blocktype.wf._IDX (ok_uwf ‹_›)
          · cases h
        · cases h

theorem snd_Bmemarg {f : Nat} {s : List Nat} {v : memidxop} {r : List Nat} (h : pmemarg f s = some (v, r))
    (hs : AllB s) : memidxop.wf v ∧ ∃ b, s = b ++ r ∧ Bmemarg b v := by
  unfold pmemarg at h
  split at h
  · rename_i n' s1 e1
    have hn := (uwf_iff _ _).mp (u32_wf e1 hs)
    obtain ⟨b1, rfl, d1⟩ := snd_u32 e1 hs
    split at h
    · rename_i hlt
      split at h
      · rename_i m' s2 e2
        have hm := (uwf_iff _ _).mp (puN_wf _ _ _ _ _ e2 hs.right)
        obtain ⟨b2, rfl, d2⟩ := snd_u64 e2 hs.right
        split at h
        · rename_i v' hc
          cases h
          refine ⟨?_, b1 ++ b2, by simp, Bmemarg.prod0 (n' := n') (m' := m') (v2 := b1) (v3 := b2) (v4 := b1) (v6 := b2) hc
            rfl rfl (uok hn) d1 rfl (uok hm) d2 (by simpa using hlt)⟩
          simp only [bind_some_eq] at hc
          destr
          exact ⟨(uwf_iff _ _).mpr (by decide), memarg.wf.mk ((uwf_iff _ _).mpr hn) ((uwf_iff _ _).mpr hm)⟩
        · cases h
      · cases h
    · rename_i hge
      split at h
      · rename_i hlt2
        split at h
        · rename_i x s2 e2
          obtain ⟨hx, b2, rfl, d2⟩ := snd_Bmemidx e2 hs.right
          split at h
          · rename_i m' s3 e3
            have hm := (uwf_iff _ _).mp (puN_wf _ _ _ _ _ e3 hs.right.right)
            obtain ⟨b3, rfl, d3⟩ := snd_u64 e3 hs.right.right
            split at h
            · rename_i v' hc
              cases h
              refine ⟨?_, b1 ++ b2 ++ b3, by simp, Bmemarg.prod1 (x := x) (n' := n') (m' := m') (v2 := b1) (v3 := b2) (v4 := b3)
                (v5 := b1) (v7 := b2) (v8 := b3) hc hx rfl rfl (uok hn) d1 rfl d2 rfl (uok hm) d3
                (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨Nat.le_of_not_lt hge, hlt2⟩)⟩
              simp only [bind_some_eq] at hc
              destr
              exact ⟨hx, memarg.wf.mk (ok_uwf ‹_›) ((uwf_iff _ _).mpr hm)⟩
            · cases h
          · cases h
        · cases h
      · cases h
  · cases h

end Jeongbon.Decode
