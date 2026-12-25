import Jeongbon.Logic.Create

/-!
# 맡겨 두기 (무신뢰, design.md 8.12)

쉬는 인스턴스는 어느 스레드의 것도 아닌 채로 공유 메모리의 구역을 계속 갖는다. 그 몫은 불변식이 아닌 이름 `ι`(`reg ι = none`)의
자리 `ri ι`, `gi ι`에 두고, 거기 이르는 사건을 `anc ι`에 적는다. `siw_pool`은 스레드의 마지막 스텝에서 그 자리와 스레드 사이의 몫을
옮긴다: 맡길 때는 그 스텝이 새 닻이 되고, 찾을 때는 옛 닻이 그 스텝에 이르러야 한다.
-/

namespace Jeongbon.Logic.Conc
open Jeongbon.Wasm Jeongbon.Wasm.ScDrf Relaxed RA

theorem hbTo_trans {acts : Nat → Option (Actor × WAct)} {n i j k : Nat} (h1 : HbTo acts n i j) (h2 : HbTo acts n j k) : HbTo acts n i k :=
  fun a h h' => (h1 a h h').trans (h2 a h h')

section
variable {G : Type} [RA G] {WS : (Nat → Option (Actor × WAct)) → Nat → World G → Prop}
  {acts : Nat → Option (Actor × WAct)} {n t : Nat} {rs : Option Nat → OwnR G} {W : World G}

/-- 이름 `ι`의 자리를 바꾼 세계 -/
def World.put (W : World G) (ι : Nat) (ri : SHeap) (gi : G) (e : Option Nat) : World G :=
  { W with ri := upd W.ri ι ri, gi := upd W.gi ι gi, anc := upd W.anc ι e }

/-- **맡기고 찾기** -/
theorem siw_pool (hs : SIw WS acts n rs W) {p : Nat} (hL : LastOf acts n (some t) p) {ι : Nat} (hnew : W.reg ι = none)
    {h' ri : SHeap} {g' gi : G} {e' : Option Nat}
    (hh : Upd ((rs (some t)).heap ⊙ W.ri ι) (h' ⊙ ri)) (hg : Upd ((rs (some t)).ghost ⊙ W.gi ι) (g' ⊙ gi))
    (hf1 : ∀ a k q v, h' (a, k) = .own q v → ∃ q0, (rs (some t)).heap (a, k) = .own q0 v ∨ W.ri ι (a, k) = .own q0 v)
    (hf2 : ∀ a k q v, ri (a, k) = .own q v → ∃ q0, (rs (some t)).heap (a, k) = .own q0 v ∨ W.ri ι (a, k) = .own q0 v)
    (hin : W.ri ι = RA.unit ∨ ∃ e, W.anc ι = some e ∧ (e = p ∨ HbTo acts n e p)) (hout : ri = RA.unit ∨ e' = some p)
    (hws : WS acts n (W.put ι ri gi e')) :
    SIw WS acts n (setR rs (some t) ⟨h', (rs (some t)).know, g'⟩) (W.put ι ri gi e') := by
  let W' := W.put ι ri gi e'
  let r' : OwnR G := ⟨h', (rs (some t)).know, g'⟩
  have hcomp : Compat2 (setR rs (some t) r') W' := fun L M hL hM => compat2_move (ι := ι) hs.compat (t := some t) (r' := r') (ri' := ri) (gi' := gi) hh hg L M hL hM
  have hvh : RA.valid ((rs (some t)).heap ⊙ W.ri ι) := compat2_hi hs.compat (some t) ι
  have hvh2 : RA.valid (h' ⊙ ri) := by have := hh RA.unit (by rw [op_unit]; exact hvh); rwa [op_unit] at this
  have hv1 : RA.valid h' := RA.valid_op _ _ hvh2
  have hv2 : RA.valid ri := RA.valid_op_right _ _ hvh2
  have hvI : RA.valid (W.ri ι) := RA.valid_op_right _ _ hvh
  have hvT : RA.valid (rs (some t)).heap := RA.valid_op _ _ hvh
  have hshare : ∀ c, fr (h' c) + fr (ri c) ≤ fr ((rs (some t)).heap c) + fr (W.ri ι c) := by
    intro c
    have h1 := upd_fr hvh hh c
    have h2 : fr ((h' ⊙ ri) c) = fr (h' c) + fr (ri c) := fr_op (hvh2 c)
    have h3 : fr (((rs (some t)).heap ⊙ W.ri ι) c) = fr ((rs (some t)).heap c) + fr (W.ri ι c) := fr_op (hvh c)
    grind
  have none1 : ∀ {a k}, (rs (some t)).heap (a, k) = .none → W.ri ι (a, k) = .none → h' (a, k) = .none ∧ ri (a, k) = .none := by
    intro a k e1 e2
    constructor
    · cases hc : h' (a, k) with
      | none => rfl
      | own q v => obtain ⟨q0, h | h⟩ := hf1 a k q v hc; · rw [e1] at h; cases h
                   · rw [e2] at h; cases h
      | bad => have := hv1 (a, k); rw [hc] at this; exact this.elim
    · cases hc : ri (a, k) with
      | none => rfl
      | own q v => obtain ⟨q0, h | h⟩ := hf2 a k q v hc; · rw [e1] at h; cases h
                   · rw [e2] at h; cases h
      | bad => have := hv2 (a, k); rw [hc] at this; exact this.elim
  have reachp : ∀ j, Reach acts n j (some t) → j = p ∨ HbTo acts n j p := by
    rintro j ⟨p', hl', h⟩; rw [lastOf_uniq hL hl']; exact h
  have hregE : W'.reg = W.reg := rfl
  have hriO : ∀ ι', ι' ≠ ι → W'.ri ι' = W.ri ι' := fun ι' h => by simp [W', World.put, upd, h]
  have hriI : W'.ri ι = ri := by simp [W', World.put, upd]
  have hancO : ∀ ι', ι' ≠ ι → W'.anc ι' = W.anc ι' := fun ι' h => by simp [W', World.put, upd, h]
  have hancI : W'.anc ι = e' := by simp [W', World.put, upd]
  have hset : ∀ u, u ≠ some t → setR rs (some t) r' u = rs u := fun u h => by simp [setR, h]
  have hsetI : setR rs (some t) r' (some t) = r' := by simp [setR]
  have rchO : ∀ {j ι'}, ι' ≠ ι → RchI acts n W j ι' → RchI acts n W' j ι' := by
    rintro j ι' hne (h1 | ⟨w, h1, h2⟩)
    · exact .inl h1
    · exact .inr ⟨w, by rw [hancO ι' hne]; exact h1, h2⟩
  -- 맡긴 몫에 이른 것은 스레드에도 이른다
  have rchT : ∀ {j}, W.ri ι ≠ RA.unit → RchI acts n W j ι → Reach acts n j (some t) := by
    rintro j hne (⟨y, c, h1, -⟩ | ⟨w, h1, h2⟩)
    · rw [hnew] at h1; cases h1
    · obtain ⟨e, h3, h4⟩ := hin.resolve_left hne
      rw [h1] at h3; cases h3
      refine ⟨p, hL, ?_⟩
      rcases h2 with rfl | h2
      · exact h4
      · rcases h4 with rfl | h4
        · exact .inr h2
        · exact .inr (hbTo_trans h2 h4)
  have hpl : ∀ ι' w, W'.anc ι' = some w → W'.reg ι' = none := fun ι' w hw => by
    by_cases hι : ι' = ι
    · subst hι; exact hnew
    · rw [hancO ι' hι] at hw; exact hs.pool ι' w hw
  have hcov : Cov acts n (setR rs (some t) r') W' := by
    intro j eJ x a k hj he hx hk hi L M hLn hMn hLr hMr
    have hMo : ∀ ι' ∈ M.erase ι, ι' ≠ ι := fun ι' h1 e => by subst e; exact hMn.not_mem_erase h1
    have e1 : fsum (M.erase ι) (fun ι' => fr (W'.ri ι' (a, k))) = fsum (M.erase ι) (fun ι' => fr (W.ri ι' (a, k))) :=
      fsum_congr fun ι' h1 => by rw [hriO ι' (hMo ι' h1)]
    have hLo : ∀ u ∈ L.erase (some t), u ≠ some t := fun u h1 e => by subst e; exact hLn.not_mem_erase h1
    have e2 : fsum (L.erase (some t)) (fun u => fr ((setR rs (some t) r' u).heap (a, k))) = fsum (L.erase (some t)) (fun u => fr ((rs u).heap (a, k))) :=
      fsum_congr fun u h1 => by rw [hset u (hLo u h1)]
    have hs0 := hshare (a, k)
    have p1 := (fr_nonneg (hv1 (a, k))).1
    have p2 := (fr_nonneg (hv2 (a, k))).1
    have p3 := (fr_nonneg (hvI (a, k))).1
    have p4 := (fr_nonneg (hvT (a, k))).1
    have hMr' : ∀ ι' ∈ M.erase ι, ¬ RchI acts n W j ι' := fun ι' h1 h2 => hMr ι' (List.mem_of_mem_erase h1) (rchO (hMo ι' h1) h2)
    have hLr' : ∀ u ∈ L.erase (some t), ¬ Reach acts n j u := fun u h1 => hLr u (List.mem_of_mem_erase h1)
    -- 새 합은 `t`와 `ι`의 새 몫과 나머지로 나뉜다
    have sL : fsum L (fun u => fr ((setR rs (some t) r' u).heap (a, k))) =
        (if some t ∈ L then fr (h' (a, k)) else 0) + fsum (L.erase (some t)) (fun u => fr ((rs u).heap (a, k))) := by
      split
      · rename_i h; rw [fsum_erase h, e2, hsetI]
      · rename_i h; rw [← e2, List.erase_of_not_mem h]; grind
    have sM : fsum M (fun ι' => fr (W'.ri ι' (a, k))) =
        (if ι ∈ M then fr (ri (a, k)) else 0) + fsum (M.erase ι) (fun ι' => fr (W.ri ι' (a, k))) := by
      split
      · rename_i h; rw [fsum_erase h, e1, hriI]
      · rename_i h; rw [← e1, List.erase_of_not_mem h]; grind
    have run : ∀ zero : (some t ∈ L ∨ (ι ∈ M ∧ ri ≠ RA.unit)) → ¬ Reach acts n j (some t),
        frS (setR rs (some t) r') W' L M a k < 1 ∧ (writing x → frS (setR rs (some t) r') W' L M a k ≤ 0) := by
      intro hz
      by_cases hb : some t ∈ L ∨ (ι ∈ M ∧ ri ≠ RA.unit)
      · have hnt := hz hb
        have hL2 : ∀ u ∈ some t :: L.erase (some t), ¬ Reach acts n j u := fun u hu => by
          cases hu with
          | head => exact hnt
          | tail _ h => exact hLr' u h
        have hLn2 : (some t :: L.erase (some t)).Nodup := List.nodup_cons.2 ⟨hLn.not_mem_erase, hLn.erase _⟩
        have key : ∃ z : Rat, fr (W.ri ι (a, k)) ≤ z ∧ (fr ((rs (some t)).heap (a, k)) + fsum (L.erase (some t)) (fun u => fr ((rs u).heap (a, k))) +
            (z + fsum (M.erase ι) (fun ι' => fr (W.ri ι' (a, k)))) < 1 ∧ (writing x → fr ((rs (some t)).heap (a, k)) + fsum (L.erase (some t)) (fun u => fr ((rs u).heap (a, k))) +
            (z + fsum (M.erase ι) (fun ι' => fr (W.ri ι' (a, k)))) ≤ 0)) := by
          by_cases hu : W.ri ι = RA.unit
          · have hc := hs.cov j eJ x a k hj he hx hk hi _ (M.erase ι) hLn2 (hMn.erase _) hL2 hMr'
            simp only [frS, fsum_cons] at hc
            refine ⟨0, by rw [hu]; show fr CellR.none ≤ 0; simp [fr], by grind, fun hw => by have := hc.2 hw; grind⟩
          · have hc := hs.cov j eJ x a k hj he hx hk hi _ (ι :: M.erase ι) hLn2 (List.nodup_cons.2 ⟨hMn.not_mem_erase, hMn.erase _⟩) hL2 (fun ι' h => by
              cases h with
              | head => exact fun hr => hnt (rchT hu hr)
              | tail _ h => exact hMr' ι' h)
            simp only [frS, fsum_cons] at hc
            exact ⟨_, Rat.le_refl, hc⟩
        obtain ⟨z, k1, k2, k3⟩ := key
        have hsum : frS (setR rs (some t) r') W' L M a k ≤ fr ((rs (some t)).heap (a, k)) + fsum (L.erase (some t)) (fun u => fr ((rs u).heap (a, k))) +
            (z + fsum (M.erase ι) (fun ι' => fr (W.ri ι' (a, k)))) := by
          simp only [frS]; rw [sL, sM]; split <;> split <;> grind
        exact ⟨by grind, fun hw => by have := k3 hw; grind⟩
      · have h1 : some t ∉ L := fun h => hb (.inl h)
        have hc := hs.cov j eJ x a k hj he hx hk hi (L.erase (some t)) (M.erase ι) (hLn.erase _) (hMn.erase _) hLr' hMr'
        have h0 : (if ι ∈ M then fr (ri (a, k)) else 0) = 0 := by
          split
          · rename_i h
            have : ri = RA.unit := Classical.byContradiction fun h2 => hb (.inr ⟨h, h2⟩)
            rw [this]; show fr CellR.none = 0; simp [fr]
          · rfl
        simp only [frS] at hc ⊢
        rw [sL, sM, h0, if_neg h1]; exact ⟨by grind, fun hw => by have := hc.2 hw; grind⟩
    refine run fun hb hr => ?_
    rcases hb with h | ⟨h, h2⟩
    · exact hLr _ h hr
    · exact hMr ι h (.inr ⟨p, by rw [hancI]; exact hout.resolve_left h2, reachp j hr⟩)
  refine ⟨hs.none, hs.lenOk, hcomp, own_of_cov hcov hcomp, ?_, ?_, ?_, hs.disj, hs.inited, ?_, ?_, hcov, hws, hpl⟩
  · intro u ι' q hk
    by_cases hu : u = some t
    · subst hu; rw [hsetI] at hk; exact hs.know _ ι' q hk
    · rw [hset u hu] at hk; exact hs.know _ ι' q hk
  · intro ι' y' c' hreg
    exact ⟨(hs.atom ι' y' c' hreg).1, ownInv_of_cov hcov hcomp hreg (hpl ι'), (hs.atom ι' y' c' hreg).2.2⟩
  · intro ι' y' c' hreg k hk
    obtain ⟨h1, h2⟩ := hs.excl ι' y' c' hreg k hk
    obtain ⟨n1, n2⟩ := none1 (h1 (some t)) (h2 ι)
    refine ⟨fun u => ?_, fun ι2 => ?_⟩
    · by_cases hu : u = some t
      · subst hu; rw [hsetI]; exact n1
      · rw [hset u hu]; exact h1 u
    · by_cases h3 : ι2 = ι
      · subst h3; rw [hriI]; exact n2
      · rw [hriO ι2 h3]; exact h2 ι2
  · intro u a k q v hq
    by_cases hu : u = some t
    · subst hu; rw [hsetI] at hq
      obtain ⟨q0, h0 | h0⟩ := hf1 a k q v hq
      · exact hs.agree _ a k q0 v h0
      · exact hs.agreeI _ a k q0 v h0
    · rw [hset u hu] at hq; exact hs.agree u a k q v hq
  · intro ι' a k q v hq
    by_cases hι : ι' = ι
    · subst hι; rw [hriI] at hq
      obtain ⟨q0, h0 | h0⟩ := hf2 a k q v hq
      · exact hs.agree _ a k q0 v h0
      · exact hs.agreeI _ a k q0 v h0
    · rw [hriO ι' hι] at hq; exact hs.agreeI ι' a k q v hq

theorem wsOf_put {K : Nat → Meaning G} (h : WSof K acts n W) {ι : Nat} (hnew : W.reg ι = none) {ri : SHeap} {gi : G} {e : Option Nat} :
    WSof K acts n (W.put ι ri gi e) := fun ι' y c hr => by
  have hι : ι' ≠ ι := fun e => by subst e; rw [show (W.put ι' ri gi _).reg ι' = W.reg ι' from rfl, hnew] at hr; cases hr
  obtain ⟨f, h1, h2⟩ := h ι' y c hr
  exact ⟨f, h1, by simpa only [World.put, upd, hι, ite_false] using h2⟩

end
end Jeongbon.Logic.Conc
