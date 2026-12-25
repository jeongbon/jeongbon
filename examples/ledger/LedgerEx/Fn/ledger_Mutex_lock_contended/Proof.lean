import LedgerEx.Contended

/-! `lock_contended`의 뒷부분. 앞의 자리들(`swap`, `load2`, `wait`)은 메모리를 많이 써서 따로 짓는다(`Contended.lean`). -/

namespace LedgerEx.Fn.ledger_Mutex_lock_contended
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Logic.Conc Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib Jeongbon.Assemble

set_option Elab.async false

section
variable {I : Impl} {K : Nat → Meaning (GG ledger.A Unit)} {busy : Bz} {cb dq : Nat} {m : moduleinst} {Fs : List funcinst} {kp : Prop}
  {Φ : TR ledger.A Unit → state → List instr → Prop} {r : TR ledger.A Unit} {S : store} {f0 : frame} {E : Cx} {κ : Cls}

set_option maxHeartbeats 0 in
/-- 0을 본 뒤의 비교 교환 -/
theorem cas (h : W0 I K busy cb dq m Fs kp Φ r S f0 E κ) (S1 : store) (a b : Nat) (hz1 : state.wf (.«%;%» S1 (Lc m a b 0))) (hE1 : Env m Fs S1) (hV1 : Virt S S1) (hO1 : SameOut D0 y0 S S1) :
    TW ledger I K busy kp Φ (some κ) (r.owe []) (.«%;%» S1 f0) (plug E [.«FRAME_%{%}%» 0 (Lc m a b 0) cs]) := by
  obtain ⟨L, hE, hd, hf0, hR, hκ, hk⟩ := id h
  obtain ⟨hkn, πy, πs, πD, hho, htok, hdb⟩ := id hR
  have hκι : κ.ι = 0 := by rw [← hκ]; rfl
  obtain ⟨-, hmem, hsh1, hlen1, -⟩ := id hE1
  obtain ⟨ha, hb, hc⟩ := Lc_lt hz1
  unf
  tw_atom L
  case got =>
    intro _ S3 s hz3 hV hO _ _ hinv
    simp only [↓reduceIte]
    rw [pay_neg (by decide), own0 hdb]
    tw_go
    tw_end
    exact hk S3 s (hE1.virt hV (store_of_wf hz3)) (virt_trans hV1 hV) (so_tr hO1 hO) hinv
  case held =>
    intro S3 w hw0 hwl hz3 hV hO _ _
    have g := hE1.virt hV (store_of_wf hz3)
    have gV := virt_trans hV1 hV
    have gO : SameOut D0 y0 S S3 := so_tr hO1 (so0 hO)
    simp only [hw0, ↓reduceIte]
    refine ⟨hw0, id, ?_⟩
    rw [pay_nil (show (r.owe []).debt = [] from rfl)]
    refine back h [] S3 _ _ (by simp) (frame_of_wf hz3) (by simp [sdepth] <;> omega) ?_
    by_cases h2 : w = 2
    · subst h2
      tw_open
      wpe
      all_goals at_G
    · tw_open
      wpe
      all_goals at_G

set_option maxHeartbeats 0 in
/-- 처음 살피는 자리 -/
theorem load1 (h : W0 I K busy cb dq m Fs kp Φ r S f0 E κ) : At I K busy m Fs kp Φ r S f0 E κ s1 [] := by
  obtain ⟨L, hE, hd, hf0, hR, hκ, hk⟩ := id h
  obtain ⟨hkn, πy, πs, πD, hho, htok, hdb⟩ := id hR
  have hκι : κ.ι = 0 := by rw [← hκ]; rfl
  intro S1 a b c hz1 hE1 hV1 hO1
  obtain ⟨-, hmem, hsh1, hlen1, -⟩ := id hE1
  obtain ⟨ha, hb, hc⟩ := Lc_lt hz1
  unf
  tw_atom L
  case zero =>
    intro _ S2 hz2 hV hO _ _
    have hE2 := hE1.virt hV (store_of_wf hz2)
    have hV2 := virt_trans hV1 hV
    have hO2 : SameOut D0 y0 S S2 := so_tr hO1 hO
    obtain ⟨-, -, hsh2, hlen2, -⟩ := id hE2
    tw_go
    tw_land
    exact cas h S2 _ _ (by first | assumption | wpe_side) hE2 hV2 hO2
  case held =>
    intro S2 w hw0 hwl hz2 hV hO _ _
    have g := hE1.virt hV (store_of_wf hz2)
    have gV := virt_trans hV1 hV
    have gO : SameOut D0 y0 S S2 := so_tr hO1 (so0 hO)
    refine ⟨hw0, id, ?_⟩
    rw [pay_nil (show (r.owe []).debt = [] from rfl)]
    refine back h [] S2 _ _ (by simp) (frame_of_wf hz2) (by simp [sdepth] <;> omega) ?_
    by_cases h2 : w = 2
    · subst h2
      tw_open
      wpe
      all_goals at_G
    · by_cases h1 : w = 1
      · subst h1
        tw_open
        wpe
        all_goals at_G
      · tw_open
        wpe
        all_goals at_G

end

set_option maxHeartbeats 0 in
theorem thread {I : Impl} {K busy} {cb dq : Nat} {m : moduleinst} {Fs} (ι : Ix) (hm0 : ι.mem 0 = x0) (L : Lock0 K busy m)
    {kp Φ c r} {S : store} {f0 : frame} {E : Cx} (hE : CxFits E dq ledger.depth) (hd : 1 ≤ dq) (hf0 : frame.wf f0) (hz : state.wf (.«%;%» S (Lc m 0 0 0)))
    (h : lockC (Env m Fs) y0 D0 (Inv0 m) 0 cb true [] c r S fun c' r' S' vs => TW ledger I K busy kp Φ c' r' (.«%;%» S' f0) (plug E (vs.map val.to_instr))) :
    TW ledger I K busy kp Φ c r (.«%;%» S f0) (plug E [.«FRAME_%{%}%» 0 (Lc m 0 0 0) [.«LABEL_%{%}%» 0 [] (body ι)]]) := by
  obtain ⟨-, rfl, hR, hEv, hk⟩ := h
  obtain ⟨hw, hmem, hsh, hlen, hfs⟩ := id hEv
  obtain ⟨hkn, πy, πs, πD, hho, htok, hdb⟩ := id hR
  unfold body; simp only [hm0]
  tw_go
  tw_land
  refine tw_spin (G m Fs S) 0 hE hf0 (by assumption) hho (by rw [hdb]; simp) (by simp [sdepth] <;> omega) ?_ ?_
  · exact ⟨hEv, virt_refl _, fun _ _ _ _ => rfl, _, _, _, rfl, .inl ⟨rfl, hdb⟩⟩
  have h : W0 I K busy cb dq m Fs kp Φ r S f0 E _ := ⟨L, hE, hd, hf0, hR, rfl, hk⟩
  intro d S1 f1 b1 hd0 hz1 ⟨hE1, hV1, hO1, a, b, c, hf1, hh⟩
  subst hf1
  rcases hh with ⟨rfl, rfl⟩ | rfl | ⟨rfl, rfl⟩ | rfl
  · exact load1 h S1 a b c hz1 hE1 hV1 hO1
  · exact swap h hd0 S1 a b c hz1 hE1 hV1 hO1
  · exact wait h S1 a b c hz1 hE1 hV1 hO1
  · exact load2 h hd0 S1 a b c hz1 hE1 hV1 hO1

end LedgerEx.Fn.ledger_Mutex_lock_contended
