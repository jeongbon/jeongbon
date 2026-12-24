import Jeongbon.Rules.GcArr

/-! # `array.copy` (무신뢰, design.md 8.8) -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Jeongbon.Rules
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]
  {R : Foot}

/-- 형이 `zt'`인 칸을 읽어 형이 `zt`인 칸에 쓰면 같은 내용이 된다 (검증된 모듈에서는 늘 그렇다) -/
def FldOk (zt zt' : storagetype) (fb : fieldval) : Prop :=
  ∃ v, «$unpackfield_» zt' («$sx» zt') fb = some v ∧ «$packfield_» zt v = some fb
def FldsOk (zt zt' : storagetype) (fs : List fieldval) : Prop := ∀ f ∈ fs, FldOk zt zt' f

theorem andDec {a b : Prop} {i1 : Decidable a} {i2 : Decidable b} (h : (decide a && decide b) = true) : a ∧ b := by
  rw [Bool.and_eq_true] at h; exact ⟨ofDec h.1, ofDec h.2⟩
theorem decAnd {a b : Prop} {i1 : Decidable a} {i2 : Decidable b} (h : a) (h' : b) : (decide a && decide b) = true := by
  rw [Bool.and_eq_true]; exact ⟨decide_eq_true h, decide_eq_true h'⟩
theorem mkDec {a : Prop} {i1 : Decidable a} (h : a) : decide a = true := decide_eq_true h

abbrev acI (p i q j n : Nat) : List instr :=
  [.«REF.ARRAY_ADDR» p, .CONST .I32 (uN.«%» i), .«REF.ARRAY_ADDR» q, .CONST .I32 (uN.«%» j), .CONST .I32 (uN.«%» n)]
abbrev acl (x y : idx) (p i q j n : Nat) : List instr :=
  [.«REF.ARRAY_ADDR» p, .CONST .I32 (uN.«%» i), .«REF.ARRAY_ADDR» q, .CONST .I32 (uN.«%» j), .CONST .I32 (uN.«%» n), .«ARRAY.COPY» x y]
abbrev acM (x y : idx) (s : Option sx) (p i q j : Nat) : List instr :=
  [.«REF.ARRAY_ADDR» p, .CONST .I32 (uN.«%» i), .«REF.ARRAY_ADDR» q, .CONST .I32 (uN.«%» j), .«ARRAY.GET» s y, .«ARRAY.SET» x]

set_option hygiene false in
macro "ac_split" : tactic => `(tactic| (
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := e2
  injection g1 with g1; injection g2 with _ g2; injection g3 with g3; injection g4 with _ g4; injection g5 with _ g5; injection g5 with g5
  subst g1 g2 g3 g4 g5))

theorem not_ac224 {S : store} {F : frame} {x y : idx} {p i q j n : Nat} (h1 : i + n ≤ (afields S p).length) (h2 : j + n ≤ (afields S q).length) :
    ¬ «Step_read.else224» (.«%;%» (.«%;%» S F) (acl x y p i q j n)) := by
  elseA (acl x y p i q j n)
  all_goals ac_split
  · exact arr_bad h1 ‹_›
  · exact arr_bad h2 ‹_›
theorem not_ac225 {S : store} {F : frame} {x y : idx} {p i q j n : Nat} (h1 : i + n ≤ (afields S p).length) (h2 : j + n ≤ (afields S q).length)
    (hn : n ≠ 0) : ¬ «Step_read.else225» (.«%;%» (.«%;%» S F) (acl x y p i q j n)) := by
  elseA (acl x y p i q j n)
  all_goals ac_split
  · exact arr_bad h1 ‹_›
  · exact arr_bad h2 ‹_›
  · exact hn (ofDec ‹decide (_ = 0) = true›)
theorem not_ac226 {S : store} {F : frame} {x y : idx} {p i q j n : Nat} (h1 : i + n ≤ (afields S p).length) (h2 : j + n ≤ (afields S q).length)
    (hn : n ≠ 0) (hlt : j < i) : ¬ «Step_read.else226» (.«%;%» (.«%;%» S F) (acl x y p i q j n)) := by
  elseA (acl x y p i q j n)
  all_goals ac_split
  · exact arr_bad h1 ‹_›
  · exact arr_bad h2 ‹_›
  · exact hn (ofDec ‹decide (_ = 0) = true›)
  · obtain ⟨this, -⟩ := andDec (by assumption)
    simp only at this; omega

theorem acI_ops {p i q j n : Nat} (hi : i < 2 ^ 32) (hj : j < 2 ^ 32) (hn : n < 2 ^ 32) :
    AllVal (acI p i q j n) ∧ WfL (acI p i q j n) := by
  refine ⟨by simp [AllVal, isValI], ?_⟩
  simp only [WfL, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨.«REF.ARRAY_ADDR», ciwf hi, .«REF.ARRAY_ADDR», ciwf hj, ciwf hn⟩
theorem acl_wf {x y : idx} {p i q j n : Nat} (hx : idx.wf x) (hy : idx.wf y) (hi : i < 2 ^ 32) (hj : j < 2 ^ 32) (hn : n < 2 ^ 32) :
    WfL (acl x y p i q j n) := by
  simp only [WfL, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨.«REF.ARRAY_ADDR», ciwf hi, .«REF.ARRAY_ADDR», ciwf hj, ciwf hn, .«ARRAY.COPY» hx hy⟩
theorem acM_wf {x y : idx} {zt : storagetype} {p i q j : Nat} (hx : idx.wf x) (hy : idx.wf y) (hi : i < 2 ^ 32) (hj : j < 2 ^ 32) :
    WfL (acM x y («$sx» zt) p i q j) := by
  simp only [WfL, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨.«REF.ARRAY_ADDR», ciwf hi, .«REF.ARRAY_ADDR», ciwf hj, .«ARRAY.GET» hy, .«ARRAY.SET» hx⟩

theorem step_acopy {S : store} {F : frame} {x y : idx} {p i q j n : Nat} {mt' : Option «mut»} {zt' : storagetype}
    (ht' : ArrTy F.MODULE y mt' zt') (hz : state.wf (.«%;%» S F)) (hx : idx.wf x) (hy : idx.wf y)
    (hi : i + n < 2 ^ 32) (hj : j + n < 2 ^ 32) (h1 : i + n ≤ (afields S p).length) (h2 : j + n ≤ (afields S q).length) :
    ∃ r, Step (.«%;%» (.«%;%» S F) (acl x y p i q j n)) (.«%;%» (.«%;%» S F) r) ∧ WfL r := by
  obtain ⟨hzt, dt, hdt, hex⟩ := ht'
  have e0 := type_mk (S := S) hdt
  have hw := acl_wf (p := p) (q := q) hx hy (show i < 2 ^ 32 by omega) (show j < 2 ^ 32 by omega) (show n < 2 ^ 32 by omega)
  have hok : (@uN.«%».ok? 32 n).isSome = true := by rw [uok32 (by omega)]; rfl
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨[], «Base.ARRAY.COPY.sound» (.«r_array.copy-zero» hok hz (u32wf _ (by omega)) (u32wf _ (by omega)) hx hy (not_ac224 h1 h2)
      (decide_eq_true rfl) hz hw (by simp)), by simp [WfL]⟩
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rcases Nat.lt_or_ge j i with hlt | hle
    · have hr : WfL (acM x y («$sx» zt') p (i + k) q (j + k) ++ acl x y p i q j k) :=
        wfL_append.mpr ⟨acM_wf hx hy (by omega) (by omega), acl_wf hx hy (by omega) (by omega) (by omega)⟩
      refine ⟨_, «Base.ARRAY.COPY.sound» (.«r_array.copy-gt» («sx?» := «$sx» zt') («mut?» := mt') (zt_2 := zt') ?_ hok hz (u32wf _ (by omega)) (u32wf _ (by omega)) hx hy hzt
        (not_ac226 h1 h2 (by omega) hlt) (by rw [e0]; rfl) (fun d hd => by rw [e0] at hd; cases hd; exact hex) (mkDec rfl) hz hw hr), hr⟩
      simp only [bind, Option.bind, ← Nat.add_assoc, itn1,
        uok32 (show i + k < 2 ^ 32 by omega), uok32 (show j + k < 2 ^ 32 by omega), uok32 (show k < 2 ^ 32 by omega)]
      rfl
    · have hr : WfL (acM x y («$sx» zt') p i q j ++ acl x y p (i + 1) q (j + 1) k) :=
        wfL_append.mpr ⟨acM_wf hx hy (by omega) (by omega), acl_wf hx hy (by omega) (by omega) (by omega)⟩
      refine ⟨_, «Base.ARRAY.COPY.sound» (.«r_array.copy-le» («sx?» := «$sx» zt') («mut?» := mt') (zt_2 := zt') ?_ hok hz (u32wf _ (by omega)) (u32wf _ (by omega)) hx hy hzt
        (not_ac225 h1 h2 (by omega)) (by rw [e0]; rfl) (fun d hd => by rw [e0] at hd; cases hd; exact hex)
        (decAnd hle rfl) hz hw hr), hr⟩
      simp only [bind, Option.bind, itn1, uok32 (show i + 1 < 2 ^ 32 by omega),
        uok32 (show j + 1 < 2 ^ 32 by omega), uok32 (show k < 2 ^ 32 by omega)]
      rfl

theorem acopy_inv {S : store} {F : frame} {z' : state} {x y : idx} {V2 l'' : List instr} {p i q j n : Nat} {mt' : Option «mut»} {zt' : storagetype}
    (ht' : ArrTy F.MODULE y mt' zt') (hi : i + n < 2 ^ 32) (hj : j + n < 2 ^ 32)
    (h1 : i + n ≤ (afields S p).length) (h2 : j + n ≤ (afields S q).length)
    (hb : BaseOf (.«ARRAY.COPY» x y) (.«%;%» (.«%;%» S F) (V2 ++ [.«ARRAY.COPY» x y])) (.«%;%» z' l'')) :
    V2.length = 5 ∧ sdepth l'' = 0 ∧ (V2 = acI p i q j n → z' = .«%;%» S F ∧
      ((n = 0 ∧ l'' = []) ∨ (∃ k, n = k + 1 ∧ i ≤ j ∧ l'' = acM x y («$sx» zt') p i q j ++ acl x y p (i + 1) q (j + 1) k) ∨
       (∃ k, n = k + 1 ∧ j < i ∧ l'' = acM x y («$sx» zt') p (i + k) q (j + k) ++ acl x y p i q j k))) := by
  obtain ⟨hzt, dt, hdt, hex⟩ := ht'
  have e0 := type_mk (S := S) hdt
  have hd := base_sdepth (i := .«ARRAY.COPY» x y) rfl hb
  change «Base.ARRAY.COPY» _ _ at hb
  generalize hc : config.«%;%» (.«%;%» S F) (V2 ++ [instr.«ARRAY.COPY» x y]) = cf at hb
  generalize hc' : config.«%;%» z' l'' = cf' at hb
  cases hb
  all_goals (injection hc with e1 e2; subst e1
             obtain ⟨rfl, hl⟩ := snoc_inv (show V2 ++ _ = [_, _, _, _, _] ++ [_] from e2); injection hl with hl hl2; subst hl hl2
             refine ⟨rfl, by simpa [sdepth] using hd, fun he => ?_⟩
             simp only [acI, List.cons.injEq, and_true, reduceCtorEq, false_and, and_false] at he)
  all_goals first
    | (obtain ⟨-, -, g3, -⟩ := he; rename_i r _ _ _ _ _; cases r <;> cases g3; done)
    | (obtain ⟨-, -, g3, -⟩ := he; cases ‹ref› <;> cases g3; done)
    | skip
  all_goals (obtain ⟨g1, g2, g3, g4, g5⟩ := he
             injection g1 with g1; injection g2 with _ g2; injection g3 with g3; injection g4 with _ g4; injection g5 with _ g5; injection g5 with g5
             subst g1 g2 g3 g4; obtain rfl := g5.symm
             injection hc' with e3 e4; subst e3 e4)
  · exact (arr_bad h1 ‹_›).elim
  · exact (arr_bad h2 ‹_›).elim
  · exact ⟨rfl, .inl ⟨ofDec ‹decide (_ = 0) = true›, rfl⟩⟩
  · refine ⟨rfl, .inr (.inl ?_)⟩
    have hn : n ≠ 0 := by
      intro h0
      refine absurd ?_ ‹¬ «Step_read.else225» _›
      exact .«array.copy-zero» ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› (not_ac224 h1 h2) (decide_eq_true h0)
    obtain ⟨k, rfl⟩ : ∃ k : Nat, n = k + 1 := ⟨n - 1, (Nat.succ_pred_eq_of_ne_zero hn).symm⟩
    obtain rfl := arr_inv (‹∀ v9, _ = some v9 → Expand v9 _› _ e0) hex
    obtain ⟨h3, h4⟩ := andDec (by assumption)
    refine ⟨k, rfl, h3, ?_⟩
    have heq : (_ : Option (List instr)) = some l'' := ‹_›
    have hd' : i + (k + 1) < 2 ^ 32 := hi
    have hs' : j + (k + 1) < 2 ^ 32 := hj
    simp only [bind, Option.bind, itn1, uok32 (show i + 1 < 2 ^ 32 by omega), uok32 (show j + 1 < 2 ^ 32 by omega),
      uok32 (show k < 2 ^ 32 by omega)] at heq
    rw [h4] at heq
    exact (Option.some.inj heq).symm
  · refine ⟨rfl, .inr (.inr ?_)⟩
    obtain rfl := arr_inv (‹∀ v9, _ = some v9 → Expand v9 _› _ e0) hex
    have h4 : _ = «$sx» _ := ofDec (by assumption)
    have hn : n ≠ 0 := by
      intro h0
      refine absurd ?_ ‹¬ «Step_read.else226» _›
      exact .«array.copy-zero» ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› (not_ac224 h1 h2) (decide_eq_true h0)
    have hlt : j < i := Nat.lt_of_not_le fun hle => by
      refine absurd ?_ ‹¬ «Step_read.else226» _›
      exact .«array.copy-le» ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› (not_ac225 h1 h2 hn) ‹_› ‹_› (decAnd hle h4)
    obtain ⟨k, rfl⟩ : ∃ k : Nat, n = k + 1 := ⟨n - 1, (Nat.succ_pred_eq_of_ne_zero hn).symm⟩
    refine ⟨k, rfl, hlt, ?_⟩
    have heq : (_ : Option (List instr)) = some l'' := ‹_›
    have hd' : i + (k + 1) < 2 ^ 32 := hi
    have hs' : j + (k + 1) < 2 ^ 32 := hj
    simp only [bind, Option.bind, ← Nat.add_assoc, itn1,
      uok32 (show i + k < 2 ^ 32 by omega), uok32 (show j + k < 2 ^ 32 by omega), uok32 (show k < 2 ^ 32 by omega)] at heq
    rw [h4] at heq
    exact (Option.some.inj heq).symm

theorem fldsOk_mono {zt zt' : storagetype} {l l' : List fieldval} (h : FldsOk zt zt' l) (hs : ∀ f ∈ l', f ∈ l) : FldsOk zt zt' l' :=
  fun f hf => h f (hs f hf)

theorem wp_array_copy_run {Φ : state → List instr → Prop} {F : frame} {x y : idx} {p q : Nat} {mt mt' : Option «mut»} {zt zt' : storagetype}
    (hR : ∀ s s', R.keep s s') (ht : ArrTy F.MODULE x mt zt) (ht' : ArrTy F.MODULE y mt' zt') (hx : idx.wf x) (hy : idx.wf y) :
    ∀ (n : Nat) {S : store} {vals : List val} {rest : List instr} {i j : Nat},
      state.wf (.«%;%» S F) → (∀ v ∈ vals, val.wf v) → WfL rest → i + n < 2 ^ 32 → j + n < 2 ^ 32 →
      i + n ≤ (afields S p).length → j + n ≤ (afields S q).length → FldsOk zt zt' (((afields S q).drop j).take n) →
      WPK R Φ (.«%;%» (arrPut S p i (((afields S q).drop j).take n)) F) (vals.map val.to_instr ++ rest) →
      WPK R Φ (.«%;%» S F) (vals.map val.to_instr ++ acl x y p i q j n ++ rest) := by
  intro n
  induction n with
  | zero =>
    intro S vals rest i j hz hvals hrest hi hj h1 h2 hf hk
    rw [List.take_zero, arrPut_nil (by omega)] at hk
    obtain ⟨o1, o2⟩ := acI_ops (p := p) (q := q) (i := i) (j := j) (n := 0) (by omega) (by omega) (by omega)
    refine wp_ops_v (ops := acI p i q j 0) hz hvals o1 o2 hrest rfl (by simp) (by simp)
      (.«ARRAY.COPY» hx hy) (step_acopy ht' hz hx hy hi hj h1 h2) ?_ (by intro V; fp_none)
    intro V2 z' l'' hb
    obtain ⟨h3, h5, h4⟩ := acopy_inv ht' hi hj h1 h2 hb
    refine ⟨h3, h5, fun he => ?_⟩
    obtain ⟨rfl, ⟨-, rfl⟩ | ⟨k', h, -⟩ | ⟨k', h, -⟩⟩ := h4 he
    · exact ⟨rfl, by simpa using hk⟩
    · omega
    · omega
  | succ k ih =>
    intro S vals rest i j hz hvals hrest hi hj h1 h2 hf hk
    obtain ⟨o1, o2⟩ := acI_ops (p := p) (q := q) (i := i) (j := j) (n := k + 1) (by omega) (by omega) (by omega)
    refine wp_ops_v (ops := acI p i q j (k + 1)) hz hvals o1 o2 hrest rfl (by simp) (by simp)
      (.«ARRAY.COPY» hx hy) (step_acopy ht' hz hx hy hi hj h1 h2) ?_ (by intro V; fp_none)
    intro V2 z' l'' hb
    obtain ⟨h3, h5, h4⟩ := acopy_inv ht' hi hj h1 h2 hb
    refine ⟨h3, h5, fun he => ?_⟩
    obtain ⟨rfl, h⟩ := h4 he
    refine ⟨rfl, ?_⟩
    rcases h with ⟨h, -⟩ | ⟨k', h, hle, rfl⟩ | ⟨k', h, hlt, rfl⟩
    · omega
    · obtain rfl : k' = k := by omega
      have hbt := List.getElem?_eq_getElem (l := afields S q) (i := j) (by omega)
      have hts := take_drop_succ' (k := k') hbt
      obtain ⟨v, hu, hp⟩ := hf (afields S q)[j] (by rw [hts]; simp)
      refine arr_move (tl := acl x y p (i + 1) q (j + 1) k') hR ht ht' hbt hu hp (by omega) (by omega) (by omega) hz hvals
        (wfL_append.mpr ⟨acl_wf hx hy (by omega) (by omega) (by omega), hrest⟩) hx hy fun hz1 => ?_
      have hw : ((afields (arrPut S p i [(afields S q)[j]]) q).drop (j + 1)).take k' = ((afields S q).drop (j + 1)).take k' := by
        rcases af_alias S p q i [(afields S q)[j]] with h | h
        · rw [h]
        · by_cases hpl : i < (afields S q).length
          · exact win_keep (.inr h) hpl (.inl (by omega))
          · rw [h]; unfold rsplice; rw [ite_eq_right (by simp; omega)]
      have h5 := ih (vals := vals) (rest := rest) (i := i + 1) (j := j + 1) hz1 hvals hrest (by omega) (by omega)
        (by rw [af_len]; omega) (by rw [af_len]; omega)
        (by rw [hw]; exact fldsOk_mono hf fun f hf' => by rw [hts]; exact List.mem_cons_of_mem _ hf')
        (by rw [hw, arrPut_cons (by simp; omega), ← hts]; exact hk)
      simpa using h5
    · obtain rfl : k' = k := by omega
      have hbt := List.getElem?_eq_getElem (l := afields S q) (i := j + k') (by omega)
      have hts := take_drop_last (k := k') hbt
      obtain ⟨v, hu, hp⟩ := hf (afields S q)[j + k'] (by rw [hts]; simp)
      refine arr_move (tl := acl x y p i q j k') hR ht ht' hbt hu hp (by omega) (by omega) (by omega) hz hvals
        (wfL_append.mpr ⟨acl_wf hx hy (by omega) (by omega) (by omega), hrest⟩) hx hy fun hz1 => ?_
      have hw : ((afields (arrPut S p (i + k') [(afields S q)[j + k']]) q).drop j).take k' = ((afields S q).drop j).take k' := by
        rcases af_alias S p q (i + k') [(afields S q)[j + k']] with h | h
        · rw [h]
        · by_cases hpl : i + k' < (afields S q).length
          · exact win_keep (.inr h) hpl (.inr (by omega))
          · rw [h]; unfold rsplice; rw [ite_eq_right (by simp; omega)]
      have hlen : (((afields S q).drop j).take k').length = k' := by simp; omega
      have hc : arrPut (arrPut S p (i + k') [(afields S q)[j + k']]) p i (((afields S q).drop j).take k') =
          arrPut S p i (((afields S q).drop j).take (k' + 1)) := by
        apply arrPut_eq
        rw [hts]
        have := rsplice_snoc (l := afields S p) (bs := ((afields S q).drop j).take k') (d := i) (b := (afields S q)[j + k']) (by rw [hlen]; omega)
        rwa [hlen] at this
      have h5 := ih (vals := vals) (rest := rest) (i := i) (j := j) hz1 hvals hrest (by omega) (by omega)
        (by rw [af_len]; omega) (by rw [af_len]; omega)
        (by rw [hw]; exact fldsOk_mono hf fun f hf' => by rw [hts]; exact List.mem_append_left _ hf')
        (by rw [hw, hc]; exact hk)
      simpa using h5

theorem wp_array_copy_e {Φ : state → List instr → Prop} {S : store} {F : frame} {V rest : List instr} {x y : idx} {p i q j n : Nat}
    {ai bi : arrayinst} {mt mt' : Option «mut»} {zt zt' : storagetype}
    (ht : ArrTy F.MODULE x mt zt) (ht' : ArrTy F.MODULE y mt' zt') (hops : V.drop (V.length - 5) = acI p i q j n)
    (ha : S.ARRAYS[p]? = some ai) (hb : S.ARRAYS[q]? = some bi) (h1 : i + n ≤ ai.FIELDS.length) (h2 : j + n ≤ bi.FIELDS.length)
    (h3 : i + n < 2 ^ 32) (h4 : j + n < 2 ^ 32) (hf : FldsOk zt zt' bi.FIELDS) (hR : ∀ s s', R.keep s s')
    (hz : state.wf (.«%;%» S F)) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest) (hx : idx.wf x) (hy : idx.wf y)
    (hk : (S.ARRAYS.set p ⟨ai.TYPE, rsplice ai.FIELDS i ((bi.FIELDS.drop j).take n)⟩)[p]? = some ⟨ai.TYPE, rsplice ai.FIELDS i ((bi.FIELDS.drop j).take n)⟩ →
      state.wf (.«%;%» (sheap S S.STRUCTS (S.ARRAYS.set p ⟨ai.TYPE, rsplice ai.FIELDS i ((bi.FIELDS.drop j).take n)⟩) S.EXNS) F) →
      WPK R Φ (.«%;%» (sheap S S.STRUCTS (S.ARRAYS.set p ⟨ai.TYPE, rsplice ai.FIELDS i ((bi.FIELDS.drop j).take n)⟩) S.EXNS) F) (V.take (V.length - 5) ++ rest)) :
    WPK R Φ (.«%;%» S F) (V ++ [.«ARRAY.COPY» x y] ++ rest) := by
  have e := take_drop_eq hops
  obtain ⟨vals, e2, hvals⟩ := vals_of_allVal (fun v hv => hVa v (List.mem_of_mem_take hv)) (wfL_take hV (V.length - 5))
  rw [e2] at e hk; rw [e]
  have hz1 := arrPut_wf (p := p) (d := i) (bs := (bi.FIELDS.drop j).take n) hz
    (fun f hf => (arr_wf_of hz hb).2 f (List.mem_of_mem_drop (List.mem_of_mem_take hf)))
  rw [arrPut_get ha] at hz1
  have := wp_array_copy_run (R := R) (Φ := Φ) (p := p) (q := q) hR ht ht' hx hy n (S := S) (rest := rest) (i := i) (j := j) hz hvals hrest h3 h4
    (by rw [af_get ha]; exact h1) (by rw [af_get hb]; exact h2)
    (by rw [af_get hb]; exact fldsOk_mono hf fun f hf' => List.mem_of_mem_drop (List.mem_of_mem_take hf'))
    (by rw [af_get hb, arrPut_get ha]; exact hk (get_set_same ha) hz1)
  simpa using this

end
end Jeongbon.Rules
