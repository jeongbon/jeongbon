import Jeongbon.Rules.GcLit

/-!
# 배열을 한꺼번에 다루는 명령 (무신뢰, design.md 8.8)

`array.fill`, `array.copy`, `array.init_data`, `array.init_elem`은 명세에서 한 칸씩 쓰며 되풀이한다.
칸 수에 대한 귀납으로 한 번의 덮어쓰기(`arrPut`)로 모은다. `array.new_data`, `array.new_elem`은 값을 쌓고
`array.new_fixed`로 간다.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Jeongbon.Rules
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab

/-- 배열 `p`의 `d`번째 칸부터 `bs`로 덮어쓴다 -/
def arrPut (S : store) (p d : Nat) (bs : List fieldval) : store :=
  match S.ARRAYS[p]? with
  | some ai => sheap S S.STRUCTS (S.ARRAYS.set p ⟨ai.TYPE, rsplice ai.FIELDS d bs⟩) S.EXNS
  | none => S

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]
  {R : Foot}

theorem af_get {S : store} {p : Nat} {ai : arrayinst} (h : S.ARRAYS[p]? = some ai) : afields S p = ai.FIELDS := by
  unfold afields; rw [h]
theorem arrPut_get {S : store} {p d : Nat} {bs : List fieldval} {ai : arrayinst} (h : S.ARRAYS[p]? = some ai) :
    arrPut S p d bs = sheap S S.STRUCTS (S.ARRAYS.set p ⟨ai.TYPE, rsplice ai.FIELDS d bs⟩) S.EXNS := by
  unfold arrPut; rw [h]
theorem af_pos {S : store} {p : Nat} (h : 0 < (afields S p).length) : ∃ ai, S.ARRAYS[p]? = some ai := by
  unfold afields at h
  cases ha : S.ARRAYS[p]? with
  | none => rw [ha] at h; simp at h
  | some ai => exact ⟨ai, rfl⟩

theorem af_put {S : store} {p d : Nat} {bs : List fieldval} (h : ∃ ai, S.ARRAYS[p]? = some ai) :
    afields (arrPut S p d bs) p = rsplice (afields S p) d bs := by
  obtain ⟨ai, ha⟩ := h
  rw [arrPut_get ha, af_get ha]
  exact af_get (ai := ⟨ai.TYPE, rsplice ai.FIELDS d bs⟩) (get_set_same ha)
theorem af_alias (S : store) (p q d : Nat) (bs : List fieldval) :
    afields (arrPut S p d bs) q = afields S q ∨ afields (arrPut S p d bs) q = rsplice (afields S q) d bs := by
  cases ha : S.ARRAYS[p]? with
  | none => left; unfold arrPut; rw [ha]
  | some ai =>
    by_cases hpq : p = q
    · subst hpq; exact .inr (af_put ⟨ai, ha⟩)
    · left; rw [arrPut_get ha]
      unfold afields
      rw [show (sheap S S.STRUCTS (S.ARRAYS.set p ⟨ai.TYPE, rsplice ai.FIELDS d bs⟩) S.EXNS).ARRAYS[q]? = S.ARRAYS[q]? from List.getElem?_set_ne hpq]
theorem af_len (S : store) (p q d : Nat) (bs : List fieldval) : (afields (arrPut S p d bs) q).length = (afields S q).length := by
  rcases af_alias S p q d bs with h | h <;> rw [h]; rw [rsplice_length]

theorem arrPut_nil {S : store} {p d : Nat} (h : d ≤ (afields S p).length) : arrPut S p d [] = S := by
  cases ha : S.ARRAYS[p]? with
  | none => unfold arrPut; rw [ha]
  | some ai =>
    rw [af_get ha] at h
    rw [arrPut_get ha, rsplice_nil h]
    obtain ⟨hl, e⟩ := List.getElem?_eq_some_iff.mp ha
    have : S.ARRAYS.set p ⟨ai.TYPE, ai.FIELDS⟩ = S.ARRAYS := by rw [← e]; exact List.set_getElem_self hl
    rw [this]; rfl

theorem arrPut_eq {S : store} {p a b c : Nat} {as bs cs : List fieldval}
    (h : rsplice (rsplice (afields S p) a as) b bs = rsplice (afields S p) c cs) :
    arrPut (arrPut S p a as) p b bs = arrPut S p c cs := by
  cases ha : S.ARRAYS[p]? with
  | none =>
    have : ∀ d xs, arrPut S p d xs = S := fun d xs => by unfold arrPut; rw [ha]
    rw [this, this, this]
  | some ai =>
    rw [af_get ha] at h
    rw [arrPut_get ha, arrPut_get ha, arrPut_get (ai := ⟨ai.TYPE, rsplice ai.FIELDS a as⟩) (get_set_same ha)]
    simp only [sheap_ARRAYS, sheap_STRUCTS, sheap_EXNS, sheap_sheap, List.set_set, h]
theorem arrPut_cons {S : store} {p d : Nat} {b : fieldval} {bs : List fieldval} (h : d + 1 + bs.length ≤ (afields S p).length) :
    arrPut (arrPut S p d [b]) p (d + 1) bs = arrPut S p d (b :: bs) := arrPut_eq (rsplice_cons h)

theorem rsplice_mem {α : Type} {l bs : List α} {d : Nat} {a : α} (h : a ∈ rsplice l d bs) : a ∈ l ∨ a ∈ bs := by
  unfold rsplice at h; split at h
  · simp only [List.mem_append] at h
    rcases h with (h | h) | h
    · exact .inl (List.mem_of_mem_take h)
    · exact .inr h
    · exact .inl (List.mem_of_mem_drop h)
  · exact .inl h

theorem arrPut_wf {S : store} {F : frame} {p d : Nat} {bs : List fieldval} (hz : state.wf (.«%;%» S F)) (hb : ∀ f ∈ bs, fieldval.wf f) :
    state.wf (.«%;%» (arrPut S p d bs) F) := by
  cases ha : S.ARRAYS[p]? with
  | none => have : arrPut S p d bs = S := by unfold arrPut; rw [ha]
            rw [this]; exact hz
  | some ai =>
    rw [arrPut_get ha]
    obtain ⟨h1, h2⟩ := arr_wf_of hz ha
    refine arr_set_wf hz (.mk h1 fun f hf => ?_)
    rcases rsplice_mem hf with h | h
    · exact h2 f h
    · exact hb f h

theorem afields_wf {S : store} {F : frame} {p : Nat} (hz : state.wf (.«%;%» S F)) : ∀ f ∈ afields S p, fieldval.wf f := by
  cases ha : S.ARRAYS[p]? with
  | none => unfold afields; rw [ha]; simp
  | some ai => rw [af_get ha]; exact (arr_wf_of hz ha).2

theorem av3 {a b c : instr} (h1 : isValI a = true) (h2 : isValI b = true) (h3 : isValI c = true) : AllVal [a, b, c] := by
  simp only [AllVal, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; exact ⟨h1, h2, h3⟩
theorem av4 {a b c d : instr} (h1 : isValI a = true) (h2 : isValI b = true) (h3 : isValI c = true) (h4 : isValI d = true) : AllVal [a, b, c, d] := by
  simp only [AllVal, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; exact ⟨h1, h2, h3, h4⟩

/-! ## 뼈대: 값들 위의 명령 하나, 칸 하나 쓰기, 칸 하나 옮기기 -/

theorem wp_ops_v {Φ : state → List instr → Prop} {z : state} {vals : List val} {rest ops : List instr} {i : instr}
    (hz : state.wf z) (hvals : ∀ v ∈ vals, val.wf v) (hoa : AllVal ops) (how : WfL ops) (hrest : WfL rest)
    (hi : isValI i = false) (hT : i ≠ .TRAP) (hR : i ≠ .THROW_REF) (hwi : instr.wf i)
    (hstep : ∃ r, Step (.«%;%» z (ops ++ [i])) (.«%;%» z r) ∧ WfL r)
    (hinv : ∀ V2 z' l'', BaseOf i (.«%;%» z (V2 ++ [i])) (.«%;%» z' l'') → V2.length = ops.length ∧ sdepth l'' = 0 ∧
      (V2 = ops → z' = z ∧ WPK R Φ z (vals.map val.to_instr ++ l'' ++ rest)))
    (hf : ∀ V, ∀ x ∈ fpI («$fof» z) V i, R.acc x) :
    WPK R Φ z (vals.map val.to_instr ++ (ops ++ [i]) ++ rest) := by
  have e : (vals.map val.to_instr ++ ops).length - ops.length = (vals.map val.to_instr).length := by simp
  have := wp_ops_d (R := R) (Φ := Φ) (V := vals.map val.to_instr ++ ops) (rest := rest) (ops := ops) (i := i) (k := ops.length)
    (by rw [e, List.drop_left]) rfl hz (allVal_append.mpr ⟨allVal_map _, hoa⟩) (wfL_append.mpr ⟨wfL_vals hvals, how⟩) hrest hi hT hR hwi
    (by obtain ⟨r, h1, h2⟩ := hstep; exact ⟨z, r, h1, hz, h2⟩)
    (by
      intro V2 z' l'' hb
      obtain ⟨h1, h2, h3⟩ := hinv V2 z' l'' hb
      refine ⟨h1, h2, fun he => ?_⟩
      obtain ⟨rfl, h4⟩ := h3 he
      refine ⟨keep_refl _, ?_⟩
      rw [e, List.take_left]; exact h4) (hf _)
  simpa using this

theorem arr_one {Φ : state → List instr → Prop} {S : store} {F : frame} {vals : List val} {rest tl : List instr} {x : idx} {p i : Nat}
    {mt : Option «mut»} {zt : storagetype} {v : val} {fv : fieldval} (hR : ∀ s s', R.keep s s')
    (ht : ArrTy F.MODULE x mt zt) (hv : val.wf v) (hp : «$packfield_» zt v = some fv) (hil : i < (afields S p).length) (hi : i < 2 ^ 32)
    (hz : state.wf (.«%;%» S F)) (hvals : ∀ v ∈ vals, val.wf v) (htl : WfL (tl ++ rest)) (hx : idx.wf x)
    (h : state.wf (.«%;%» (arrPut S p i [fv]) F) → WPK R Φ (.«%;%» (arrPut S p i [fv]) F) (vals.map val.to_instr ++ (tl ++ rest))) :
    WPK R Φ (.«%;%» S F) (vals.map val.to_instr ++ ([.«REF.ARRAY_ADDR» p, .CONST .I32 (uN.«%» i), v.to_instr, .«ARRAY.SET» x] ++ tl) ++ rest) := by
  obtain ⟨ai, ha⟩ := af_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) hil)
  rw [af_get ha] at hil
  have hz1 := arrPut_wf (p := p) (d := i) (bs := [fv]) hz (by simpa using pack_wf hv hp)
  have e1 : arrPut S p i [fv] = sheap S S.STRUCTS (S.ARRAYS.set p ⟨ai.TYPE, ai.FIELDS.set i fv⟩) S.EXNS := by
    rw [arrPut_get ha, rsplice_single hil]
  have h' := h hz1
  rw [e1] at h'
  have e : (vals.map val.to_instr ++ [instr.«REF.ARRAY_ADDR» p, .CONST .I32 (uN.«%» i), v.to_instr]).length - 3 = (vals.map val.to_instr).length := by simp
  have := wp_array_set_e (R := R) (Φ := Φ) (S := S) (F := F) (V := vals.map val.to_instr ++ [.«REF.ARRAY_ADDR» p, .CONST .I32 (uN.«%» i), v.to_instr])
    (rest := tl ++ rest) ht (by rw [e, List.drop_left]) ha hil hp hR hz
    (allVal_append.mpr ⟨allVal_map _, av3 rfl rfl (isValI_to_instr v)⟩)
    (wfL_append.mpr ⟨wfL_vals hvals, by
      simp only [WfL, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨.«REF.ARRAY_ADDR», ciwf hi, wfL_vals (vals := [v]) (by simpa using hv) _ (by simp)⟩⟩) htl hx
    (fun _ _ => by rw [e, List.take_left]; exact h')
  simpa using this

theorem arr_move {Φ : state → List instr → Prop} {S : store} {F : frame} {vals : List val} {rest tl : List instr} {x y : idx} {p q i e : Nat}
    {mt mt' : Option «mut»} {zt zt' : storagetype} {v : val} {fb fv : fieldval} (hR : ∀ s s', R.keep s s')
    (ht : ArrTy F.MODULE x mt zt) (ht' : ArrTy F.MODULE y mt' zt') (hb : (afields S q)[e]? = some fb)
    (hu : «$unpackfield_» zt' («$sx» zt') fb = some v) (hp : «$packfield_» zt v = some fv)
    (hil : i < (afields S p).length) (hi : i < 2 ^ 32) (he : e < 2 ^ 32)
    (hz : state.wf (.«%;%» S F)) (hvals : ∀ v ∈ vals, val.wf v) (htl : WfL (tl ++ rest)) (hx : idx.wf x) (hy : idx.wf y)
    (h : state.wf (.«%;%» (arrPut S p i [fv]) F) → WPK R Φ (.«%;%» (arrPut S p i [fv]) F) (vals.map val.to_instr ++ (tl ++ rest))) :
    WPK R Φ (.«%;%» S F) (vals.map val.to_instr ++ ([.«REF.ARRAY_ADDR» p, .CONST .I32 (uN.«%» i), .«REF.ARRAY_ADDR» q, .CONST .I32 (uN.«%» e),
      .«ARRAY.GET» («$sx» zt') y, .«ARRAY.SET» x] ++ tl) ++ rest) := by
  obtain ⟨bi, hbi⟩ := af_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) (List.getElem?_eq_some_iff.mp hb).1)
  rw [af_get hbi] at hb
  let V1 : List instr := vals.map val.to_instr ++ [.«REF.ARRAY_ADDR» p, .CONST .I32 (uN.«%» i)]
  have e1 : (V1 ++ [instr.«REF.ARRAY_ADDR» q, .CONST .I32 (uN.«%» e)]).length - 2 = V1.length := by simp
  have := wp_array_get_e (R := R) (Φ := Φ) (S := S) (F := F) (V := V1 ++ [.«REF.ARRAY_ADDR» q, .CONST .I32 (uN.«%» e)])
    (rest := .«ARRAY.SET» x :: (tl ++ rest)) ht' (by rw [e1, List.drop_left]) hbi hb hu hz
    (allVal_append.mpr ⟨allVal_append.mpr ⟨allVal_map _, by simp [AllVal, isValI]⟩, by simp [AllVal, isValI]⟩)
    (wfL_append.mpr ⟨wfL_append.mpr ⟨wfL_vals hvals, by simp [WfL, ciwf hi, instr.wf.«REF.ARRAY_ADDR»]⟩, by simp [WfL, ciwf he, instr.wf.«REF.ARRAY_ADDR»]⟩)
    (wfL_append.mpr ⟨(wfL_one (.«ARRAY.SET» hx) : WfL [instr.«ARRAY.SET» x]), htl⟩) hy
    (fun hv => by
      rw [e1, List.take_left]
      have := arr_one (R := R) (Φ := Φ) hR ht hv hp hil hi hz hvals htl hx h
      simpa [V1] using this)
  simpa [V1] using this

/-! ## 경계 조건 -/

theorem arr_bad {S : store} {F : frame} {p a : Nat} (h1 : a ≤ (afields S p).length)
    (h : ((((((«$s» (.«%;%» S F)).ARRAYS[p]?) >>= fun v1 => some v1.FIELDS) >>= fun v2 => some v2.length) >>= fun v3 => some v3) >>=
      fun v4 => some (decide (a > v4))) = some true) : False := by
  unfold afields at h1
  simp only [«$s», «$store»] at h
  cases hm : S.ARRAYS[p]? with
  | none => rw [hm] at h; cases h
  | some t => rw [hm] at h h1; simp only [bind, Option.bind, Option.some.injEq] at h; have := ofDec h; simp only at h1; omega

theorem elem_bad {S : store} {F : frame} {y : idx} {a : Nat} (h1 : a ≤ (serefs S F.MODULE y).length)
    (h : (((((«$elem» (.«%;%» S F) y) >>= fun v1 => some v1.REFS) >>= fun v2 => some v2.length) >>= fun v3 => some v3) >>=
      fun v4 => some (decide (a > v4))) = some true) : False := by
  rw [elem_mk] at h; unfold serefs at h1
  cases hm : (F.MODULE.ELEMS[uval y]? >>= fun a => S.ELEMS[a]?) with
  | none => rw [hm] at h; cases h
  | some t => rw [hm] at h h1; simp only [bind, Option.bind, Option.some.injEq] at h; have := ofDec h; simp at h1; omega

theorem data_bad {S : store} {F : frame} {y : idx} {j n : Nat} {zt : storagetype} (hn : numz zt = true)
    (h1 : j + n * zbn zt ≤ (sdbytes S F.MODULE y).length)
    (h : ((((((«$zsize» zt) >>= fun v7 => some (n * v7)) >>= fun v8 => some ((v8 : Nat) : Rat)) >>= fun v9 => ratDiv v9 (((8 : Nat) : Nat) : Rat)) >>=
      fun v10 => some (((j : Nat) : Rat) + v10)) >>= fun v11 => (((((«$data» (.«%;%» S F) y) >>= fun v3 => some v3.BYTES) >>= fun v4 => some v4.length) >>=
      fun v5 => some ((v5 : Nat) : Rat)) >>= fun v6 => some v6) >>= fun v12 => some (decide (v11 > v12))) = some true) : False := by
  rw [data_mk] at h; unfold sdbytes at h1
  have e : n * (8 * zbn zt) = 8 * (n * zbn zt) := by rw [Nat.mul_left_comm]
  cases hm : (F.MODULE.DATAS[uval y]? >>= fun a => S.DATAS[a]?) with
  | none => rw [hm, zsize_lw hn] at h; simp only [bind, Option.bind, e, rat_div8, reduceCtorEq] at h
  | some t =>
    rw [hm, zsize_lw hn] at h; rw [hm] at h1
    simp only [bind, Option.bind, e, rat_div8, Option.some.injEq] at h
    have h2 := ofDec h
    simp at h1
    have h3 : ((j + n * zbn zt : Nat) : Rat) > ((t.BYTES.length : Nat) : Rat) := by rw [Rat.natCast_add]; exact h2
    have := Rat.natCast_lt_natCast.mp h3
    omega

set_option hygiene false in
/-- `Step_read.else…`의 부정: 이 명령의 앞선 규칙들의 조건만 남긴다 -/
macro "elseA " t:term : tactic => `(tactic| (
  intro h
  generalize hc : config.«%;%» (state.«%;%» S F) $t = cf at h
  cases h
  all_goals (injection hc with e1 e2
             first
               | (have h' := congrArg List.getLast? e2; simp at h'; done)
               | (have h' := congrArg List.length e2; simp at h'; done)
               | (have h' := congrArg (fun l => instr.THROW_REF ∈ l) e2; simp at h'; done)
               | (simp only [List.cons.injEq, reduceCtorEq, false_and, and_false] at e2; done)
               | skip)
  all_goals (subst e1; simp only [List.cons.injEq, and_true] at e2)))

/-! ## `array.fill` -/

abbrev afl (x : idx) (p i : Nat) (v : val) (n : Nat) : List instr :=
  [.«REF.ARRAY_ADDR» p, .CONST .I32 (uN.«%» i), v.to_instr, .CONST .I32 (uN.«%» n), .«ARRAY.FILL» x]
abbrev aflS (x : idx) (p i : Nat) (v : val) (k : Nat) : List instr :=
  [.«REF.ARRAY_ADDR» p, .CONST .I32 (uN.«%» i), v.to_instr, .«ARRAY.SET» x,
    .«REF.ARRAY_ADDR» p, .CONST .I32 (uN.«%» (i + 1)), v.to_instr, .CONST .I32 (uN.«%» k), .«ARRAY.FILL» x]

theorem not_af218 {S : store} {F : frame} {x : idx} {p i n : Nat} {v : val} (h1 : i + n ≤ (afields S p).length) :
    ¬ «Step_read.else218» (.«%;%» (.«%;%» S F) (afl x p i v n)) := by
  elseA (afl x p i v n)
  obtain ⟨g1, g2, g3, g4, g5⟩ := e2
  injection g1 with g1; injection g2 with _ g2; injection g4 with _ g4; injection g4 with g4; subst g1 g2 g4
  exact arr_bad h1 ‹_›
theorem not_af219 {S : store} {F : frame} {x : idx} {p i n : Nat} {v : val} (h1 : i + n ≤ (afields S p).length) (hn : n ≠ 0) :
    ¬ «Step_read.else219» (.«%;%» (.«%;%» S F) (afl x p i v n)) := by
  elseA (afl x p i v n)
  all_goals (obtain ⟨g1, g2, g3, g4, g5⟩ := e2
             injection g1 with g1; injection g2 with _ g2; injection g4 with _ g4; injection g4 with g4; subst g1 g2 g4)
  · exact arr_bad h1 ‹_›
  · exact hn (ofDec ‹decide (_ = 0) = true›)

theorem afl_ops {x : idx} {p i n : Nat} {v : val} (hv : val.wf v) (hi : i < 2 ^ 32) (hn : n < 2 ^ 32) :
    AllVal [.«REF.ARRAY_ADDR» p, .CONST .I32 (uN.«%» i), v.to_instr, .CONST .I32 (uN.«%» n)] ∧
    WfL [.«REF.ARRAY_ADDR» p, .CONST .I32 (uN.«%» i), v.to_instr, .CONST .I32 (uN.«%» n)] := by
  refine ⟨av4 rfl rfl (isValI_to_instr v) rfl, ?_⟩
  simp only [WfL, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨.«REF.ARRAY_ADDR», ciwf hi, wfL_vals (vals := [v]) (by simpa using hv) _ (by simp), ciwf hn⟩

theorem step_afl {S : store} {F : frame} {x : idx} {p i n : Nat} {v : val} (hz : state.wf (.«%;%» S F)) (hx : idx.wf x) (hv : val.wf v)
    (hi : i + n < 2 ^ 32) (h1 : i + n ≤ (afields S p).length) :
    ∃ r, Step (.«%;%» (.«%;%» S F) (afl x p i v n)) (.«%;%» (.«%;%» S F) r) ∧ WfL r := by
  have hf : instr.wf (.«ARRAY.FILL» x) := .«ARRAY.FILL» hx
  have hvi : instr.wf v.to_instr := wfL_vals (vals := [v]) (by simpa using hv) _ (by simp)
  have hw : WfL (afl x p i v n) := by
    simp only [WfL, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨.«REF.ARRAY_ADDR», ciwf (by omega), hvi, ciwf (by omega), hf⟩
  have hok : (@uN.«%».ok? 32 n).isSome = true := by rw [uok32 (by omega)]; rfl
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨[], «Base.ARRAY.FILL.sound» (.«r_array.fill-zero» (val' := v) hok hz (u32wf _ (by omega)) hv hx (not_af218 h1)
      (decide_eq_true rfl) hz hw (by simp)), by simp [WfL]⟩
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have hrs : WfL (aflS x p i v k) := by
      simp only [WfL, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨.«REF.ARRAY_ADDR», ciwf (by omega), hvi, .«ARRAY.SET» hx, .«REF.ARRAY_ADDR», ciwf (by omega), hvi, ciwf (by omega), hf⟩
    refine ⟨_, «Base.ARRAY.FILL.sound» (.«r_array.fill-succ» (val' := v) ?_ hok hz (u32wf _ (by omega)) hv hx
      (not_af219 h1 (by omega)) hz hw hrs), hrs⟩
    simp only [bind, Option.bind, itn1, uok32 (show i + 1 < 2 ^ 32 by omega), uok32 (show k < 2 ^ 32 by omega)]
    rfl

theorem afl_inv {S : store} {F : frame} {z' : state} {x : idx} {V2 l'' : List instr} {p i n : Nat} {v : val} (hi : i + n < 2 ^ 32)
    (h1 : i + n ≤ (afields S p).length)
    (hb : BaseOf (.«ARRAY.FILL» x) (.«%;%» (.«%;%» S F) (V2 ++ [.«ARRAY.FILL» x])) (.«%;%» z' l'')) :
    V2.length = 4 ∧ sdepth l'' = 0 ∧ (V2 = [.«REF.ARRAY_ADDR» p, .CONST .I32 (uN.«%» i), v.to_instr, .CONST .I32 (uN.«%» n)] → z' = .«%;%» S F ∧
      ((n = 0 ∧ l'' = []) ∨ (∃ k, n = k + 1 ∧ l'' = aflS x p i v k))) := by
  have hd := base_sdepth (i := .«ARRAY.FILL» x) rfl hb
  change «Base.ARRAY.FILL» _ _ at hb
  generalize hc : config.«%;%» (.«%;%» S F) (V2 ++ [instr.«ARRAY.FILL» x]) = cf at hb
  generalize hc' : config.«%;%» z' l'' = cf' at hb
  cases hb
  all_goals (injection hc with e1 e2; subst e1
             obtain ⟨rfl, hl⟩ := snoc_inv (show V2 ++ _ = [_, _, _, _] ++ [_] from e2); injection hl with hl; subst hl
             refine ⟨rfl, by simpa [sdepth] using hd, fun he => ?_⟩
             first | (injection he with he; cases he; done) | skip)
  all_goals (simp only [List.cons.injEq, and_true] at he
             obtain ⟨g1, g2, g3, g4⟩ := he
             injection g1 with g1; injection g2 with _ g2; injection g4 with _ g4; injection g4 with g4; subst g1 g2
             obtain rfl := g4.symm; obtain rfl := val_to_instr_inj g3
             injection hc' with e3 e4; subst e3 e4)
  · exact (arr_bad h1 ‹_›).elim
  · exact ⟨rfl, .inl ⟨ofDec ‹decide (_ = 0) = true›, rfl⟩⟩
  · refine ⟨rfl, .inr ?_⟩
    have hn : n ≠ 0 := by
      intro h0
      refine absurd ?_ ‹¬ «Step_read.else219» _›
      exact .«array.fill-zero» ‹_› ‹_› ‹_› ‹_› ‹_› (not_af218 h1) (decide_eq_true h0)
    obtain ⟨k, rfl⟩ : ∃ k : Nat, n = k + 1 := ⟨n - 1, (Nat.succ_pred_eq_of_ne_zero hn).symm⟩
    refine ⟨k, rfl, ?_⟩
    have heq : (_ : Option (List instr)) = some l'' := ‹_›
    have hi' : i + (k + 1) < 2 ^ 32 := hi
    simp only [bind, Option.bind, itn1, uok32 (show i + 1 < 2 ^ 32 by omega), uok32 (show k < 2 ^ 32 by omega)] at heq
    exact (Option.some.inj heq).symm

theorem wp_array_fill_run {Φ : state → List instr → Prop} {F : frame} {x : idx} {p : Nat} {mt : Option «mut»} {zt : storagetype} {v : val} {fv : fieldval}
    (hR : ∀ s s', R.keep s s') (ht : ArrTy F.MODULE x mt zt) (hv : val.wf v) (hp : «$packfield_» zt v = some fv) (hx : idx.wf x) :
    ∀ (n : Nat) {S : store} {vals : List val} {rest : List instr} {i : Nat},
      state.wf (.«%;%» S F) → (∀ v ∈ vals, val.wf v) → WfL rest → i + n < 2 ^ 32 → i + n ≤ (afields S p).length →
      WPK R Φ (.«%;%» (arrPut S p i (List.replicate n fv)) F) (vals.map val.to_instr ++ rest) →
      WPK R Φ (.«%;%» S F) (vals.map val.to_instr ++ afl x p i v n ++ rest) := by
  intro n
  induction n with
  | zero =>
    intro S vals rest i hz hvals hrest hi h1 hk
    rw [show List.replicate 0 fv = [] from rfl, arrPut_nil (by omega)] at hk
    obtain ⟨o1, o2⟩ := afl_ops (x := x) (p := p) (i := i) (n := 0) hv (by omega) (by omega)
    refine wp_ops_v (ops := [.«REF.ARRAY_ADDR» p, .CONST .I32 (uN.«%» i), v.to_instr, .CONST .I32 (uN.«%» 0)]) hz hvals o1 o2 hrest rfl (by simp) (by simp)
      (.«ARRAY.FILL» hx) (step_afl hz hx hv hi h1) ?_ (by intro V; fp_none)
    intro V2 z' l'' hb
    obtain ⟨h3, h5, h4⟩ := afl_inv (v := v) hi h1 hb
    refine ⟨h3, h5, fun he => ?_⟩
    obtain ⟨rfl, ⟨-, rfl⟩ | ⟨k', h, -⟩⟩ := h4 he
    · exact ⟨rfl, by simpa using hk⟩
    · omega
  | succ k ih =>
    intro S vals rest i hz hvals hrest hi h1 hk
    obtain ⟨o1, o2⟩ := afl_ops (x := x) (p := p) (i := i) (n := k + 1) hv (by omega) (by omega)
    refine wp_ops_v (ops := [.«REF.ARRAY_ADDR» p, .CONST .I32 (uN.«%» i), v.to_instr, .CONST .I32 (uN.«%» (k + 1))]) hz hvals o1 o2 hrest rfl (by simp) (by simp)
      (.«ARRAY.FILL» hx) (step_afl hz hx hv hi h1) ?_ (by intro V; fp_none)
    intro V2 z' l'' hb
    obtain ⟨h3, h5, h4⟩ := afl_inv (v := v) hi h1 hb
    refine ⟨h3, h5, fun he => ?_⟩
    obtain ⟨rfl, ⟨h, -⟩ | ⟨k', h, rfl⟩⟩ := h4 he
    · omega
    obtain rfl : k' = k := by omega
    refine ⟨rfl, ?_⟩
    obtain ⟨o3, o4⟩ := afl_ops (x := x) (p := p) (i := i + 1) (n := k') hv (by omega) (by omega)
    refine arr_one (tl := afl x p (i + 1) v k') hR ht hv hp (by omega) (by omega) hz hvals
      (wfL_append.mpr ⟨wfL_append.mpr ⟨o4, wfL_one (.«ARRAY.FILL» hx)⟩, hrest⟩) hx fun hz1 => ?_
    have := ih (vals := vals) (rest := rest) (i := i + 1) hz1 hvals hrest (by omega) (by rw [af_len]; omega)
      (by rw [arrPut_cons (by simp; omega)]; exact hk)
    simpa using this

theorem wp_array_fill_e {Φ : state → List instr → Prop} {S : store} {F : frame} {V rest : List instr} {x : idx} {p i n : Nat}
    {ai : arrayinst} {mt : Option «mut»} {zt : storagetype} {fv : fieldval} {v : val}
    (ht : ArrTy F.MODULE x mt zt) (hops : V.drop (V.length - 4) = [.«REF.ARRAY_ADDR» p, .CONST .I32 (uN.«%» i), v.to_instr, .CONST .I32 (uN.«%» n)])
    (ha : S.ARRAYS[p]? = some ai) (hil : i + n ≤ ai.FIELDS.length) (h32 : i + n < 2 ^ 32) (hp : «$packfield_» zt v = some fv) (hR : ∀ s s', R.keep s s')
    (hz : state.wf (.«%;%» S F)) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest) (hx : idx.wf x)
    (hk : (S.ARRAYS.set p ⟨ai.TYPE, rsplice ai.FIELDS i (List.replicate n fv)⟩)[p]? = some ⟨ai.TYPE, rsplice ai.FIELDS i (List.replicate n fv)⟩ →
      state.wf (.«%;%» (sheap S S.STRUCTS (S.ARRAYS.set p ⟨ai.TYPE, rsplice ai.FIELDS i (List.replicate n fv)⟩) S.EXNS) F) →
      WPK R Φ (.«%;%» (sheap S S.STRUCTS (S.ARRAYS.set p ⟨ai.TYPE, rsplice ai.FIELDS i (List.replicate n fv)⟩) S.EXNS) F) (V.take (V.length - 4) ++ rest)) :
    WPK R Φ (.«%;%» S F) (V ++ [.«ARRAY.FILL» x] ++ rest) := by
  have hv : val.wf v := vwfi (hV _ (List.mem_of_mem_drop (by rw [hops]; simp : v.to_instr ∈ V.drop (V.length - 4))))
  have e := take_drop_eq hops
  obtain ⟨vals, e2, hvals⟩ := vals_of_allVal (fun v hv => hVa v (List.mem_of_mem_take hv)) (wfL_take hV (V.length - 4))
  rw [e2] at e hk; rw [e]
  have hz1 := arrPut_wf (p := p) (d := i) (bs := List.replicate n fv) hz (fun f hf => by rw [(List.mem_replicate.mp hf).2]; exact pack_wf hv hp)
  rw [arrPut_get ha] at hz1
  have := wp_array_fill_run (R := R) (Φ := Φ) (p := p) hR ht hv hp hx n (S := S) (rest := rest) (i := i) hz hvals hrest h32 (by rw [af_get ha]; exact hil)
    (by rw [arrPut_get ha]; exact hk (get_set_same ha) hz1)
  simpa using this

end
end Jeongbon.Rules
