import Jeongbon.Rules.Copy

/-! # `memory.fill`과 `br_table` (무신뢰, design.md 8.8)

`memory.fill`의 명세는 한 바이트씩 푸는 재귀다. 닫힌 꼴 하나로 접는다: `[d, d+n)`에 같은 바이트를 쓴 저장소. -/

set_option linter.unusedSectionVars false

namespace Jeongbon.Rules
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]
  {R : Foot}

abbrev fil (x : idx) (d v n : Nat) : List instr :=
  [.CONST .I32 (uN.«%» d), .CONST .I32 (uN.«%» v), .CONST .I32 (uN.«%» n), .«MEMORY.FILL» x]

/-- 한 바이트 쓰고 나머지 -/
abbrev filS (x : idx) (d v k : Nat) : List instr :=
  [.CONST .I32 (uN.«%» d), .CONST .I32 (uN.«%» v), .STORE .I32 (some st8) x ma0,
    .CONST .I32 (uN.«%» (d + 1)), .CONST .I32 (uN.«%» v), .CONST .I32 (uN.«%» k), .«MEMORY.FILL» x]

theorem val_c32 {v : val} {c : num_ .I32} (h : v.to_instr = .CONST .I32 c) : v = .CONST .I32 c := by
  cases v <;> simp [val.to_instr] at h
  obtain ⟨rfl, h⟩ := h; cases h; rfl

set_option hygiene false in
macro "fill_cases" : tactic => `(tactic| (
  intro h
  generalize hc : config.«%;%» z (fil x d v n) = cf at h
  cases h
  all_goals (injection hc with e1 e2
             first
               | (have h' := congrArg List.getLast? e2; simp at h'; done)
               | (have h' := congrArg List.length e2; simp at h'; done)
               | (have h' := congrArg (fun l => instr.THROW_REF ∈ l) e2; simp at h'; done)
               | (obtain ⟨h, -⟩ := List.cons.inj e2; injection h with h'; cases h'; done)
               | (obtain ⟨-, h⟩ := List.cons.inj e2; obtain ⟨-, h⟩ := List.cons.inj h; obtain ⟨h, -⟩ := List.cons.inj h
                  injection h with h'; cases h'; done)
               | skip)
  all_goals (injection e2 with e3 e2; injection e3 with _ e3; cases e3
             injection e2 with e4 e2
             injection e2 with e5 e2; injection e5 with _ e5; injection e5 with e5
             injection e2 with e6 _; injection e6 with e7
             subst e1 e5 e7)))

theorem not_fill155 {z : state} {x : idx} {d v n : Nat} (h1 : d + n ≤ (mbytes z x).length) :
    ¬ «Step_read.else155» (.«%;%» z (fil x d v n)) := by
  fill_cases
  have h : (_ : Option Bool) = some true := ‹_›
  unfold mbytes at h1
  cases hm : «$mem» z x <;> simp [hm, bind, Option.bind] at h h1 <;> first | omega | exact absurd h1 (Nat.not_le.mpr h)

theorem not_fill157 {z : state} {x : idx} {d v n : Nat} (h1 : d + n ≤ (mbytes z x).length) (hn : n ≠ 0) :
    ¬ «Step_read.else157» (.«%;%» z (fil x d v n)) := by
  fill_cases
  · have h : (_ : Option Bool) = some true := ‹_›
    unfold mbytes at h1
    cases hm : «$mem» z x <;> simp [hm, bind, Option.bind] at h h1 <;> first | omega | exact absurd h1 (Nat.not_le.mpr h)
  · exact hn (of_decide_eq_true ‹decide (_ = 0) = true›)

theorem fill_inv {z z' : state} {x : idx} {V2 l'' : List instr} {d v n : Nat} (hd : d + n < 2 ^ 32)
    (h1 : d + n ≤ (mbytes z x).length)
    (hb : BaseOf (.«MEMORY.FILL» x) (.«%;%» z (V2 ++ [.«MEMORY.FILL» x])) (.«%;%» z' l'')) :
    V2.length = 3 ∧ (V2 = [.CONST .I32 (uN.«%» d), .CONST .I32 (uN.«%» v), .CONST .I32 (uN.«%» n)] → z' = z ∧
      ((n = 0 ∧ l'' = []) ∨ (∃ k, n = k + 1 ∧ l'' = filS x d v k))) := by
  change «Base.MEMORY.FILL» _ _ at hb
  generalize hc : config.«%;%» z (V2 ++ [instr.«MEMORY.FILL» x]) = cf at hb
  generalize hc' : config.«%;%» z' l'' = cf' at hb
  cases hb
  all_goals (injection hc with e1 e2; subst e1
             obtain ⟨rfl, hl⟩ := snoc_inv (show V2 ++ _ = [_, _, _] ++ [_] from e2); cases hl
             refine ⟨rfl, fun he => ?_⟩
             first | (cases he; done) | skip)
  all_goals (simp only [List.cons.injEq, and_true] at he
             obtain ⟨g1, g2, g3⟩ := he
             cases g1; obtain rfl := val_c32 g2; injection g3 with _ g3; injection g3 with g3; obtain rfl := g3.symm
             injection hc' with e3 e4; subst e3 e4)
  · exfalso
    have h : (_ : Option Bool) = some true := ‹_›
    unfold mbytes at h1
    cases hm : «$mem» z' x <;> simp [hm, bind, Option.bind] at h h1 <;> first | omega | exact absurd h1 (Nat.not_le.mpr h)
  · exact ⟨rfl, .inl ⟨of_decide_eq_true ‹decide (_ = 0) = true›, rfl⟩⟩
  · refine ⟨rfl, .inr ?_⟩
    have hn : n ≠ 0 := by
      intro h0
      refine absurd ?_ ‹¬ «Step_read.else157» _›
      exact .«memory.fill-zero_I32» ‹_› ‹_› ‹_› ‹_› ‹_› (not_fill155 h1) (decide_eq_true h0)
    obtain ⟨k, rfl⟩ : ∃ k : Nat, n = k + 1 := ⟨n - 1, (Nat.succ_pred_eq_of_ne_zero hn).symm⟩
    refine ⟨k, rfl, ?_⟩
    have heq : (_ : Option (List instr)) = some l'' := ‹_›
    have hd' : d + (k + 1) < 2 ^ 32 := hd
    have e1 : «$iadd_» («$size» (addrtype.to_numtype .I32)) (@uN.«%» 32 d) (@uN.«%» 32 1) = some (uN.«%» (d + 1)) := iadd1 (by omega)
    simp only [bind, Option.bind, uok32 (show d < 2 ^ 32 by omega), e1, sz8,
      st8ok, ma0_eq, uok32 (show (1 : Nat) < 2 ^ 32 by decide), itn1, uok32 (show d + 1 < 2 ^ 32 by omega),
      uok32 (show k < 2 ^ 32 by omega)] at heq
    exact (Option.some.inj heq).symm

theorem fil_wf {x : idx} {d v n : Nat} (hx : idx.wf x) (hd : d < 2 ^ 32) (hv : v < 2 ^ 32) (hn : n < 2 ^ 32) :
    WfL (fil x d v n) := by
  simp only [WfL, fil, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨ciwf hd, ciwf hv, ciwf hn, instr.wf.«MEMORY.FILL» hx⟩

theorem step_fill {z : state} {x : idx} {d v n : Nat} (hz : state.wf z) (hx : idx.wf x)
    (hd : d + n < 2 ^ 32) (hv : v < 2 ^ 32) (h1 : d + n ≤ (mbytes z x).length) :
    ∃ r, Step (.«%;%» z (fil x d v n)) (.«%;%» z r) ∧ WfL r := by
  have hw := fil_wf hx (show d < 2 ^ 32 by omega) hv (show n < 2 ^ 32 by omega)
  have hid := u32wf d (by omega)
  have hvw : val.wf (.CONST .I32 (uN.«%» v)) := .CONST (u32wf v hv)
  have hok : (@uN.«%».ok? 32 n).isSome = true := by rw [uok32 (by omega)]; rfl
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨[], «Base.MEMORY.FILL.sound» (.«r_memory.fill-zero_I32» (val' := .CONST .I32 (uN.«%» v)) hok hz hid hvw hx (not_fill155 h1)
      (by decide) hz hw (by simp)), by simp [WfL]⟩
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have hr : WfL (filS x d v k) := by
      simp only [WfL, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨ciwf (by omega), ciwf hv, st8i_wf hx, ciwf (by omega), ciwf hv, ciwf (by omega), instr.wf.«MEMORY.FILL» hx⟩
    refine ⟨_, «Base.MEMORY.FILL.sound» (.«r_memory.fill-succ_I32» (val' := .CONST .I32 (uN.«%» v)) ?_ hok hz hid hvw hx
      (not_fill157 h1 (by omega)) hz hw hr), hr⟩
    have e1 : «$iadd_» («$size» (addrtype.to_numtype .I32)) (@uN.«%» 32 d) (@uN.«%» 32 1) = some (uN.«%» (d + 1)) := iadd1 (by omega)
    simp only [bind, Option.bind, uok32 (show d < 2 ^ 32 by omega), e1, sz8,
      st8ok, ma0_eq, uok32 (show (1 : Nat) < 2 ^ 32 by decide), itn1, uok32 (show d + 1 < 2 ^ 32 by omega),
      uok32 (show k < 2 ^ 32 by omega)]
    rfl

/-- 같은 바이트 `n`개 -/
abbrev filB (v n : Nat) : List byte := List.replicate n (.«%» (v % 256))

theorem splice_fill {l : List byte} {d n : Nat} {b : byte} (h : d + (n + 1) ≤ l.length) :
    splice (splice l d [b]) (d + 1) (List.replicate n b) = splice l d (List.replicate (n + 1) b) := by
  apply List.ext_getElem?; intro j
  rw [splice_get (by simp; omega), splice_get (l := l) (bs := List.replicate (n + 1) b) (by simp; omega), splice_get (l := l) (bs := [b]) (by simp; omega)]
  simp only [List.length_replicate, List.length_singleton]
  by_cases c1 : j < d
  · simp [c1, show j < d + 1 by omega]
  by_cases c2 : j = d
  · subst c2; simp
  by_cases c3 : j < d + 1 + n
  · simp [c1, c3, show ¬ j < d + 1 by omega, show j < d + (n + 1) by omega, List.getElem?_replicate, show j - (d + 1) < n by omega, show j - d < n + 1 by omega]
  · simp [c1, c3, show ¬ j < d + 1 by omega, show ¬ j < d + (n + 1) by omega]

/-- 메모리 `x`에 쓰는 것이 발자국 안이다. `P`는 쓰면서 지켜지는 저장소의 성질 -/
structure MayWrite (R : Foot) (mi : moduleinst) (x : idx) (P : store → Prop) : Prop where
  keep : ∀ S ea bs, P S → R.keep S (smemSet S mi x ea bs)
  step : ∀ S ea bs, P S → P (smemSet S mi x ea bs)

theorem wp_fill_run {Φ : state → List instr → Prop} {x : idx} {F : frame} {P : store → Prop} (hR : MayWrite R F.MODULE x P) (hx : idx.wf x) {v : Nat} (hv : v < 2 ^ 32) :
    ∀ (n : Nat) {S : store} {V rest : List instr} {d : Nat}, P S → (∀ i, i < n → R.acc (.mem (maddr F x) (some (d + i)) 1 true)) →
      state.wf (.«%;%» S F) → AllVal V → WfL V → WfL rest → d + n < 2 ^ 32 →
      d + n ≤ (smbytes S F.MODULE x).length →
      (state.wf (.«%;%» (smemSet S F.MODULE x d (filB v n)) F) → WPK R Φ (.«%;%» (smemSet S F.MODULE x d (filB v n)) F) (V ++ rest)) →
      WPK R Φ (.«%;%» S F) (V ++ fil x d v n ++ rest) := by
  intro n
  induction n with
  | zero =>
    intro S V rest d hP hA hz hVa hV hrest hd h1 hk
    have e : smemSet S F.MODULE x d (filB v 0) = S := by
      unfold smemSet
      cases h2 : F.MODULE.MEMS[uval x]? with
      | none => rfl
      | some a =>
        cases h3 : S.MEMS[a]? with
        | none => simp only [h3]
        | some mi =>
          have h4 : splice mi.BYTES d (filB v 0) = mi.BYTES := by simp [splice, filB]
          simp only [h3, h4]
          have h5 : S.MEMS.set a mi = S.MEMS := by
            obtain ⟨h6, h7⟩ := List.getElem?_eq_some_iff.mp h3
            rw [← h7]; exact List.set_getElem_self h6
          rw [show ({ TYPE := mi.TYPE, BYTES := mi.BYTES } : meminst) = mi from rfl, h5]
    rw [e] at hk
    have := wp_ops_e (R := R) (Φ := Φ) (V := V ++ [.CONST .I32 (uN.«%» d), .CONST .I32 (uN.«%» v), .CONST .I32 (uN.«%» 0)]) (rest := rest)
      (ops := [.CONST .I32 (uN.«%» d), .CONST .I32 (uN.«%» v), .CONST .I32 (uN.«%» 0)]) (i := .«MEMORY.FILL» x) (k := 3) (by simp) rfl hz
      (allVal_append.mpr ⟨hVa, by simp [AllVal, isValI]⟩)
      (wfL_append.mpr ⟨hV, by simp [WfL, ciwf (show d < 2 ^ 32 by omega), ciwf hv, ciwf (show 0 < 2 ^ 32 by omega)]⟩)
      hrest rfl (by simp) (by simp) (.«MEMORY.FILL» hx)
      (by obtain ⟨r, h, hr⟩ := step_fill hz hx hd hv (by rwa [mbytes_mk]); exact ⟨_, r, h, hz, hr⟩)
      (by
        intro V2 z' l'' hb
        obtain ⟨h3, h4⟩ := fill_inv (v := v) hd (by rwa [mbytes_mk]) hb
        refine ⟨h3, fun he => ?_⟩
        obtain ⟨rfl, ⟨-, rfl⟩ | ⟨k', h, -⟩⟩ := h4 he
        · exact ⟨keep_refl _, by simpa using hk hz⟩
        · omega)
    simpa using this
  | succ k ih =>
    intro S V rest d hP hA hz hVa hV hrest hd h1 hk
    have := wp_ops_e (R := R) (Φ := Φ) (V := V ++ [.CONST .I32 (uN.«%» d), .CONST .I32 (uN.«%» v), .CONST .I32 (uN.«%» (k + 1))]) (rest := rest)
      (ops := [.CONST .I32 (uN.«%» d), .CONST .I32 (uN.«%» v), .CONST .I32 (uN.«%» (k + 1))]) (i := .«MEMORY.FILL» x) (k := 3) (by simp) rfl hz
      (allVal_append.mpr ⟨hVa, by simp [AllVal, isValI]⟩)
      (wfL_append.mpr ⟨hV, by simp [WfL, ciwf (show d < 2 ^ 32 by omega), ciwf hv, ciwf (show k + 1 < 2 ^ 32 by omega)]⟩)
      hrest rfl (by simp) (by simp) (.«MEMORY.FILL» hx)
      (by obtain ⟨r, h, hr⟩ := step_fill hz hx hd hv (by rwa [mbytes_mk]); exact ⟨_, r, h, hz, hr⟩)
      (by
        intro V2 z' l'' hb
        obtain ⟨h3, h4⟩ := fill_inv (v := v) hd (by rwa [mbytes_mk]) hb
        refine ⟨h3, fun he => ?_⟩
        obtain ⟨rfl, ⟨h, -⟩ | ⟨k', h, rfl⟩⟩ := h4 he
        · omega
        obtain rfl : k' = k := by omega
        refine ⟨keep_refl _, ?_⟩
        have hrest2 : WfL (fil x (d + 1) v k' ++ rest) := wfL_append.mpr ⟨fil_wf hx (by omega) hv (by omega), hrest⟩
        have hs' := wp_storen_e (R := R) (Φ := Φ) (store_p32 1 (.inl rfl)) (z := .«%;%» S F) (x := x) (ao := ma0) (n := d)
          (c := uN.«%» v) (V := V ++ [.CONST .I32 (uN.«%» d), .CONST .I32 (uN.«%» v)])
          (rest := fil x (d + 1) v k' ++ rest) (by simp) hz
          (allVal_append.mpr ⟨hVa, by simp [AllVal, isValI]⟩)
          (wfL_append.mpr ⟨hV, by simp [WfL, ciwf (show d < 2 ^ 32 by omega), ciwf hv]⟩)
          hrest2 (by omega) hx ma0_wf (by rw [mbytes_mk]; simp [uval]; omega) (show R.acc (.mem (maddr F x) (some (d + 0)) 1 true) from hA 0 (by omega)) (by
            rw [memSet_mk]; exact .inr (hR.keep _ _ _ hP)) (by
            rw [memSet_mk, show d + uval ma0.OFFSET = d from rfl, show uval (uN.«%» v : num_ .I32) = v from rfl]
            have e1 : leb 1 v = [byte.«%» (v % 256)] := by simp [leb]
            rw [e1]
            intro hz1
            have := ih (S := smemSet S F.MODULE x d [byte.«%» (v % 256)]) (V := V) (rest := rest) (d := d + 1) (hR.step _ _ _ hP)
              (fun i hi => by have := hA (i + 1) (by omega); rwa [show d + (i + 1) = d + 1 + i by omega] at this)
              hz1 hVa hV hrest (by omega) (by rw [smbytes_set, splice_length]; omega) (by
                have e2 : smemSet (smemSet S F.MODULE x d [byte.«%» (v % 256)]) F.MODULE x (d + 1) (filB v k') = smemSet S F.MODULE x d (filB v (k' + 1)) := by
                  have := memSet_splice_eq (z := .«%;%» S F) (x := x) (a := d) (b := d + 1) (c := d) (as := [byte.«%» (v % 256)]) (bs := filB v k') (cs := filB v (k' + 1))
                    (splice_fill (by rw [mbytes_mk]; omega))
                  simpa only [memSet_mk, state.«%;%».injEq, and_true] using this
                rw [e2]; exact hk)
            simpa using this)
        simpa using hs')
    simpa using this

/-- 저장소 꼴의 채우기 규칙 (엘라보레이터용) -/
theorem wp_fill_e {Φ : state → List instr → Prop} {x : idx} {n : Nat} {S : store} {F : frame} {P : store → Prop} {V rest : List instr} {d v : Nat}
    (hops : V.drop (V.length - 3) = [.CONST .I32 (uN.«%» d), .CONST .I32 (uN.«%» v), .CONST .I32 (uN.«%» n)])
    (hR : MayWrite R F.MODULE x P) (hP : P S) (hA : ∀ i, i < n → R.acc (.mem (maddr F x) (some (d + i)) 1 true))
    (hz : state.wf (.«%;%» S F)) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest) (hx : idx.wf x) (hv : v < 2 ^ 32)
    (hd : d + n < 2 ^ 32) (h1 : d + n ≤ (smbytes S F.MODULE x).length)
    (hk : state.wf (.«%;%» (smemSet S F.MODULE x d (filB v n)) F) →
      WPK R Φ (.«%;%» (smemSet S F.MODULE x d (filB v n)) F) (V.take (V.length - 3) ++ rest)) :
    WPK R Φ (.«%;%» S F) (V ++ [.«MEMORY.FILL» x] ++ rest) := by
  have e := take_drop_eq hops
  have := wp_fill_run (R := R) (Φ := Φ) hR hx hv n (V := V.take (V.length - 3)) (rest := rest) (d := d) hP hA
    hz (fun v hv => hVa v (List.mem_of_mem_take hv)) (wfL_take hV _) hrest hd h1 hk
  rw [e]; simpa using this

/-- `br_table`의 갈래들 -/
def BrT (P : labelidx → Prop) (c : Nat) (ld : labelidx) : List labelidx → Nat → Prop
  | [], j => j ≤ c → P ld
  | l :: ls, j => (c = j → P l) ∧ BrT P c ld ls (j + 1)

theorem brT_get {P : labelidx → Prop} {c : Nat} {ld : labelidx} : ∀ {ls : List labelidx} {j : Nat}, BrT P c ld ls j →
    (∀ i l, ls[i]? = some l → c = j + i → P l) ∧ (j + ls.length ≤ c → P ld)
  | [], j, h => ⟨fun i l h1 => by simp at h1, fun h1 => h (by simpa using h1)⟩
  | l0 :: ls, j, ⟨h1, h2⟩ => by
    obtain ⟨h3, h4⟩ := brT_get h2
    refine ⟨fun i l h5 h6 => ?_, fun h5 => h4 (by simp at h5; omega)⟩
    cases i with
    | zero => simp at h5; subst h5; exact h1 (by omega)
    | succ i => exact h3 i l (by simpa using h5) (by omega)

theorem wp_br_table_e {Φ : state → List instr → Prop} {z : state} {V rest : List instr} {c : Nat} {ls : List labelidx} {ld : labelidx}
    (hops : V.drop (V.length - 1) = [.CONST .I32 (uN.«%» c)])
    (hz : state.wf z) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest) (hcw : c < 2^32)
    (hls : ∀ l ∈ ls, labelidx.wf l) (hld : labelidx.wf ld)
    (hk : BrT (fun l => WPK R Φ z (V.take (V.length - 1) ++ [.BR l] ++ rest)) c ld ls 0) :
    WPK R Φ z (V ++ [.BR_TABLE ls ld] ++ rest) := by
  obtain ⟨hk1, hk2⟩ := brT_get hk
  have hwc : num_.wf .I32 (uN.«%» c) := u32wf c hcw
  have hwi : instr.wf (.BR_TABLE ls ld) := instr.wf.BR_TABLE hls hld
  have hw1 : WfL [.CONST .I32 (uN.«%» c), .BR_TABLE ls ld] := by simp [WfL]; exact ⟨instr.wf.CONST hwc, hwi⟩
  refine wp_ops_e (k := 1) hops rfl hz hVa hV hrest rfl (by simp) (by simp) hwi ?_ ?_
  · by_cases h : c < ls.length
    · have hg : ls[c]? = some ls[c] := List.getElem?_eq_getElem h
      have hr : WfL [instr.BR ls[c]] := by simp [WfL]; exact instr.wf.BR (hls _ (List.getElem_mem _))
      refine ⟨z, [.BR ls[c]], «Base.BR_TABLE.sound» (.«p_br_table-lt» ?_ hwc hls hld (by simpa using h) hz hw1 hr), hz, hr⟩
      simp [hg, bind, Option.bind]
    · have hr : WfL [instr.BR ld] := by simp [WfL]; exact instr.wf.BR hld
      exact ⟨z, [.BR ld], «Base.BR_TABLE.sound» (.«p_br_table-ge» hwc hls hld (by simpa using h) hz hw1 hr), hz, hr⟩
  · intro V2 z' l'' hb
    change «Base.BR_TABLE» _ _ at hb
    generalize hc : config.«%;%» z (V2 ++ [instr.BR_TABLE ls ld]) = cf at hb
    generalize hc' : config.«%;%» z' l'' = cf' at hb
    cases hb with
    | «p_br_table-lt» h0 h1 h2 h3 h4 h5 w1 w2 =>
      injection hc with e1 e2; injection hc' with e3 e4; subst e1 e3 e4
      obtain ⟨rfl, e5⟩ := snoc_inv (show V2 ++ _ = [_] ++ [_] from e2)
      cases e5
      refine ⟨rfl, fun he => ⟨keep_refl _, ?_⟩⟩
      cases he
      have hlt : c < ls.length := of_decide_eq_true h4
      have hg : ls[c]? = some ls[c] := List.getElem?_eq_getElem hlt
      simp [hg, bind, Option.bind] at h0
      subst h0
      exact hk1 c _ hg (by omega)
    | «p_br_table-ge» h1 h2 h3 h4 h5 w1 w2 =>
      injection hc with e1 e2; injection hc' with e3 e4; subst e1 e3 e4
      obtain ⟨rfl, e5⟩ := snoc_inv (show V2 ++ _ = [_] ++ [_] from e2)
      cases e5
      refine ⟨rfl, fun he => ⟨keep_refl _, ?_⟩⟩
      cases he
      have hge : ls.length ≤ c := of_decide_eq_true h4
      exact hk2 (by omega)

end

/-- 순차 함수 계약의 발자국 -/
theorem mayWrite_ft {T : Prop} {d : Nat} {mi : moduleinst} {x : idx} : MayWrite (Ft T d) mi x (fun _ => True) :=
  ⟨fun _ _ _ _ => trivial, fun _ _ _ _ => trivial⟩

end Jeongbon.Rules
