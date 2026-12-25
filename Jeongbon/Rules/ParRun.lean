import Jeongbon.Rules.Lock
import Jeongbon.Rules.Ctx

/-!
# 스레드 증명의 걸음 (무신뢰, design.md 8.6)

스레드 증명의 목표는 늘 `TW … r (S; f0) (plug E [FRAME n f b])`(껍질 `E` 안에서 함수 하나를 도는 중)이다. 걸음은 셋이다.
- `tw_run`(전술 `tw_go`): 다음 원자 명령이나 끝까지 순차 실행기(`wpe`)로 간다. 닿은 곳이 `Land`다.
- `tw_call`: 원자 명령을 품은 함수를 부른다. 그 함수의 계약(`ThrFn`)은 모든 껍질 `E`에 대한 것이라 그대로 쓴다.
- 원자 명령 하나: 자기 것(`tw_own_*`), 락(`LockRun.lean`, 전술 `tw_atom`), 잠들기와 깨우기(`tw_wait`, `tw_wake_pay`).
-/

namespace Jeongbon.Logic.Conc
open Jeongbon.Wasm Jeongbon.Wasm.ScDrf Relaxed RA Obl Jeongbon.Assemble Jeongbon.Rules Jeongbon.Elab
set_option linter.unusedSectionVars false

section
variable {S : ConcSpec} {U : Type} [RA U] {I : Impl} {K : Nat → Meaning (GG S.A U)} {busy : Bz}
  {kp : Prop} {Φ : TR S.A U → state → List instr → Prop} {c : Option Cls} {r : TR S.A U} {f0 f : frame} {n : Nat} {b : List instr} {S0 S1 : store}
  {E : Cx} {dp : Nat}

/-- 스레드 구간의 발자국, 쌓을 수 있는 깊이는 `dp` -/
abbrev Rd (S : ConcSpec) {U : Type} [RA U] (kp : Prop) (r : TR S.A U) (c : Option Cls) (S0 : store) (dp : Nat) : Foot := { Rt S kp r c S0 with dep := dp }

/-- 자리 `E` 안에서 목록 `l`을 순차로 돈다 -/
theorem tw_in {l : List instr} (hE : CxFits E dp S.depth) (hf0 : frame.wf f0) (hl : sdepth l ≤ dp)
    (h : WPA I (Rd S kp r c S0 dp) (fun z l' => state.wf z ∧ «$fof» z = inFr f0 E ∧ (KR kp S0 («$sof» z) → (sdepth (plugL E.L l') ≤ S.depth ∨ Mt S r c) →
      TW S I K busy kp Φ c r (.«%;%» («$sof» z) f0) (plugL E.L l'))) (.«%;%» S0 (inFr f0 E)) (E.V ++ l ++ E.R)) :
    TW S I K busy kp Φ c r (.«%;%» S0 f0) (plug E l) := by
  refine tw_of_wp (S0 := S0) ?_ (.refl _ _) (.inl (hE.dep l hl))
  have := wpa_plug (R := Rt S kp r c S0) (Ψ := fun s l' => KR kp S0 s → (sdepth (plugL E.L l') ≤ S.depth ∨ Mt S r c) → TW S I K busy kp Φ c r (.«%;%» s f0) (plugL E.L l'))
    hE hf0 (Nat.le_refl _) h
  unfold WPA at this
  useI I, noHost
  refine this.mono ?_
  rintro z l' ⟨h1, h2, l1, rfl, h3⟩
  refine ⟨h1, fun h4 h5 => ?_⟩
  cases z; cases h2; exact h3 h4 h5

/-- 순차 구간이 끝난 자리에서 스레드 증명이 이어진다 -/
def Land (S : ConcSpec) {U : Type} [RA U] (I : Impl) (K : Nat → Meaning (GG S.A U)) (busy : Bz) (kp : Prop)
    (Φ : TR S.A U → state → List instr → Prop) (c : Option Cls) (r : TR S.A U) (f0 : frame) (E : Cx) (n : Nat) (S0 : store) (z : state) (b : List instr) : Prop :=
  state.wf z ∧ (KR kp S0 («$sof» z) → (sdepth (plug E [.«FRAME_%{%}%» n («$fof» z) b]) ≤ S.depth ∨ Mt S r c) →
    TW S I K busy kp Φ c r (.«%;%» («$sof» z) f0) (plug E [.«FRAME_%{%}%» n («$fof» z) b]))

theorem land_mk (hz : state.wf (.«%;%» S1 f)) (h : KR kp S0 S1 → TW S I K busy kp Φ c r (.«%;%» S1 f0) (plug E [.«FRAME_%{%}%» n f b])) :
    Land S I K busy kp Φ c r f0 E n S0 (.«%;%» S1 f) b := ⟨hz, fun h1 _ => h h1⟩

/-- 프레임이 바뀐 자리의 적격성도 넘긴다 -/
theorem land_mk' (hz : state.wf (.«%;%» S1 f)) (h : state.wf (.«%;%» S1 f) → KR kp S0 S1 → TW S I K busy kp Φ c r (.«%;%» S1 f0) (plug E [.«FRAME_%{%}%» n f b])) :
    Land S I K busy kp Φ c r f0 E n S0 (.«%;%» S1 f) b := ⟨hz, fun h1 _ => h hz h1⟩

/-- 껍질과 프레임 안의 순차 구간. 끝의 조건은 프레임 안의 상태와 목록으로 적는다. -/
theorem wpa_ctx {Ψ : state → List instr → Prop} {S1 : store} (hE : CxFits E dp S.depth) (hf0 : frame.wf f0) (hf : frame.wf f) (hd : 1 ≤ dp)
    (h : WPA I (Rd S kp r c S1 dp).down (fun z b => state.wf z ∧ Ψ z b) (.«%;%» S0 f) b) :
    WPA I (Rt S kp r c S1) (fun z l => state.wf z ∧ ∃ S' f' b', z = .«%;%» S' f0 ∧ l = plug E [.«FRAME_%{%}%» n f' b'] ∧ state.wf (.«%;%» S' f') ∧ Ψ (.«%;%» S' f') b')
      (.«%;%» S0 f0) (plug E [.«FRAME_%{%}%» n f b]) := by
  have hg : frame.wf (inFr f0 E) := inFr_wf hE hf0
  have := wpa_plug (R := Rt S kp r c S1) (Ψ := fun s l => ∃ f' b', l = E.V ++ [.«FRAME_%{%}%» n f' b'] ++ E.R ∧ state.wf (.«%;%» s f') ∧ Ψ (.«%;%» s f') b')
    (S0 := S0) (l := [.«FRAME_%{%}%» n f b]) hE hf0 (Nat.le_refl _) (by
      unfold WPA at *
      useI I, noHost
      refine wp_frame (R := Rd S kp r c S1 dp) hE.av hE.wv hE.wr hg (.inl hd) ?_ h S0 _ rfl hf
      rintro s' fi' b' ⟨hz', h'⟩
      have hs' : store.wf s' := by cases hz'; assumption
      exact .done ⟨.«%;%» hs' hg, rfl, _, _, rfl, hz', h'⟩)
  unfold WPA at *
  useI I, noHost
  refine this.mono ?_
  rintro ⟨S', f'⟩ l ⟨hw, h2, l', rfl, f2, b2, rfl, h3, h4⟩
  cases h2
  exact ⟨hw, _, _, _, rfl, rfl, h3, h4⟩

theorem tw_run (hE : CxFits E dp S.depth) (hf0 : frame.wf f0) (hf : frame.wf f) (hd : sdepth b + 1 ≤ dp)
    (h : WPA I (Rd S kp r c S0 dp).down (Land S I K busy kp Φ c r f0 E n S0) (.«%;%» S0 f) b) :
    TW S I K busy kp Φ c r (.«%;%» S0 f0) (plug E [.«FRAME_%{%}%» n f b]) := by
  refine tw_of_wp (S0 := S0) ?_ (.refl _ _) (.inl (hE.dep _ (by simpa [sdepth] using hd)))
  have := wpa_ctx (n := n) (Ψ := fun z b => KR kp S0 («$sof» z) → (sdepth (plug E [.«FRAME_%{%}%» n («$fof» z) b]) ≤ S.depth ∨ Mt S r c) →
    TW S I K busy kp Φ c r (.«%;%» («$sof» z) f0) (plug E [.«FRAME_%{%}%» n («$fof» z) b])) hE hf0 hf (by omega) h
  unfold WPA at this
  useI I, noHost
  refine this.mono ?_
  rintro z l ⟨h1, S', f', b', rfl, rfl, h2, h3⟩
  exact ⟨h1, h3⟩

/-- 함수가 끝난 자리: 부른 쪽으로 돌아간다 -/
theorem land_end {Q : store → List val → Prop} {z : state} (hE : CxFits E dp S.depth) (h1 : 1 ≤ dp) (hf0 : frame.wf f0) (h : FnEnd n Q z b)
    (hQ : ∀ S' vs, Q S' vs → store.wf S' → (∀ v ∈ vs, val.wf v) → TW S I K busy kp Φ c r (.«%;%» S' f0) (plug E (vs.map val.to_instr))) : Land S I K busy kp Φ c r f0 E n S0 z b := by
  obtain ⟨hz, ws, vs, hws, hvs, hl, hQ', hend⟩ := h
  refine ⟨hz, fun _ hd => ?_⟩
  cases z with
  | «%;%» S1 f1 =>
  have hs' : store.wf S1 := by cases hz; assumption
  have hf1 : frame.wf f1 := by cases hz; assumption
  have hg : frame.wf (inFr f0 E) := inFr_wf hE hf0
  have hzo : state.wf (.«%;%» S1 (inFr f0 E)) := .«%;%» hs' hg
  refine tw_of_wp (S0 := S1) ?_ (.refl _ _) hd
  have h2 : WPA I (Rd S kp r c S1 dp) (fun z l' => state.wf z ∧ «$fof» z = inFr f0 E ∧ (KR kp S1 («$sof» z) → (sdepth (plugL E.L l') ≤ S.depth ∨ Mt S r c) →
      TW S I K busy kp Φ c r (.«%;%» («$sof» z) f0) (plugL E.L l'))) (.«%;%» S1 (inFr f0 E)) (E.V ++ [.«FRAME_%{%}%» n f1 b] ++ E.R) := by
    unfold WPA
    useI I, noHost
    have hk : WPK (Rd S kp r c S1 dp) (fun z l' => state.wf z ∧ «$fof» z = inFr f0 E ∧ (KR kp S1 («$sof» z) → (sdepth (plugL E.L l') ≤ S.depth ∨ Mt S r c) →
      TW S I K busy kp Φ c r (.«%;%» («$sof» z) f0) (plugL E.L l')))
        (.«%;%» S1 (inFr f0 E)) (E.V ++ vs.map val.to_instr ++ E.R) := .done ⟨hzo, rfl, fun _ _ => hQ _ _ hQ' hs' hvs⟩
    rcases hend with rfl | ⟨instrs, hins, rfl⟩
    · exact wp_frame_vals hzo hE.av hE.wv hE.wr hf1 hvs hl hk
    · exact wp_return_frame hzo hE.av hE.wv hE.wr hf1 hws hvs hins hl hk
  have := wpa_plug (R := Rt S kp r c S1) (Ψ := fun s l' => KR kp S1 s → (sdepth (plugL E.L l') ≤ S.depth ∨ Mt S r c) → TW S I K busy kp Φ c r (.«%;%» s f0) (plugL E.L l'))
    (S0 := S1) (l := [.«FRAME_%{%}%» n f1 b]) hE hf0 (Nat.le_refl _) h2
  unfold WPA at this
  useI I, noHost
  refine this.mono ?_
  rintro z l' ⟨h1, h2, l1, rfl, h3⟩
  refine ⟨h1, fun h4 h5 => ?_⟩
  cases z; cases h2; exact h3 h4 h5

/-! ## 함수로 들어가기 -/

/-- `args; ref.func_addr a; call_ref`에서 본문으로 -/
theorem tw_enter_fn {a : addr} {yy : typeuse} {fi : funcinst} {x : idx} {ts : List valtype} {body : List instr} {t1 t2 : List valtype} {ds : List (Option val)}
    {args : List val} (hE : CxFits E dp S.depth) (hF : FnFacts fi x ts body t1 t2 ds) (hS : store.wf S0) (hf0 : frame.wf f0) (hfi : S0.FUNCS[a]? = some fi) (hyy : typeuse.wf yy)
    (hargs : ∀ v ∈ args, val.wf v) (hl : args.length = t1.length) (hd : 1 ≤ dp)
    (h : state.wf (.«%;%» S0 (callFrame fi args ds)) →
      TW S I K busy kp Φ c r (.«%;%» S0 f0) (plug E [.«FRAME_%{%}%» t2.length (callFrame fi args ds) [.«LABEL_%{%}%» t2.length [] body]])) :
    TW S I K busy kp Φ c r (.«%;%» S0 f0) (plug E (args.map val.to_instr ++ [.«REF.FUNC_ADDR» a, .CALL_REF yy])) := by
  have hf : frame.wf (callFrame fi args ds) := by
    useI I, noHost
    exact callFrame_wf (args := args) hF.hfiw hargs hF.hdsw
  refine tw_in hE hf0 (by rw [sdepth_append]; simp [sdepth]) ?_
  have h := h (.«%;%» hS hf)
  have hg : frame.wf (inFr f0 E) := inFr_wf hE hf0
  obtain ⟨W, hW, hWw⟩ := vals_of_allVal hE.av hE.wv
  unfold WPA
  useI I, noHost
  have := wp_call_ref (R := Rd S kp r c S0 dp) (Φ := fun z l' => state.wf z ∧ «$fof» z = inFr f0 E ∧ (KR kp S0 («$sof» z) → (sdepth (plugL E.L l') ≤ S.depth ∨ Mt S r c) →
      TW S I K busy kp Φ c r (.«%;%» («$sof» z) f0) (plugL E.L l')))
    (z := .«%;%» S0 (inFr f0 E)) (W := W) (rest := E.R) (.«%;%» hS hg) hWw hargs hE.wr hyy (by simpa [«$s», «$store»] using hfi) hF.hfiw hF.hcode hF.hexp hF.ht1 hF.ht2 hF.hts hF.hx
    hF.hbody hl hF.h1 hF.h2 hF.hds hf hF.hflat (.inl hd) (.done ⟨.«%;%» hS hg, rfl, fun _ _ => by rw [← hW]; simpa [plug] using h⟩)
  rw [hW]
  simpa using this

/-- `args; call x`에서 본문으로 -/
theorem tw_call_fn {a : addr} {fi : funcinst} {x y : idx} {ts : List valtype} {body : List instr} {t1 t2 : List valtype} {ds : List (Option val)}
    {args : List val} (hE : CxFits E dp S.depth) (hF : FnFacts fi x ts body t1 t2 ds) (hS : store.wf S0) (hf0 : frame.wf f0) (hy : idx.wf y) (hx : (inFr f0 E).MODULE.FUNCS[uval y]? = some a)
    (hfi : S0.FUNCS[a]? = some fi) (hargs : ∀ v ∈ args, val.wf v) (hl : args.length = t1.length) (hd : 1 ≤ dp)
    (h : state.wf (.«%;%» S0 (callFrame fi args ds)) →
      TW S I K busy kp Φ c r (.«%;%» S0 f0) (plug E [.«FRAME_%{%}%» t2.length (callFrame fi args ds) [.«LABEL_%{%}%» t2.length [] body]])) :
    TW S I K busy kp Φ c r (.«%;%» S0 f0) (plug E (args.map val.to_instr ++ [.CALL y])) := by
  have hyy : typeuse.wf (deftype.to_typeuse fi.TYPE) := typeuse_wf_of hF.hfiw
  have hg : frame.wf (inFr f0 E) := inFr_wf hE hf0
  have hz : state.wf (.«%;%» S0 (inFr f0 E)) := .«%;%» hS hg
  refine tw_in hE hf0 (by rw [sdepth_append]; simp [sdepth]) ?_
  have k := tw_enter_fn (S := S) (I := I) (K := K) (busy := busy) (kp := kp) (Φ := Φ) (c := c) (r := r) (args := args) hE hF hS hf0 hfi hyy hargs hl hd h
  unfold WPA
  useI I, noHost
  have := wp_ops_e (R := Rd S kp r c S0 dp) (Φ := fun z l' => state.wf z ∧ «$fof» z = inFr f0 E ∧ (KR kp S0 («$sof» z) → (sdepth (plugL E.L l') ≤ S.depth ∨ Mt S r c) →
      TW S I K busy kp Φ c r (.«%;%» («$sof» z) f0) (plugL E.L l')))
    (z := .«%;%» S0 (inFr f0 E)) (V := E.V ++ args.map val.to_instr) (rest := E.R) (ops := []) (i := .CALL y) (k := 0) (by simp) rfl hz (allVal_append.mpr ⟨hE.av, allVal_map args⟩)
    (wfL_append.mpr ⟨hE.wv, wfL_vals hargs⟩) hE.wr rfl (by simp) (by simp) (.CALL hy) ?_ ?_
  · simpa using this
  · have hr : WfL [instr.«REF.FUNC_ADDR» a, .CALL_REF (deftype.to_typeuse fi.TYPE)] := by
      simp only [WfL, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨.«REF.FUNC_ADDR», .CALL_REF hyy⟩
    refine ⟨.«%;%» S0 (inFr f0 E), _, «Base.CALL.sound» (.r_call (a := a) ?_ hz hy ?_ ?_ ?_ hz ?_ hr), hz, hr⟩
    · simp [«$s», «$store», hfi, bind, Option.bind]
    · have := (List.getElem?_eq_some_iff.mp hfi).1; simp [«$s», «$store», this]
    · have := (List.getElem?_eq_some_iff.mp hx).1; cases y; simp [uval] at this; simp [«$f», «$frame», this]
    · cases y; simp [uval] at hx; simp [«$f», «$frame», hx, bind, Option.bind]
    · simp [cfgL, instr.wf.CALL hy]
  · intro V2 z' l'' hb
    obtain ⟨a', fi', rfl, rfl, h1, h2, rfl⟩ := base_call hb
    refine ⟨rfl, fun _ => ⟨keep_refl _, .done ⟨hz, rfl, fun _ _ => ?_⟩⟩⟩
    have e1 : a' = a := Option.some.inj ((show (inFr f0 E).MODULE.FUNCS[uval y]? = some a' from h1).symm.trans hx)
    subst e1
    have e2 : fi' = fi := Option.some.inj ((show S0.FUNCS[a']? = some fi' from h2).symm.trans hfi)
    subst e2
    have e3 : (E.V ++ args.map val.to_instr).take ((E.V ++ args.map val.to_instr).length - 0) = E.V ++ args.map val.to_instr := List.take_of_length_le (by omega)
    rw [e3]
    simpa [plug] using k

/-- 도는 함수 안의 `call`: 부른 자리를 덧붙여 본문으로 들어간다 -/
theorem tw_call {a : addr} {fi : funcinst} {x y : idx} {ts : List valtype} {body : List instr} {t1 t2 : List valtype} {ds : List (Option val)}
    (E' : List Lay) (V R : List instr) (args : List val) (dq : Nat) (hE : CxFits E dp S.depth) (hE' : CxFitsL (.fr n f [] [] :: E') dq dp) (hV : AllVal V) (wV : WfL V) (wR : WfL R) (dR : sdepth R ≤ dq)
    (hb : b = plugL E' (V ++ (args.map val.to_instr ++ [.CALL y]) ++ R))
    (hF : FnFacts fi x ts body t1 t2 ds) (hS : store.wf S0) (hf0 : frame.wf f0) (hy : idx.wf y) (hx : (inFrL f E').MODULE.FUNCS[uval y]? = some a)
    (hfi : S0.FUNCS[a]? = some fi) (hargs : ∀ v ∈ args, val.wf v) (hl : args.length = t1.length) (hd : 1 ≤ dq)
    (h : CxFits (E.push n f E' V R) dq S.depth → state.wf (.«%;%» S0 (callFrame fi args ds)) →
      TW S I K busy kp Φ c r (.«%;%» S0 f0) (plug (E.push n f E' V R) [.«FRAME_%{%}%» t2.length (callFrame fi args ds) [.«LABEL_%{%}%» t2.length [] body]])) :
    TW S I K busy kp Φ c r (.«%;%» S0 f0) (plug E [.«FRAME_%{%}%» n f b]) := by
  subst hb
  have hE2 := hE.push hE' hV wV wR dR
  have := tw_call_fn (args := args) hE2 hF hS hf0 hy (by rw [inFr_push]; exact hx) hfi hargs hl hd (h hE2)
  rwa [plug_push] at this

/-- 부른 함수가 돌아온 자리 -/
theorem tw_back {E' : List Lay} {V R l : List instr} (h : TW S I K busy kp Φ c r (.«%;%» S0 f0) (plug E [.«FRAME_%{%}%» n f (plugL E' (V ++ l ++ R))])) :
    TW S I K busy kp Φ c r (.«%;%» S0 f0) (plug (E.push n f E' V R) l) := by rw [plug_push]; exact h

/-! ## 자기 것에 대한 원자 명령 -/

theorem atomAt_fp {F : frame} {l : List instr} {y : ILoc} {rd wr} (h : AtomAt F l y rd wr) : ∀ x ∈ fpF F l, AccY x →
    (∃ w, x = .mem (some y.a) (some y.off) y.len w) ∨ (∀ a ea n w, x ≠ .mem a ea n w) := by
  intro x hx _
  cases h
  case' cas => rename_i h1 h2 h3 h4 _
  case' load => rename_i h1 h2 h3 h4
  case' store => rename_i h1 h2 h3 h4
  case' rmw => rename_i h1 h2 h3 h4
  all_goals
    rw [fpF_focus h1] at hx
    simp only [fpP, h2, h3, h4, List.mem_cons, List.not_mem_nil, or_false] at hx
    (repeat' rcases hx with hx | hx) <;> (try subst hx) <;> first | exact .inl ⟨_, rfl⟩ | exact .inr (by simp)

theorem tw_own {F : frame} {l : List instr} {y : ILoc} {rd : Bool} {wr : List byte → Bool} {W : List byte → List byte} {R : List byte → List instr}
    (h : AtF I F l y rd wr W R) (hS : store.wf S0) (hF : frame.wf F) (hsh : Shr S0 y.a) (hb : y.off + y.len ≤ (bytesOf S0 y.a).length)
    (hπ : ∀ k, inY y k → r.π (y.a, k) = some 1) (hd : sdepth (R (slice (bytesOf S0 y.a) y.off y.len)) ≤ S.depth)
    (k : state.wf (.«%;%» (putB S0 y.a y.off (W (slice (bytesOf S0 y.a) y.off y.len))) F) →
      TW S I K busy kp Φ c r (.«%;%» (putB S0 y.a y.off (W (slice (bytesOf S0 y.a) y.off y.len))) F) (R (slice (bytesOf S0 y.a) y.off y.len))) :
    TW S I K busy kp Φ c r (.«%;%» S0 F) l := by
  obtain ⟨h1, h2⟩ := h.step S0 hS hb
  refine tw_plain ⟨.inl (h.act S0 hS hb), fun x hx => ?_, h1, fun z' l' hs => ?_⟩
  · have hx' : x ∈ fpF F l := hx
    have hy := h.acc x hx'
    rcases atomAt_fp h.aa x hx' hy with ⟨w, rfl⟩ | hn
    · exact .inr fun k h3 h4 _ => ⟨1, hπ k ⟨h3, h4⟩, fun _ => rfl⟩
    · cases x with
      | mem a ea n w => exact (hn a ea n w rfl).elim
      | al ea n => cases ea <;> exact hy
      | wild => exact hy.elim
      | _ => trivial
  · obtain ⟨rfl, rfl, h3⟩ := h2 z' l' hs
    have hz : state.wf (.«%;%» (putB S0 y.a y.off (W (slice (bytesOf S0 y.a) y.off y.len))) F) := .«%;%» h3 hF
    exact ⟨hz, .of_virt (putB_virt hsh (by rw [h.wlen _ (slice_len hb)]; exact hb)), .inl hd, k hz⟩

/-! ## 명령마다: 메모리 꼴(`smemSet`, `sld`)로 -/

variable {g : frame} {V0 : List instr} {t : Inn} {so : Option sz} {x : memidx} {ao : memarg} {k m a : Nat} {k' : List instr → List instr} {F : frame} {l : List instr}

theorem sld_slice (hx : maddr g x = some a) (S : store) (o k : Nat) : ldv (slice (bytesOf S a) o k) = sld k S g.MODULE x o := by
  unfold sld slice; rw [smbytes_bytesOf hx]

/-- 자기 것에 비교 교환 -/
theorem tw_own_cas {e v : Nat} (hS : store.wf S0) (hF : frame.wf F) (hl : WfL l) (hx : maddr g x = some a) (hs : AtS t so ao k m)
    (hfo : focus F l = some (g, V0 ++ [.CONST .I32 (uN.«%» m), .CONST (Inn.to_numtype t) (cn t e), .CONST (Inn.to_numtype t) (cn t v)], .«ATOMIC.CMPXCHG» t so x ao, k'))
    (he : e < 2 ^ (8 * k)) (hv : v < 2 ^ wd t) (hsh : Shr S0 a) (hb : m + uval ao.OFFSET + k ≤ (smbytes S0 g.MODULE x).length)
    (hπ : ∀ i, inY ⟨a, m + uval ao.OFFSET, k⟩ i → r.π (a, i) = some 1)
    (hd : ∀ v, sdepth (k' (V0 ++ [.CONST (Inn.to_numtype t) (cn t v)])) ≤ S.depth)
    (ok : sld k S0 g.MODULE x (m + uval ao.OFFSET) = e → state.wf (.«%;%» (smemSet S0 g.MODULE x (m + uval ao.OFFSET) (leb k v)) F) →
      TW S I K busy kp Φ c r (.«%;%» (smemSet S0 g.MODULE x (m + uval ao.OFFSET) (leb k v)) F) (k' (V0 ++ [.CONST (Inn.to_numtype t) (cn t e)])))
    (no : sld k S0 g.MODULE x (m + uval ao.OFFSET) ≠ e →
      TW S I K busy kp Φ c r (.«%;%» S0 F) (k' (V0 ++ [.CONST (Inn.to_numtype t) (cn t (sld k S0 g.MODULE x (m + uval ao.OFFSET)))]))) :
    TW S I K busy kp Φ c r (.«%;%» S0 F) l := by
  rw [smbytes_bytesOf hx] at hb
  have hsl : (slice (bytesOf S0 a) (m + uval ao.OFFSET) k).length = k := slice_len hb
  refine tw_own (atF_cas hF hl hx hs hfo (Nat.lt_of_lt_of_le he (Nat.pow_le_pow_right (by decide) hs.le)) hv) hS hF hsh hb hπ (hd _) ?_
  simp only [sld_slice hx, casw, Nat.mod_eq_of_lt he]
  split
  · rename_i h1
    rw [← smemSet_putB hx (by rw [leb_length]; exact hb) (by rw [leb_length]; exact hs.pos), h1]
    exact ok h1
  · rename_i h1
    rw [putB_id (by rw [hsl]; exact hb)]
    exact fun _ => no h1

/-- 자기 것에 읽고 고쳐 쓰기 -/
theorem tw_own_rmw {v : Nat} {op : atomicop} (hS : store.wf S0) (hF : frame.wf F) (hl : WfL l) (hx : maddr g x = some a) (hs : AtS t so ao k m)
    (hfo : focus F l = some (g, V0 ++ [.CONST .I32 (uN.«%» m), .CONST (Inn.to_numtype t) (cn t v)], .«ATOMIC.RMW» t so op x ao, k'))
    (hv : v < 2 ^ wd t) (hsh : Shr S0 a) (hb : m + uval ao.OFFSET + k ≤ (smbytes S0 g.MODULE x).length)
    (hπ : ∀ i, inY ⟨a, m + uval ao.OFFSET, k⟩ i → r.π (a, i) = some 1)
    (hd : ∀ v, sdepth (k' (V0 ++ [.CONST (Inn.to_numtype t) (cn t v)])) ≤ S.depth)
    (ok : state.wf (.«%;%» (smemSet S0 g.MODULE x (m + uval ao.OFFSET) (leb k (aop t op (sld k S0 g.MODULE x (m + uval ao.OFFSET)) v))) F) →
      TW S I K busy kp Φ c r (.«%;%» (smemSet S0 g.MODULE x (m + uval ao.OFFSET) (leb k (aop t op (sld k S0 g.MODULE x (m + uval ao.OFFSET)) v))) F)
        (k' (V0 ++ [.CONST (Inn.to_numtype t) (cn t (sld k S0 g.MODULE x (m + uval ao.OFFSET)))]))) :
    TW S I K busy kp Φ c r (.«%;%» S0 F) l := by
  rw [smbytes_bytesOf hx] at hb
  refine tw_own (atF_rmw hF hl hx hs hfo hv) hS hF hsh hb hπ (hd _) ?_
  simp only [sld_slice hx]
  rw [← smemSet_putB hx (by rw [leb_length]; exact hb) (by rw [leb_length]; exact hs.pos)]
  exact ok

/-- 자기 것에 원자 쓰기 -/
theorem tw_own_store {v : Nat} (hS : store.wf S0) (hF : frame.wf F) (hl : WfL l) (hx : maddr g x = some a) (hs : AtS t so ao k m)
    (hfo : focus F l = some (g, V0 ++ [.CONST .I32 (uN.«%» m), .CONST (Inn.to_numtype t) (cn t v)], .«ATOMIC.STORE» t so x ao, k'))
    (hv : v < 2 ^ wd t) (hsh : Shr S0 a) (hb : m + uval ao.OFFSET + k ≤ (smbytes S0 g.MODULE x).length)
    (hπ : ∀ i, inY ⟨a, m + uval ao.OFFSET, k⟩ i → r.π (a, i) = some 1) (hd : sdepth (k' V0) ≤ S.depth)
    (ok : state.wf (.«%;%» (smemSet S0 g.MODULE x (m + uval ao.OFFSET) (leb k v)) F) →
      TW S I K busy kp Φ c r (.«%;%» (smemSet S0 g.MODULE x (m + uval ao.OFFSET) (leb k v)) F) (k' V0)) :
    TW S I K busy kp Φ c r (.«%;%» S0 F) l := by
  rw [smbytes_bytesOf hx] at hb
  refine tw_own (atF_store hF hl hx hs hfo hv) hS hF hsh hb hπ hd ?_
  rw [← smemSet_putB hx (by rw [leb_length]; exact hb) (by rw [leb_length]; exact hs.pos)]
  exact ok

/-- 깨운 뒤의 자원 -/
def payR (r : TR S.A U) : Option Nat → TR S.A U
  | none => r
  | some ι => r.owe (r.debt.filter (· ≠ ι))

/-- 깨우기: 깨운 수는 무엇이든 될 수 있다. 불변식 `ι`의 위치에서 하나 이상 깨우면 그 빚을 갚는다. -/
theorem tw_wake {kk : Nat} {pay : Option Nat} (hx : maddr g x = some a) (hsh : Shr S0 a)
    (hfo : focus F l = some (g, V0 ++ [.CONST .I32 (uN.«%» m), .CONST .I32 (uN.«%» kk)], .«MEMORY.ATOMIC.NOTIFY» x ao, k'))
    (hb : m + uval ao.OFFSET + 4 ≤ (smbytes S0 g.MODULE x).length) (hal : (m + uval ao.OFFSET) % 4 = 0)
    (hd : ∀ v, sdepth (k' (V0 ++ [.CONST .I32 (uN.«%» v)])) ≤ S.depth) (hkk : kk < 2 ^ 32)
    (hpay : ∀ ι, pay = some ι → 1 ≤ kk ∧ ∃ n cb, r.kn ι = some (⟨a, m + uval ao.OFFSET, n⟩, cb))
    (ok : ∀ j, j ≤ kk → TW S I K busy kp Φ c (payR r pay) (.«%;%» S0 F) (k' (V0 ++ [.CONST .I32 (uN.«%» j)]))) :
    TW S I K busy kp Φ c r (.«%;%» S0 F) l := by
  rw [smbytes_bytesOf hx] at hb
  have e : ∀ j, j ≤ kk → mkuN 32 j = uN.«%» j := fun j hj => by unfold mkuN; rw [Nat.mod_eq_of_lt (by omega)]
  refine tw_notify ⟨g, _, V0, x, ao, k', .I32, uN.«%» m, uN.«%» kk, a, hfo, rfl, hx, hsh, by simpa [numNat, uNval, ← uNval_uval] using hb, by simpa [numNat, uNval, ← uNval_uval] using hal,
    payR r pay, ?_, fun j hj => by rw [e j hj]; exact ⟨.inl (hd j), ok j hj⟩⟩
  cases pay with
  | none => exact .inl rfl
  | some ι =>
    obtain ⟨h1, n, cb, h2⟩ := hpay ι rfl
    exact .inr ⟨h1, ι, _, cb, h2, rfl, by simp [numNat, uNval, ← uNval_uval], rfl⟩

end
end Jeongbon.Logic.Conc
