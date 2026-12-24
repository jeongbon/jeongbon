import Jeongbon.Assemble.HW
import Jeongbon.Assemble.Verify
import Jeongbon.Elab.Go

/-!
# 바깥 함수를 부르는 코드의 조립 규칙 (무신뢰, design.md 8.12의 2)

- `hw_label`, `hw_frame`: 안쪽에서 보인 것을 바깥 문맥으로 올린다.
- `HCon`: 세상까지 말하는 함수 계약. 바깥 함수(`hcon_host`)와, 안에서 바깥을 부르는 함수(`hcon_of_body`)를 같은 꼴로 다룬다.
- `hw_call`: 어느 문맥 안에서든 `call x`를 계약 하나로 넘는다.
- `hw_loop`: 바깥을 부르는 루프. 머리에서 불변식을 세우고 줄어드는 양으로 귀납한다.
-/

namespace Jeongbon.Assemble
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Logic.Conc Jeongbon.Wasm.ScDrf Jeongbon.Rules Jeongbon.Elab
set_option linter.unusedSectionVars false
universe u

/-! ## 바깥 자리를 문맥으로 올리기 -/

theorem focusAt_vals {F : frame} : ∀ {V : List instr} (acc l : List instr), AllVal V → focusAt F acc (V ++ l) = focusAt F (acc ++ V) l
  | [], acc, l, _ => by simp
  | v :: V, acc, l, h => by
    rw [List.cons_append, focusAt_val (h v (.head _)), focusAt_vals _ _ fun x hx => h x (.tail _ hx)]; simp

theorem _root_.Jeongbon.Logic.AtHost.layer {F G : frame} {b V rest : List instr} {fa fi t1 t2 args K} {j : instr} (A : AtHost G b fa fi t1 t2 args K) (hF : frame.wf F)
    (hj : inner F j = some (G, b)) (hjv : isValI j = false) (hVa : AllVal V) (hw : WfL (V ++ [j] ++ rest)) :
    AtHost F (V ++ [j] ++ rest) fa fi t1 t2 args (fun r => V ++ [putIn j (K r)] ++ rest) := by
  obtain ⟨g, V0, yy, k, hfo, rfl⟩ := A.red
  refine ⟨⟨g, V0, yy, fun x => V ++ [putIn j (k x)] ++ rest, ?_, rfl⟩, hF, hw, A.fiw, A.code, A.exp, A.w1, A.w2, A.len, A.l1, A.l2⟩
  unfold focus at *
  rw [List.append_assoc, focusAt_vals _ _ hVa, List.nil_append, List.singleton_append]
  rcases focusAt_nv (F := F) (acc := V) (r := rest) hjv with ⟨G', b', g1, vs1, j1, k1, h1, h2, h3⟩ | ⟨h1, -⟩
  · rw [hj] at h1; simp only [Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    rw [hfo] at h2; simp only [Option.some.injEq, Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h2
    rw [h3]; simp
  · rw [h1 _ _ hj] at hfo; cases hfo

section
variable {I : Impl} {S : HostT.{u}} {names : Nat → Option String} {R : Foot} {Φ Ψ : S.W → state → List instr → Prop} {w : S.W} {V rest c : List instr} {k : n}

theorem hw_label (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest) (hc : WfL c)
    (hk : ∀ w z b, Ψ w z b → HW I S names R Φ w z (V ++ [.«LABEL_%{%}%» k c b] ++ rest)) {z : state} {b : List instr}
    (h : HW I S names R Ψ w z b) : HW I S names R Φ w z (V ++ [.«LABEL_%{%}%» k c b] ++ rest) := by
  refine HW.coind (fun w z l => ∃ b, l = V ++ [.«LABEL_%{%}%» k c b] ++ rest ∧ HW I S names R Ψ w z b) ?_ ⟨b, rfl, h⟩
  rintro w z _ ⟨b, rfl, h⟩
  have h1 := h.unfold
  unfold HWF WPA at *
  useI I, noHost
  refine wp_label hVa hV hrest hc ?_ h1
  rintro z b (h2 | h2)
  · refine WPK.mono (fun z l h3 => ?_) (hk w z b h2).unfold
    exact h3.imp id (HostAt.mono fun _ _ _ h4 => .inr h4)
  · refine .done (.inr ?_)
    obtain ⟨s, F, fa, fi, nm, t1, t2, args, K, rfl, a1, a2, a3, a4, a7⟩ := h2
    refine ⟨s, F, fa, fi, nm, t1, t2, args, _, rfl, a1.layer (j := .«LABEL_%{%}%» k c b) a1.wfF rfl rfl hVa ?_, a2, a3, a4, S.mono ?_ a7⟩
    · exact wfL_append.mpr ⟨wfL_append.mpr ⟨hV, wf_one (.«LABEL_%{%}%» hc a1.wfl)⟩, hrest⟩
    · intro w' s' vs h3; exact .inl ⟨_, rfl, h3⟩

theorem hw_frame {fo : frame} (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest) (hfo : frame.wf fo) (hd : 1 ≤ R.dep ∨ R.trap)
    (hk : ∀ w s f b, Ψ w (.«%;%» s f) b → HW I S names R Φ w (.«%;%» s fo) (V ++ [.«FRAME_%{%}%» k f b] ++ rest)) {s : store} {f : frame} {b : List instr}
    (hf : frame.wf f) (h : HW I S names R.down Ψ w (.«%;%» s f) b) : HW I S names R Φ w (.«%;%» s fo) (V ++ [.«FRAME_%{%}%» k f b] ++ rest) := by
  refine HW.coind (fun w z l => ∃ s f b, z = .«%;%» s fo ∧ l = V ++ [.«FRAME_%{%}%» k f b] ++ rest ∧ frame.wf f ∧ HW I S names R.down Ψ w (.«%;%» s f) b) ?_ ⟨s, f, b, rfl, rfl, hf, h⟩
  rintro w _ _ ⟨s, f, b, rfl, rfl, hf, h⟩
  have h1 := h.unfold
  unfold HWF WPA at *
  useI I, noHost
  refine wp_frame hVa hV hrest hfo hd ?_ h1 s f rfl hf
  rintro s f b (h2 | h2)
  · refine WPK.mono (fun z l h3 => ?_) (hk w s f b h2).unfold
    exact h3.imp id (HostAt.mono fun _ _ _ h4 => .inr h4)
  · refine .done (.inr ?_)
    obtain ⟨s, F, fa, fi, nm, t1, t2, args, K, e, a1, a2, a3, a4, a7⟩ := h2
    injection e with e1 e2; subst e1; subst e2
    refine ⟨s, fo, fa, fi, nm, t1, t2, args, _, rfl, a1.layer (j := .«FRAME_%{%}%» k f b) hfo rfl rfl hVa ?_, a2, a3, a4, S.mono ?_ a7⟩
    · exact wfL_append.mpr ⟨wfL_append.mpr ⟨hV, wf_one (.«FRAME_%{%}%» a1.wfF a1.wfl)⟩, hrest⟩
    · intro w' s' vs h3; exact .inl ⟨_, _, _, rfl, rfl, a1.wfF, h3⟩
end

/-! ## 문맥 -/

/-- `K`는 프레임 `F` 안에서 프레임 `g`의 자리에 구멍이 난 문맥이다. `d`는 지나온 프레임 수. -/
inductive Ctx : frame → frame → (List instr → List instr) → Nat → Prop
  | hole {F} : Ctx F F id 0
  | label {F g K d V rest n c} : AllVal V → WfL V → WfL rest → WfL c → Ctx F g K d → Ctx F g (fun x => V ++ [.«LABEL_%{%}%» n c (K x)] ++ rest) d
  | frame {F f g K d V rest n} : AllVal V → WfL V → WfL rest → frame.wf f → Ctx f g K d → Ctx F g (fun x => V ++ [.«FRAME_%{%}%» n f (K x)] ++ rest) (d + 1)

/-- 핸들러 문맥 없이 redex까지 내려간다 -/
def noHandler : List instr → Bool
  | [] => true
  | .«HANDLER_%{%}%» _ _ _ :: _ => false
  | .«LABEL_%{%}%» _ _ b :: r => noHandler b && noHandler r
  | .«FRAME_%{%}%» _ _ b :: r => noHandler b && noHandler r
  | _ :: r => noHandler r

theorem noHandler_cons {i : instr} {r : List instr} (h : noHandler (i :: r) = true) : noHandler r = true := by
  cases i <;> simp_all [noHandler]

theorem ctx_of_focusAt : ∀ (l : List instr) {F g : frame} {acc vs : List instr} {i : instr} {k : List instr → List instr},
    focusAt F acc l = some (g, vs, i, k) → AllVal acc → WfL acc → WfL l → noHandler l = true →
    ∃ K r d, Ctx F g K d ∧ WfL r ∧ acc ++ l = K (vs ++ [i] ++ r) ∧ (∀ x, k x = K (x ++ r)) ∧ d ≤ sdepth l
  | [], F, g, acc, vs, i, k, h, _, _, _, _ => by rw [focusAt_allVal fun _ h => by cases h] at h; cases h
  | j :: r, F, g, acc, vs, i, k, h, ha, hw, hl, hn => by
    have hj : instr.wf j := hl j (.head _)
    have hr : WfL r := fun x hx => hl x (.tail _ hx)
    cases hv : isValI j with
    | true =>
      rw [focusAt_val hv] at h
      obtain ⟨K, r1, d, h1, h2, h3, h4, h5⟩ := ctx_of_focusAt r h (allVal_append.mpr ⟨ha, by intro x hx; simp at hx; subst hx; exact hv⟩)
        (wfL_append.mpr ⟨hw, by intro v hv; simp only [List.mem_singleton] at hv; subst hv; exact hj⟩) hr (noHandler_cons hn)
      exact ⟨K, r1, d, h1, h2, by simpa using h3, h4, by rw [sdepth_cons]; omega⟩
    | false =>
      rcases focusAt_nv (F := F) (acc := acc) (r := r) hv with ⟨G, b, g1, vs1, j1, k1, h1, h2, h3⟩ | ⟨h1, h2⟩
      · have := inner_size h1
        rw [h3] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        cases j <;> simp only [inner, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h1 <;> obtain ⟨rfl, rfl⟩ := h1
        case «LABEL_%{%}%» n c b =>
          simp only [noHandler, Bool.and_eq_true] at hn
          obtain ⟨hc, hb⟩ : WfL c ∧ WfL b := by cases hj; exact ⟨‹_›, ‹_›⟩
          obtain ⟨K, r1, d, g1, g2, g3, g4, g5⟩ := ctx_of_focusAt b h2 (acc := []) (by intro _ h; cases h) (by intro _ h; cases h) hb hn.1
          refine ⟨_, r1, d, .label (n := n) ha hw hr hc g1, g2, ?_, fun x => ?_, by simp only [sdepth]; omega⟩
          · rw [← g3]; simp
          · simp only [putIn, g4]; simp
        case «FRAME_%{%}%» n G b =>
          simp only [noHandler, Bool.and_eq_true] at hn
          obtain ⟨hf, hb⟩ : frame.wf G ∧ WfL b := by cases hj; exact ⟨‹_›, ‹_›⟩
          obtain ⟨K, r1, d, g1, g2, g3, g4, g5⟩ := ctx_of_focusAt b h2 (acc := []) (by intro _ h; cases h) (by intro _ h; cases h) hb hn.1
          refine ⟨_, r1, d + 1, .frame (n := n) ha hw hr hf g1, g2, ?_, fun x => ?_, by simp only [sdepth]; omega⟩
          · rw [← g3]; simp
          · simp only [putIn, g4]; simp
        case «HANDLER_%{%}%» => simp [noHandler] at hn
      · rw [h2] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        exact ⟨id, r, 0, .hole, hr, by simp, fun x => rfl, Nat.zero_le _⟩
termination_by l => sizeOf l

section
variable {I : Impl} {S : HostT.{u}} {names : Nat → Option String} {T : Prop} {Φ : S.W → state → List instr → Prop} {w : S.W}

/-- 구멍 자리에서 보인 것을 문맥 전체로 -/
theorem hw_ctx {F g : frame} {K : List instr → List instr} {d : Nat} (hc : Ctx F g K d) : ∀ {D : Nat} {Φ : S.W → state → List instr → Prop} {Ψ : S.W → store → List instr → Prop} {w : S.W} {s : store} {l : List instr},
    frame.wf F → (d ≤ D ∨ T) → HW I S names (Ft T (D - d)) (fun w z l => ∃ s, z = .«%;%» s g ∧ Ψ w s l) w (.«%;%» s g) l →
    (∀ w s l, Ψ w s l → HW I S names (Ft T D) Φ w (.«%;%» s F) (K l)) → HW I S names (Ft T D) Φ w (.«%;%» s F) (K l) := by
  induction hc with
  | hole =>
    intro D Φ Ψ w s l hF hd h hk
    have h0 : HW I S names (Ft T D) (fun w z l => ∃ s, z = .«%;%» s _ ∧ Ψ w s l) w (.«%;%» s _) l := h
    refine HW.coind (fun w z l => HW I S names (Ft T D) (fun w z l => ∃ s, z = .«%;%» s _ ∧ Ψ w s l) w z l) (fun w z l h => ?_) h0
    refine wpa_bind (fun z l h1 => ?_) h.unfold
    rcases h1 with ⟨s, rfl, h1⟩ | h1
    · exact (hk _ _ _ h1).unfold.mono fun _ _ _ h => .inr h
    · exact wpa_done (.inr (h1.mono fun _ _ _ h => .inl h))
  | @label F g K0 d V rest n c h1 h2 h3 h4 _ ih =>
    intro D Φ Ψ w s l hF hd h hk
    refine hw_label (Ψ := fun w z b => ∃ s l, z = .«%;%» s _ ∧ b = K0 l ∧ Ψ w s l) h1 h2 h3 h4 ?_ (ih (Ψ := Ψ) hF hd h fun w s l h => hw_done ⟨s, l, rfl, rfl, h⟩)
    rintro w _ _ ⟨s, l, rfl, rfl, h⟩
    exact hk w s l h
  | @frame F f g K d V rest n h1 h2 h3 h4 _ ih =>
    intro D Φ Ψ w s l hF hd h hk
    refine hw_frame (R := Ft T D) (Ψ := fun w z b => ∃ s l, z = .«%;%» s f ∧ b = K l ∧ Ψ w s l) h1 h2 h3 hF (hd.imp (fun (h : d + 1 ≤ D) => (show 1 ≤ D by omega)) id) ?_ h4
      (ih (D := D - 1) (Ψ := Ψ) h4 (hd.imp (fun h => by omega) id) (by rw [show D - 1 - d = D - (d + 1) by omega]; exact h) fun w s l h => hw_done ⟨s, l, rfl, rfl, h⟩)
    rintro w s f' _ ⟨s', l, e, rfl, h⟩
    injection e with e1 e2; subst e1; subst e2
    exact hk w s l h

/-! ## 세상까지 말하는 함수 계약 -/

/-- 주소 `a`의 함수를 부르면: `Pre`에서 시작해 돌아올 때 `Post`이다. `m`은 필요한 프레임 깊이. -/
def HCon (I : Impl) (S : HostT.{u}) (names : Nat → Option String) (T : Prop) (m : Nat) (a : addr) (k n : Nat) (Pre : S.W → store → List val → Prop)
    (Post : S.W → store → List val → S.W → store → List val → Prop) : Prop :=
  ∀ (w : S.W) (s : store) (args : List val), args.length = k → Pre w s args → store.wf s → (∀ v ∈ args, val.wf v) →
  ∀ (d : Nat) (Φ : S.W → state → List instr → Prop) (fo : frame) (W : List val) (rest : List instr) (yy : typeuse),
    (m ≤ d ∨ T) → frame.wf fo → typeuse.wf yy → (∀ v ∈ W, val.wf v) → WfL rest →
    (∀ w' s' vs, Post w s args w' s' vs → store.wf s' → (∀ v ∈ vs, val.wf v) → vs.length = n →
      HW I S names (Ft T d) Φ w' (.«%;%» s' fo) (W.map val.to_instr ++ vs.map val.to_instr ++ rest)) →
    HW I S names (Ft T d) Φ w (.«%;%» s fo) ((W ++ args).map val.to_instr ++ [.«REF.FUNC_ADDR» a, .CALL_REF yy] ++ rest)

theorem HCon.mono {m : Nat} {a : addr} {k n : Nat} {Pre Pre' : S.W → store → List val → Prop} {Post Post' : S.W → store → List val → S.W → store → List val → Prop}
    (h : HCon I S names T m a k n Pre Post) (h1 : ∀ w s args, Pre' w s args → Pre w s args)
    (h2 : ∀ w s args w' s' vs, Pre' w s args → Post w s args w' s' vs → Post' w s args w' s' vs) : HCon I S names T m a k n Pre' Post' :=
  fun w s args hl hp hs ha d Φ fo W rest yy hd hfo hyy hW hr hk => h w s args hl (h1 _ _ _ hp) hs ha d Φ fo W rest yy hd hfo hyy hW hr
    fun w' s' vs hq => hk w' s' vs (h2 _ _ _ _ _ _ hp hq)

/-- 본문 증명에서 계약으로 -/
theorem hcon_of_body {m : Nat} {a : addr} {k n : Nat} {Pre : S.W → store → List val → Prop} {Post : S.W → store → List val → S.W → store → List val → Prop}
    {fi : funcinst} {x : idx} {ts : List valtype} {body : List instr} {t1 t2 : List valtype} {ds : List (Option val)}
    (hF : FnFacts fi x ts body t1 t2 ds) (hk : t1.length = k) (hn : t2.length = n) (hfa : ∀ w s args, Pre w s args → s.FUNCS[a]? = some fi)
    (hb : ∀ w s args d, Pre w s args → args.length = k → (m ≤ d ∨ T) → state.wf (.«%;%» s (callFrame fi args ds)) →
      HW I S names (Ft T d) (fun w' => FnEnd n (fun s' vs => Post w s args w' s' vs)) w (.«%;%» s (callFrame fi args ds)) [.«LABEL_%{%}%» n [] body]) :
    HCon I S names T (m + 1) a k n Pre Post := by
  intro w s args hl hpre hS hargs d Φ fo W rest yy hd hfo hyy hW hrest hpost
  subst hn
  have hd1 : 1 ≤ (Ft T d).dep ∨ (Ft T d).trap := hd.imp (fun h => (show 1 ≤ d by omega)) id
  have hf : frame.wf (callFrame fi args ds) := by useI I, noHost; exact callFrame_wf hF.hfiw hargs hF.hdsw
  have hB := hb w s args (d - 1) hpre hl (hd.imp (fun h => by omega) id) (.«%;%» hS hf)
  have hV := wfL_vals hW
  have key : HW I S names (Ft T d) Φ w (.«%;%» s fo) (W.map val.to_instr ++ [.«FRAME_%{%}%» t2.length (callFrame fi args ds) [.«LABEL_%{%}%» t2.length [] body]] ++ rest) := by
    refine hw_frame (R := Ft T d) (allVal_map _) hV hrest hfo hd1 ?_ hf hB
    rintro w' s' f' b' ⟨hz', ws, vs, hws, hvs, hl, hQ, hend⟩
    have hs' : store.wf s' := by cases hz'; assumption
    have hf' : frame.wf f' := by cases hz'; assumption
    have hzo : state.wf (.«%;%» s' fo) := .«%;%» hs' hfo
    refine hw_run ?_
    have hk := hpost w' s' vs hQ hs' hvs hl
    unfold WPA
    useI I, noHost
    rcases hend with rfl | ⟨instrs, hins, rfl⟩
    · exact wp_frame_vals hzo (allVal_map _) hV hrest hf' hvs hl (.done hk)
    · exact wp_return_frame hzo (allVal_map _) hV hrest hf' hws hvs hins hl (.done hk)
  refine hw_run ?_
  unfold WPA
  useI I, noHost
  rw [show (W ++ args).map val.to_instr ++ [.«REF.FUNC_ADDR» a, .CALL_REF yy] ++ rest =
    (W ++ args).map val.to_instr ++ [.«REF.FUNC_ADDR» a] ++ [.CALL_REF yy] ++ rest by simp]
  exact wp_call_ref (R := Ft T d) (.«%;%» hS hfo) hW hargs hrest hyy (by simpa [«$s», «$store»] using hfa w s args hpre) hF.hfiw hF.hcode hF.hexp hF.ht1 hF.ht2 hF.hts hF.hx
    hF.hbody (hl.trans hk.symm) hF.h1 hF.h2 hF.hds hf hF.hflat hd1 (.done (by simpa using key))

/-- 바깥 함수 하나를 바로 부르는 계약. `HCon`과 달리 부르는 자리에서 반드시 바깥에 닿는다는 것까지 말한다 (`hw_stream`에 쓴다).
`T`와 `m`은 `HCon`과 자리를 맞추려고 둔다. -/
def HImp (_ : Impl) (S : HostT.{u}) (names : Nat → Option String) (_ : Prop) (_ : Nat) (a : addr) (k n : Nat) (Pre : S.W → store → List val → Prop)
    (Post : S.W → store → List val → S.W → store → List val → Prop) : Prop :=
  ∀ (w : S.W) (s : store) (args : List val), args.length = k → Pre w s args → store.wf s → (∀ v ∈ args, val.wf v) →
  ∀ (X : S.W → state → List instr → Prop) (fo : frame) (W : List val) (rest : List instr) (yy : typeuse),
    frame.wf fo → typeuse.wf yy → (∀ v ∈ W, val.wf v) → WfL rest →
    (∀ w' s' vs, Post w s args w' s' vs → store.wf s' → (∀ v ∈ vs, val.wf v) → vs.length = n → X w' (.«%;%» s' fo) (W.map val.to_instr ++ vs.map val.to_instr ++ rest)) →
    HostAt S names X w (.«%;%» s fo) ((W ++ args).map val.to_instr ++ [.«REF.FUNC_ADDR» a, .CALL_REF yy] ++ rest)

theorem HImp.con {m m' : Nat} {a : addr} {k n : Nat} {Pre : S.W → store → List val → Prop} {Post : S.W → store → List val → S.W → store → List val → Prop}
    (h : HImp I S names T m a k n Pre Post) : HCon I S names T m' a k n Pre Post :=
  fun w s args hl hp hs ha _ _ fo W rest yy _ hfo hyy hW hr hk => hw_host (h w s args hl hp hs ha _ fo W rest yy hfo hyy hW hr hk)

/-- 바깥 함수의 계약: `run`이 사후조건을 준다 -/
theorem himp_run {a : addr} {nm : String} {t1 t2 : List valtype} {fi : funcinst} {k n : Nat} {Pre : S.W → store → List val → Prop}
    {Post : S.W → store → List val → S.W → store → List val → Prop} (hnm : names a = some nm) (hfiw : funcinst.wf fi)
    (hcode : fi.CODE = ._HOSTFUNC (toString a)) (hexp : Expand fi.TYPE (.«FUNC%->%» (list.«%» t1) (list.«%» t2)))
    (hw1 : ∀ t ∈ t1, valtype.wf t) (hw2 : ∀ t ∈ t2, valtype.wf t) (hk : t1.length = k)
    (h1 : k < 2 ^ 32) (h2 : t2.length < 2 ^ 32) (hfa : ∀ w s args, Pre w s args → s.FUNCS[a]? = some fi)
    (h : ∀ w s args, Pre w s args → store.wf s → S.run nm t1 t2 args w s (fun w' s' vs => Post w s args w' s' vs ∧ store.wf s' ∧ (∀ v ∈ vs, val.wf v) ∧ vs.length = n)) :
    HImp I S names T 0 a k n Pre Post := by
  intro w s args hl hpre hS hargs X fo W rest yy hfo hyy hW hrest hpost
  have hr := h w s args hpre hS
  subst hk
  have hwl : WfL ((W ++ args).map val.to_instr ++ [.«REF.FUNC_ADDR» a, .CALL_REF yy] ++ rest) := by
    refine wfL_append.mpr ⟨wfL_append.mpr ⟨wfL_vals ?_, ?_⟩, hrest⟩
    · intro v hv; rcases List.mem_append.mp hv with h | h; exact hW v h; exact hargs v h
    · intro v hv; simp at hv; rcases hv with rfl | rfl; exact .«REF.FUNC_ADDR»; exact .CALL_REF hyy
  refine ⟨s, fo, a, fi, nm, t1, t2, args, fun r => W.map val.to_instr ++ r ++ rest, rfl, ⟨⟨fo, W, yy, fun x => x ++ rest, ?_, rfl⟩, hfo, hwl, hfiw, hcode, hexp, hw1, hw2, hl, h1, h2⟩,
    hS, hfa w s args hpre, hnm, S.mono (fun w' s' vs h3 => hpost _ _ _ h3.1 h3.2.1 h3.2.2.1 h3.2.2.2) hr⟩
  unfold focus
  rw [show (W ++ args).map val.to_instr ++ [.«REF.FUNC_ADDR» a, .CALL_REF yy] ++ rest =
    ((W ++ args).map val.to_instr ++ [.«REF.FUNC_ADDR» a]) ++ (.CALL_REF yy :: rest) by simp, focusAt_vals _ _ (allVal_append.mpr ⟨allVal_map _, by simp [AllVal, isValI]⟩)]
  rcases focusAt_nv (F := fo) (acc := [] ++ ((W ++ args).map val.to_instr ++ [.«REF.FUNC_ADDR» a])) (i := .CALL_REF yy) (r := rest) rfl with ⟨_, _, _, _, _, _, h, -⟩ | ⟨-, h⟩
  · cases h
  · rw [h]; rfl

theorem hcon_run {a : addr} {nm : String} {t1 t2 : List valtype} {fi : funcinst} {k n : Nat} {Pre : S.W → store → List val → Prop}
    {Post : S.W → store → List val → S.W → store → List val → Prop} (hnm : names a = some nm) (hfiw : funcinst.wf fi)
    (hcode : fi.CODE = ._HOSTFUNC (toString a)) (hexp : Expand fi.TYPE (.«FUNC%->%» (list.«%» t1) (list.«%» t2)))
    (hw1 : ∀ t ∈ t1, valtype.wf t) (hw2 : ∀ t ∈ t2, valtype.wf t) (hk : t1.length = k)
    (h1 : k < 2 ^ 32) (h2 : t2.length < 2 ^ 32) (hfa : ∀ w s args, Pre w s args → s.FUNCS[a]? = some fi)
    (h : ∀ w s args, Pre w s args → store.wf s → S.run nm t1 t2 args w s (fun w' s' vs => Post w s args w' s' vs ∧ store.wf s' ∧ (∀ v ∈ vs, val.wf v) ∧ vs.length = n)) :
    HCon I S names T 0 a k n Pre Post := (himp_run hnm hfiw hcode hexp hw1 hw2 hk h1 h2 hfa h).con

/-- `HostFn`으로 약속한 바깥 함수의 계약 -/
theorem hcon_host {S : ImpSpec} {a : addr} {nm : String} {f : HostFn S.W} {fi : funcinst} {k n : Nat} {Pre : S.W → store → List val → Prop}
    {Post : S.W → store → List val → S.W → store → List val → Prop} (hnm : names a = some nm) (hf : S.find nm = some f) (hfiw : funcinst.wf fi)
    (hcode : fi.CODE = ._HOSTFUNC (toString a)) (hexp : Expand fi.TYPE (.«FUNC%->%» (list.«%» f.params) (list.«%» f.results)))
    (hw1 : ∀ t ∈ f.params, valtype.wf t) (hw2 : ∀ t ∈ f.results, valtype.wf t) (hk : f.params.length = k) (hn : f.results.length = n)
    (h1 : k < 2 ^ 32) (h2 : n < 2 ^ 32) (hfa : ∀ w s args, Pre w s args → s.FUNCS[a]? = some fi)
    (h : ∀ w s args, Pre w s args → store.wf s → f.okCall w args ∧ HC f (f.start w args) s (fun w' s' vs => store.wf s' → (∀ v ∈ vs, val.wf v) → vs.length = n → Post w s args w' s' vs)) :
    HCon I S names T 0 a k n Pre Post := by
  subst hn
  refine hcon_run (S := S.host) (t1 := f.params) (t2 := f.results) hnm hfiw hcode hexp hw1 hw2 hk h1 h2 hfa fun w s args hpre hS => ?_
  obtain ⟨g1, J, g2, g3⟩ := h w s args hpre hS
  refine ⟨f, hf, rfl, rfl, g1, J, g2, fun p s hj hs hn => ⟨(g3 p s hj hs hn).1, fun vs h3 h4 => ?_⟩⟩
  have hvw : ∀ v ∈ vs, val.wf v := by
    intro v hv
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hv
    have hi1 := (List.getElem?_eq_some_iff.mp hi).1
    exact val_ok_wf (h4.2 i v _ hi (List.getElem?_eq_getElem (h4.1 ▸ hi1)))
  exact ⟨(g3 p s hj hs hn).2 vs h3 h4 hs hvw h4.1, hs, hvw, h4.1⟩

/-- **어느 문맥 안에서든 `call x`를 계약으로 넘는다** -/
theorem hw_call {F g : frame} {l : List instr} {V0 args : List val} {x : idx} {K : List instr → List instr} {s : store} {a : addr} {fi : funcinst} {m k n D : Nat}
    {Pre : S.W → store → List val → Prop} {Post : S.W → store → List val → S.W → store → List val → Prop}
    (hC : HCon I S names T m a k n Pre Post) (hfo : focus F l = some (g, (V0 ++ args).map val.to_instr, .CALL x, K)) (hn : noHandler l = true)
    (hz : state.wf (.«%;%» s F)) (hl : WfL l) (hx : g.MODULE.FUNCS[uval x]? = some a) (hfi : s.FUNCS[a]? = some fi) (hlen : args.length = k)
    (hpre : Pre w s args) (hd : sdepth l + m ≤ D ∨ T)
    (hk : ∀ w' s' vs, Post w s args w' s' vs → state.wf (.«%;%» s' F) → (∀ v ∈ vs, val.wf v) → vs.length = n →
      HW I S names (Ft T D) Φ w' (.«%;%» s' F) (K (V0.map val.to_instr ++ vs.map val.to_instr))) :
    HW I S names (Ft T D) Φ w (.«%;%» s F) l := by
  have hS : store.wf s := by cases hz; assumption
  have hF : frame.wf F := by cases hz; assumption
  obtain ⟨h1, h2, h3, h4, h5⟩ : AllVal ((V0 ++ args).map val.to_instr) ∧ WfL ((V0 ++ args).map val.to_instr) ∧ instr.wf (.CALL x) ∧ isValI (.CALL x) = false ∧ frame.wf g := by
    useI I, noHost
    obtain ⟨h1, h2, h3, h4, h5, -⟩ := one_focus hS hF hl hfo (by intro G b; simp [inner])
    exact ⟨h1, h2, h3, h4, h5⟩
  have hv := wfL_vals_inv h2
  obtain ⟨C, r, d, c1, c2, c3, c4, c5⟩ := ctx_of_focusAt l hfo (by intro _ h; cases h) (by intro _ h; cases h) hl hn
  rw [List.nil_append] at c3
  rw [c3]
  have hxw : idx.wf x := by cases h3; assumption
  have hfiw : funcinst.wf fi := by useI I, noHost; exact store_func_wf hS hfi
  have hyy : typeuse.wf (deftype.to_typeuse fi.TYPE) := typeuse_wf_of hfiw
  refine hw_ctx c1 (Ψ := fun w' s' l' => ∃ vs, l' = V0.map val.to_instr ++ vs.map val.to_instr ++ r ∧ Post w s args w' s' vs ∧ store.wf s' ∧ (∀ v ∈ vs, val.wf v) ∧ vs.length = n)
    hF (hd.imp (fun h => by omega) id) ?_ ?_
  · have h6 := hC w s args hlen hpre hS (fun v h => hv v (by simp [h])) (D - d)
      (fun w' z' l' => ∃ s', z' = .«%;%» s' g ∧ ∃ vs, l' = V0.map val.to_instr ++ vs.map val.to_instr ++ r ∧ Post w s args w' s' vs ∧ store.wf s' ∧ (∀ v ∈ vs, val.wf v) ∧ vs.length = n)
      g V0 r (deftype.to_typeuse fi.TYPE) (hd.imp (fun h => by omega) id) h5 hyy (fun v h => hv v (by simp [h])) c2
      fun w' s' vs p1 p2 p3 p4 => hw_done ⟨s', rfl, vs, rfl, p1, p2, p3, p4⟩
    refine hw_run ?_
    unfold WPA
    useI I, noHost
    have hzg : state.wf (.«%;%» s g) := .«%;%» hS h5
    have hr : WfL [instr.«REF.FUNC_ADDR» a, .CALL_REF (deftype.to_typeuse fi.TYPE)] := by
      simp only [WfL, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨.«REF.FUNC_ADDR», .CALL_REF hyy⟩
    refine wp_ops_e (V := (V0 ++ args).map val.to_instr) (ops := []) (k := 0) (by simp) rfl hzg h1 h2 c2 rfl (by simp) (by simp) h3 ?_ ?_
    · refine ⟨.«%;%» s g, _, «Base.CALL.sound» (.r_call (a := a) ?_ hzg hxw ?_ ?_ ?_ hzg ?_ hr), hzg, hr⟩
      · simp [«$s», «$store», hfi, bind, Option.bind]
      · have := (List.getElem?_eq_some_iff.mp hfi).1; simp [«$s», «$store», this]
      · have := (List.getElem?_eq_some_iff.mp hx).1; cases x; simp [uval] at this; simp [«$f», «$frame», this]
      · cases x; simp [uval] at hx; simp [«$f», «$frame», hx, bind, Option.bind]
      · simp [cfgL, instr.wf.CALL hxw]
    · intro V2 z' l'' hb
      obtain ⟨a', fi', rfl, rfl, e1, e2, rfl⟩ := base_call hb
      refine ⟨rfl, fun _ => ⟨keep_refl _, .done ?_⟩⟩
      obtain rfl : a' = a := Option.some.inj ((show g.MODULE.FUNCS[uval x]? = some a' from e1).symm.trans hx)
      obtain rfl : fi' = fi := Option.some.inj ((show s.FUNCS[a']? = some fi' from e2).symm.trans hfi)
      have e : List.take (V0.length + args.length) (V0.map val.to_instr ++ args.map val.to_instr) = V0.map val.to_instr ++ args.map val.to_instr :=
        List.take_of_length_le (by simp)
      simpa [e] using h6
  · rintro w' s' _ ⟨vs, rfl, p1, p2, p3, p4⟩
    rw [← c4]
    exact hk w' s' vs p1 (.«%;%» p2 hF) p3 p4

/-! ## 바깥에 닿았음을 아는 목표 -/

/-- `HW … (Grd Φ Ψ)`: 바깥을 한 번 부르기 전이다. 그대로 끝나면 `Φ`, 바깥을 부르고 나면 `HW … Ψ`로 이어 간다. -/
def Grd (I : Impl) (S : HostT.{u}) (names : Nat → Option String) (R : Foot) (Φ Ψ : S.W → state → List instr → Prop) (w : S.W) (z : state) (l : List instr) : Prop :=
  Φ w z l ∨ HostAt S names (HW I S names R Ψ) w z l

theorem hw_bind {R : Foot} {Φ Ψ : S.W → state → List instr → Prop} (hk : ∀ w z l, Φ w z l → HW I S names R Ψ w z l) {z : state} {l : List instr} (h : HW I S names R Φ w z l) : HW I S names R Ψ w z l := by
  refine HW.coind (fun w z l => HW I S names R Φ w z l) (fun w z l h => wpa_bind (fun z l h1 => ?_) h.unfold) h
  rcases h1 with h1 | h1
  · exact (hk _ _ _ h1).unfold.mono fun _ _ _ h => .inr h
  · exact wpa_done (.inr (h1.mono fun _ _ _ h => .inl h))

theorem atHost_ctx (I : Impl) {F g : frame} {K : List instr → List instr} {d : Nat} (hc : Ctx F g K d) : ∀ {b : List instr} {fa fi t1 t2 args K1}, frame.wf F → AtHost g b fa fi t1 t2 args K1 →
    AtHost F (K b) fa fi t1 t2 args (fun r => K (K1 r)) := by
  useI I, noHost
  induction hc with
  | hole => intro _ _ _ _ _ _ _ _ h; exact h
  | @label F g K0 d V rest n c h1 h2 h3 h4 _ ih =>
    intro b _ _ _ _ _ _ hF h
    have h := ih hF h
    exact h.layer (j := .«LABEL_%{%}%» n c (K0 b)) hF rfl rfl h1 (wfL_append.mpr ⟨wfL_append.mpr ⟨h2, wf_one (.«LABEL_%{%}%» h4 h.wfl)⟩, h3⟩)
  | @frame F f g K0 d V rest n h1 h2 h3 h4 _ ih =>
    intro b _ _ _ _ _ _ hF h
    have h := ih h4 h
    exact h.layer (j := .«FRAME_%{%}%» n f (K0 b)) hF rfl rfl h1 (wfL_append.mpr ⟨wfL_append.mpr ⟨h2, wf_one (.«FRAME_%{%}%» h4 h.wfl)⟩, h3⟩)

theorem hostAt_ctx (I : Impl) {F g : frame} {K : List instr → List instr} {d : Nat} (hc : Ctx F g K d) (hF : frame.wf F) {X : S.W → state → List instr → Prop} {s : store} {l : List instr}
    (h : HostAt S names (fun w z l => ∃ s, z = .«%;%» s g ∧ X w (.«%;%» s F) (K l)) w (.«%;%» s g) l) : HostAt S names X w (.«%;%» s F) (K l) := by
  obtain ⟨s, g', fa, fi, nm, t1, t2, args, K1, e, a1, a2, a3, a4, a7⟩ := h
  injection e with e1 e2; subst e1; subst e2
  refine ⟨s, F, fa, fi, nm, t1, t2, args, _, rfl, atHost_ctx I hc hF a1, a2, a3, a4, S.mono ?_ a7⟩
  rintro w' s' vs ⟨s1, e, h⟩
  injection e with e1; subst e1; exact h

/-- `hw_call`의 짝: 바깥 함수를 바로 부르면 그 뒤로는 바깥에 닿은 것이다 -/
theorem hw_callG {F g : frame} {l : List instr} {V0 args : List val} {x : idx} {K : List instr → List instr} {s : store} {a : addr} {fi : funcinst} {m k n D : Nat} {Ψ : S.W → state → List instr → Prop}
    {Pre : S.W → store → List val → Prop} {Post : S.W → store → List val → S.W → store → List val → Prop}
    (hC : HImp I S names T m a k n Pre Post) (hfo : focus F l = some (g, (V0 ++ args).map val.to_instr, .CALL x, K)) (hn : noHandler l = true)
    (hz : state.wf (.«%;%» s F)) (hl : WfL l) (hx : g.MODULE.FUNCS[uval x]? = some a) (hfi : s.FUNCS[a]? = some fi) (hlen : args.length = k)
    (hpre : Pre w s args) (hd : sdepth l + m ≤ D ∨ T)
    (hk : ∀ w' s' vs, Post w s args w' s' vs → state.wf (.«%;%» s' F) → (∀ v ∈ vs, val.wf v) → vs.length = n →
      HW I S names (Ft T D) Ψ w' (.«%;%» s' F) (K (V0.map val.to_instr ++ vs.map val.to_instr))) :
    HW I S names (Ft T D) (Grd I S names (Ft T D) Φ Ψ) w (.«%;%» s F) l := by
  have hS : store.wf s := by cases hz; assumption
  have hF : frame.wf F := by cases hz; assumption
  obtain ⟨h1, h2, h3, h4, h5⟩ : AllVal ((V0 ++ args).map val.to_instr) ∧ WfL ((V0 ++ args).map val.to_instr) ∧ instr.wf (.CALL x) ∧ isValI (.CALL x) = false ∧ frame.wf g := by
    useI I, noHost
    obtain ⟨h1, h2, h3, h4, h5, -⟩ := one_focus hS hF hl hfo (by intro G b; simp [inner])
    exact ⟨h1, h2, h3, h4, h5⟩
  have hv := wfL_vals_inv h2
  obtain ⟨C, r, d, c1, c2, c3, c4, c5⟩ := ctx_of_focusAt l hfo (by intro _ h; cases h) (by intro _ h; cases h) hl hn
  rw [List.nil_append] at c3
  rw [c3]
  have hxw : idx.wf x := by cases h3; assumption
  have hfiw : funcinst.wf fi := by useI I, noHost; exact store_func_wf hS hfi
  have hyy : typeuse.wf (deftype.to_typeuse fi.TYPE) := typeuse_wf_of hfiw
  refine hw_ctx c1 (Ψ := fun w' s' l' => w' = w ∧ s' = s ∧ l' = (V0 ++ args).map val.to_instr ++ [.«REF.FUNC_ADDR» a, .CALL_REF (deftype.to_typeuse fi.TYPE)] ++ r)
    hF (hd.imp (fun h => by omega) id) ?_ ?_
  · refine hw_run ?_
    unfold WPA
    useI I, noHost
    have hzg : state.wf (.«%;%» s g) := .«%;%» hS h5
    have hr : WfL [instr.«REF.FUNC_ADDR» a, .CALL_REF (deftype.to_typeuse fi.TYPE)] := by
      simp only [WfL, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨.«REF.FUNC_ADDR», .CALL_REF hyy⟩
    refine wp_ops_e (V := (V0 ++ args).map val.to_instr) (ops := []) (k := 0) (by simp) rfl hzg h1 h2 c2 rfl (by simp) (by simp) h3 ?_ ?_
    · refine ⟨.«%;%» s g, _, «Base.CALL.sound» (.r_call (a := a) ?_ hzg hxw ?_ ?_ ?_ hzg ?_ hr), hzg, hr⟩
      · simp [«$s», «$store», hfi, bind, Option.bind]
      · have := (List.getElem?_eq_some_iff.mp hfi).1; simp [«$s», «$store», this]
      · have := (List.getElem?_eq_some_iff.mp hx).1; cases x; simp [uval] at this; simp [«$f», «$frame», this]
      · cases x; simp [uval] at hx; simp [«$f», «$frame», hx, bind, Option.bind]
      · simp [cfgL, instr.wf.CALL hxw]
    · intro V2 z' l'' hb
      obtain ⟨a', fi', rfl, rfl, e1, e2, rfl⟩ := base_call hb
      refine ⟨rfl, fun _ => ⟨keep_refl _, .done (hw_done ⟨s, rfl, rfl, rfl, ?_⟩)⟩⟩
      obtain rfl : a' = a := Option.some.inj ((show g.MODULE.FUNCS[uval x]? = some a' from e1).symm.trans hx)
      obtain rfl : fi' = fi := Option.some.inj ((show s.FUNCS[a']? = some fi' from e2).symm.trans hfi)
      have e : List.take (V0.length + args.length) (V0.map val.to_instr ++ args.map val.to_instr) = V0.map val.to_instr ++ args.map val.to_instr :=
        List.take_of_length_le (by simp)
      simp [e]
  · rintro w' s' _ ⟨rfl, rfl, rfl⟩
    refine hw_done (.inr (hostAt_ctx I c1 hF (hC _ _ args hlen hpre hS (fun v h => hv v (by simp [h])) _ g V0 r (deftype.to_typeuse fi.TYPE) h5 hyy (fun v h => hv v (by simp [h])) c2 ?_)))
    intro w' s' vs p1 p2 p3 p4
    refine ⟨s', rfl, ?_⟩
    rw [← c4]
    exact hk w' s' vs p1 (.«%;%» p2 hF) p3 p4

/-- 바깥을 부르는 루프: 머리에서 불변식 `P a w s ls`(`a`는 요약, `ls`는 지역 변수)를 세우고 `μ a`로 귀납한다 -/
theorem hw_loop {R : Foot} {α : Type} (P : α → S.W → store → List (Option val) → Prop) (μ : α → Nat) {m : moduleinst} {l : List instr} {s : store} {ls : List (Option val)}
    (a : α) (hz : state.wf (.«%;%» s ⟨ls, m⟩)) (h0 : P a w s ls)
    (h : ∀ a w s ls, P a w s ls → state.wf (.«%;%» s ⟨ls, m⟩) →
      (∀ a' w' s' ls', μ a' < μ a → P a' w' s' ls' → state.wf (.«%;%» s' ⟨ls', m⟩) → HW I S names R Φ w' (.«%;%» s' ⟨ls', m⟩) l) →
      HW I S names R Φ w (.«%;%» s ⟨ls, m⟩) l) : HW I S names R Φ w (.«%;%» s ⟨ls, m⟩) l := by
  suffices H : ∀ n a w s ls, μ a = n → P a w s ls → state.wf (.«%;%» s ⟨ls, m⟩) → HW I S names R Φ w (.«%;%» s ⟨ls, m⟩) l from H _ a w s ls rfl h0 hz
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rintro a w s ls rfl hp hz
    exact h a w s ls hp hz fun a' w' s' ls' hm hp' hz' => ih _ hm a' w' s' ls' rfl hp' hz'

/-- 끝나지 않아도 되는(바깥과 영원히 주고받는) 루프: 머리에서 머리로 가는 사이에 바깥을 한 번은 부른다 -/
theorem hw_forever {R : Foot} (P : S.W → store → List (Option val) → Prop) {m : moduleinst} {l : List instr} {s : store} {ls : List (Option val)}
    (hz : state.wf (.«%;%» s ⟨ls, m⟩)) (h0 : P w s ls)
    (h : ∀ w s ls, P w s ls → state.wf (.«%;%» s ⟨ls, m⟩) →
      HWF I S names R Φ (fun w z l' => (∃ s ls, z = .«%;%» s ⟨ls, m⟩ ∧ l' = l ∧ P w s ls ∧ state.wf z) ∨ HW I S names R Φ w z l') w (.«%;%» s ⟨ls, m⟩) l) :
    HW I S names R Φ w (.«%;%» s ⟨ls, m⟩) l := by
  refine HW.coind (fun w z l' => ∃ s ls, z = .«%;%» s ⟨ls, m⟩ ∧ l' = l ∧ P w s ls ∧ state.wf z) ?_ ⟨s, ls, rfl, rfl, h0, hz⟩
  rintro w _ _ ⟨s, ls, rfl, rfl, hp, hz⟩
  exact h w s ls hp hz

/-- 끝나지 않아도 되는 루프, 귀납 가정처럼 쓰는 꼴: 머리로 돌아올 때 세상이 바뀌어 있으면 된다.
세상은 바깥을 불러야만 바뀌므로, 조용히 헛도는 루프는 여기에 들지 않는다. -/
theorem hw_ever {R : Foot} (P : S.W → store → List (Option val) → Prop) {m : moduleinst} {l : List instr} {s : store} {ls : List (Option val)}
    (hz : state.wf (.«%;%» s ⟨ls, m⟩)) (h0 : P w s ls)
    (h : ∀ Ψ : S.W → state → List instr → Prop, (∀ w z l, Φ w z l → Ψ w z l) → ∀ w s ls, P w s ls → state.wf (.«%;%» s ⟨ls, m⟩) →
      (∀ w' s' ls', w' ≠ w → P w' s' ls' → state.wf (.«%;%» s' ⟨ls', m⟩) → HW I S names R Ψ w' (.«%;%» s' ⟨ls', m⟩) l) →
      HW I S names R Ψ w (.«%;%» s ⟨ls, m⟩) l) :
    HW I S names R Φ w (.«%;%» s ⟨ls, m⟩) l := by
  let Q : S.W → S.W → state → List instr → Prop := fun w0 w' z l' =>
    Φ w' z l' ∨ ∃ s' ls', z = .«%;%» s' ⟨ls', m⟩ ∧ l' = l ∧ P w' s' ls' ∧ state.wf z ∧ w' ≠ w0
  have go : ∀ w s ls, P w s ls → state.wf (.«%;%» s ⟨ls, m⟩) → HW I S names R (Q w) w (.«%;%» s ⟨ls, m⟩) l := fun w s ls hp hz =>
    h (Q w) (fun _ _ _ h => .inl h) w s ls hp hz fun w' s' ls' hne hp' hz' => hw_done (.inr ⟨s', ls', rfl, rfl, hp', hz', hne⟩)
  refine HW.coind (fun w z l' => ∃ w0, HW I S names R (Q w0) w z l') ?_ ⟨w, go w s ls h0 hz⟩
  rintro w z l' ⟨w0, hq⟩
  have up : ∀ w0 z l', HostAt S names (HW I S names R (Q w0)) w z l' →
      HostAt S names (fun w z l' => (∃ w0, HW I S names R (Q w0) w z l') ∨ HW I S names R Φ w z l') w z l' :=
    fun w0 z l' h => h.mono fun _ _ _ h => .inl ⟨w0, h⟩
  refine wpa_bind ?_ hq.unfold
  rintro z l' ((h1 | ⟨s', ls', rfl, rfl, hp, hz', -⟩) | h1)
  · exact wpa_done (.inl h1)
  · refine wpa_bind ?_ (go w s' ls' hp hz').unfold
    rintro z l' ((h1 | ⟨_, _, _, _, _, _, hne⟩) | h1)
    · exact wpa_done (.inl h1)
    · exact (hne rfl).elim
    · exact wpa_done (.inr (up _ _ _ h1))
  · exact wpa_done (.inr (up _ _ _ h1))

/-- 끝나지 않아도 되는 루프, 세상이 그대로여도 되는 꼴: 머리에서 `Grd`로 시작해 바깥을 한 번 부른 뒤에야 귀납 가정을 쓸 수 있다. -/
theorem hw_stream {R : Foot} (P : S.W → store → List (Option val) → Prop) {m : moduleinst} {l : List instr} {s : store} {ls : List (Option val)}
    (hz : state.wf (.«%;%» s ⟨ls, m⟩)) (h0 : P w s ls)
    (h : ∀ Ψ : S.W → state → List instr → Prop, (∀ w z l, Φ w z l → Ψ w z l) → ∀ w s ls, P w s ls → state.wf (.«%;%» s ⟨ls, m⟩) →
      (∀ w' s' ls', P w' s' ls' → state.wf (.«%;%» s' ⟨ls', m⟩) → HW I S names R Ψ w' (.«%;%» s' ⟨ls', m⟩) l) →
      HW I S names R (Grd I S names R Φ Ψ) w (.«%;%» s ⟨ls, m⟩) l) :
    HW I S names R Φ w (.«%;%» s ⟨ls, m⟩) l := by
  let Q : S.W → state → List instr → Prop := fun w' z l' => Φ w' z l' ∨ ∃ s' ls', z = .«%;%» s' ⟨ls', m⟩ ∧ l' = l ∧ P w' s' ls' ∧ state.wf z
  have go : ∀ w s ls, P w s ls → state.wf (.«%;%» s ⟨ls, m⟩) → HW I S names R (Grd I S names R Φ Q) w (.«%;%» s ⟨ls, m⟩) l := fun w s ls hp hz =>
    h Q (fun _ _ _ h => .inl h) w s ls hp hz fun w' s' ls' hp' hz' => hw_done (.inr ⟨s', ls', rfl, rfl, hp', hz'⟩)
  have up : ∀ {w z l'}, HW I S names R (Grd I S names R Φ Q) w z l' → HW I S names R Q w z l' :=
    fun h => hw_bind (fun _ _ _ h => h.elim (fun h => hw_done (.inl h)) hw_host) h
  refine HW.coind (fun w z l' => HW I S names R Q w z l') ?_ (up (go w s ls h0 hz))
  intro w z l' hq
  refine wpa_bind ?_ hq.unfold
  rintro z l' ((h1 | ⟨s', ls', rfl, rfl, hp, hz'⟩) | h1)
  · exact wpa_done (.inl h1)
  · refine wpa_bind ?_ (go w s' ls' hp hz').unfold
    rintro z l' ((h1 | h1) | h1)
    · exact wpa_done (.inl h1)
    · exact wpa_done (.inr (h1.mono fun _ _ _ h => .inl h))
    · exact wpa_done (.inr (h1.mono fun _ _ _ h => .inl (up h)))
  · exact wpa_done (.inr (h1.mono fun _ _ _ h => .inl h))
end

end Jeongbon.Assemble
