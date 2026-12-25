import Jeongbon.Elab.Go
import Jeongbon.Assemble.Verify
import Jeongbon.Assemble.ParDef
import Jeongbon.Rules.HostRun

/-!
# 평가 문맥 (무신뢰, design.md 8.6)

부른 함수를 도는 동안 부른 쪽의 프레임과 레이블은 그대로 남는다. 그 껍질을 층의 목록 `E`로 적고 `plug E l`로 채운다.
스레드 증명은 껍질 `E`에 대해 한 번 한다(`∀ E`). 그래서 원자 명령을 품은 함수도 부르는 자리마다 다시 증명하지 않는다.
-/

namespace Jeongbon.Logic.Conc
open Jeongbon.Wasm Jeongbon.Wasm.ScDrf Relaxed RA Obl Jeongbon.Assemble Jeongbon.Rules Jeongbon.Elab

/-- 껍질의 한 층 -/
inductive Lay where
  | fr (n : Nat) (f : frame) (V rest : List instr)
  | lb (n : Nat) (c V rest : List instr)
  | hd (n : Nat) (c : List «catch») (V rest : List instr)

def Lay.put : Lay → List instr → List instr
  | .fr n f V rest, l => V ++ [.«FRAME_%{%}%» n f l] ++ rest
  | .lb n c V rest, l => V ++ [.«LABEL_%{%}%» n c l] ++ rest
  | .hd n c V rest, l => V ++ [.«HANDLER_%{%}%» n c l] ++ rest

def Lay.wf : Lay → Prop
  | .fr _ f V rest => AllVal V ∧ WfL V ∧ WfL rest ∧ frame.wf f
  | .lb _ c V rest => AllVal V ∧ WfL V ∧ WfL rest ∧ WfL c
  | .hd _ c V rest => AllVal V ∧ WfL V ∧ WfL rest ∧ ∀ x ∈ c, «catch».wf x

/-- 껍질을 채운다. 앞 층이 바깥이다. -/
def plugL : List Lay → List instr → List instr
  | [], l => l
  | y :: E, l => y.put (plugL E l)

/-- 껍질 안의 프레임 -/
def inFrL (F : frame) : List Lay → frame
  | [] => F
  | .fr _ f _ _ :: E => inFrL f E
  | _ :: E => inFrL F E

/-- 껍질이 쌓은 프레임 수 -/
def nfr : List Lay → Nat
  | [] => 0
  | .fr _ _ _ _ :: E => nfr E + 1
  | _ :: E => nfr E

theorem plugL_nil (l : List instr) : plugL [] l = l := rfl

theorem plugL_app : ∀ (E E' : List Lay) (l : List instr), plugL (E ++ E') l = plugL E (plugL E' l)
  | [], _, _ => rfl
  | y :: E, E', l => by simp only [List.cons_append, plugL, plugL_app E E' l]

theorem inFrL_app : ∀ (E E' : List Lay) (F : frame), inFrL F (E ++ E') = inFrL (inFrL F E) E'
  | [], _, _ => rfl
  | .fr _ f _ _ :: E, E', _ => inFrL_app E E' f
  | .lb _ _ _ _ :: E, E', F => inFrL_app E E' F
  | .hd _ _ _ _ :: E, E', F => inFrL_app E E' F

theorem nfr_app : ∀ (E E' : List Lay), nfr (E ++ E') = nfr E + nfr E'
  | [], _ => (Nat.zero_add _).symm
  | .fr _ _ _ _ :: E, E' => by simp only [List.cons_append, nfr, nfr_app E E']; omega
  | .lb _ _ _ _ :: E, E' => nfr_app E E'
  | .hd _ _ _ _ :: E, E' => nfr_app E E'

/-- 껍질 `E`가 옳고, 깊이 `dp`까지를 채우면 모두 `D` 안이다 -/
structure CxFitsL (E : List Lay) (dp D : Nat) : Prop where
  wf : ∀ y ∈ E, y.wf
  fr : nfr E + dp ≤ D
  dep : ∀ l, sdepth l ≤ dp → sdepth (plugL E l) ≤ D

theorem CxFitsL.nil {dp D : Nat} (h : dp ≤ D) : CxFitsL [] dp D := ⟨fun _ h => (nomatch h), by simpa [nfr] using h, fun _ h' => Nat.le_trans h' h⟩

theorem CxFitsL.app {E E' : List Lay} {dp dq D : Nat} (h : CxFitsL E dp D) (h' : CxFitsL E' dq dp) : CxFitsL (E ++ E') dq D where
  wf y hy := (List.mem_append.1 hy).elim (h.wf y) (h'.wf y)
  fr := by have := h.fr; have := h'.fr; rw [nfr_app]; omega
  dep l hl := by rw [plugL_app]; exact h.dep _ (h'.dep l hl)

theorem CxFitsL.mono {E : List Lay} {dp dq D : Nat} (h : CxFitsL E dp D) (hq : dq ≤ dp) : CxFitsL E dq D :=
  ⟨h.wf, by have := h.fr; omega, fun l hl => h.dep l (Nat.le_trans hl hq)⟩

theorem wfL_one' {i : instr} (h : instr.wf i) : WfL [i] := by simp only [WfL, List.mem_singleton, forall_eq]; exact h

theorem Lay.put_wf {y : Lay} {l : List instr} (h : y.wf) (hl : WfL l) : WfL (y.put l) := by
  cases y <;> obtain ⟨-, h1, h2, h3⟩ := h
  · exact wfL_append.mpr ⟨wfL_append.mpr ⟨h1, wfL_one' (.«FRAME_%{%}%» h3 hl)⟩, h2⟩
  · exact wfL_append.mpr ⟨wfL_append.mpr ⟨h1, wfL_one' (.«LABEL_%{%}%» h3 hl)⟩, h2⟩
  · exact wfL_append.mpr ⟨wfL_append.mpr ⟨h1, wfL_one' (.«HANDLER_%{%}%» h3 hl)⟩, h2⟩

theorem plugL_wf : ∀ {E : List Lay} {l : List instr}, (∀ y ∈ E, y.wf) → WfL l → WfL (plugL E l)
  | [], _, _, h => h
  | y :: E, l, h, hl => Lay.put_wf (h y (.head _)) (plugL_wf (fun x hx => h x (.tail _ hx)) hl)

theorem inFrL_wf : ∀ {E : List Lay} {F : frame}, (∀ y ∈ E, y.wf) → frame.wf F → frame.wf (inFrL F E)
  | [], _, _, h => h
  | .fr _ f _ _ :: E, _, h, _ => inFrL_wf (E := E) (F := f) (fun x hx => h x (.tail _ hx)) (h _ (.head _)).2.2.2
  | .lb _ _ _ _ :: E, F, h, hF => inFrL_wf (E := E) (F := F) (fun x hx => h x (.tail _ hx)) hF
  | .hd _ _ _ _ :: E, F, h, hF => inFrL_wf (E := E) (F := F) (fun x hx => h x (.tail _ hx)) hF

theorem focus_plugL {g : frame} {vs : List instr} {i : instr} {l : List instr} : ∀ {E : List Lay} {F : frame} {k}, (∀ y ∈ E, y.wf) →
    focus (inFrL F E) l = some (g, vs, i, k) → focus F (plugL E l) = some (g, vs, i, fun x => plugL E (k x))
  | [], _, _, _, h => h
  | .fr n f V rest :: E, F, k, hw, h => by
    have ih := focus_plugL (E := E) (F := f) (fun x hx => hw x (.tail _ hx)) h
    unfold focus at ih ⊢
    simp only [plugL, Lay.put, List.append_assoc, List.singleton_append]
    rw [focusAt_vals _ _ (hw _ (.head _)).1]
    simp [focusAt, instrVal?, ih]
  | .lb n c V rest :: E, F, k, hw, h => by
    have ih := focus_plugL (E := E) (F := F) (fun x hx => hw x (.tail _ hx)) h
    unfold focus at ih ⊢
    simp only [plugL, Lay.put, List.append_assoc, List.singleton_append]
    rw [focusAt_vals _ _ (hw _ (.head _)).1]
    simp [focusAt, instrVal?, ih]
  | .hd n c V rest :: E, F, k, hw, h => by
    have ih := focus_plugL (E := E) (F := F) (fun x hx => hw x (.tail _ hx)) h
    unfold focus at ih ⊢
    simp only [plugL, Lay.put, List.append_assoc, List.singleton_append]
    rw [focusAt_vals _ _ (hw _ (.head _)).1]
    simp [focusAt, instrVal?, ih]

/-- 껍질 안의 실행을 껍질째로 -/
theorem wpa_plugL {I : Impl} {dp : Nat} : ∀ {E : List Lay} {F : frame} {R : Foot} {Ψ : store → List instr → Prop} {S0 : store} {l : List instr},
    (∀ y ∈ E, y.wf) → frame.wf F → nfr E + dp ≤ R.dep →
    WPA I { R with dep := dp } (fun z l => state.wf z ∧ «$fof» z = inFrL F E ∧ Ψ («$sof» z) l) (.«%;%» S0 (inFrL F E)) l →
    WPA I R (fun z l' => state.wf z ∧ «$fof» z = F ∧ ∃ l, l' = plugL E l ∧ Ψ («$sof» z) l) (.«%;%» S0 F) (plugL E l)
  | [], F, R, Ψ, S0, l, _, _, hd, h => by
    unfold WPA at *
    useI I, noHost
    have hle : Foot.Le { R with dep := dp } R := ⟨fun _ _ h => h, id, by simpa [nfr] using hd, fun _ h => h⟩
    refine (WPK.weaken hle h).mono ?_
    rintro z l' ⟨h1, h2, h3⟩
    exact ⟨h1, h2, _, rfl, h3⟩
  | .fr n f V rest :: E, F, R, Ψ, S0, l, hw, hF, hd, h => by
    have hy := hw _ (.head _)
    have hd' : nfr E + 1 + dp ≤ R.dep := hd
    have ih := wpa_plugL (E := E) (F := f) (R := R.down) (Ψ := Ψ) (fun x hx => hw x (.tail _ hx)) hy.2.2.2 (by show _ ≤ R.dep - 1; omega) h
    unfold WPA at *
    useI I, noHost
    refine wp_frame (R := R) hy.1 hy.2.1 hy.2.2.1 hF (.inl (by omega)) ?_ ih S0 f rfl hy.2.2.2
    rintro s' fi' b' ⟨h1, h2, l', rfl, h3⟩
    cases h2
    exact .done ⟨.«%;%» (by cases h1; assumption) hF, rfl, l', rfl, h3⟩
  | .lb n c V rest :: E, F, R, Ψ, S0, l, hw, hF, hd, h => by
    have hy := hw _ (.head _)
    have ih := wpa_plugL (E := E) (F := F) (R := R) (Ψ := Ψ) (fun x hx => hw x (.tail _ hx)) hF hd h
    unfold WPA at *
    useI I, noHost
    refine wp_label hy.1 hy.2.1 hy.2.2.1 hy.2.2.2 ?_ ih
    rintro z' b' ⟨h1, h2, l', rfl, h3⟩
    exact .done ⟨h1, h2, l', rfl, h3⟩
  | .hd n c V rest :: E, F, R, Ψ, S0, l, hw, hF, hd, h => by
    have hy := hw _ (.head _)
    have ih := wpa_plugL (E := E) (F := F) (R := R) (Ψ := Ψ) (fun x hx => hw x (.tail _ hx)) hF hd h
    unfold WPA at *
    useI I, noHost
    refine wp_handler hy.1 hy.2.1 hy.2.2.1 hy.2.2.2 ?_ ih
    rintro z' b' ⟨h1, h2, l', rfl, h3⟩
    exact .done ⟨h1, h2, l', rfl, h3⟩

/-! ## 도는 함수의 자리 -/

/-- 도는 함수의 프레임이 놓인 자리: 바깥 층들 `L`, 그 안에서 앞에 쌓인 값들 `V`와 뒤에 남은 명령들 `R` -/
structure Cx where
  L : List Lay := []
  V : List instr := []
  R : List instr := []

/-- 빈 자리: 맨 바깥 -/
abbrev Cx.nil : Cx := {}

/-- 자리를 채운다 -/
def plug (E : Cx) (l : List instr) : List instr := plugL E.L (E.V ++ l ++ E.R)

/-- 자리 바깥의 프레임 -/
abbrev inFr (F : frame) (E : Cx) : frame := inFrL F E.L

/-- 프레임 `n f` 안, 층들 `E'` 속, 값들 `V`와 명령들 `R` 사이에서 부른 함수의 자리 -/
def Cx.push (E : Cx) (n : Nat) (f : frame) (E' : List Lay) (V R : List instr) : Cx := ⟨E.L ++ .fr n f E.V E.R :: E', V, R⟩

theorem plug_nil (l : List instr) : plug .nil l = l := by simp [plug, plugL]

theorem plug_push (E : Cx) (n : Nat) (f : frame) (E' : List Lay) (V R l : List instr) :
    plug (E.push n f E' V R) l = plug E [.«FRAME_%{%}%» n f (plugL E' (V ++ l ++ R))] := by
  simp only [plug, Cx.push, plugL_app, plugL, Lay.put]

theorem inFr_push {F : frame} (E : Cx) (n : Nat) (f : frame) (E' : List Lay) (V R : List instr) : inFr F (E.push n f E' V R) = inFrL f E' := by
  simp only [inFr, Cx.push, inFrL_app, inFrL]

/-- 자리 `E`가 옳고, 깊이 `dp`까지를 채우면 모두 `D` 안이다 -/
structure CxFits (E : Cx) (dp D : Nat) : Prop where
  l : CxFitsL E.L dp D
  av : AllVal E.V
  wv : WfL E.V
  wr : WfL E.R
  dr : sdepth E.R ≤ dp

theorem CxFits.nil {dp D : Nat} (h : dp ≤ D) : CxFits .nil dp D := ⟨.nil h, by simp [AllVal], by simp [WfL], by simp [WfL], by simp⟩

theorem sdepth_allVal {V : List instr} (h : AllVal V) (hw : WfL V) : sdepth V = 0 := by
  obtain ⟨vs, rfl, -⟩ := vals_of_allVal h hw; exact sdepth_vals vs

theorem CxFits.dep {E : Cx} {dp D : Nat} (h : CxFits E dp D) (l : List instr) (hl : sdepth l ≤ dp) : sdepth (plug E l) ≤ D := by
  refine h.l.dep _ ?_
  rw [sdepth_append, sdepth_append, sdepth_allVal h.av h.wv]; have := h.dr; omega

theorem plug_wf {E : Cx} {dp D : Nat} {l : List instr} (h : CxFits E dp D) (hl : WfL l) : WfL (plug E l) :=
  plugL_wf h.l.wf (wfL_append.mpr ⟨wfL_append.mpr ⟨h.wv, hl⟩, h.wr⟩)

theorem inFr_wf {E : Cx} {dp D : Nat} {F : frame} (h : CxFits E dp D) (hF : frame.wf F) : frame.wf (inFr F E) := inFrL_wf h.l.wf hF

theorem CxFits.push {E : Cx} {n : Nat} {f : frame} {E' : List Lay} {V R : List instr} {dp dq D : Nat} (h : CxFits E dp D)
    (h' : CxFitsL (.fr n f [] [] :: E') dq dp) (hV : AllVal V) (wV : WfL V) (wR : WfL R) (dR : sdepth R ≤ dq) : CxFits (E.push n f E' V R) dq D := by
  refine ⟨h.l.app (E' := .fr n f E.V E.R :: E') ⟨?_, h'.fr, fun l hl => ?_⟩, hV, wV, wR, dR⟩
  · intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨h.av, h.wv, h.wr, (h'.wf _ (.head _)).2.2.2⟩
    · exact h'.wf y (.tail _ hy)
  · have h1 := h'.dep l hl
    simp only [plugL, Lay.put, sdepth_append, sdepth_nil] at h1 ⊢
    have := sdepth_allVal h.av h.wv; have := h.dr; omega

theorem focus_plug {n : Nat} {f g : frame} {vs : List instr} {i : instr} {b : List instr} {E : Cx} {F : frame} {k} {dp D : Nat} (hE : CxFits E dp D)
    (h : focus f b = some (g, vs, i, k)) : focus F (plug E [.«FRAME_%{%}%» n f b]) = some (g, vs, i, fun x => plug E [.«FRAME_%{%}%» n f (k x)]) := by
  refine focus_plugL (k := fun x => E.V ++ [.«FRAME_%{%}%» n f (k x)] ++ E.R) hE.l.wf ?_
  unfold focus at h ⊢
  rw [List.append_assoc, focusAt_vals _ _ hE.av]
  simp [focusAt, instrVal?, h]

/-- 자리 안의 실행을 바깥째로 -/
theorem wpa_plug {I : Impl} {dp D : Nat} {E : Cx} {F : frame} {R : Foot} {Ψ : store → List instr → Prop} {S0 : store} {l : List instr}
    (hE : CxFits E dp D) (hF : frame.wf F) (hd : D ≤ R.dep)
    (h : WPA I { R with dep := dp } (fun z l => state.wf z ∧ «$fof» z = inFr F E ∧ Ψ («$sof» z) l) (.«%;%» S0 (inFr F E)) (E.V ++ l ++ E.R)) :
    WPA I R (fun z l' => state.wf z ∧ «$fof» z = F ∧ ∃ l, l' = plugL E.L l ∧ Ψ («$sof» z) l) (.«%;%» S0 F) (plug E l) :=
  wpa_plugL hE.l.wf hF (Nat.le_trans hE.l.fr hd) h

end Jeongbon.Logic.Conc
