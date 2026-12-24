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
def plug : List Lay → List instr → List instr
  | [], l => l
  | y :: E, l => y.put (plug E l)

/-- 껍질 안의 프레임 -/
def inFr (F : frame) : List Lay → frame
  | [] => F
  | .fr _ f _ _ :: E => inFr f E
  | _ :: E => inFr F E

/-- 껍질이 쌓은 프레임 수 -/
def nfr : List Lay → Nat
  | [] => 0
  | .fr _ _ _ _ :: E => nfr E + 1
  | _ :: E => nfr E

@[simp] theorem plug_nil (l : List instr) : plug [] l = l := rfl

theorem plug_app : ∀ (E E' : List Lay) (l : List instr), plug (E ++ E') l = plug E (plug E' l)
  | [], _, _ => rfl
  | y :: E, E', l => by simp only [List.cons_append, plug, plug_app E E' l]

theorem inFr_app : ∀ (E E' : List Lay) (F : frame), inFr F (E ++ E') = inFr (inFr F E) E'
  | [], _, _ => rfl
  | .fr _ f _ _ :: E, E', _ => inFr_app E E' f
  | .lb _ _ _ _ :: E, E', F => inFr_app E E' F
  | .hd _ _ _ _ :: E, E', F => inFr_app E E' F

theorem nfr_app : ∀ (E E' : List Lay), nfr (E ++ E') = nfr E + nfr E'
  | [], _ => (Nat.zero_add _).symm
  | .fr _ _ _ _ :: E, E' => by simp only [List.cons_append, nfr, nfr_app E E']; omega
  | .lb _ _ _ _ :: E, E' => nfr_app E E'
  | .hd _ _ _ _ :: E, E' => nfr_app E E'

/-- 껍질 `E`가 옳고, 깊이 `dp`까지를 채우면 모두 `D` 안이다 -/
structure Fits (E : List Lay) (dp D : Nat) : Prop where
  wf : ∀ y ∈ E, y.wf
  fr : nfr E + dp ≤ D
  dep : ∀ l, sdepth l ≤ dp → sdepth (plug E l) ≤ D

theorem Fits.nil {dp D : Nat} (h : dp ≤ D) : Fits [] dp D := ⟨fun _ h => (nomatch h), by simpa [nfr] using h, fun _ h' => Nat.le_trans h' h⟩

theorem Fits.app {E E' : List Lay} {dp dq D : Nat} (h : Fits E dp D) (h' : Fits E' dq dp) : Fits (E ++ E') dq D where
  wf y hy := (List.mem_append.1 hy).elim (h.wf y) (h'.wf y)
  fr := by have := h.fr; have := h'.fr; rw [nfr_app]; omega
  dep l hl := by rw [plug_app]; exact h.dep _ (h'.dep l hl)

theorem Fits.mono {E : List Lay} {dp dq D : Nat} (h : Fits E dp D) (hq : dq ≤ dp) : Fits E dq D :=
  ⟨h.wf, by have := h.fr; omega, fun l hl => h.dep l (Nat.le_trans hl hq)⟩

theorem wfL_one' {i : instr} (h : instr.wf i) : WfL [i] := by simp only [WfL, List.mem_singleton, forall_eq]; exact h

theorem Lay.put_wf {y : Lay} {l : List instr} (h : y.wf) (hl : WfL l) : WfL (y.put l) := by
  cases y <;> obtain ⟨-, h1, h2, h3⟩ := h
  · exact wfL_append.mpr ⟨wfL_append.mpr ⟨h1, wfL_one' (.«FRAME_%{%}%» h3 hl)⟩, h2⟩
  · exact wfL_append.mpr ⟨wfL_append.mpr ⟨h1, wfL_one' (.«LABEL_%{%}%» h3 hl)⟩, h2⟩
  · exact wfL_append.mpr ⟨wfL_append.mpr ⟨h1, wfL_one' (.«HANDLER_%{%}%» h3 hl)⟩, h2⟩

theorem plug_wf : ∀ {E : List Lay} {l : List instr}, (∀ y ∈ E, y.wf) → WfL l → WfL (plug E l)
  | [], _, _, h => h
  | y :: E, l, h, hl => Lay.put_wf (h y (.head _)) (plug_wf (fun x hx => h x (.tail _ hx)) hl)

theorem inFr_wf : ∀ {E : List Lay} {F : frame}, (∀ y ∈ E, y.wf) → frame.wf F → frame.wf (inFr F E)
  | [], _, _, h => h
  | .fr _ f _ _ :: E, _, h, _ => inFr_wf (E := E) (F := f) (fun x hx => h x (.tail _ hx)) (h _ (.head _)).2.2.2
  | .lb _ _ _ _ :: E, F, h, hF => inFr_wf (E := E) (F := F) (fun x hx => h x (.tail _ hx)) hF
  | .hd _ _ _ _ :: E, F, h, hF => inFr_wf (E := E) (F := F) (fun x hx => h x (.tail _ hx)) hF

theorem focus_plug {g : frame} {vs : List instr} {i : instr} {l : List instr} : ∀ {E : List Lay} {F : frame} {k}, (∀ y ∈ E, y.wf) →
    focus (inFr F E) l = some (g, vs, i, k) → focus F (plug E l) = some (g, vs, i, fun x => plug E (k x))
  | [], _, _, _, h => h
  | .fr n f V rest :: E, F, k, hw, h => by
    have ih := focus_plug (E := E) (F := f) (fun x hx => hw x (.tail _ hx)) h
    unfold focus at ih ⊢
    simp only [plug, Lay.put, List.append_assoc, List.singleton_append]
    rw [focusAt_vals _ _ (hw _ (.head _)).1]
    simp [focusAt, instrVal?, ih]
  | .lb n c V rest :: E, F, k, hw, h => by
    have ih := focus_plug (E := E) (F := F) (fun x hx => hw x (.tail _ hx)) h
    unfold focus at ih ⊢
    simp only [plug, Lay.put, List.append_assoc, List.singleton_append]
    rw [focusAt_vals _ _ (hw _ (.head _)).1]
    simp [focusAt, instrVal?, ih]
  | .hd n c V rest :: E, F, k, hw, h => by
    have ih := focus_plug (E := E) (F := F) (fun x hx => hw x (.tail _ hx)) h
    unfold focus at ih ⊢
    simp only [plug, Lay.put, List.append_assoc, List.singleton_append]
    rw [focusAt_vals _ _ (hw _ (.head _)).1]
    simp [focusAt, instrVal?, ih]

/-- 껍질 안의 실행을 껍질째로 -/
theorem wpa_plug {I : Impl} {dp : Nat} : ∀ {E : List Lay} {F : frame} {R : Foot} {Ψ : store → List instr → Prop} {S0 : store} {l : List instr},
    (∀ y ∈ E, y.wf) → frame.wf F → nfr E + dp ≤ R.dep →
    WPA I { R with dep := dp } (fun z l => state.wf z ∧ «$fof» z = inFr F E ∧ Ψ («$sof» z) l) (.«%;%» S0 (inFr F E)) l →
    WPA I R (fun z l' => state.wf z ∧ «$fof» z = F ∧ ∃ l, l' = plug E l ∧ Ψ («$sof» z) l) (.«%;%» S0 F) (plug E l)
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
    have ih := wpa_plug (E := E) (F := f) (R := R.down) (Ψ := Ψ) (fun x hx => hw x (.tail _ hx)) hy.2.2.2 (by show _ ≤ R.dep - 1; omega) h
    unfold WPA at *
    useI I, noHost
    refine wp_frame (R := R) hy.1 hy.2.1 hy.2.2.1 hF (.inl (by omega)) ?_ ih S0 f rfl hy.2.2.2
    rintro s' fi' b' ⟨h1, h2, l', rfl, h3⟩
    cases h2
    exact .done ⟨.«%;%» (by cases h1; assumption) hF, rfl, l', rfl, h3⟩
  | .lb n c V rest :: E, F, R, Ψ, S0, l, hw, hF, hd, h => by
    have hy := hw _ (.head _)
    have ih := wpa_plug (E := E) (F := F) (R := R) (Ψ := Ψ) (fun x hx => hw x (.tail _ hx)) hF hd h
    unfold WPA at *
    useI I, noHost
    refine wp_label hy.1 hy.2.1 hy.2.2.1 hy.2.2.2 ?_ ih
    rintro z' b' ⟨h1, h2, l', rfl, h3⟩
    exact .done ⟨h1, h2, l', rfl, h3⟩
  | .hd n c V rest :: E, F, R, Ψ, S0, l, hw, hF, hd, h => by
    have hy := hw _ (.head _)
    have ih := wpa_plug (E := E) (F := F) (R := R) (Ψ := Ψ) (fun x hx => hw x (.tail _ hx)) hF hd h
    unfold WPA at *
    useI I, noHost
    refine wp_handler hy.1 hy.2.1 hy.2.2.1 hy.2.2.2 ?_ ih
    rintro z' b' ⟨h1, h2, l', rfl, h3⟩
    exact .done ⟨h1, h2, l', rfl, h3⟩

end Jeongbon.Logic.Conc
