import PerThreadEx.Fn.f7.Body
import PerThreadEx.Inv

/-!
# 시작 함수: 데이터를 채우고(`__wasm_init_memory`) 자기 자리를 정한다(`thread_start`)
-/

namespace PerThreadEx.Fn.f7
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Logic.Conc Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib Jeongbon.Assemble

-- 두 정리를 나란히 정교화하면 멈출 자리(`stopsRef`)가 섞인다
set_option Elab.async false

set_option maxHeartbeats 0 in
theorem first {I : Impl} {K busy} {m : moduleinst} {Fs} (ι : Ix) {k0 k1 a0 a1 : Nat} (hf0' : ι.f 0 = .«%» k0) (hf1' : ι.f 1 = .«%» k1)
    (hk0 : k0 < 2 ^ 32) (hk1 : k1 < 2 ^ 32) (hc0 : m.FUNCS[k0]? = some a0) (hc1 : m.FUNCS[k1]? = some a1)
    (T0 : ThrFn perthread I K busy Fs a0 0 1 (initC1 m Fs) true) (T1 : ThrFn perthread I K busy Fs a1 0 2 (startC1 m Fs) true)
    {Φ c r} {S : store} {f0 : frame} {E : Cx} (hE : CxFits E 1000 perthread.depth) (hf0 : frame.wf f0) (hz : state.wf (.«%;%» S ⟨[], m⟩))
    (h : c = none ∧ Own r ∧ Env m Fs S ∧ sld32 S m x0 68692 = 0 ∧
      ∀ S', Env m Fs S' → sgval S' m (.«%» 0) = sgval S m (.«%» 0) → sgval S' m (.«%» 1) = some (i32v 65536) → sld32 S' m x0 65536 = 2 → sld32 S' m x0 65540 = 8 →
        sld32 S' m x0 65552 = 1 → sld32 S' m x0 68688 = 0 → sld32 S' m x0 68692 = 2 → TW perthread I K busy False Φ none r (.«%;%» S' f0) (plug E [])) :
    TW perthread I K busy False Φ c r (.«%;%» S f0) (plug E [.«FRAME_%{%}%» 0 ⟨[], m⟩ [.«LABEL_%{%}%» 0 [] (body ι)]]) := by
  obtain ⟨rfl, hπ, hEv, h0, hk⟩ := h
  obtain ⟨⟨hw, hmem, hsh, hlen, hfs⟩, -⟩ := id hEv
  unfold body; simp only [hf0', hf1']
  tw_go
  tw_land
  tw_call
  refine ⟨rfl, rfl, hπ, hEv, h0, fun S1 hE1 e0 e1 e2 e3 e4 e5 e6 => ?_⟩
  obtain ⟨⟨hw1, -, hsh1, hlen1, hfs1⟩, -⟩ := id hE1
  tw_ret hw1
  tw_go
  tw_land
  tw_call
  refine ⟨rfl, rfl, hπ, hE1, e4, fun hE2 => ?_⟩
  tw_ret hE2.ev.wf
  tw_go
  tw_end
  have ll : (leb 4 1).length = 4 := rfl
  refine hk _ hE2 ((sgval_smemSet ..).trans e0) ((sgval_smemSet ..).trans e1) ?_ ?_ (sld32_set_same (by decide) (by rw [hlen1]; decide)) ?_ ?_
  · rw [sld32_set_disj (by rw [hlen1, ll]; decide) (by omega)]; exact e2
  · rw [sld32_set_disj (by rw [hlen1, ll]; decide) (by omega)]; exact e3
  · rw [sld32_set_disj (by rw [hlen1, ll]; decide) (by omega)]; exact e5
  · rw [sld32_set_disj (by rw [hlen1, ll]; decide) (by omega)]; exact e6

set_option maxHeartbeats 0 in
theorem later {I : Impl} {cb : Nat} {m : moduleinst} {Fs} (ι : Ix) {k0 k1 a0 a1 : Nat} (hf0' : ι.f 0 = .«%» k0) (hf1' : ι.f 1 = .«%» k1)
    (hk0 : k0 < 2 ^ 32) (hk1 : k1 < 2 ^ 32) (hc0 : m.FUNCS[k0]? = some a0) (hc1 : m.FUNCS[k1]? = some a1)
    (T0 : ThrFn perthread I K busy Fs a0 0 1 (initC2 m Fs cb) true) (T1 : ThrFn perthread I K busy Fs a1 0 2 (startC2 m Fs cb) true)
    {Φ c r} {S : store} {f0 : frame} {E : Cx} (hE : CxFits E 1000 perthread.depth) (hf0 : frame.wf f0) (hz : state.wf (.«%;%» S ⟨[], m⟩))
    (h : startC2 m Fs cb [] c r S fun c' r' S' vs => TW perthread I K busy False Φ c' r' (.«%;%» S' f0) (plug E (vs.map val.to_instr))) :
    TW perthread I K busy False Φ c r (.«%;%» S f0) (plug E [.«FRAME_%{%}%» 0 ⟨[], m⟩ [.«LABEL_%{%}%» 0 [] (body ι)]]) := by
  obtain ⟨-, rfl, hN, hEv, hk⟩ := h
  obtain ⟨⟨hw, hmem, hsh, hlen, hfs⟩, -⟩ := id hEv
  unfold body; simp only [hf0', hf1']
  tw_go
  tw_land
  tw_call
  refine ⟨rfl, rfl, hN, hEv, fun S1 hE1 _ => ?_⟩
  obtain ⟨⟨hw1, -, hsh1, hlen1, hfs1⟩, -⟩ := id hE1
  tw_ret hw1
  tw_go
  tw_land
  tw_call
  refine ⟨rfl, rfl, hN, hE1, fun S2 w h1 h2 hE2 hZ => ?_⟩
  tw_ret hE2.ev.wf
  tw_go
  tw_end
  exact hk S2 w h1 h2 hE2 hZ

end PerThreadEx.Fn.f7
