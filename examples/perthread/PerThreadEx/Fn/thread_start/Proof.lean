import PerThreadEx.Fn.thread_start.Body
import PerThreadEx.Inv

/-!
# `thread_start`: 자기 자리를 정한다

- `first`: 첫 인스턴스는 링커가 준 스택과 TLS를 그대로 쓴다.
- `later`: 받은 자리의 TLS 아래를 스택으로 삼고 TLS에 처음 값을 채운다.
-/

namespace PerThreadEx.Fn.thread_start
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Logic.Conc Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib Jeongbon.Assemble

-- 두 정리를 나란히 정교화하면 멈출 자리(`stopsRef`)가 섞인다
set_option Elab.async false

set_option maxHeartbeats 0 in
theorem first {I : Impl} {K busy} {m : moduleinst} {Fs} (ι : Ix) (hg0 : ι.g 0 = .«%» 0) {k0 k1 a0 a1 : Nat} (hf0' : ι.f 0 = .«%» k0) (hf1' : ι.f 1 = .«%» k1)
    (hk0 : k0 < 2 ^ 32) (hk1 : k1 < 2 ^ 32) (hc0 : m.FUNCS[k0]? = some a0) (hc1 : m.FUNCS[k1]? = some a1)
    (T0 : ThrFn perthread I K busy Fs a0 0 1 (areaC1 m Fs) true)
    {Φ c r} {S : store} {f0 : frame} {E : Cx} (hE : CxFits E 2 perthread.depth) (hf0 : frame.wf f0) (hz : state.wf (.«%;%» S ⟨[some (i32v 0)], m⟩))
    (h : startC1 m Fs [] c r S fun c' r' S' vs => TW perthread I K busy False Φ c' r' (.«%;%» S' f0) (plug E (vs.map val.to_instr))) :
    TW perthread I K busy False Φ c r (.«%;%» S f0) (plug E [.«FRAME_%{%}%» 0 ⟨[some (i32v 0)], m⟩ [.«LABEL_%{%}%» 0 [] (body ι)]]) := by
  obtain ⟨-, rfl, hπ, hEv, h0, hk⟩ := h
  obtain ⟨⟨hw, hmem, hsh, hlen, hfs⟩, -⟩ := id hEv
  unfold i32v at *
  unfold body; simp only [hg0, hf0', hf1']
  tw_go
  tw_land
  tw_call
  refine ⟨rfl, rfl, hπ, hEv, h0, fun hE1 => ?_⟩
  tw_ret hE1.ev.wf
  unfold i32v
  tw_go
  tw_end
  first | assumption | exact hk hE1

set_option maxHeartbeats 0 in
theorem later {I : Impl} {cb : Nat} {m : moduleinst} {Fs} (ι : Ix) (hg0 : ι.g 0 = .«%» 0) {k0 k1 a0 a1 : Nat} (hf0' : ι.f 0 = .«%» k0) (hf1' : ι.f 1 = .«%» k1)
    (hk0 : k0 < 2 ^ 32) (hk1 : k1 < 2 ^ 32) (hc0 : m.FUNCS[k0]? = some a0) (hc1 : m.FUNCS[k1]? = some a1)
    (T0 : ThrFn perthread I K busy Fs a0 0 1 (areaC2 m Fs cb) true) (T1 : ThrFn perthread I K busy Fs a1 1 1 (tlsC m Fs) true)
    {Φ c r} {S : store} {f0 : frame} {E : Cx} (hE : CxFits E 2 perthread.depth) (hf0 : frame.wf f0) (hz : state.wf (.«%;%» S ⟨[some (i32v 0)], m⟩))
    (h : startC2 m Fs cb [] c r S fun c' r' S' vs => TW perthread I K busy False Φ c' r' (.«%;%» S' f0) (plug E (vs.map val.to_instr))) :
    TW perthread I K busy False Φ c r (.«%;%» S f0) (plug E [.«FRAME_%{%}%» 0 ⟨[some (i32v 0)], m⟩ [.«LABEL_%{%}%» 0 [] (body ι)]]) := by
  obtain ⟨-, rfl, hN, hEv, hk⟩ := h
  obtain ⟨⟨hw, hmem, hsh, hlen, hfs⟩, -⟩ := id hEv
  unfold i32v at *
  unfold body; simp only [hg0, hf0', hf1']
  tw_go
  tw_land
  tw_call
  refine ⟨rfl, rfl, hN, hEv, fun S1 w hw1 hw3 hE1 => ?_⟩
  obtain ⟨⟨hwf1, -, hsh1, hlen1, hfs1⟩, hseg1, ⟨v1, hg1⟩, ⟨v0, hg0''⟩, hnd⟩ := id hE1
  tw_ret hwf1
  unfold i32v
  generalize htb : 65552 + 1040 * w = tb
  have hb1 : 66592 ≤ tb := by omega
  have hb2 : tb ≤ 68672 := by omega
  tw_go
  tw_land
  tw_call
  have g0 : sgval (sgSet S1 m (.«%» 0) (.CONST .I32 (.«%» tb))) m (.«%» 0) = some (i32v tb) := sgval_sgSet_same (by rw [hg0'']; rfl)
  have hE2 : Env m Fs (sgSet S1 m (.«%» 0) (.CONST .I32 (.«%» tb))) := hE1.glob0 (store_of_wf (by assumption)) sgSet_mems (sgSet_FUNCS ..) sgSet_datas
    ⟨_, (sgval_sgSet_ne hnd (by decide)).trans hg1⟩ ⟨_, g0⟩
  refine ⟨tb, rfl, rfl, by omega, ?_, hE2, fun S3 hE3 h0' h1' h2' h3' => ?_⟩
  · intro k h1 h2
    refine if_pos ⟨rng_iff.2 ⟨rfl, by omega, by omega⟩, ?_⟩
    cases e : Pl (w + 1) (0, k) with
    | false => rfl
    | true => have := (rng_iff.1 e).2.1; omega
  tw_ret hE3.ev.wf
  tw_go
  tw_end
  subst htb
  exact hk S3 w hw1 hw3 hE3 ⟨by omega, .inr ⟨by omega, by omega⟩, by decide, h0'.trans g0, h1', h2', h3'⟩

end PerThreadEx.Fn.thread_start
