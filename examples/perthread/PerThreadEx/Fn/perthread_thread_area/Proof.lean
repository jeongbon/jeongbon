import PerThreadEx.Fn.perthread_thread_area.Body
import PerThreadEx.Inv

/-! 
# `thread_area`: 번호를 하나 받고 그 자리의 주소를 돌려준다

- `first`: 첫 인스턴스는 0을 받는다. 자리는 링커가 준 것을 쓴다.
- `later`: 나중 인스턴스는 표 한 장을 내고 번호 `w`(1부터 3)를 받는다. 자리 `w`의 칸이 자기 것이 된다. 표가 석 장뿐이라 번호는 모자라지 않는다.
 -/

namespace PerThreadEx.Fn.perthread_thread_area
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Logic.Conc Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib Jeongbon.Assemble

-- 두 정리를 나란히 정교화하면 멈출 자리(`stopsRef`)가 섞인다
set_option Elab.async false

set_option maxHeartbeats 0 in
theorem first {I : Impl} {K busy} {m : moduleinst} {Fs} (ι : Ix) (hm0 : ι.mem 0 = x0)
    {Φ c r} {S : store} {f0 : frame} {E : Cx} {dq : Nat} (hE : CxFits E dq perthread.depth) (hd : 1 ≤ dq) (hf0 : frame.wf f0) (hz : state.wf (.«%;%» S ⟨[some (i32v 0), some (i32v 0)], m⟩))
    (h : areaC1 m Fs [] c r S fun c' r' S' vs => TW perthread I K busy False Φ c' r' (.«%;%» S' f0) (plug E (vs.map val.to_instr))) :
    TW perthread I K busy False Φ c r (.«%;%» S f0) (plug E [.«FRAME_%{%}%» 1 ⟨[some (i32v 0), some (i32v 0)], m⟩ [.«LABEL_%{%}%» 1 [] (body ι)]]) := by
  obtain ⟨-, rfl, hπ, hEv, h0, hk⟩ := h
  obtain ⟨⟨hw, hmem, hsh, hlen, hfs⟩, -⟩ := id hEv
  have hπ' : ∀ k, r.π (0, k) = some 1 := hπ
  unfold i32v at *
  unfold body; simp only [hm0]
  tw_go
  tw_land
  tw_own_step
  case hπ => exact fun i _ => hπ' i
  rw [h0, show aop .I32 .ADD 0 1 = 1 from rfl]
  intro hz1
  tw_go
  tw_end
  exact hk (hEv.set (by assumption))

set_option maxHeartbeats 0 in
theorem later {I : Impl} {cb : Nat} {m : moduleinst} {Fs} (ι : Ix) (hm0 : ι.mem 0 = x0)
    {Φ c r} {S : store} {f0 : frame} {E : Cx} {dq : Nat} (hE : CxFits E dq perthread.depth) (hd : 1 ≤ dq) (hf0 : frame.wf f0) (hz : state.wf (.«%;%» S ⟨[some (i32v 0), some (i32v 0)], m⟩))
    (h : areaC2 m Fs cb [] c r S fun c' r' S' vs => TW perthread I K busy False Φ c' r' (.«%;%» S' f0) (plug E (vs.map val.to_instr))) :
    TW perthread I K busy False Φ c r (.«%;%» S f0) (plug E [.«FRAME_%{%}%» 1 ⟨[some (i32v 0), some (i32v 0)], m⟩ [.«LABEL_%{%}%» 1 [] (body ι)]]) := by
  obtain ⟨-, rfl, hN, hEv, hk⟩ := h
  obtain ⟨⟨hw, hmem, hsh, hlen, hfs⟩, -⟩ := id hEv
  have hkn := hN.k0
  unfold i32v at *
  unfold body; simp only [hm0]
  tw_go
  tw_land
  tw_room cell0
  case πy => exact fun _ _ => hN.π _
  case πs => intro a k q h; rw [hN.π] at h; cases h
  case πP => exact fun _ _ _ => hN.π _
  case hDin => intro v c h; have := (rng_iff.1 h).2.2; simp only [hlen]; omega
  intro S1 w hok hv hw2 hz1 hV hO hl1 hsh1
  rw [hN.g] at hv ⊢
  have hw3 : w ≤ 3 := by have : 1 + (w - 1) ≤ 3 := hv; omega
  have hw1 : 1 ≤ w := hok.1
  have e : aop .I32 .ADD w 1 % 2 ^ (8 * 4) = w + 1 := by rw [aop_add]; simp [wd]; omega
  rw [e]
  refine ⟨⟨by omega, by omega⟩, fun c hc => ?_, RA.unit, ?_, ?_⟩
  · have := rng_iff.1 hc; exact rng_iff.2 ⟨this.1, by omega, this.2.2⟩
  · refine (?_ : ((⟨1⟩ : T3) ⊙ Tk w) = RA.unit ⊙ Tk (w + 1)) ▸ RA.Upd.refl _
    show (⟨1 + (w - 1)⟩ : T3) = ⟨0 + (w + 1 - 1)⟩
    congr 1; omega
  tw_go
  tw_end
  have := hk S1 w hw1 hw3 (hEv.virt hV (by assumption))
  rwa [show 65552 + 1040 * w = w * 1040 + 65552 by omega] at this

end PerThreadEx.Fn.perthread_thread_area
