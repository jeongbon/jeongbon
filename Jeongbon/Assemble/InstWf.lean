import Jeongbon.Assemble.Inst

/-! # 인스턴스화 결과의 적격성 (무신뢰): `$instantiate`가 낸 저장소와 프레임은 적격하다 -/

namespace Jeongbon.Assemble
open Jeongbon.Wasm Jeongbon.Logic

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]

set_option maxHeartbeats 16000000 in
theorem instantiate_wf {s : store} {m : module} {xs : List externaddr} {c : config}
    (h : «$instantiate» s m xs = some c) :
    ∃ s' f is, c = mkConfig s' f is ∧ store.wf s' ∧ frame.wf f := by
  unfold «$instantiate» at h
  simp only at h
  split at h
  · simp at h
  · rename_i v hv
    subst h
    obtain ⟨g, hok, hk⟩ := guessC_some hv
    clear hv
    obtain ⟨s4, mi, iS, xI, xE, eG, gt, eT, tt, bb, dm, em, eE, rt, xo, z1, vG, z2, rT, z3, rE, s3, f3⟩ := g
    simp only at hk hok
    peel hk
    simp only [Option.some.injEq] at hk
    subst hk
    destr
    exact ⟨_, _, _, rfl, by assumption, frame.wf.mk (by simp) (by assumption)⟩

end
end Jeongbon.Assemble
