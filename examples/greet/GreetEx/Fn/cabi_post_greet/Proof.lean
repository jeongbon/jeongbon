import GreetEx.Fn.cabi_post_greet.Body
import Jeongbon.Lib.Vec

/-! # `cabi_post_greet`: 결과 문자열을 돌려놓는다 -/

namespace GreetEx.Fn.cabi_post_greet
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib

@[wpe_unfold] def pre (H : HL) (fs : List funcinst) (m : moduleinst) (r n : Nat) (L L' : List (Nat × Nat)) (g : Option val) (S : store) (args : List val) : Prop :=
  args = [i32c r] ∧ World H fs m S L g ∧ r + 8 ≤ H.ta ∧ sld32 S m x0 (r + 4) = n ∧ n < 2 ^ 32 ∧ n ≠ 0 ∧ Takes L (sld32 S m x0 r, cls n) L'
@[wpe_unfold] def post (H : HL) (fs : List funcinst) (m : moduleinst) (L' : List (Nat × Nat)) (g : Option val) (S : store) (_ : List val) (S' : store) (vs : List val) : Prop :=
  vs = [] ∧ World H fs m S' L' g ∧ Eff m S S' (Kept H L')

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]
variable {H : HL}

set_option maxHeartbeats 0 in
theorem contract {T : Prop} {d : Nat} (hd : 2 ≤ d ∨ T) {a ad : addr} {fi fid : funcinst} {xx : idx} {t1 t2 : List valtype}
    {fs : List funcinst} {m : moduleinst} (ι : Ix) (hm0 : ι.mem 0 = x0) {kd : Nat} (hf0 : ι.f 0 = .«%» kd)
    (hfa : fs[a]? = some fi) (hmod : fi.MODULE = m)
    (hF : FnFacts fi xx [.I32] (body ι) t1 t2 [some (i32c 0)]) (h1 : t1.length = 1) (h2 : t2.length = 0)
    (hdd : m.FUNCS[kd]? = some ad) (hfad : fs[ad]? = some fid) (hkd : kd < 2 ^ 32)
    (hD : ∀ p n L0 L g, Contract (Ft T (d - 1)) ad 2 0 (deallocPre H fs m p n L0 L g) (deallocPost H fs m L g))
    (r n : Nat) (L L' : List (Nat × Nat)) (g : Option val) : Contract (Ft T d) a 1 0 (pre H fs m r n L L' g) (post H fs m L' g) := by
  subst hmod
  refine contract_of_body' hF h1 h2 (hd.imp_left fun h => (by omega : 1 ≤ d)) (fun S args h => get_funcs h.2.1 hfa) ?_
  rintro S args ⟨rfl, hw, hr, hn, hnl, hn0, ht⟩ hz
  have := H.h1; have := H.h2; have := hw.lo; have := hw.cap
  have hm := hw.mem
  unfold callFrame body i32c at *
  try simp only [wpe_unfold] at *
  simp only [hm0, hf0] at *
  wpe_run

end
end GreetEx.Fn.cabi_post_greet
