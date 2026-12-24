import LoopsEx.Fn.max3.Body
import LoopsEx.Fn.max3.Contract
import Jeongbon.Elab.Infer

namespace LoopsEx.Fn.max3
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]

set_option maxHeartbeats 0 in
theorem contract {T : Prop} {d : Nat} (hd : 1 ≤ d ∨ T) {a : addr} {fi : funcinst} {x : idx} {t1 t2 : List valtype} (ι : Ix)
    (hF : FnFacts fi x [] (body ι) t1 t2 []) (h1 : t1.length = 3) (h2 : t2.length = 1) (p q r : Nat) :
    Contract (Ft T d) a 3 1 (pre a fi p q r) (post p q r) := by
  refine contract_of_body' hF h1 h2 hd (fun S args h => h.2.1) ?_
  rintro S args ⟨rfl, -, hp, hq, hr⟩ hz
  unfold callFrame body post i32v at *
  wpe
  refine ⟨_, rfl, ?_⟩
  simp only [sgn, sgn32, Int.max_def]
  (repeat' split) <;> omega

end
end LoopsEx.Fn.max3
