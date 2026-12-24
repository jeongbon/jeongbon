import LoopsEx.Fn.sum.Body
import LoopsEx.Fn.sum.Contract
import Jeongbon.Elab.Infer

namespace LoopsEx.Fn.sum
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]

set_option maxHeartbeats 0 in
theorem contract {T : Prop} {d : Nat} (hd : 1 ≤ d ∨ T) {a : addr} {fi : funcinst} {x : idx} {ts t1 t2 : List valtype} (ι : Ix)
    (hF : FnFacts fi x ts (body ι) t1 t2 [some (i32v 0), some (i32v 0)]) (h1 : t1.length = 1) (h2 : t2.length = 1)
    (n : Nat) : Contract (Ft T d) a 1 1 (pre a fi n) (post n) := by
  refine contract_of_body' hF h1 h2 hd (fun S args h => h.2.1) ?_
  rintro S args ⟨rfl, -, hn⟩ hz
  unfold callFrame body post i32v at *
  wpe_auto

end
end LoopsEx.Fn.sum
