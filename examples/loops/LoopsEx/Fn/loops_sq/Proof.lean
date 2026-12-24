import LoopsEx.Fn.loops_sq.Body
import LoopsEx.Fn.loops_sq.Contract
import Jeongbon.Elab.Infer

namespace LoopsEx.Fn.loops_sq
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]

theorem contract {T : Prop} {d : Nat} (hd : 1 ≤ d ∨ T) {a : addr} {fi : funcinst} {x : idx} {t1 t2 : List valtype} (ι : Ix)
    (hF : FnFacts fi x [] (body ι) t1 t2 []) (h1 : t1.length = 1) (h2 : t2.length = 1) (v : Nat) :
    Contract (Ft T d) a 1 1 (pre a fi v) (post v) := by
  refine contract_of_body' hF h1 h2 hd (fun S args h => h.2.1) ?_
  rintro S args ⟨rfl, -, hv⟩ hz
  unfold callFrame body post i32v at *
  wpe

end
end LoopsEx.Fn.loops_sq
