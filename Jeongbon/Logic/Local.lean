import Jeongbon.Logic.LocalElse

namespace Jeongbon.Logic
open Jeongbon.Wasm
set_option linter.unusedSectionVars false
section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]

set_option maxHeartbeats 4000000 in
/-- 읽기 규칙의 국소성 -/
theorem read_moves (l' : List instr) : Moves (fun c => Step_read c l') := by moves

end
end Jeongbon.Logic
