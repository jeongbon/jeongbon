import LoopsEx.Fn.sumsq.Body
import LoopsEx.Fn.sumsq.Contract
import LoopsEx.Fn.loops_sq.Contract
import Jeongbon.Elab.Infer

/-! 호출 대상 `sq`는 계약만 import한다(증명은 import하지 않는다). -/

namespace LoopsEx.Fn.sumsq
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]

theorem contract {T : Prop} {d : Nat} (hd : 1 ≤ d ∨ T) {a aSq : addr} {fi fiSq : funcinst} {x : idx} {t1 t2 : List valtype} (ι : Ix) (kSq : Nat)
    (hι : ι.f 0 = .«%» kSq) (hk : kSq < 2^32)
    (hF : FnFacts fi x [] (body ι) t1 t2 []) (h1 : t1.length = 2) (h2 : t2.length = 1)
    (hm : fi.MODULE.FUNCS[kSq]? = some aSq)
    (hC : ∀ v, Contract (Ft T (d - 1)) aSq 1 1 (loops_sq.pre aSq fiSq v) (loops_sq.post v)) (p q : Nat) :
    Contract (Ft T d) a 2 1 (fun S args => pre a fi p q S args ∧ S.FUNCS[aSq]? = some fiSq) (post p q) := by
  refine contract_of_body' hF h1 h2 hd (fun S args h => h.1.2.1) ?_
  rintro S args ⟨⟨rfl, hfa, hp, hq⟩, hfi⟩ hz
  have he : (p * p % 2^32 + q * q % 2^32) % 2^32 = (p * p + q * q) % 2^32 := by omega
  unfold callFrame body post loops_sq.pre loops_sq.post i32v at *
  rw [hι, ← he]
  wpe_auto

end
end LoopsEx.Fn.sumsq
