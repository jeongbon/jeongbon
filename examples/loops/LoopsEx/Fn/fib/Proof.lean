import LoopsEx.Fn.fib.Body
import LoopsEx.Fn.fib.Contract
import Jeongbon.Elab.Infer

/-! 재귀: 더 작은 인자에 대한 자기 계약을 귀납 가정으로 쓴다. 루프 불변식은 힌트 없이 추론한다. -/

namespace LoopsEx.Fn.fib
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]

set_option maxHeartbeats 0 in
theorem contract {T : Prop} {d : Nat} {a : addr} {fi : funcinst} {x : idx} {ts t1 t2 : List valtype} (ι : Ix) (k : Nat)
    (hι : ι.f 0 = .«%» k) (hk : k < 2^32)
    (hF : FnFacts fi x ts (body ι) t1 t2 [some (i32v 0)]) (h1 : t1.length = 1) (h2 : t2.length = 1)
    (hm : fi.MODULE.FUNCS[k]? = some a) (v : Nat) (hd : v + 1 ≤ d ∨ T) :
    Contract (Ft T d) a 1 1 (pre a fi v) (post v) := by
  induction v using Nat.strongRecOn generalizing d with
  | ind v ih0 =>
  have ih : ∀ y, y < v → Contract (Ft T (d - 1)) a 1 1 (pre a fi y) (post y) := fun y hy =>
    ih0 y hy (hd.imp (fun h => by omega) id)
  clear ih0
  refine contract_of_body' hF h1 h2 (hd.imp (fun h => by simp only; omega) id) (fun S args h => h.2.1) ?_
  rintro S args ⟨rfl, hfa, hv⟩ hz
  unfold callFrame body pre post i32v at *
  rw [hι]
  wpe_auto

end
end LoopsEx.Fn.fib
