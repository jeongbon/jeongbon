import GreetEx.Asm
import GreetEx.Layout
import GreetEx.Fn.cabi_realloc.Proof
import GreetEx.Fn.cabi_post_greet.Proof
import GreetEx.Fn.greet.Proof

/-! # 함수마다의 계약을 이 모듈의 실제 번호로 잇는다. 할당자는 라이브러리 정리를 그대로 쓴다. -/

namespace GreetEx
open Jeongbon Jeongbon.Wasm Jeongbon.Logic Jeongbon.Rules Jeongbon.Assemble Jeongbon.Lib Asm

/-- 모듈의 함수 표 -/
noncomputable abbrev F : List funcinst := (cS M).FUNCS
noncomputable abbrev m : moduleinst := cM M

section
variable (I : Impl) {s : store} (hS : s.FUNCS = F) (hw : store.wf s) {T : Prop} {d : Nat}
include hS hw

theorem c_dealloc (hd : 1 ≤ d ∨ T) (p n : Nat) (L0 L : List (Nat × Nat)) (g : Option val) :
    ContractI I (Ft T d) 0 2 0 (deallocPre H F m p n L0 L g) (deallocPost H F m L g) := by
  useI I, noHost
  obtain ⟨fi, hfi, hm, hF⟩ := fn_greet_alloc_Heap_give hS hw
  exact dealloc_ok hd (hS ▸ hfi) hm hF rfl rfl p n L0 L g

theorem c_alloc (hd : 1 ≤ d ∨ T) (n : Nat) (L : List (Nat × Nat)) (g : Option val) :
    ContractI I (Ft T d) 1 1 1 (allocPre H F m n L g) (allocPost H F m n L g) := by
  useI I, noHost
  obtain ⟨fi, hfi, hm, hF⟩ := fn_greet_alloc_Heap_take hS hw
  exact alloc_ok hd (hS ▸ hfi) hm hF rfl rfl n L g

theorem c_abort (hT : T) : ContractI I (Ft T d) 6 0 0 (panicPre F 0) panicPost := by
  useI I, noHost
  obtain ⟨fi, hfi, hm, hF⟩ := fn_core_panicking_panic_nounwind_fmt hS hw
  exact unreachable_ok hT (hS ▸ hfi) hF rfl rfl

theorem c_overflow (hT : T) : ContractI I (Ft T d) 5 0 0 (panicPre F 0) panicPost := by
  useI I, noHost
  obtain ⟨fi, hfi, hm, hF⟩ := fn_alloc_raw_vec_capacity_overflow hS hw
  obtain ⟨fj, hfj, -, -⟩ := fn_core_panicking_panic_nounwind_fmt hS hw
  exact panicCall0_ok hT (hS ▸ hfi) hm hF rfl rfl (by kernel_rfl) (hS ▸ hfj) (by decide) (c_abort I hS hw hT)

theorem c_realloc (hT : T) (n : Nat) (L : List (Nat × Nat)) (g : Option val) :
    ContractI I (Ft T d) 3 4 1 (Fn.cabi_realloc.pre H F m n L g) (Fn.cabi_realloc.post H F m n L g) := by
  useI I, noHost
  obtain ⟨fi, hfi, hm, hF⟩ := fn_cabi_realloc hS hw
  obtain ⟨fa, hfa, -, -⟩ := fn_greet_alloc_Heap_take hS hw
  exact Fn.cabi_realloc.contract hT _ rfl rfl (hS ▸ hfi) hm hF rfl rfl (by kernel_rfl) (hS ▸ hfa) (by decide)
    (c_alloc I hS hw (.inr hT)) n L g

theorem c_post (hd : 2 ≤ d ∨ T) (r n : Nat) (L L' : List (Nat × Nat)) (g : Option val) :
    ContractI I (Ft T d) 2 1 0 (Fn.cabi_post_greet.pre H F m r n L L' g) (Fn.cabi_post_greet.post H F m L' g) := by
  useI I, noHost
  obtain ⟨fi, hfi, hm, hF⟩ := fn_cabi_post_greet hS hw
  obtain ⟨fa, hfa, -, -⟩ := fn_greet_alloc_Heap_give hS hw
  exact Fn.cabi_post_greet.contract hd _ rfl rfl (hS ▸ hfi) hm hF rfl rfl (by kernel_rfl) (hS ▸ hfa) (by decide)
    (c_dealloc I hS hw (hd.imp_left fun h => by omega)) r n L L' g

theorem c_greet (hT : T) (p n : Nat) (L L' : List (Nat × Nat)) (g : Option val) :
    ContractI I (Ft T d) 4 2 1 (Fn.greet.pre H F m p n L L' g) (Fn.greet.post H F m p n L' g) := by
  useI I, noHost
  obtain ⟨fi, hfi, hm, hF⟩ := fn_greet hS hw
  obtain ⟨fa, hfa, -, -⟩ := fn_greet_alloc_Heap_take hS hw
  obtain ⟨fb, hfb, -, -⟩ := fn_greet_alloc_Heap_give hS hw
  obtain ⟨fc, hfc, -, -⟩ := fn_alloc_raw_vec_capacity_overflow hS hw
  obtain ⟨fe, hfe, -, -⟩ := fn_core_panicking_panic_nounwind_fmt hS hw
  exact Fn.greet.contract hT _ rfl rfl rfl rfl rfl (hS ▸ hfi) hm rfl hF rfl rfl (by kernel_rfl) (hS ▸ hfa) (by decide)
    (by kernel_rfl) (hS ▸ hfb) (by decide) (by kernel_rfl) (hS ▸ hfc) (by decide) (by kernel_rfl) (hS ▸ hfe) (by decide)
    (c_alloc I hS hw (.inr hT)) (c_dealloc I hS hw (.inr hT)) (c_overflow I hS hw hT) (c_abort I hS hw hT) p n L L' g

end
end GreetEx
