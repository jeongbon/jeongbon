import UpperEx.Link
import UpperEx.Fn._start.Proof

/-! # upper 모듈의 최종 정리 -/

namespace UpperEx
open Jeongbon Jeongbon.Wasm Jeongbon.Rules Jeongbon.Assemble Jeongbon.Lib Jeongbon.Tool Asm

abbrev J (w : prog.W) (s : store) : Prop := Inv (cM M) w s

theorem glob0 : sgval (cS M) (cM M) x0 = some (i32c 1048576) := by kernel_rfl
theorem pages : bootPages M = 17 := by kernel_rfl

theorem init_ok (I : Impl) : J prog.init («$sof» (bootZ M)) := by
  useI I, noHost
  exact ⟨rfl, rfl, (boot_memOk (cshape inst) bootOk).1, (boot_sgval ..).trans glob0, (boot_mlen (cshape inst)).trans (by rw [pages])⟩

jb_io_module UpperEx

end UpperEx
