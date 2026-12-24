import HelloEx.Link
import HelloEx.Fn._start.Proof

/-! # hello 모듈의 최종 정리 -/

namespace HelloEx
open Jeongbon Jeongbon.Wasm Jeongbon.Logic Jeongbon.Logic.Conc Jeongbon.Rules Jeongbon.Assemble Jeongbon.Lib Jeongbon.Lib.Wasi Jeongbon.Tool Asm

abbrev J (_ : prog.W) (s : store) : Prop := Mem (cM M) s

theorem glob0 : sgval (cS M) (cM M) x0 = some (i32c 1048576) := by kernel_rfl
theorem pages : bootPages M = 17 := by kernel_rfl
theorem text0 : ((List.range 14).map fun i => bootLd M (1048576 + i) 1) = msg := by kernel_rfl

theorem init_ok (I : Impl) : J prog.init («$sof» (bootZ M)) := by
  useI I, noHost
  have hs := cshape inst
  refine ⟨?_, ?_, ?_⟩
  · exact (boot_sgval ..).trans glob0
  · exact (boot_mlen hs).trans (by rw [pages])
  · rw [← text0]
    exact List.map_congr_left fun i hi => boot_sld hs bootOk 1 _ (by have := List.mem_range.mp hi; rw [pages]; omega)

jb_io_module HelloEx

end HelloEx
