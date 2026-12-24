import BackupEx.Link
import BackupEx.Fn.backup.Proof

/-! # backup 모듈의 최종 정리 -/

namespace BackupEx
open Jeongbon Jeongbon.Wasm Jeongbon.Rules Jeongbon.Assemble Jeongbon.Lib Jeongbon.Tool Asm

abbrev J (_ : prog.W) (s : store) : Prop := Mem (cM M) s

theorem glob0 : sgval (cS M) (cM M) x0 = some (i32c 1048576) := by kernel_rfl
theorem pages : bootPages M = 17 := by kernel_rfl
theorem name1 : ((List.range 8).map fun i => bootLd M (1048576 + i) 1) = Wasi.ascii "note.txt" := by kernel_rfl
theorem name2 : ((List.range 8).map fun i => bootLd M (1048584 + i) 1) = Wasi.ascii "note.bak" := by kernel_rfl

theorem init_ok (I : Impl) : J prog.init («$sof» (bootZ M)) := by
  useI I, noHost
  have hs := cshape inst
  refine ⟨(boot_sgval ..).trans glob0, (boot_mlen hs).trans (by rw [pages]), ?_, ?_⟩
  · rw [← name1]
    exact List.map_congr_left fun i hi => boot_sld hs bootOk 1 _ (by have := List.mem_range.mp hi; rw [pages]; omega)
  · rw [← name2]
    exact List.map_congr_left fun i hi => boot_sld hs bootOk 1 _ (by have := List.mem_range.mp hi; rw [pages]; omega)

jb_io_module BackupEx

end BackupEx
