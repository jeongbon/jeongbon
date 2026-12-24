import BackupEx.Fn.backup_now.Deps
import BackupEx.Mem
import Jeongbon.Tool.Io

/-! # `now`: 단조 시계 -/

namespace BackupEx
open Jeongbon.Wasm Jeongbon.Wasm.Wasi Jeongbon.Logic Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib Jeongbon.Assemble

jb_io BackupEx.Fn.backup_now
  requires args = [] ∧ Mem m S
  ensures ∃ t, vs = [i64 t] ∧ t < 2 ^ 64 ∧ Mem m S' ∧ (∀ q ∈ w.times, q.1 = 1 → q.2 ≤ t) ∧ w' = w.after ⟨.clockTime 1 0, 0, .num t⟩
  by
    unfold Mem at *
    jb_split
    hw_go
    hw_step (c_clock_time_get 1 0 1048568)
    · trivial
    · rintro w2 _ _ ⟨e, t, rfl, he, ht, rfl, h0, h1⟩ hz2 - -
      by_cases he0 : e = 0
      · subst he0
        obtain ⟨hm, rfl⟩ := h0 rfl
        hw_go
        hw_end
        refine ⟨t, rfl, ht, ⟨?_, ?_, ?_⟩, hm trivial, rfl⟩ <;> io_mem
      · obtain rfl := h1 he0
        hw_go
        hw_step c_backup_fail
        · exact bad_after (bad_err he0)
        · rintro _ _ _ ⟨_, ⟨⟩⟩

end BackupEx
