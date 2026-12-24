import BackupEx.Fn.backup_close.Deps
import BackupEx.Mem
import Jeongbon.Tool.Io

/-! # `close`: 닫는다 -/

namespace BackupEx
open Jeongbon.Wasm Jeongbon.Wasm.Wasi Jeongbon.Logic Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib Jeongbon.Assemble

jb_io BackupEx.Fn.backup_close (fd : Nat)
  requires args = [i32c fd] ∧ fd < 2 ^ 32 ∧ Mem m S ∧ (w.opened fd).isSome = true
  ensures vs = [] ∧ Mem m S' ∧ w' = w.after ⟨.close fd, 0, .unit⟩
  by
    jb_split
    hw_go
    hw_step (c_fd_close fd)
    · assumption
    · rintro w2 _ _ ⟨e, rfl, he, rfl, rfl⟩ hz2 - -
      by_cases he0 : e = 0
      · subst he0
        hw_go
        hw_end
      · hw_go
        hw_step c_backup_fail
        · exact bad_after (bad_err he0)
        · rintro _ _ _ ⟨_, ⟨⟩⟩

end BackupEx
