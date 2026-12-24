import BackupEx.Fn.backup_read.Deps
import BackupEx.Mem
import Jeongbon.Tool.Io

/-! # `read`: 버퍼에 한 번 읽는다 -/

namespace BackupEx
open Jeongbon.Wasm Jeongbon.Wasm.Wasi Jeongbon.Logic Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib Jeongbon.Assemble

jb_io BackupEx.Fn.backup_read (fd : Nat)
  requires args = [i32c fd] ∧ fd < 2 ^ 32 ∧ Mem m S ∧ w.opened fd = some openFrom
  ensures ∃ n, vs = [i32c n] ∧ n ≤ 1024 ∧ Mem m S' ∧ w' = w.after ⟨.read fd 1024, 0, .bytes (txt S' m 1048592 n)⟩
  by
    unfold Mem at *
    jb_split
    hw_go
    hw_step (c_fd_read fd 1048564 1048572 1048592 1024)
    · assumption
    · rintro w2 _ _ ⟨e, c, bs, rfl, he, hc, hbl, hb, rfl, h0, h1⟩ hz2 - -
      by_cases he0 : e = 0
      · subst he0
        obtain ⟨hcl, rfl⟩ := h0 rfl
        hw_go
        hw_end
        refine ⟨c, rfl, hcl, ⟨?_, ?_, ?_⟩, ?_⟩
        · io_mem
        · io_mem
        · io_mem
        · simp (disch := wpe_mem) only [wpe_ld]
          rw [Jeongbon.Lib.Wasi.txt_fill (by omega) (by wpe_mem)]
      · obtain rfl := h1 he0
        hw_go
        hw_step c_backup_fail
        · exact bad_after (bad_err he0)
        · rintro _ _ _ ⟨_, ⟨⟩⟩

end BackupEx
