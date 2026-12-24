import BackupEx.Fn.backup_open.Deps
import BackupEx.Mem
import Jeongbon.Tool.Io

/-! # `open`: 3번 폴더에서 연다 -/

namespace BackupEx
open Jeongbon.Wasm Jeongbon.Wasm.Wasi Jeongbon.Logic Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib Jeongbon.Assemble

jb_io BackupEx.Fn.backup_open (p f r : Nat)
  requires args = [i32c p, i32c f, i64 r] ∧ p < 2 ^ 32 ∧ f < 2 ^ 32 ∧ r < 2 ^ 64 ∧ 1048576 ≤ p ∧ p + 8 ≤ 1048592 ∧ Mem m S ∧
    (Op.open 3 0 (txt S m p 8) f r 0 0 = openFrom ∨ Op.open 3 0 (txt S m p 8) f r 0 0 = openTo)
  ensures ∃ fd, vs = [i32c fd] ∧ fd < 2 ^ 31 ∧ fd ∉ w.fds ∧ Mem m S' ∧ w' = w.after ⟨.open 3 0 (txt S m p 8) f r 0 0, 0, .fd fd⟩
  by
    unfold Mem at *
    jb_split
    hw_go
    hw_step (c_path_open 3 0 p 8 f r 0 0 1048572)
    · simp (disch := wpe_mem) only [wpe_ld]; assumption
    · rintro w2 _ _ ⟨e, t, rfl, he, ht, rfl, h0, h1⟩ hz2 - -
      simp (disch := wpe_mem) only [wpe_ld] at h0
      by_cases he0 : e = 0
      · subst he0
        obtain ⟨hm, hn, rfl⟩ := h0 rfl
        hw_go
        hw_end
        refine ⟨t, rfl, hm, hn, ?_⟩
        refine ⟨⟨?_, ?_, ?_⟩, rfl⟩ <;> io_mem
      · obtain rfl := h1 he0
        hw_go
        hw_step c_backup_fail
        · exact bad_after (bad_err he0)
        · rintro _ _ _ ⟨_, ⟨⟩⟩

end BackupEx
