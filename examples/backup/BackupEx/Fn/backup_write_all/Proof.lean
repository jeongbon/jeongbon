import BackupEx.Fn.backup_write_all.Deps
import BackupEx.Mem
import Jeongbon.Tool.Io

/-! # `write_all`: 버퍼의 `n`바이트를 다 쓴다 -/

namespace BackupEx
open Jeongbon.Wasm Jeongbon.Wasm.Wasi Jeongbon.Logic Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib Jeongbon.Assemble

jb_io BackupEx.Fn.backup_write_all (fd n : Nat)
  requires args = [i32c fd, i32c n] ∧ fd < 2 ^ 32 ∧ Mem m S ∧ 0 < n ∧ n ≤ 1024 ∧ w.opened fd = some openTo
  ensures vs = [] ∧ Mem m S' ∧ Wrote fd (txt S m 1048592 n) w w'
  by
    unfold Mem at *
    jb_split
    hw_go
    generalize hA : txt S m 1048592 n = A at *
    have hAl : A.length = n := by rw [← hA]; simp
    refine hw_loop (S := prog) (fun (l : Nat) (w' : Wasi.World) s' ls => ∃ k x, k + l = n ∧ 0 < l ∧ ls = [some (i32c fd), some (i32c l), some (i32c 1048560), some (i32c (1048592 + k)), some (i32c x)] ∧ x < 2 ^ 32 ∧
        Wrote fd (A.take k) w w' ∧ s'.FUNCS = S.FUNCS ∧ sgval s' m x0 = some (i32c 1048560) ∧ mlen s' m = 1114112 ∧ txt s' m 1048592 n = A ∧
        txt s' m 1048576 8 = ascii "note.txt" ∧ txt s' m 1048584 8 = ascii "note.bak")
      id n (by assumption) ?_ ?_
    · refine ⟨0, 0, by omega, by assumption, rfl, by omega, Wrote.refl, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> io_mem
    · rintro l w1 s1 _ ⟨k, x, hk, hl, rfl, hx, hW, hF1, hg1, hl1, ht1, hn1, hn2⟩ hz1 ih
      unfold i32c at *
      hw_in
      hw_step (c_fd_write fd 1048564 1048572 (1048592 + k) l)
      · exact (hW.opened fd).trans (by assumption)
      rintro w2 _ _ ⟨e, c, rfl, he2, hc2, rfl, h0, h1⟩ hz2 - -
      simp (disch := wpe_mem) only [wpe_ld] at h0
      have htp : txt s1 m (1048592 + k) l = A.drop k := by
        rw [txt_part (n := n) (by omega), ht1]; exact List.take_of_length_le (by rw [List.length_drop, hAl]; omega)
      rw [htp] at h0
      by_cases he0 : e = 0
      · subst he0; clear h1
        obtain ⟨hcl, rfl⟩ := h0 rfl; clear h0
        have hW2 := hW.step (x := A.drop k) (c := c)
        rw [← List.take_add] at hW2
        hw_go
        · hw_step c_backup_fail
          · obtain rfl : c = 0 := by omega
            refine bad_after ?_
            cases h : A.drop k with
            | nil => have := congrArg List.length h; simp [hAl] at this; omega
            | cons => rfl
          · rintro _ _ _ ⟨_, ⟨⟩⟩
        · refine ih (l - c) _ _ _ ?_ ⟨k + c, c, by omega, by omega, by rw [Nat.add_assoc], hc2, hW2, ?_, ?_, ?_, ?_, ?_, ?_⟩ (by assumption)
          · show l - c < l
            have : c ≠ 0 := by rintro rfl; omega
            omega
          all_goals io_mem
        · rw [List.take_of_length_le (by omega)] at hW2
          hw_go
          hw_end
          refine ⟨hF1, ⟨?_, ?_, ?_⟩, hW2⟩ <;> io_mem
      · obtain rfl := h1 he0; clear h0 h1
        hw_go
        hw_step c_backup_fail
        · exact bad_after (bad_err he0)
        · rintro _ _ _ ⟨_, ⟨⟩⟩

end BackupEx
