import UpperEx.Fn.upper_write_all.Deps
import UpperEx.Mem
import Jeongbon.Tool.Io

/-! # `write_all`: 버퍼의 `n`바이트를 다 쓴다 -/

namespace UpperEx
open Jeongbon.Wasm Jeongbon.Wasm.Wasi Jeongbon.Logic Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib Jeongbon.Assemble

jb_io UpperEx.Fn.upper_write_all (n : Nat)
  requires args = [i32c n] ∧ Mem m S ∧ 0 < n ∧ n ≤ 1024 ∧ w.err = [] ∧ w.out ++ txt S m 1048576 n = w.inp.map up
  ensures vs = [] ∧ Mem m S' ∧ w'.err = [] ∧ w'.out = w'.inp.map up ∧ w'.inp = w.inp ∧ w'.eof = w.eof
  by
    unfold Mem at *
    jb_split
    hw_go
    generalize hA : txt S m 1048576 n = A at *
    have hw : Wasi.World.out w ++ A = (Wasi.World.inp w).map up := by assumption
    have hAl : A.length = n := by rw [← hA]; simp
    refine hw_loop (S := prog) (fun (l : Nat) (w' : Wasi.World) s' ls => ∃ k x, k + l = n ∧ 0 < l ∧ ls = [some (i32c l), some (i32c 1048560), some (i32c (1048576 + k)), some (i32c x)] ∧ x < 2 ^ 32 ∧
        w'.err = [] ∧ w'.inp = w.inp ∧ w'.eof = w.eof ∧ w'.out = w.out ++ A.take k ∧
        s'.FUNCS = S.FUNCS ∧ MemOk s' m x0 ∧ sgval s' m x0 = some (i32c 1048560) ∧ mlen s' m = 1114112 ∧ txt s' m 1048576 n = A)
      id n (by assumption) ?_ ?_
    · refine ⟨0, 0, by omega, by assumption, rfl, by omega, by assumption, rfl, rfl, by simp, ?_, ?_, ?_, ?_, ?_⟩ <;> io_mem
    · rintro l w1 s1 _ ⟨k, x, hk, hl, rfl, hx, he, hi, hf, ho, hF1, hk1, hg1, hl1, ht1⟩ hz1 ih
      unfold i32c at *
      hw_in
      hw_step (c_fd_write 1 1048564 1048572 (1048576 + k) l)
      rintro w2 _ _ ⟨e, c, rfl, he2, hc2, rfl, h0, h1⟩ hz2 - -
      simp (disch := wpe_mem) only [wpe_ld] at h0
      have htp : txt s1 m (1048576 + k) l = A.drop k := by
        rw [txt_part (n := n) (by omega), ht1]; exact List.take_of_length_le (by rw [List.length_drop, hAl]; omega)
      rw [htp] at h0
      have hout : ∀ c, w1.out ++ (A.drop k).take c = w.out ++ A.take (k + c) := by
        intro c; rw [ho, List.append_assoc, ← List.take_add]
      have hpre : ∀ j, w.out ++ A.take j <+: w1.inp.map up := by
        intro j; rw [hi, ← hw]; exact (List.prefix_append_right_inj _).mpr (List.take_prefix _ _)
      by_cases he0 : e = 0
      · subst he0; clear h1
        obtain ⟨hcl, rfl⟩ := h0 rfl; clear h0
        have hne : (A.drop k).isEmpty = false := by
          have : (A.drop k).length = l := by simp [hAl]; omega
          cases h : A.drop k with
          | nil => rw [h] at this; simp at this; omega
          | cons => rfl
        have hwr : ∀ x, World.write w1 1 x = { w1 with out := w1.out ++ x } := fun x => rfl
        simp only [hwr, hout, hne]
        hw_go
        · hw_step c_upper_fail
          · obtain rfl : c = 0 := by omega
            simp
          · exact hpre _
          · rintro _ _ _ ⟨_, ⟨⟩⟩
        · refine ih (l - c) _ _ _ ?_ ⟨k + c, c, by omega, by omega, by rw [Nat.add_assoc], hc2, he, hi, hf, rfl, ?_, ?_, ?_, ?_, ?_⟩ (by assumption)
          · show l - c < l
            have : c ≠ 0 := by rintro rfl; omega
            omega
          all_goals io_mem
        · hw_go
          hw_end
          refine ⟨hF1, ?_, he, ?_, hi, hf⟩
          · io_mem
          · show w.out ++ A.take (k + c) = w1.inp.map up
            rw [hi, ← hw, List.take_of_length_le (by omega)]
      · obtain rfl := h1 he0; clear h0 h1
        hw_go
        hw_step c_upper_fail
        · rw [ho]; exact hpre k
        · rintro _ _ _ ⟨_, ⟨⟩⟩

end UpperEx
