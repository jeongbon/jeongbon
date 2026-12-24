import UpperEx.Fn.upper_read.Deps
import UpperEx.Mem
import Jeongbon.Tool.Io

/-! # `read`: 버퍼에 읽은 만큼이 세상의 입력에 더해진다 -/

namespace UpperEx
open Jeongbon.Wasm Jeongbon.Wasm.Wasi Jeongbon.Logic Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib Jeongbon.Assemble

jb_io UpperEx.Fn.upper_read
  requires args = [] ∧ Mem m S ∧ w.err = [] ∧ w.out = w.inp.map up
  ensures ∃ n, vs = [i32c n] ∧ n ≤ 1024 ∧ Mem m S' ∧ w'.err = [] ∧ w'.out = w.out ∧ w'.inp = w.inp ++ txt S' m 1048576 n ∧ (n = 0 → w'.eof = true)
  by
    unfold Mem at *
    jb_split
    hw_go
    hw_step (c_fd_read 1048564 1048572 1048576 1024)
    rintro w2 _ _ ⟨e, c, bs, rfl, he, hc, hbl, hb, rfl, h0, h1⟩ hz2 - -
    by_cases he0 : e = 0
    · subst he0
      obtain ⟨hcl, rfl⟩ := h0 rfl
      hw_go
      hw_end
      refine ⟨c, rfl, hcl, ?_, ?_, ?_, ?_⟩
      · io_mem
      · io_mem
      · simp (disch := wpe_mem) only [wpe_ld]
        rw [Jeongbon.Lib.Wasi.txt_fill (by omega) (by wpe_mem)]
      · rintro rfl; simp
    · obtain rfl := h1 he0
      hw_go
      hw_step c_upper_fail
      · exact ‹_ = List.map up _› ▸ List.prefix_refl _
      · rintro _ _ _ ⟨_, ⟨⟩⟩

end UpperEx
