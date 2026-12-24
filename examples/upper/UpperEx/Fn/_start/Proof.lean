import UpperEx.Fn._start.Deps
import UpperEx.Mem
import Jeongbon.Tool.Io

/-! # `_start`: 읽고, 바꾸고, 쓰기를 입력이 끝날 때까지 -/

namespace UpperEx
open Jeongbon.Wasm Jeongbon.Wasm.Wasi Jeongbon.Logic Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib Jeongbon.Assemble

/-- 명세의 상태와 메모리의 관계 -/
@[wpe_unfold] def Inv (m : moduleinst) (w : Wasi.World) (S : store) : Prop := w.err = [] ∧ w.out = w.inp.map up ∧ Mem m S

jb_io UpperEx.Fn._start
  requires args = [] ∧ Inv m w S
  ensures vs = [] ∧ w'.eof = true ∧ Inv m w' S'
  by
    unfold Inv at *
    jb_split
    hw_go
    refine hw_ever (S := prog) (fun (w : Wasi.World) s ls => ∃ x, ls = [some (i32c x)] ∧ x < 2 ^ 32 ∧ s.FUNCS = S.FUNCS ∧ w.err = [] ∧ w.out = w.inp.map up ∧ Mem m s)
      (by assumption) ⟨0, rfl, by omega, rfl, by assumption, by assumption, by assumption⟩ ?_
    rintro Ψ hΨ w1 s1 _ ⟨x, rfl, hx, hF1, he, ho, hk1, hg1, hl1⟩ hz1 ih
    unfold i32c at *
    hw_in
    hw_step c_upper_read
    rintro w2 s2 _ ⟨hF2, c, rfl, hc, ⟨hk2, hg2, hl2⟩, he2, ho2, hi2, hf2⟩ hz2 - -
    by_cases h0 : c = 0
    · subst h0
      hw_go
      hw_end_by hΨ
      refine ⟨hF2, by assumption, he2, ?_, hk2, hg2, hl2⟩
      rw [ho2, hi2, ho]; simp
    · hw_go
      hw_step (c_upper_write_all c)
      · show w2.out ++ _ = w2.inp.map up
        rw [ho2, hi2, ho, ‹txt _ m 1048576 c = _›, List.map_append]
      · rintro w3 s4 _ ⟨hF4, rfl, hM4, he4, ho4, hi4, -⟩ hz4 - -
        hw_go
        refine ih w3 s4 _ ?_ ⟨c, rfl, by omega, hF4, he4, ho4, hM4⟩ (by assumption)
        rintro rfl
        have := congrArg List.length (hi4.trans hi2)
        simp at this; omega

end UpperEx
