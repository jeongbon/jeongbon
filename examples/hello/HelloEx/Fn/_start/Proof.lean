import HelloEx.Fn._start.Deps
import HelloEx.Spec
import Jeongbon.Tool.Io

/-! # `_start`: 글을 다 쓸 때까지 `fd_write`를 부른다 -/

namespace HelloEx
open Jeongbon.Wasm Jeongbon.Wasm.Wasi Jeongbon.Logic Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib Jeongbon.Assemble

/-- 모듈이 늘 지키는 것: 스택 꼭대기, 메모리 길이, 글 -/
def Mem (m : moduleinst) (s : store) : Prop :=
  sgval s m x0 = some (i32c 1048576) ∧ mlen s m = 1114112 ∧ txt s m 1048576 14 = msg

jb_io HelloEx.Fn._start
  requires args = [] ∧ Mem m S
  ensures vs = [] ∧ printed w w' ∧ Mem m S'
  by
    unfold Mem at *
    jb_split
    hw_go
    refine hw_loop (S := prog) (fun (l : Nat) (w' : Wasi.World) s' ls => ∃ k x, k + l = 14 ∧ 0 < l ∧ ls = [some (i32c 1048560), some (i32c l), some (i32c (1048576 + k)), some (i32c x)] ∧ x < 2 ^ 32 ∧
        w'.err = w.err ∧ w'.out = w.out ++ msg.take k ∧ s'.FUNCS = S.FUNCS ∧ sgval s' m x0 = some (i32c 1048560) ∧ mlen s' m = 1114112 ∧ txt s' m 1048576 14 = msg)
      id 14 (by assumption) ?_ ?_
    · refine ⟨0, 0, rfl, by omega, rfl, by omega, rfl, by simp, ?_, ?_, ?_, ?_⟩ <;> io_mem
    · rintro l w1 s1 _ ⟨k, x, hk, hl, rfl, hx, he, ho, hF1, hg1, hl1, ht1⟩ hz1 ih
      unfold i32c at *
      hw_in
      hw_step (c_fd_write 1 1048564 1048572 (1048576 + k) l)
      rintro w2 _ _ ⟨e, c, rfl, he2, hc2, rfl, h0, h1⟩ hz2 - -
      simp (disch := wpe_mem) only [wpe_ld] at h0
      have hml : msg.length = 14 := rfl
      have htp : txt s1 m (1048576 + k) l = msg.drop k := by
        rw [txt_part (n := 14) (by omega), ht1]; exact List.take_of_length_le (by rw [List.length_drop, hml]; omega)
      rw [htp] at h0
      have hout : ∀ c, w1.out ++ (msg.drop k).take c = w.out ++ msg.take (k + c) := by
        intro c; rw [ho, List.append_assoc, ← List.take_add]
      by_cases he0 : e = 0
      · subst he0; clear h1
        obtain ⟨hcl, rfl⟩ := h0 rfl; clear h0
        have hne : (msg.drop k).isEmpty = false := by
          have : (msg.drop k).length = l := by simp [hml]; omega
          cases h : msg.drop k with
          | nil => rw [h] at this; simp at this; omega
          | cons => rfl
        have hwr : ∀ x, World.write w1 1 x = { w1 with out := w1.out ++ x } := fun x => rfl
        simp only [hwr, hout, hne]
        hw_go
        · hw_end
          refine ⟨by io_mem, ⟨he, k + c, by rw [hml]; omega, rfl, fun hf => ?_⟩, ?_, ?_⟩
          · have : c ≠ 0 := by rintro rfl; simp at hf
            rw [hml]; omega
          all_goals io_mem
        · refine ih (l - c) _ _ _ ?_ ⟨k + c, c, by omega, by omega, by rw [Nat.add_assoc], hc2, he, rfl, ?_, ?_, ?_, ?_⟩ (by assumption)
          · show l - c < l
            have : c ≠ 0 := by rintro rfl; omega
            omega
          all_goals io_mem
        · hw_end
          refine ⟨by io_mem, ⟨he, k + c, by rw [hml]; omega, rfl, fun hf => by rw [hml]; omega⟩, ?_, ?_⟩
          all_goals io_mem
      · obtain rfl := h1 he0; clear h0 h1
        hw_go
        all_goals hw_end
        refine ⟨by io_mem, ⟨he, k, by rw [hml]; omega, ho, fun hf => by simp at hf⟩, ?_, ?_⟩
        all_goals io_mem

end HelloEx
