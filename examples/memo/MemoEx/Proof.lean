import MemoEx.Asm
import MemoEx.Fn.__wasm_init_memory.Proof
import MemoEx.Fn.cube.Proof
import MemoEx.Fn.tick.Proof
import Jeongbon.Assemble.ParInst

/-! # memo 모듈의 최종 정리: 스레드마다 인스턴스를 만들고 메모리는 함께 쓴다 -/

namespace MemoEx
set_option maxRecDepth 1000000

open Jeongbon Jeongbon.Wasm Jeongbon.Logic Jeongbon.Logic.Conc Jeongbon.Rules Jeongbon.Lib Jeongbon.Assemble Jeongbon.Elab Asm

/-- 새 인스턴스의 전역 변수는 처음 값이다 -/
theorem glob0 {A : store} (h : IShape M A) : Glob (iM A M) (iS A M) :=
  ⟨65536, 0, by decide, h.glob' 0 (by kernel_rfl), h.glob' 2 (by kernel_rfl), h.glob' 3 (by kernel_rfl)⟩

theorem len0 : (memInit shared).BYTES.length = 131072 := List.length_replicate ..

noncomputable def proof (I : Impl) : InstProof I M memo shared Unit where
  tys := tys
  K := K
  busy := busy
  Ys := Ys
  Yn := by simp [Ys]
  Yd := by
    intro ι ι' y y' h1 h2 _ ⟨k, h3, h4⟩
    simp only [Ys, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h1 h2
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> first | rfl | (simp only [inY] at h3 h4; omega)
  g0 := ()
  g0v := trivial
  noTrap _ _ h := h
  Base := Base
  baseV _ _ _ hI h hV := h.virt hI.mem0 hV
  imps := by kernel_rfl
  shr := rfl
  inst := inst
  sep := sepOk
  is0 := is0
  code := code
  own0 := by kernel_rfl
  dep0 := by simp [is0, sdepth]
  tysOk := tysOk
  depth := by decide
  start := by
    intro s mi hs hm hI hw hf hmem
    have hm0 := hI.mem0
    obtain ⟨a, fi, ha, hfi, rfl, hF⟩ := fn___wasm_init_memory hI hw
    obtain ⟨hsh, hl0, hz0⟩ := fresh_mem hI hmem rfl
    have hG : Glob fi.MODULE s := by rw [hs, hm]; exact glob0 (ishape (inst _) sepOk)
    refine tw_top (tw_call_fn (E := .nil) (args := []) (a := a) (.nil (Nat.le_refl 1000)) hF hw hf (.«%» (by decide)) ha hfi (by simp) rfl (by decide) fun hz => ?_)
    unfold callFrame at hz ⊢
    refine Fn.__wasm_init_memory.first _ rfl hm0 hf hz hsh (hl0.trans len0) (hz0 4 65540) ?_
    intro S' hw' hfs hsh' hlen hg e1 e2
    refine ⟨.«%;%» hw' hf, rfl, ⟨hfs, hsh', hlen, ?_⟩, rfl, rfl, ?_⟩
    · obtain ⟨sp, n, h⟩ := hG; exact ⟨sp, n, by simpa only [sof_mk, hg] using h⟩
    have hπ : ∀ k, πall s (0, k) = some 1 := fun k => πall_own hsh
    have w0 := word_at (S := S') (y := y0) hm0 (by rw [hlen]; decide)
    have w1 := word_at (S := S') (y := y1) hm0 (by rw [hlen]; decide)
    refine splits_word cell0 (u := some memo.init) (tg' := .none) (fun i hi => ⟨hπ i, w0.1 i hi⟩) (congrArg some (w0.2.trans e1).symm) (.inr ⟨rfl, rfl⟩) ?_
    refine splits_word cell1 (u := none) (tg' := .none) (fun i hi => ⟨?_, w1.1 i hi⟩) ⟨rfl, w1.2.trans e2⟩ (.inl ⟨rfl, rfl⟩) trivial
    rw [if_neg fun h => by have h1 := h.2.2; have h2 := hi.1; simp only at h1 h2; omega]
    exact hπ i
  start1 := by
    intro A s mi cb hA hs hm hI hw hf hmv hall
    have hm0 := hI.mem0
    obtain ⟨a, fi, ha, hfi, rfl, hF⟩ := fn___wasm_init_memory hI hw
    obtain ⟨hsh, hl0⟩ := later_mem hI hmv hall
    have hB : Base fi.MODULE s := ⟨hsh, hl0.trans len0, by rw [hs, hm]; exact glob0 hA⟩
    refine tw_top (tw_call_fn (E := .nil) (args := []) (a := a) (.nil (Nat.le_refl 1000)) hF hw hf (.«%» (by decide)) ha hfi (by simp) rfl (by decide) fun hz => ?_)
    unfold callFrame at hz ⊢
    exact Fn.__wasm_init_memory.later _ rfl hm0 hf hz hB
  exports := by
    intro nm hnm
    simp only [memo, List.mem_cons, List.not_mem_nil, or_false] at hnm
    rcases hnm with rfl | rfl
    · refine ⟨2, _, _, by kernel_rfl, rfl, ?_⟩
      intro mi A s args cb f0 yy fa hI hB hw _ hargs hfa hf0 hyy
      have hm0 := hI.mem0
      obtain rfl := argsOk_nil hargs
      obtain ⟨a, fi, ha, hfi, rfl, hF⟩ := fn_tick hI hw
      obtain rfl : a = fa := by rw [ha] at hfa; cases hfa; rfl
      refine ⟨by simp, tw_top (tw_enter_fn (E := .nil) (.nil (Nat.le_refl 1000)) hF hw hf0 hfi hyy (by simp) rfl (by decide) fun hz => ?_)⟩
      unfold callFrame at hz ⊢
      exact Fn.tick.thread _ rfl hm0 hf0 hz hB
    · refine ⟨1, _, _, by kernel_rfl, rfl, ?_⟩
      intro mi A s args cb f0 yy fa hI hB hw _ hargs hfa hf0 hyy
      have hm0 := hI.mem0
      obtain ⟨_, _, rfl, hv, ht⟩ := argsOk_cons hargs
      obtain rfl := argsOk_nil ht
      obtain ⟨n, hn, rfl⟩ := val_i32 hv
      obtain ⟨a, fi, ha, hfi, rfl, hF⟩ := fn_cube hI hw
      obtain rfl : a = fa := by rw [ha] at hfa; cases hfa; rfl
      refine ⟨by simp [ownV], tw_top (tw_enter_fn (E := .nil) (args := [i32v n]) (.nil (Nat.le_refl 1000)) hF hw hf0 hfi hyy
        (by simp only [List.mem_singleton, forall_eq]; exact val_ok_wf hv) rfl (by decide) fun hz => ?_)⟩
      unfold callFrame at hz ⊢
      exact Fn.cube.thread _ rfl rfl rfl hI.globs hn hf0 hz hB

/-- **최종 정리** -/
theorem verified : Wasm.Verified Lock.bytes spec :=
  instVerified bytes_eq bytes.valid linkOk fun I => ⟨proof I⟩

end MemoEx
