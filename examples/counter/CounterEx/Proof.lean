import CounterEx.Asm
import CounterEx.Fn.__wasm_init_memory.Proof
import CounterEx.Fn.get.Proof
import CounterEx.Fn.incr.Proof
import Jeongbon.Assemble.ParMod

/-! # counter 모듈의 최종 정리: 락 하나가 수 하나를 지킨다 -/

namespace CounterEx
set_option maxRecDepth 1000000

open Jeongbon Jeongbon.Wasm Jeongbon.Logic Jeongbon.Logic.Conc Jeongbon.Rules Jeongbon.Lib Jeongbon.Assemble Jeongbon.Elab Asm

/-- 락의 위치와 락이 지키는 영역 -/
abbrev y : ILoc := ⟨0, 65536, 4⟩
abbrev D : Nat × Nat → Bool := rng 0 65540 65544
/-- 락의 불변식: 메모리의 수가 추상 상태다 -/
abbrev Inv (a : Nat) (S : store) : Prop := sld32 S (cM M) x0 65540 = a
noncomputable abbrev K : Nat → Meaning (GG counter.A Unit) := fun _ => lockK y D Inv
abbrev busy : Bz := lockBz (fun _ => y) fun _ _ => False

theorem mem0 : (cM M).MEMS[0]? = some 0 := by kernel_rfl

theorem lock : LockAt K busy 0 y D Inv where
  hK := rfl
  hB _ := .rfl
  hC _ := .rfl
  inv a S S' h h1 := (sld_congr (k := 4) mem0 fun i h1 h2 => (h (0, i) (by simp [rng]; omega)).symm).trans h1
  off k h := by simp [rng, inY] at h ⊢; omega
  mem c h := (rng_iff.1 h).1
  ne := ⟨(0, 65540), by decide⟩

/-- 준비된 저장소: 메모리 0이 공유되고 크기가 두 쪽이다 -/
def Base (s : store) : Prop := Shr s 0 ∧ (smbytes s (cM M) x0).length = 131072

noncomputable def proof (I : Impl) : ConcProof I M counter Unit where
  tys := tys
  K := K
  busy := busy
  Ys := [(0, y)]
  Yn := by simp
  Yd := by intro ι ι' y1 y2 h1 h2 _ _; simp at h1 h2; rw [h1.1, h2.1]
  g0 := ()
  g0v := trivial
  Base := Base
  baseV _ _ h hV := have h1 := virt_facts mem0 hV h.1; ⟨h1.1, h1.2.trans h.2⟩
  inst := inst
  code := codeP
  tysOk := tysOk
  depth := by decide
  start := by
    intro hw hf
    have h0 : Base (cS M) := ⟨by unfold Shr; kernel_rfl, by kernel_rfl⟩
    obtain ⟨fi, hfi, hm, hF⟩ := fn___wasm_init_memory rfl hw
    rw [show startInstrs (startOf M) = [.CALL (.«%» 0)] by kernel_rfl]
    refine tw_top (tw_call_fn (E := .nil) (args := []) (a := 0) (.nil (Nat.le_refl 1000)) hF hw hf (.«%» (by decide)) (by kernel_rfl) hfi (by simp) rfl (by decide) fun hz => ?_)
    unfold callFrame at hz ⊢
    rw [hm] at hz ⊢
    refine Fn.__wasm_init_memory.thread _ rfl mem0 hf hz h0.1 h0.2 (by kernel_rfl) ?_
    intro S' hw' hfs hsh hlen e1 e2
    refine ⟨.«%;%» hw' hf, rfl, ⟨hfs, hsh, hlen⟩, rfl, rfl, ?_⟩
    have hπ : ∀ k, πall (cS M) (0, k) = some 1 := fun k => πall_own h0.1
    refine splits_lock lock hw' (fun i hi => ⟨hπ i, bval_zero mem0 (by rw [hlen]; decide) e1 i hi.1 hi.2⟩) ?_ e2 (Ys := []) trivial fun _ => rfl
    rintro ⟨a, i⟩ hc
    obtain ⟨rfl, h1, h2⟩ := rng_iff.1 hc
    exact ⟨hπ i, bval_some mem0 (Nat.lt_of_lt_of_eq (Nat.lt_trans h2 (by decide)) hlen.symm)⟩
  exports := by
    intro nm hnm
    simp only [counter, List.mem_cons, List.not_mem_nil, or_false] at hnm
    rcases hnm with rfl | rfl
    · refine ⟨2, _, _, by kernel_rfl, rfl, ?_⟩
      intro s args cb f0 yy hw hfs ⟨hsh, hlen⟩ _ hargs hf0 hyy
      obtain rfl := argsOk_nil hargs
      obtain ⟨fi, hfi, hm, hF⟩ := fn_incr hfs hw
      refine tw_top (tw_enter_fn (E := .nil) (.nil (Nat.le_refl 1000)) hF hw hf0 hfi hyy (by simp) rfl (by decide) fun hz => ?_)
      unfold callFrame at hz ⊢
      rw [hm] at hz ⊢
      exact Fn.incr.thread _ rfl mem0 lock hf0 hz hsh hlen
    · refine ⟨1, _, _, by kernel_rfl, rfl, ?_⟩
      intro s args cb f0 yy hw hfs ⟨hsh, hlen⟩ _ hargs hf0 hyy
      obtain rfl := argsOk_nil hargs
      obtain ⟨fi, hfi, hm, hF⟩ := fn_get hfs hw
      refine tw_top (tw_enter_fn (E := .nil) (.nil (Nat.le_refl 1000)) hF hw hf0 hfi hyy (by simp) rfl (by decide) fun hz => ?_)
      unfold callFrame at hz ⊢
      rw [hm] at hz ⊢
      exact Fn.get.thread _ rfl mem0 lock hf0 hz hsh hlen

/-- **최종 정리** -/
theorem verified : Wasm.Verified Lock.bytes spec :=
  concVerified bytes_eq bytes.valid linkOk fun I => ⟨proof I⟩

end CounterEx
