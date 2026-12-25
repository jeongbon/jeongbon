import PerThreadEx.Asm
import PerThreadEx.Fn.__wasm_init_tls.Proof
import PerThreadEx.Fn.__wasm_init_memory.Proof
import PerThreadEx.Fn.perthread_thread_area.Proof
import PerThreadEx.Fn.thread_start.Proof
import PerThreadEx.Fn.f7.Proof
import PerThreadEx.Fn.cube.Proof
import PerThreadEx.Fn.digit.Proof
import PerThreadEx.Fn.tick.Proof
import Jeongbon.Assemble.ParInst

/-! # perthread 모듈의 최종 정리: 스레드마다 인스턴스를 만들고, 공유 메모리 안에 저마다 섀도 스택과 TLS 구역을 갖는다 -/

namespace PerThreadEx
set_option maxRecDepth 1000000

open Jeongbon Jeongbon.Wasm Jeongbon.Logic Jeongbon.Logic.Conc Jeongbon.Rules Jeongbon.Lib Jeongbon.Assemble Jeongbon.Elab Asm

theorem len0 : (memInit shared).BYTES.length = 131072 := List.length_replicate ..

/-- 갓 만든 인스턴스의 환경 -/
theorem env0 {A s : store} {mi : moduleinst} (h : IShape M A) (hs : s = iS A M) (hm : mi = iM A M) (hI : IsI M mi s) (hw : store.wf s) (hsh : Shr s 0)
    (hl : (smbytes s mi x0).length = 131072) : Env mi s.FUNCS s ∧ sgval s mi (.«%» 0) = some (i32v 65536) := by
  have h0 : sgval s mi (.«%» 0) = some (i32v 65536) := by rw [hs, hm]; exact h.glob' 0 (by kernel_rfl)
  exact ⟨⟨⟨hw, hI.mem0, hsh, hl, rfl⟩, by rw [hs, hm]; exact h.data' 0 (by kernel_rfl), ⟨0, by rw [hs, hm]; exact h.glob' 1 (by kernel_rfl)⟩, ⟨_, h0⟩, hI.globs⟩, h0⟩

section
variable {I : Impl} {mi : moduleinst} {s : store} (hI : IsI M mi s) (hw : store.wf s)
include hI hw

theorem t_tls {K busy} : ∃ a, mi.FUNCS[0]? = some a ∧ ThrFn perthread I K busy s.FUNCS a 1 1 (tlsC mi s.FUNCS) true := by
  obtain ⟨a, fi, ha, hfi, rfl, hF⟩ := fn___wasm_init_tls hI hw
  refine ⟨a, ha, .mkG hfi hF rfl (Nat.le_refl _) fun Φ c r S0 f0 E args hE hf0 hfs hz hl h => ?_⟩
  obtain ⟨t, rfl, h'⟩ := id h
  unfold callFrame at hz ⊢
  exact Fn.__wasm_init_tls.thread _ rfl rfl rfl hE (Nat.le_refl _) hf0 hz h

theorem t_mem1 {K busy} : ∃ a, mi.FUNCS[1]? = some a ∧ ThrFn perthread I K busy s.FUNCS a 0 1 (initC1 mi s.FUNCS) true := by
  obtain ⟨a, fi, ha, hfi, rfl, hF⟩ := fn___wasm_init_memory hI hw
  refine ⟨a, ha, .mkG hfi hF rfl (Nat.le_refl _) fun Φ c r S0 f0 E args hE hf0 hfs hz hl h => ?_⟩
  obtain rfl := List.length_eq_zero_iff.1 hl
  unfold callFrame at hz ⊢
  exact Fn.__wasm_init_memory.first _ rfl rfl rfl hE (Nat.le_refl _) hf0 hz h

theorem t_mem2 {cb} : ∃ a, mi.FUNCS[1]? = some a ∧ ThrFn perthread I K busy s.FUNCS a 0 1 (initC2 mi s.FUNCS cb) true := by
  obtain ⟨a, fi, ha, hfi, rfl, hF⟩ := fn___wasm_init_memory hI hw
  refine ⟨a, ha, .mkG hfi hF rfl (Nat.le_refl _) fun Φ c r S0 f0 E args hE hf0 hfs hz hl h => ?_⟩
  obtain rfl := List.length_eq_zero_iff.1 hl
  unfold callFrame at hz ⊢
  exact Fn.__wasm_init_memory.later _ rfl rfl rfl hE (Nat.le_refl _) hf0 hz h

theorem t_area1 {K busy} : ∃ a, mi.FUNCS[3]? = some a ∧ ThrFn perthread I K busy s.FUNCS a 0 1 (areaC1 mi s.FUNCS) true := by
  obtain ⟨a, fi, ha, hfi, rfl, hF⟩ := fn_perthread_thread_area hI hw
  refine ⟨a, ha, .mkG hfi hF rfl (Nat.le_refl _) fun Φ c r S0 f0 E args hE hf0 hfs hz hl h => ?_⟩
  obtain rfl := List.length_eq_zero_iff.1 hl
  unfold callFrame at hz ⊢
  exact Fn.perthread_thread_area.first _ rfl hE (Nat.le_refl _) hf0 hz h

theorem t_area2 {cb} : ∃ a, mi.FUNCS[3]? = some a ∧ ThrFn perthread I K busy s.FUNCS a 0 1 (areaC2 mi s.FUNCS cb) true := by
  obtain ⟨a, fi, ha, hfi, rfl, hF⟩ := fn_perthread_thread_area hI hw
  refine ⟨a, ha, .mkG hfi hF rfl (Nat.le_refl _) fun Φ c r S0 f0 E args hE hf0 hfs hz hl h => ?_⟩
  obtain rfl := List.length_eq_zero_iff.1 hl
  unfold callFrame at hz ⊢
  exact Fn.perthread_thread_area.later _ rfl hE (Nat.le_refl _) hf0 hz h

theorem t_start1 {K busy} : ∃ a, mi.FUNCS[2]? = some a ∧ ThrFn perthread I K busy s.FUNCS a 0 2 (startC1 mi s.FUNCS) true := by
  obtain ⟨a0, h0, T0⟩ := t_area1 (I := I) (K := K) (busy := busy) hI hw
  obtain ⟨a1, h1, -⟩ := t_tls (I := I) (K := K) (busy := busy) hI hw
  obtain ⟨a, fi, ha, hfi, rfl, hF⟩ := fn_thread_start hI hw
  refine ⟨a, ha, .mkG hfi hF rfl (by decide) fun Φ c r S0 f0 E args hE hf0 hfs hz hl h => ?_⟩
  obtain rfl := List.length_eq_zero_iff.1 hl
  unfold callFrame at hz ⊢
  exact Fn.thread_start.first _ rfl rfl rfl (by decide) (by decide) h0 h1 T0 hE hf0 hz h

theorem t_start2 {cb} : ∃ a, mi.FUNCS[2]? = some a ∧ ThrFn perthread I K busy s.FUNCS a 0 2 (startC2 mi s.FUNCS cb) true := by
  obtain ⟨a0, h0, T0⟩ := t_area2 (I := I) (cb := cb) hI hw
  obtain ⟨a1, h1, T1⟩ := t_tls (I := I) (K := K) (busy := busy) hI hw
  obtain ⟨a, fi, ha, hfi, rfl, hF⟩ := fn_thread_start hI hw
  refine ⟨a, ha, .mkG hfi hF rfl (by decide) fun Φ c r S0 f0 E args hE hf0 hfs hz hl h => ?_⟩
  obtain rfl := List.length_eq_zero_iff.1 hl
  unfold callFrame at hz ⊢
  exact Fn.thread_start.later _ rfl rfl rfl (by decide) (by decide) h0 h1 T0 T1 hE hf0 hz h
end

/-- 시작이 끝난 메모리를 첫 인스턴스의 구역과 불변식 셋으로 나눈다 -/
theorem parts0 {mi : moduleinst} {s S' : store} {Fs st kn} (hE : Env mi Fs S') (hsh : Shr s 0) (hZ : Zone mi S' 0 65536 2)
    (e0 : sld32 S' mi x0 65552 = 1) (e1 : sld32 S' mi x0 68688 = 0) (e2 : sld32 S' mi x0 68692 = 2) :
    Parts perthread T3 K busy Ys [⟨1⟩, ⟨1⟩, ⟨1⟩] (Rest mi S') ⟨πall s, kn, some perthread.init, ⟨3⟩, st, [], []⟩ S' := by
  have hπ : ∀ k, πall s (0, k) = some 1 := fun k => πall_own hsh
  have hl := hE.ev.len
  have hb : ∀ k, k < 131072 → (bval S' 0 k).isSome := fun k h => bval_some hE.ev.mem (Nat.lt_of_lt_of_eq h hl.symm)
  have w0 := word_at (S := S') (y := y0) hE.ev.mem (by rw [hl]; decide)
  have w1 := word_at (S := S') (y := y1) hE.ev.mem (by rw [hl]; decide)
  have w2 := word_at (S := S') (y := y2) hE.ev.mem (by rw [hl]; decide)
  have hown : ∀ k, 65544 ≤ k → (if rng 0 0 65544 (0, k) = true then none else πall s (0, k)) = some 1 := fun k h => by
    rw [if_neg fun h' => by have := (rng_iff.1 h').2.2; omega]; exact hπ k
  refine ⟨own 0 65536, fun c => if rng 0 0 65544 c = true then none else πall s c, RA.unit, RA.unit, ⟨rfl, 0, 65536, 2, hZ, rfl⟩, ?_, RA.Upd.refl _, ?_⟩
  · intro c
    by_cases h : rng 0 0 65544 c = true
    · refine .inr ⟨?_, if_pos h⟩
      obtain ⟨a, k⟩ := c
      obtain rfl : a = 0 := (rng_iff.1 h).1
      exact (if_pos h).trans (hπ k).symm
    · exact .inl ⟨if_neg h, if_neg h⟩
  have v0 : yv y0 (fun i => (bval S' y0.a i).getD 0) = 1 := w0.2.trans e0
  have e : (RA.unit : T3) = RA.unit ⊙ Tk (yv y0 (fun i => (bval S' y0.a i).getD 0)) := by rw [v0]; rfl
  show Splits K busy [(0, y0), (1, y1), (2, y2)] _ ((tokG (some perthread.init), (RA.unit : T3)) : GG perthread.A T3)
  rw [e]
  refine splits_room (π := fun c => if rng 0 0 65544 c = true then none else πall s c) (gg := RA.unit) cell0 hE.ev.wf (fun i hi => ⟨hown i (by have := hi.1; simp only at this; omega), w0.1 i hi⟩) (by rw [v0]; exact ⟨by decide, by decide⟩) ?_ ?_
  · rintro ⟨a, k⟩ hc
    rw [v0] at hc
    obtain ⟨rfl, h1, h2⟩ := rng_iff.1 hc
    exact ⟨hown k (by omega), hb k (by omega)⟩
  rw [v0]
  have hq : ∀ k, 68688 ≤ k → (open Classical in if Pl 1 (0, k) = true ∨ (0 = y0.a ∧ inY y0 k) then none else (if rng 0 0 65544 (0, k) = true then none else πall s (0, k))) = some 1 := fun k h => by
    rw [if_neg]
    · exact hown k (by omega)
    · rintro (h' | ⟨-, h'⟩)
      · have := (rng_iff.1 h').2.2; omega
      · simp only [inY] at h'; omega
  refine splits_word cell1 (u := some perthread.init) (tg' := .none) (fun i hi => ⟨hq i hi.1, w1.1 i hi⟩) (congrArg some (w1.2.trans e1).symm) (.inr ⟨rfl, rfl⟩) ?_
  refine splits_word cell2 (u := none) (tg' := .none) (fun i hi => ⟨?_, w2.1 i hi⟩) ⟨rfl, w2.2.trans e2⟩ (.inl ⟨rfl, rfl⟩) trivial
  rw [if_neg fun h => by have h1 := h.2.2; have h2 := hi.1; simp only at h1 h2; omega]
  exact hq i (by have := hi.1; simp only at this; omega)

noncomputable def proof (I : Impl) : RegionProof I M perthread shared T3 where
  tys := tys
  K := K
  busy := busy
  Ys := Ys
  Yn := by simp [Ys]
  Yd := by
    intro ι ι' y y' h1 h2 _ ⟨k, h3, h4⟩
    simp only [Ys, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h1 h2
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> first | rfl | (simp only [inY] at h3 h4; omega)
  g0 := ⟨3⟩
  g0v := Nat.le_refl _
  Base := Base
  baseV _ _ _ hI h hV := have h1 := virt_facts hI.mem0 hV h.1; ⟨h1.1, h1.2.trans h.2⟩
  Rest := Rest
  cap := some 4
  tick := [⟨1⟩, ⟨1⟩, ⟨1⟩]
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
    obtain ⟨hsh, hl0, hz0⟩ := fresh_mem hI hmem rfl
    obtain ⟨hE0, hsp⟩ := env0 (ishape (inst _) sepOk) hs hm hI hw hsh (hl0.trans len0)
    obtain ⟨a0, h0, T0⟩ := t_mem1 (I := I) (K := K) (busy := busy) hI hw
    obtain ⟨a1, h1, T1⟩ := t_start1 (I := I) (K := K) (busy := busy) hI hw
    obtain ⟨a, fi, ha, hfi, rfl, hF⟩ := fn_f7 hI hw
    refine tw_top (tw_call_fn (E := .nil) (args := []) (a := a) (.nil (Nat.le_refl 1000)) hF hw hf (.«%» (by decide)) ha hfi (by simp) rfl (by decide) fun hz => ?_)
    unfold callFrame at hz ⊢
    refine Fn.f7.first _ rfl rfl (by decide) (by decide) h0 h1 T0 T1 (.nil (Nat.le_refl 1000)) hf hz ⟨rfl, fun k => πall_own hsh, hE0, hz0 4 68692, ?_⟩
    intro S' hE' g0 g1 e2 e3 e4 e5 e6
    refine tw_done ⟨.«%;%» hE'.ev.wf hf, rfl, ⟨hE'.ev.fs, hE'.ev.sh, hE'.ev.len⟩, rfl, rfl, ?_⟩
    exact parts0 hE' hsh ⟨by decide, .inl (by decide), by decide, g0.trans hsp, g1, e2, e3⟩ e4 e5 e6
  start1 := by
    intro A s mi cb i hi hcap hA hs hm hI hw hf hmv hall
    obtain ⟨hsh, hl0⟩ := later_mem hI hmv hall
    obtain ⟨hE0, -⟩ := env0 hA hs hm hI hw hsh (hl0.trans len0)
    obtain ⟨a0, h0, T0⟩ := t_mem2 (I := I) (cb := cb) hI hw
    obtain ⟨a1, h1, T1⟩ := t_start2 (I := I) (cb := cb) hI hw
    obtain ⟨a, fi, ha, hfi, rfl, hF⟩ := fn_f7 hI hw
    refine tw_top (tw_call_fn (E := .nil) (args := []) (a := a) (.nil (Nat.le_refl 1000)) hF hw hf (.«%» (by decide)) ha hfi (by simp) rfl (by decide) fun hz => ?_)
    unfold callFrame at hz ⊢
    have ht : (([⟨1⟩, ⟨1⟩, ⟨1⟩] : List T3)[i - 1]?.getD RA.unit) = ⟨1⟩ := by
      have := hcap 4 rfl
      obtain rfl | rfl | rfl : i = 1 ∨ i = 2 ∨ i = 3 := by omega
      all_goals rfl
    refine Fn.f7.later (cb := cb) _ rfl rfl (by decide) (by decide) h0 h1 T0 T1 (.nil (Nat.le_refl 1000)) hf hz ⟨rfl, rfl, ⟨rfl, rfl, fun _ => rfl, ht⟩, hE0, ?_⟩
    intro S' w hw1 hw3 hE' hZ
    refine tw_done ⟨.«%;%» hE'.ev.wf hf, rfl, ⟨hE'.ev.fs, hE'.ev.sh, hE'.ev.len⟩, rfl, rfl, own (64528 + 1040 * w) (65552 + 1040 * w), RA.unit, ⟨rfl, _, _, 2, hZ, rfl⟩, ?_, RA.Upd.refl _⟩
    intro c q hc
    obtain ⟨h2, h3, h4⟩ := own_iff hc
    have hq : own (64528 + 1040 * w) (65552 + 1040 * w) c = some 1 := if_pos (rng_iff.2 ⟨h2, h3, h4⟩)
    rw [hq] at hc; cases hc
    refine if_pos ⟨rng_iff.2 ⟨h2, by omega, by omega⟩, ?_⟩
    cases e : Pl (w + 1) c with
    | false => rfl
    | true => have := (rng_iff.1 e).2.1; omega
  exports := by
    intro nm hnm
    simp only [perthread, List.mem_cons, List.not_mem_nil, or_false] at hnm
    rcases hnm with rfl | rfl | rfl
    · refine ⟨6, _, _, by kernel_rfl, rfl, ?_⟩
      intro mi A s args cb f0 yy fa hI hB hw _ hargs hfa hf0 hyy
      have hm0 := hI.mem0
      obtain rfl := argsOk_nil hargs
      obtain ⟨a, fi, ha, hfi, rfl, hF⟩ := fn_tick hI hw
      obtain rfl : a = fa := by rw [ha] at hfa; cases hfa; rfl
      refine ⟨by simp, ?_⟩
      rintro π g ⟨rfl, lo, tb, n, hZ, rfl⟩
      refine tw_top (tw_enter_fn (E := .nil) (.nil (Nat.le_refl 1000)) hF hw hf0 hfi hyy (by simp) rfl (by decide) fun hz => ?_)
      unfold callFrame at hz ⊢
      exact Fn.tick.thread _ rfl hf0 hz hB hm0 hZ
    · refine ⟨4, _, _, by kernel_rfl, rfl, ?_⟩
      intro mi A s args cb f0 yy fa hI hB hw _ hargs hfa hf0 hyy
      have hm0 := hI.mem0
      obtain ⟨_, _, rfl, hv, ht⟩ := argsOk_cons hargs
      obtain rfl := argsOk_nil ht
      obtain ⟨n, hn, rfl⟩ := val_i32 hv
      obtain ⟨a, fi, ha, hfi, rfl, hF⟩ := fn_cube hI hw
      obtain rfl : a = fa := by rw [ha] at hfa; cases hfa; rfl
      refine ⟨by simp [ownV], ?_⟩
      rintro π g ⟨rfl, lo, tb, n', hZ, rfl⟩
      refine tw_top (tw_enter_fn (E := .nil) (args := [i32v n]) (.nil (Nat.le_refl 1000)) hF hw hf0 hfi hyy
        (by simp only [List.mem_singleton, forall_eq]; exact val_ok_wf hv) rfl (by decide) fun hz => ?_)
      unfold callFrame at hz ⊢
      exact Fn.cube.thread _ rfl rfl hn hf0 hz hB hm0 hZ
    · refine ⟨5, _, _, by kernel_rfl, rfl, ?_⟩
      intro mi A s args cb f0 yy fa hI hB hw _ hargs hfa hf0 hyy
      have hm0 := hI.mem0
      obtain ⟨_, _, rfl, hv, ht⟩ := argsOk_cons hargs
      obtain ⟨_, _, rfl, hv', ht'⟩ := argsOk_cons ht
      obtain rfl := argsOk_nil ht'
      obtain ⟨n, hn, rfl⟩ := val_i32 hv
      obtain ⟨j, hj, rfl⟩ := val_i32 hv'
      obtain ⟨a, fi, ha, hfi, rfl, hF⟩ := fn_digit hI hw
      obtain rfl : a = fa := by rw [ha] at hfa; cases hfa; rfl
      refine ⟨by simp [ownV], ?_⟩
      rintro π g ⟨rfl, lo, tb, n', hZ, rfl⟩
      refine tw_top (tw_enter_fn (E := .nil) (args := [i32v n, i32v j]) (.nil (Nat.le_refl 1000)) hF hw hf0 hfi hyy
        (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨val_ok_wf hv, val_ok_wf hv'⟩) rfl (by decide) fun hz => ?_)
      unfold callFrame at hz ⊢
      exact Fn.digit.thread _ rfl rfl hn hj hf0 hz hB hm0 hZ

/-- **최종 정리** -/
theorem verified : Wasm.Verified Lock.bytes spec :=
  regionVerified bytes_eq bytes.valid linkOk fun I => ⟨proof I, rfl⟩

end PerThreadEx
