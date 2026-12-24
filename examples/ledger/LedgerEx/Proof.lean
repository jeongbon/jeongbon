import LedgerEx.Asm
import LedgerEx.Fn.__wasm_init_memory.Proof
import LedgerEx.Fn.ledger_note.Proof
import LedgerEx.Fn.ledger_Mutex_lock_contended.Proof
import LedgerEx.Fn.ledger_Mutex_lock.Proof
import LedgerEx.Fn.ledger_Mutex_unlock.Proof
import LedgerEx.Fn.add.Proof
import LedgerEx.Fn.total.Proof
import Jeongbon.Assemble.ParMod

/-! # ledger 모듈의 최종 정리: 자는 뮤텍스가 합계를, 스핀 락이 부른 횟수를 지킨다 -/

namespace LedgerEx
set_option maxRecDepth 1000000

open Jeongbon Jeongbon.Wasm Jeongbon.Logic Jeongbon.Logic.Conc Jeongbon.Rules Jeongbon.Lib Jeongbon.Assemble Jeongbon.Elab Asm

noncomputable abbrev K : Nat → Meaning (GG ledger.A Unit) := fun ι => if ι = 0 then lockK y0 D0 (Inv0 (cM M)) else lockK y1 D1 (fun _ _ => True) false
abbrev busy : Bz := lockBz (fun ι => if ι = 0 then y0 else y1) fun ι v => ι = 0 ∧ v = 2

theorem mem0 : (cM M).MEMS[0]? = some 0 := by kernel_rfl

theorem lock0 : Lock0 K busy (cM M) where
  hK := rfl
  hB _ := by simp [lockBz]
  hC _ := by simp [lockBz]
  inv a S S' h h1 := (sld_congr (k := 4) mem0 fun i h1 h2 => (h (0, i) (by simp [rng]; omega)).symm).trans h1
  off k h := by simp [rng, inY] at h ⊢; omega
  mem c h := (rng_iff.1 h).1
  ne := ⟨(0, 65548), by decide⟩

theorem lock1 : Lock1 K busy where
  hK := rfl
  hB _ := by simp [lockBz]
  hC _ := by simp [lockBz]
  inv _ _ _ _ _ := trivial
  off k h := by simp [rng, inY] at h ⊢; omega
  mem c h := (rng_iff.1 h).1
  ne := ⟨(0, 65544), by decide⟩

/-- 준비된 저장소: 메모리 0이 공유되고 크기가 두 쪽이다 -/
def Base (s : store) : Prop := Shr s 0 ∧ (smbytes s (cM M) x0).length = 131072

noncomputable abbrev Fs : List funcinst := (cS M).FUNCS

section
variable {I : Impl} {cb : Nat} {S : store} (hS : S.FUNCS = Fs) (hw : store.wf S)
include hS hw

theorem t_note : ThrFn ledger I K busy Fs 1 0 1 (noteC (cM M) Fs cb) := by
  obtain ⟨fi, hfi, hm, hF⟩ := fn_ledger_note hS hw
  rw [hS] at hfi
  refine .mk' hfi hF rfl (Nat.le_refl _) fun kp Φ c r S0 f0 E args hE hf0 hfs hz hl h => ?_
  obtain rfl := List.length_eq_zero_iff.1 hl
  unfold callFrame at hz ⊢
  rw [hm] at hz ⊢
  exact Fn.ledger_note.thread _ rfl lock1 hE (Nat.le_refl _) hf0 hz h

theorem t_cont : ThrFn ledger I K busy Fs 2 0 1 (lockC (Env (cM M) Fs) y0 D0 (Inv0 (cM M)) 0 cb) := by
  obtain ⟨fi, hfi, hm, hF⟩ := fn_ledger_Mutex_lock_contended hS hw
  rw [hS] at hfi
  refine .mk' hfi hF rfl (Nat.le_refl _) fun kp Φ c r S0 f0 E args hE hf0 hfs hz hl h => ?_
  obtain rfl := List.length_eq_zero_iff.1 hl
  unfold callFrame at hz ⊢
  rw [hm] at hz ⊢
  exact Fn.ledger_Mutex_lock_contended.thread _ rfl lock0 hE (Nat.le_refl _) hf0 hz h

theorem t_lock : ThrFn ledger I K busy Fs 3 0 2 (lockC (Env (cM M) Fs) y0 D0 (Inv0 (cM M)) 0 cb) := by
  obtain ⟨fi, hfi, hm, hF⟩ := fn_ledger_Mutex_lock hS hw
  rw [hS] at hfi
  refine .mk' hfi hF rfl (by decide) fun kp Φ c r S0 f0 E args hE hf0 hfs hz hl h => ?_
  obtain rfl := List.length_eq_zero_iff.1 hl
  unfold callFrame at hz ⊢
  rw [hm] at hz ⊢
  exact Fn.ledger_Mutex_lock.thread _ rfl lock0 (k := 2) rfl (by decide) (by kernel_rfl) (t_cont hS hw) hE hf0 hz h

theorem t_unlock : ThrFn ledger I K busy Fs 4 0 1 (unlockC (Env (cM M) Fs) y0 D0 (Inv0 (cM M)) 0 cb) := by
  obtain ⟨fi, hfi, hm, hF⟩ := fn_ledger_Mutex_unlock hS hw
  rw [hS] at hfi
  refine .mk' hfi hF rfl (Nat.le_refl _) fun kp Φ c r S0 f0 E args hE hf0 hfs hz hl h => ?_
  obtain rfl := List.length_eq_zero_iff.1 hl
  unfold callFrame at hz ⊢
  rw [hm] at hz ⊢
  exact Fn.ledger_Mutex_unlock.thread _ rfl lock0 hE (Nat.le_refl _) hf0 hz h
end

/-- 두 락의 이름과 자리 -/
abbrev Ys : List (Nat × ILoc) := [(0, y0), (1, y1)]

theorem rdy0 {cb nm args} : Rdy (callR ledger Unit Ys cb nm args) y0 D0 0 cb where
  kn := rfl
  πy _ _ := rfl
  πs _ _ _ h := by cases h
  πD _ _ := rfl
  hho _ h := by cases h
  tok _ := rfl
  debt := rfl

theorem rdy1 {cb nm args} : Rdy (callR ledger Unit Ys cb nm args) y1 D1 1 cb false where
  kn := rfl
  πy _ _ := rfl
  πs _ _ _ h := by cases h
  πD _ _ := rfl
  hho _ h := by cases h
  tok h := by cases h
  debt := rfl

noncomputable def proof (I : Impl) : ConcProof I M ledger Unit where
  tys := tys
  K := K
  busy := busy
  Ys := Ys
  Yn := by decide
  Yd := by
    intro ι ι' y y' h1 h2 _ ⟨k, h3, h4⟩
    simp only [Ys, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1 h2
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> first | rfl | (simp only [inY] at h3 h4; omega)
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
    intro S' hw' hfs hsh hlen e1 e2 e3
    refine ⟨.«%;%» hw' hf, rfl, ⟨hfs, hsh, hlen⟩, rfl, rfl, ?_⟩
    have hπ : ∀ k, πall (cS M) (0, k) = some 1 := fun k => πall_own h0.1
    have hb : ∀ k, k < 131072 → (bval S' 0 k).isSome := fun k h => bval_some mem0 (Nat.lt_of_lt_of_eq h hlen.symm)
    refine splits_lock lock0 hw' (fun i hi => ⟨hπ i, bval_zero mem0 (by rw [hlen]; decide) e1 i hi.1 hi.2⟩) ?_ e3 (Ys := [(1, y1)]) ?_ fun _ => rfl
    · rintro ⟨a, i⟩ hc
      obtain ⟨rfl, h1, h2⟩ := rng_iff.1 hc
      exact ⟨hπ i, hb i (by omega)⟩
    refine splits_lock (s := (0 : Nat)) lock1 hw' (fun i hi => ⟨?_, bval_zero mem0 (by rw [hlen]; decide) e2 i hi.1 hi.2⟩) ?_ trivial (Ys := []) trivial fun h => by cases h
    · simp only [inY] at hi
      rw [if_neg (by simp [rng, inY]; omega)]
      exact hπ i
    · rintro ⟨a, i⟩ hc
      obtain ⟨rfl, h1, h2⟩ := rng_iff.1 hc
      rw [if_neg (by simp [rng, inY]; omega)]
      exact ⟨hπ i, hb i (by omega)⟩
  exports := by
    intro nm hnm
    simp only [ledger, List.mem_cons, List.not_mem_nil, or_false] at hnm
    rcases hnm with rfl | rfl
    · refine ⟨5, _, _, by kernel_rfl, rfl, ?_⟩
      intro s args cb f0 yy hw hfs ⟨hsh, hlen⟩ _ hargs hf0 hyy
      obtain ⟨n, vs, hn, rfl, hv⟩ := args_i32 hargs
      obtain rfl := argsOk_nil hv
      obtain ⟨fi, hfi, hm, hF⟩ := fn_add hfs hw
      refine tw_top (tw_enter_fn (E := .nil) (args := [.CONST .I32 (uN.«%» n)]) (.nil (Nat.le_refl 1000)) hF hw hf0 hfi hyy (by simp only [List.mem_singleton, forall_eq]; exact .CONST (num_wf_i32.2 hn)) rfl (by decide) fun hz => ?_)
      unfold callFrame at hz ⊢
      rw [hm] at hz ⊢
      exact Fn.add.thread _ rfl hn lock0 (k0 := 3) (k1 := 1) (k2 := 4) rfl rfl rfl (by decide) (by decide) (by decide) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
        (t_lock hfs hw) (t_note hfs hw) (t_unlock hfs hw) hf0 hz rdy0 rdy1 rfl rfl ⟨hw, mem0, hsh, hlen, hfs⟩
    · refine ⟨6, _, _, by kernel_rfl, rfl, ?_⟩
      intro s args cb f0 yy hw hfs ⟨hsh, hlen⟩ _ hargs hf0 hyy
      obtain rfl := argsOk_nil hargs
      obtain ⟨fi, hfi, hm, hF⟩ := fn_total hfs hw
      refine tw_top (tw_enter_fn (E := .nil) (.nil (Nat.le_refl 1000)) hF hw hf0 hfi hyy (by simp) rfl (by decide) fun hz => ?_)
      unfold callFrame at hz ⊢
      rw [hm] at hz ⊢
      exact Fn.total.thread _ rfl lock0 (k0 := 3) (k1 := 4) rfl rfl (by decide) (by decide) (by kernel_rfl) (by kernel_rfl) (t_lock hfs hw) (t_unlock hfs hw)
        hf0 hz rdy0 rfl rfl ⟨hw, mem0, hsh, hlen, hfs⟩

/-- **최종 정리** -/
theorem verified : Wasm.Verified Lock.bytes spec :=
  concVerified bytes_eq bytes.valid linkOk fun I => ⟨proof I⟩

end LedgerEx
