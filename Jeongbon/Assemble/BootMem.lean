import Jeongbon.Assemble.Verify
import Jeongbon.Lib.Vec

/-!
# 막 켜진 모듈의 메모리 (무신뢰, design.md 단계 6)

부팅 직후 메모리는 0으로 채워지고 데이터 세그먼트가 놓인 것이다. `bootByte`가 주소마다의 바이트를 커널 계산으로
내고, `boot_sld`가 그것을 `sld`로 잇는다. 이로부터 할당자의 처음 불변식(`boot_ai`)과 정적 `Vec`의 처음 꼴이 나온다.
-/

set_option linter.unusedSectionVars false

namespace Jeongbon.Assemble
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Rules Jeongbon.Lib Jeongbon.Valid

/-- 부팅 직후의 저장소 -/
def bootS (m : module) : store := «$sof» (bootZ m)


section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]
variable {m : module}

/-- 부팅 직후 주소 `a`의 바이트 (커널 계산용) -/
def bootByte (m : module) (a : Nat) : Nat := match segAt (cZ m) x0 a (itemsOf m) with | some b => bval b | none => 0

/-- 처음 쪽 수 -/
def bootPages (m : module) : Nat :=
  match (cM m).MEMS[0]? with
  | some a => match (cS m).MEMS[a]? with | some mi => pagesMin mi.TYPE | none => 0
  | none => 0

theorem boot_mbytes (hs : CShape m) (hb : bootB m = true) (a : Nat) (ha : a < 65536 * bootPages m) :
    (smbytes (bootS m) (cM m) x0)[a]? = some (match segAt (cZ m) x0 a (itemsOf m) with | some b => b | none => byte.«%» 0) := by
  simp only [bootB, Bool.and_eq_true] at hb
  obtain ⟨⟨hb1, hb2⟩, -⟩ := hb
  have hz : mbytes (bootZ m) x0 = smbytes (bootS m) (cM m) x0 := by
    have h1 : zmod (bootZ m) = cM m := (zmod_runItems _ _).trans rfl
    unfold bootS; cases h : bootZ m with
    | «%;%» S F => rw [h] at h1; simp only [zmod] at h1; rw [mbytes_mk, h1]; rfl
  rw [← hz, bootZ, runItems_mbytes (z := cZ m) ⟨hs.datas, hs.elems⟩ hs.mems (fun i hi => okB_sound hs (List.all_eq_true.mp hb1 i hi)) (pairB_sound hb2)]
  cases segAt (cZ m) x0 a (itemsOf m) with
  | some b => rfl
  | none =>
    simp only
    unfold bootPages at ha
    split at ha
    · rename_i k hk
      split at ha
      · rename_i mi hm
        obtain ⟨t, rfl⟩ := hs.mem mi (List.mem_of_getElem? hm)
        have : mbytes (cZ m) x0 = (memInit t).BYTES := by
          unfold mbytes «$mem» cZ
          simp only [«$fof», «$frame», «$sof», «$store», bind, Option.bind]
          rw [show (cF m).MODULE.MEMS[x0.1]? = some k from hk]; simp [hm]
        rw [this]; exact memInit_get t (by rw [memInit_len]; exact ha)
      · simp at ha
    · simp at ha

/-- 부팅은 전역을 바꾸지 않는다 -/
theorem boot_sgval (m : module) (x : idx) : sgval (bootS m) (cM m) x = sgval (cS m) (cM m) x := by
  unfold sgval bootS bootZ; rw [runItems_GLOBALS]; rfl

theorem boot_mlen (hs : CShape m) : (smbytes (bootS m) (cM m) x0).length = 65536 * bootPages m := by
  have hz : mbytes (bootZ m) x0 = smbytes (bootS m) (cM m) x0 := by
    have h1 : zmod (bootZ m) = cM m := (zmod_runItems _ _).trans rfl
    unfold bootS; cases h : bootZ m with
    | «%;%» S F => rw [h] at h1; simp only [zmod] at h1; rw [mbytes_mk, h1]; rfl
  rw [← hz, bootZ, runItems_mlen (z := cZ m)]
  unfold bootPages mbytes «$mem» cZ
  simp only [«$fof», «$frame», «$sof», «$store», bind, Option.bind]
  change _ = 65536 * (match (cF m).MODULE.MEMS[0]? with | some a => _ | none => 0)
  rw [show (cF m).MODULE.MEMS[x0.1]? = (cF m).MODULE.MEMS[0]? from rfl]
  cases (cF m).MODULE.MEMS[0]? with
  | none => rfl
  | some a =>
    simp only
    cases hm : (cS m).MEMS[a]? with
    | none => rfl
    | some mi =>
      obtain ⟨t, rfl⟩ := hs.mem mi (List.mem_of_getElem? hm)
      exact memInit_len t

/-- 부팅 직후 `e`부터 `k`바이트의 값 (커널 계산용) -/
def bootLd (m : module) (e : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => bootByte m e + 256 * bootLd m (e + 1) k

theorem boot_sld (hs : CShape m) (hb : bootB m = true) : ∀ (k e : Nat), e + k ≤ 65536 * bootPages m →
    sld k (bootS m) (cM m) x0 e = bootLd m e k
  | 0, e, _ => by simp [sld, bootLd, ldv]
  | k + 1, e, h => by
    have ih := boot_sld hs hb k (e + 1) (by omega)
    have h1 := boot_mbytes hs hb e (by omega)
    have hl : e < (smbytes (bootS m) (cM m) x0).length := by rw [boot_mlen hs]; omega
    unfold sld at ih ⊢
    rw [List.drop_eq_getElem_cons hl, List.take_succ_cons]
    rw [List.getElem?_eq_getElem hl, Option.some.injEq] at h1
    rw [bootLd, ← ih, h1]
    simp only [ldv]
    unfold bootByte
    cases segAt (cZ m) x0 e (itemsOf m) <;> rfl

theorem bootLd_zero {e k : Nat} (h : ∀ i, i < k → bootByte m (e + i) = 0) : bootLd m e k = 0 := by
  induction k generalizing e with
  | zero => rfl
  | succ k ih =>
    rw [bootLd, show bootByte m e = 0 from h 0 (by omega), ih fun i hi => by have := h (i + 1) (by omega); rwa [show e + 1 + i = e + (i + 1) by omega]]

/-! ## 힙을 쓰는 모듈의 처음 `World` -/

/-- 메모리 0의 꼴: 32비트 주소, 쪽 단위, 크기 제한이 맞고 세그먼트가 모두 여기에 놓인다 -/
def bootMemB (m : module) : Bool :=
  (match (cM m).MEMS[0]? with
   | some a => match (cS m).MEMS[a]? with
     | some mi => match mi.TYPE with | .«%%PAGE%» .I32 lim _ => wfB_limits lim && decide (pagesMin mi.TYPE ≤ 57344) | _ => false
     | none => false
   | none => false) &&
  (itemsOf m).all fun | .data x _ _ _ => decide (x = x0) | _ => true

/-- 할당자의 정적 자리가 0이다 -/
def bootHeapB (H : HL) (m : module) : Bool :=
  bootMemB m && decide (H.lo ≤ 65536 * bootPages m) &&
  (List.range (H.fb + 128 - H.ta)).all fun i => decide (bootByte m (H.ta + i) = 0)

theorem memOk_congr {S S' : store} {M : moduleinst} (h : S'.MEMS = S.MEMS) (hm : MemOk S M x0) : MemOk S' M x0 := by
  unfold MemOk smem at *; rw [h]; exact hm

theorem run_memOk {z : state} {i : Item} (hi : ∀ x y o n, i = .data x y o n → x = x0) (h : MemOk («$sof» z) (zmod z) x0) :
    MemOk («$sof» (i.run z)) (zmod z) x0 := by
  cases z with
  | «%;%» S F =>
  cases i with
  | data x y o n =>
    obtain rfl := hi _ _ _ _ rfl
    change MemOk (sdataDrop (smemSet S F.MODULE x0 o (segBytes (.«%;%» S F) y)) F.MODULE y) F.MODULE x0
    refine memOk_congr (S := smemSet S F.MODULE x0 o (segBytes (.«%;%» S F) y)) ?_ ((memOk_smemSet _ _ h).mpr trivial)
    unfold sdataDrop; (repeat' split) <;> rfl
  | elem x y o n =>
    change MemOk (selemDrop (stabSet S F.MODULE x o _) F.MODULE y) F.MODULE x0
    refine memOk_congr (S := S) ?_ h
    unfold selemDrop stabSet; (repeat' split) <;> rfl
  | drop y =>
    change MemOk (selemDrop S F.MODULE y) F.MODULE x0
    refine memOk_congr (S := S) ?_ h
    unfold selemDrop; (repeat' split) <;> rfl

theorem runItems_memOk : ∀ (is : List Item) (z : state), (∀ i ∈ is, ∀ x y o n, i = .data x y o n → x = x0) →
    MemOk («$sof» z) (zmod z) x0 → MemOk («$sof» (runItems z is)) (zmod z) x0
  | [], _, _, h => h
  | i :: is, z, hi, h => by
    have := runItems_memOk is (i.run z) (fun j hj => hi j (by simp [hj])) (by rw [zmod_run]; exact run_memOk (hi i (by simp)) h)
    rwa [zmod_run] at this

theorem boot_memOk (hs : CShape m) (hc : bootMemB m = true) : MemOk (bootS m) (cM m) x0 ∧ bootPages m ≤ 57344 := by
  simp only [bootMemB, Bool.and_eq_true, List.all_eq_true] at hc
  obtain ⟨h1, h2⟩ := hc
  split at h1 <;> try contradiction
  rename_i a ha
  split at h1 <;> try contradiction
  rename_i mi hm
  split at h1 <;> try contradiction
  rename_i lim sh ht
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  obtain ⟨t, rfl⟩ := hs.mem mi (List.mem_of_getElem? hm)
  have hp : bootPages m = pagesMin (memInit t).TYPE := by unfold bootPages; rw [ha]; simp only [hm]
  refine ⟨?_, by omega⟩
  refine runItems_memOk (itemsOf m) (cZ m) (fun i hi x y o n e => ?_) ?_
  · subst e; simpa using h2 _ hi
  · refine ⟨memInit t, lim, sh, pagesMin (memInit t).TYPE, ?_, ht, wfB_limits_sound h1.1, memInit_len t, by omega⟩
    change ((cM m).MEMS[uval x0]?).bind (fun a => (cS m).MEMS[a]?) = _
    rw [show (cM m).MEMS[uval x0]? = some a from ha]; exact hm

/-- 부팅 직후: 블록이 하나도 없는 건강한 할당자 -/
theorem boot_world {H : HL} (hs : CShape m) (hb : bootB m = true) (hc : bootHeapB H m = true) :
    Lib.World H (cS m).FUNCS (cM m) (bootS m) [] (sgval (cS m) (cM m) x0) := by
  simp only [bootHeapB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range] at hc
  obtain ⟨⟨h1, h2⟩, h3⟩ := hc
  obtain ⟨hm, hp⟩ := boot_memOk hs h1
  have := H.h1; have := H.h2
  have hl := boot_mlen hs
  have hz : ∀ e, H.ta ≤ e → e + 4 ≤ H.fb + 128 → sld32 (bootS m) (cM m) x0 e = 0 := by
    intro e h4 h5
    rw [← sld_four, boot_sld hs hb 4 e (by omega)]
    exact bootLd_zero fun i hi => by have := h3 (e + i - H.ta) (by omega); rwa [show H.ta + (e + i - H.ta) = e + i by omega] at this
  refine ⟨runItems_FUNCS _ _, ?_, hm, fun _ => [], ?_⟩
  · unfold sgval bootS bootZ; rw [runItems_GLOBALS]; rfl
  · exact {
      lo := by rw [hl]; exact h2
      top := by rw [hz _ (by omega) (by omega)]; exact Nat.zero_le _
      cap := by rw [hl]; omega
      tlo := .inl (hz _ (by omega) (by omega))
      chain := fun c h3 h28 => hz _ (by omega) (by omega)
      rng := fun p c h => by rcases h with h | ⟨-, h⟩ <;> cases h
      al := fun p c h => by rcases h with h | ⟨-, h⟩ <;> cases h
      sepL := .nil
      sepLF := fun _ _ _ _ h => by cases h
      sepF := fun _ _ => .nil
      sepFF := fun _ _ _ _ _ _ _ h => by cases h }

end
end Jeongbon.Assemble
