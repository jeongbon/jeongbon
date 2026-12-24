import Jeongbon.Rules.OneNum
import Jeongbon.Rules.Indirect
import Jeongbon.Rules.Attr

/-!
# 저장소 수준의 여러 폭 메모리 읽기 (무신뢰, design.md 8.8)

`sld k S m x e`: 저장소 `S`에서 모듈 `m`의 메모리 `x`의 `e`부터 `k`바이트를 읽은 수. `k = 4`는 `sld32`로 쓴다.
읽기-쓰기 보조정리에는 `@[wpe_ld]`를, 연산의 뜻에는 `@[wpe_sem]`을 단다. 엘라보레이터는 이 두 묶음만 본다.
-/

namespace Jeongbon.Rules
open Jeongbon.Wasm Jeongbon.Logic

set_option linter.unusedSectionVars false

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]

def sld (k : Nat) (S : store) (m : moduleinst) (x : idx) (e : Nat) : Nat := ldv (((smbytes S m x).drop e).take k)

@[wpe_ld] theorem sld_four (S : store) (m : moduleinst) (x : idx) (e : Nat) : sld 4 S m x e = sld32 S m x e := rfl

@[wpe_ld] theorem ldn_mk (k : Nat) (S : store) (F : frame) (x : idx) (e : Nat) :
    ldn k (.«%;%» S F) x e = sld k S F.MODULE x e := by unfold ldn sld; rw [mbytes_mk]

theorem sld_lt {S : store} {ls : List (Option val)} {m : moduleinst} (k : Nat) (x : idx) (e : Nat)
    (hz : state.wf (.«%;%» S ⟨ls, m⟩)) : sld k S m x e < 256 ^ k := by
  have := ldn_lt k (.«%;%» S ⟨ls, m⟩) x e hz
  rwa [ldn_mk] at this

/-- 메모리의 바이트는 모두 256보다 작다. 엘라보레이터가 새 저장소마다 이 사실을 남긴다. -/
def BW (S : store) (m : moduleinst) (x : idx) : Prop := ∀ b ∈ smbytes S m x, bval b < 256

theorem BW.of {S : store} {ls : List (Option val)} {m : moduleinst} (x : idx) (hz : state.wf (.«%;%» S ⟨ls, m⟩)) : BW S m x := by
  have h : ∀ b ∈ mbytes (.«%;%» S ⟨ls, m⟩) x, bval b < 256 := by
    unfold mbytes
    cases hm : «$mem» (.«%;%» S ⟨ls, m⟩) x with
    | none => simp
    | some mi => exact mem_bytes_lt hz hm
  rwa [mbytes_mk] at h

theorem sld_ltM {S : store} {ls : List (Option val)} {m : moduleinst} {k M : Nat} {x : idx} {e : Nat}
    (hz : state.wf (.«%;%» S ⟨ls, m⟩)) (hM : 256 ^ k ≤ M) : sld k S m x e < M :=
  Nat.lt_of_lt_of_le (sld_lt k x e hz) hM

theorem sld32_lt64 {S : store} {ls : List (Option val)} {m : moduleinst} {x : idx} {e : Nat}
    (hz : state.wf (.«%;%» S ⟨ls, m⟩)) : sld32 S m x e < 2 ^ 64 :=
  Nat.lt_of_lt_of_le (sld32_lt x e hz) (by decide)

theorem ldv_append (a b : List byte) : ldv (a ++ b) = ldv a + 256 ^ a.length * ldv b := by
  induction a with
  | nil => simp [ldv]
  | cons x a ih => simp only [List.cons_append, ldv, ih, List.length_cons, Nat.pow_succ']; rw [Nat.mul_add, Nat.mul_assoc]; omega

theorem ldv_take (bs : List byte) (k : Nat) (h : ∀ b ∈ bs, bval b < 256) : ldv (bs.take k) = ldv bs % 256 ^ k := by
  have h1 := ldv_append (bs.take k) (bs.drop k)
  rw [List.take_append_drop] at h1
  have h2 := ldv_lt (bs.take k) (fun b hb => h b (List.mem_of_mem_take hb))
  by_cases hk : k ≤ bs.length
  · have hl : (bs.take k).length = k := by simp; omega
    rw [hl] at h1 h2
    rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2]
  · have ht : bs.take k = bs := List.take_of_length_le (by omega)
    rw [ht] at h2 ⊢
    exact (Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by decide) (by omega)))).symm

theorem ldv_drop (bs : List byte) (d : Nat) (h : ∀ b ∈ bs, bval b < 256) : ldv (bs.drop d) = ldv bs / 256 ^ d := by
  have h1 := ldv_append (bs.take d) (bs.drop d)
  rw [List.take_append_drop] at h1
  have h2 := ldv_lt (bs.take d) (fun b hb => h b (List.mem_of_mem_take hb))
  by_cases hd : d ≤ bs.length
  · have hl : (bs.take d).length = d := by simp; omega
    rw [hl] at h1 h2
    rw [h1, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt h2, Nat.zero_add]
  · rw [List.drop_of_length_le (by omega)]
    have := ldv_lt bs h
    exact (Nat.div_eq_of_lt (Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) (by omega)))).symm

/-- 단어의 바이트 -/
theorem word_byte {S : store} {m : moduleinst} {x : idx} {e d : Nat} (hb : BW S m x) (hd : d < 4) :
    sld32 S m x e % 256 ^ 4 / 256 ^ d % 256 = sld 1 S m x (e + d) := by
  have h1 : ∀ b ∈ ((smbytes S m x).drop e).take 4, bval b < 256 := fun b h => hb b (List.mem_of_mem_drop (List.mem_of_mem_take h))
  have h2 : sld32 S m x e = ldv (((smbytes S m x).drop e).take 4) := rfl
  have h3 : ldv (((smbytes S m x).drop e).take 4) < 256 ^ 4 :=
    Nat.lt_of_lt_of_le (ldv_lt _ h1) (Nat.pow_le_pow_right (by decide) (List.length_take_le _ _))
  rw [h2, Nat.mod_eq_of_lt h3, ← ldv_drop _ _ h1]
  show _ % 256 ^ 1 = _
  rw [← ldv_take _ _ (fun b h => h1 b (List.mem_of_mem_drop h))]
  unfold sld
  congr 1
  apply List.ext_getElem?; intro j
  by_cases hj : j < 1
  · rw [List.getElem?_take_of_lt hj, List.getElem?_take_of_lt hj, List.getElem?_drop, List.getElem?_take_of_lt (by omega), List.getElem?_drop, List.getElem?_drop, Nat.add_assoc]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

/-- 쓴 구간 안을 읽기: `n`바이트 쓴 것의 `d`번째부터 `k`바이트 -/
theorem sld_set_in {S : store} {m : moduleinst} {x : idx} {ea v e : Nat} (k n d : Nat) (he : e = ea + d) (hd : d + k ≤ n)
    (h : ea + n ≤ (smbytes S m x).length) : sld k (smemSet S m x ea (leb n v)) m x e = v % 256 ^ n / 256 ^ d % 256 ^ k := by
  subst he
  have hl := leb_length n v
  unfold sld
  rw [smbytes_set]
  have hw : ((splice (smbytes S m x) ea (leb n v)).drop (ea + d)).take k = ((leb n v).drop d).take k := by
    apply List.ext_getElem?; intro j
    rw [window_get, window_get, splice_get (by omega)]
    by_cases hj : j < k
    · simp only [hj, if_true]
      rw [if_neg (by omega), if_pos (by omega)]; congr 1; omega
    · simp [hj]
  rw [hw, ldv_take _ _ (fun b hb => bytes_wf_leb n v b (List.mem_of_mem_drop hb)), ldv_drop _ _ (bytes_wf_leb n v), ldv_leb]

@[wpe_ld] theorem sld_set_disj {S : store} {m : moduleinst} {x : idx} {ea e k : Nat} {bs : List byte}
    (h : ea + bs.length ≤ (smbytes S m x).length) (hd : e + k ≤ ea ∨ ea + bs.length ≤ e) :
    sld k (smemSet S m x ea bs) m x e = sld k S m x e := by
  unfold sld; rw [smbytes_set, window_disj h hd]

@[wpe_ld] theorem sld_set_same {S : store} {m : moduleinst} {x : idx} {ea v k : Nat} (hv : v < 256 ^ k)
    (h : ea + k ≤ (smbytes S m x).length) : sld k (smemSet S m x ea (leb k v)) m x ea = v := by
  rw [sld_set_in k k 0 (Nat.add_zero ea).symm (by omega) h, Nat.pow_zero, Nat.div_one, Nat.mod_mod, Nat.mod_eq_of_lt hv]

/-- 주소의 겉모양이 달라도 같은 주소이면 -/
@[wpe_ld low] theorem sld32_set_same' {S : store} {m : moduleinst} {x : idx} {ea e v : Nat} (he : e = ea) (hv : v < 2 ^ 32)
    (h : ea + 4 ≤ (smbytes S m x).length) : sld32 (smemSet S m x ea (leb 4 v)) m x e = v := by
  subst he; exact sld32_set_same hv h

/-- 8바이트로 쓴 것을 4바이트 둘로 읽기 (rustc가 이웃한 두 필드를 한 번에 쓴다) -/
@[wpe_ld] theorem sld32_set8_lo {S : store} {m : moduleinst} {x : idx} {ea v : Nat}
    (h : ea + 8 ≤ (smbytes S m x).length) : sld32 (smemSet S m x ea (leb 8 v)) m x ea = v % 2 ^ 32 := by
  have := sld_set_in (S := S) (m := m) (x := x) (ea := ea) (e := ea) (v := v) 4 8 0 (Nat.add_zero ea).symm (by omega) h
  rw [sld_four] at this; rw [this]; omega

@[wpe_ld] theorem sld32_set8_hi {S : store} {m : moduleinst} {x : idx} {ea e v : Nat} (he : e = ea + 4)
    (h : ea + 8 ≤ (smbytes S m x).length) : sld32 (smemSet S m x ea (leb 8 v)) m x e = v / 2 ^ 32 % 2 ^ 32 := by
  have := sld_set_in (S := S) (m := m) (x := x) (ea := ea) (e := e) (v := v) 4 8 4 he (by omega) h
  rw [sld_four] at this; rw [this]; omega

@[wpe_ld] theorem sld_sgSet (k : Nat) (S : store) (m m' : moduleinst) (x y : idx) (v : val) (e : Nat) :
    sld k (sgSet S m' y v) m x e = sld k S m x e := by simp only [sld, smbytes_sgSet]

@[wpe_sem] theorem extv_u (M N v : Nat) : extv M N .U v = v := rfl
@[wpe_sem] theorem extv_s (M N v : Nat) : extv M N .S v = sext M N v := rfl

attribute [wpe_ld] sld32_set_same sld32_set_disj sld32_sgSet
attribute [wpe_sem] i32_add i32_mul i32_sub i32_and i32_or i32_shl i32_shr_u i32_eqz i32_clz
  i32_eq i32_ne i32_lt_u i32_gt_u i32_le_u i32_ge_u i32_lt_s i32_gt_s i32_le_s i32_ge_s
  i64_add i64_mul i64_and i64_or i64_shl i64_shr_u i64_eqz
  i64_eq i64_ne i64_lt_u i64_gt_u i64_le_u i64_ge_u i64_lt_s i64_gt_s cvt_extend_u cvt_wrap

/-! 상수만큼 밀기: 왼쪽은 넘치지 않으면 그냥 곱셈, 오른쪽은 나눗셈. 이동량마다 한 줄씩이다. -/
theorem shl_k {a : Nat} (k c : Nat) (hc : c = 2 ^ k) (hk : k < 32) :
    «$binop_» .I32 binop_.inst0.SHL (uN.«%» a) (uN.«%» k) = some [uN.«%» (a * c % 2 ^ 32)] := by
  subst hc; rw [i32_shl, Nat.mod_eq_of_lt hk]
theorem shl_k_lt {a : Nat} (k c : Nat) (hc : c = 2 ^ k) (hk : k < 32) (h : a * c < 2 ^ 32) :
    «$binop_» .I32 binop_.inst0.SHL (uN.«%» a) (uN.«%» k) = some [uN.«%» (a * c)] := by
  rw [shl_k k c hc hk, Nat.mod_eq_of_lt h]

theorem wf_const_i64 {a : Nat} (h : a < 2 ^ 64) : instr.wf (.CONST .I64 (uN.«%» a)) := .CONST (u64wf a h)

theorem local_i64_lt {S : store} {ls : List (Option val)} {m : moduleinst} {a : Nat}
    (hz : state.wf (.«%;%» S ⟨ls, m⟩)) (h : some (val.CONST .I64 (uN.«%» a)) ∈ ls) : a < 2 ^ 64 := by
  cases hz with
  | «%;%» _ hf =>
    cases hf with
    | mk hl _ =>
      have hv := hl _ h _ rfl
      cases hv with
      | CONST hc => exact u64wf_inv hc

end
end Jeongbon.Rules
