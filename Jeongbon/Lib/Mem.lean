import Jeongbon.Rules.Grow
import Jeongbon.Rules.Copy

/-!
# 저장소 변화의 요약 (무신뢰, design.md 단계 6)

함수 계약은 "무엇이 바뀌었나"가 아니라 "`P`인 주소의 바이트는 그대로다"로 틀을 말한다(`Eff`).
`Eff`는 이어 붙일 수 있고(`trans`), 읽기 하나를 `Eff` 너머로 옮기는 보조정리(`Eff.ld`)만 있으면 된다.
메모리는 모듈의 0번 메모리로 고정한다(다중 메모리는 `x`를 매개변수로 올리면 된다).
-/

set_option linter.unusedSectionVars false

namespace Jeongbon.Lib
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Rules

abbrev x0 : idx := uN.«%» 0

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]

/-- 메모리 상한 (57344쪽 = 3.5 GiB): 할당자가 이보다 늘리지 않는다 -/
notation "capB" => (3758096384 : Nat)

/-- 메모리 길이 -/
notation "mlen " S:max m:max => List.length (smbytes S m x0)

/-- `S`에서 `S'`로: 함수 표는 그대로, 메모리는 줄지 않고, `P`인 주소의 바이트는 그대로 -/
structure Eff (m : moduleinst) (S S' : store) (P : Nat → Prop) : Prop where
  funcs : S'.FUNCS = S.FUNCS
  mem : MemOk S' m x0
  len : mlen S m ≤ mlen S' m
  cap : mlen S m ≤ capB → mlen S' m ≤ capB
  same : ∀ a, a < mlen S m → P a → (smbytes S' m x0)[a]? = (smbytes S m x0)[a]?

variable {m : moduleinst} {S S' S'' : store} {P Q : Nat → Prop}

theorem Eff.refl (h : MemOk S m x0) : Eff m S S P := ⟨rfl, h, Nat.le_refl _, id, fun _ _ _ => rfl⟩

theorem Eff.trans (h : Eff m S S' P) (h' : Eff m S' S'' Q) : Eff m S S'' (fun a => P a ∧ Q a) where
  funcs := h'.funcs.trans h.funcs
  mem := h'.mem
  len := Nat.le_trans h.len h'.len
  cap hc := h'.cap (h.cap hc)
  same a ha hp := (h'.same a (Nat.lt_of_lt_of_le ha h.len) hp.2).trans (h.same a ha hp.1)

theorem Eff.mono (h : Eff m S S' P) (hq : ∀ a, Q a → P a) : Eff m S S' Q :=
  { h with same := fun a ha hp => h.same a ha (hq a hp) }

theorem Eff.trans' {R : Nat → Prop} (h : Eff m S S' P) (h' : Eff m S' S'' Q) (hq : ∀ a, R a → P a ∧ Q a) : Eff m S S'' R :=
  (h.trans h').mono hq

theorem window_same_of {A B : List byte} {e k : Nat} (h : ∀ j, j < k → A[e + j]? = B[e + j]?) :
    (A.drop e).take k = (B.drop e).take k := by
  apply List.ext_getElem?; intro j
  rw [window_get, window_get]
  by_cases hj : j < k
  · simp [hj, h j hj]
  · simp [hj]

theorem window_same_of' {A B : List byte} {e e' k : Nat} (h : ∀ j, j < k → A[e + j]? = B[e' + j]?) :
    (A.drop e).take k = (B.drop e').take k := by
  apply List.ext_getElem?; intro j
  rw [window_get, window_get]
  by_cases hj : j < k
  · simp [hj, h j hj]
  · simp [hj]

/-- 읽기를 `Eff` 너머로 -/
theorem Eff.ldk (h : Eff m S S' P) (k e : Nat) (hl : e + k ≤ mlen S m) (hp : ∀ j, j < k → P (e + j)) :
    sld k S' m x0 e = sld k S m x0 e := by
  unfold sld; rw [window_same_of fun j hj => h.same (e + j) (by omega) (hp j hj)]

theorem Eff.ld (h : Eff m S S' P) (e : Nat) (hl : e + 4 ≤ mlen S m) (hp : ∀ j, j < 4 → P (e + j)) :
    sld32 S' m x0 e = sld32 S m x0 e := h.ldk 4 e hl hp

theorem Eff.set (hm : MemOk S m x0) (ea : Nat) (bs : List byte) (h : ea + bs.length ≤ mlen S m) :
    Eff m S (smemSet S m x0 ea bs) (fun a => a < ea ∨ ea + bs.length ≤ a) where
  funcs := smemSet_FUNCS ..
  mem := (memOk_smemSet ea bs hm).mpr trivial
  len := by simp [smbytes_set]
  cap hc := by simpa [smbytes_set] using hc
  same a _ hp := by
    rw [smbytes_set, splice_get h]
    rcases hp with hp | hp
    · rw [if_pos hp]
    · rw [if_neg (by omega), if_neg (by omega)]

theorem Eff.grow (hm : MemOk S m x0) {k n : Nat} (hk : mlen S m = 65536 * k) (hn : k + n ≤ 57344) :
    Eff m S (sgrow S m x0 n) (fun _ => True) where
  funcs := (sgrow_fields S m x0 n).2.2.1
  mem := memOk_sgrow hm hk (by omega)
  len := by have := smbytes_sgrow_len (n := n) hm; omega
  cap _ := by have := smbytes_sgrow_len (n := n) hm; omega
  same a ha _ := by rw [smbytes_sgrow n hm, List.getElem?_append_left ha]

theorem Eff.sg (h : MemOk S m x0) (m' : moduleinst) (x : idx) (v : val) : Eff m S (sgSet S m' x v) P where
  funcs := sgSet_FUNCS ..
  mem := by rw [memOk_sgSet]; exact h
  len := by rw [smbytes_sgSet]; exact Nat.le_refl _
  cap := by rw [smbytes_sgSet]; exact id
  same _ _ _ := by rw [smbytes_sgSet]

/-! 한 걸음씩 잇기: 틀 `P`는 고정하고 저장소 식의 바깥부터 벗긴다 -/

theorem Eff.step (h : Eff m S S' P) (h' : Eff m S' S'' Q) (hq : ∀ a, P a → Q a) : Eff m S S'' P :=
  h.trans' h' fun a ha => ⟨ha, hq a ha⟩

theorem Eff.stepH (h' : Eff m S' S'' Q) (h : Eff m S S' P) (hq : ∀ a, P a → Q a) : Eff m S S'' P := h.step h' hq

theorem Eff.stepSet {ea : Nat} {bs : List byte} (h : Eff m S S' P) (hb : ea + bs.length ≤ mlen S' m)
    (hq : ∀ a, P a → a < ea ∨ ea + bs.length ≤ a) : Eff m S (smemSet S' m x0 ea bs) P := h.step (Eff.set h.mem ea bs hb) hq

theorem Eff.stepSg {m' : moduleinst} {x : idx} {v : val} (h : Eff m S S' P) : Eff m S (sgSet S' m' x v) P :=
  h.step (Eff.sg (P := P) h.mem m' x v) fun _ => id

/-- 바이트 구간의 복사본 -/
def Copied (m : moduleinst) (S S' : store) (p q n : Nat) : Prop :=
  ∀ i, i < n → (smbytes S' m x0)[p + i]? = (smbytes S m x0)[q + i]?

theorem Copied.ldk {p q n : Nat} (h : Copied m S S' p q n) (k e : Nat) (he : e + k ≤ n) :
    sld k S' m x0 (p + e) = sld k S m x0 (q + e) := by
  unfold sld; rw [window_same_of' fun j hj => ?_]
  rw [Nat.add_assoc, Nat.add_assoc]; exact h (e + j) (by omega)

theorem Copied.ld {p q n : Nat} (h : Copied m S S' p q n) (e : Nat) (he : e + 4 ≤ n) :
    sld32 S' m x0 (p + e) = sld32 S m x0 (q + e) := h.ldk 4 e he

/-- 복사한 구간: 목적지의 `j`번째 바이트는 옛 메모리의 출발지 `j`번째 바이트 -/
theorem get_set (ea : Nat) (bs : List byte) (h : ea + bs.length ≤ mlen S m) (j : Nat) (hj : j < bs.length) :
    (smbytes (smemSet S m x0 ea bs) m x0)[ea + j]? = bs[j]? := by
  rw [smbytes_set, splice_get h, if_neg (by omega), if_pos (by omega)]; congr 1; omega

end
end Jeongbon.Lib
