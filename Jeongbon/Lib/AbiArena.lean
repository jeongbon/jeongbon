import Jeongbon.Lib.AbiLoad

/-!
# 값을 내리는 자리 (무신뢰, design.md 8.12.1의 1)

`Arena`는 할당자가 해 주는 일만 말한다: 블록은 서로 겹치지 않고, 블록 안에 써도 되고, `realloc`은 새 블록을 준다.
`Post`는 쓰기 하나의 결과(어느 구간 밖은 그대로, 새 블록 `L'`, 놓인 값)이고 `Arena.seq`가 둘을 잇는다.
-/

namespace Jeongbon.Lib
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Rules Jeongbon.Elab Jeongbon.Abi Jeongbon.Assemble
set_option linter.unusedSectionVars false

def Apart (a b : Nat × Nat) : Prop := a.1 + a.2 ≤ b.1 ∨ b.1 + b.2 ≤ a.1 ∨ a.2 = 0 ∨ b.2 = 0
theorem Apart.symm {a b : Nat × Nat} (h : Apart a b) : Apart b a := by unfold Apart at *; omega

/-- 바이트 하나하나로 본 블록 밖 -/
def Out (p n a : Nat) : Prop := a < p ∨ p + n ≤ a

structure Arena (K : Contracts) (cn : Canon) (T : Prop) (m : moduleinst) (W : store → Blks → Prop) : Prop where
  mem0 : m.MEMS[0]? = some 0
  cmem : cn.cx.mem = 0
  sep : ∀ {s L}, W s L → L.Pairwise Apart
  inb : ∀ {s L b}, W s L → b ∈ L → b.1 + b.2 ≤ mlen s m
  perm : ∀ {s L L'}, W s L → L.Perm L' → W s L'
  put : ∀ {s L b a} {bs : List Nat}, W s L → b ∈ L → b.1 ≤ a → a + bs.length ≤ b.1 + b.2 → W (smemSet s m x0 a (bs.map byte.«%»)) L
  /-- 새 자리. 할당자는 주소 공간의 반을 넘는 블록을 주지 않는다. -/
  alloc : ∀ {s L al ns} {Q : Nat → store → Prop}, W s L → Al al →
    (∀ r s', W s' ((r, ns) :: L) → al ∣ r → r < 2 ^ (8 * cn.cx.ptrSize) → ns < 2 ^ (8 * cn.cx.ptrSize - 1) → mlen s m ≤ mlen s' m →
      WinB (membytes s m) (membytes s' m) L → Q r s') →
    VWP K cn T (reallocate cn.cx 0 0 al ns) Q s

/-- 자리 늘리기와 줄이기: 앞부분은 옮겨진다. 부르는 쪽과 부호화가 다른 문자열에만 쓰인다. -/
def Mover (K : Contracts) (cn : Canon) (T : Prop) (m : moduleinst) (W : store → Blks → Prop) : Prop :=
  ∀ {s L o os al ns} {Q : Nat → store → Prop}, W s ((o, os) :: L) → Al al →
    (∀ r s', W s' ((r, ns) :: L) → al ∣ r → r < 2 ^ (8 * cn.cx.ptrSize) → ns < 2 ^ (8 * cn.cx.ptrSize - 1) → mlen s m ≤ mlen s' m →
      WinB (membytes s m) (membytes s' m) L → (∀ i, i < os → i < ns → (membytes s' m)[r + i]? = (membytes s m)[o + i]?) → Q r s') →
    VWP K cn T (reallocate cn.cx o os al ns) Q s

/-! ## 쓰기 한 번 -/

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]

theorem membytes_put {s : store} {m : moduleinst} {a : Nat} {bs : List Nat} (h : a + bs.length ≤ mlen s m) (i : Nat) :
    (membytes (smemSet s m x0 a (bs.map byte.«%»)) m)[i]? = if a ≤ i ∧ i < a + bs.length then bs[i - a]? else (membytes s m)[i]? := by
  have h' : a + (bs.map byte.«%»).length ≤ (smbytes s m x0).length := by simpa using h
  unfold membytes
  rw [List.getElem?_map, smbytes_set, splice_in h', List.getElem?_map]
  have hl : ((smbytes s m x0).take a).length = a := by simp; omega
  split
  · rename_i hi
    rw [List.append_assoc, List.getElem?_append_right (by omega), hl, List.getElem?_append_left (by simp; omega), List.getElem?_map, Option.map_map]
    exact congrFun Option.map_id _
  · rename_i hi
    by_cases h1 : i < a
    · rw [List.append_assoc, List.getElem?_append_left (by omega), List.getElem?_take_of_lt h1]
    · rw [List.append_assoc, List.getElem?_append_right (by omega), hl, List.getElem?_append_right (by simp; omega), List.getElem?_drop]
      congr 2; simp; omega

theorem mlen_put {s : store} {m : moduleinst} {a : Nat} {bs : List Nat} (h : a + bs.length ≤ mlen s m) : mlen (smemSet s m x0 a (bs.map byte.«%»)) m = mlen s m := by
  rw [smbytes_set, splice_length]

/-- 쓴 것을 읽으면 그것이다 -/
theorem put_win {s : store} {m : moduleinst} {a : Nat} {bs : List Nat} (h : a + bs.length ≤ mlen s m) :
    ((membytes (smemSet s m x0 a (bs.map byte.«%»)) m).drop a).take bs.length = bs := by
  apply List.ext_getElem?; intro i
  by_cases hi : i < bs.length
  · rw [List.getElem?_take_of_lt hi, List.getElem?_drop, membytes_put h, if_pos (by omega)]; congr 1; omega
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

theorem toBytes_len (v : Int) (n : Nat) : (toBytes v n).length = n := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => simp [toBytes, ih]

theorem fromBytes_toBytes (n : Nat) : ∀ v : Int, (fromBytes (toBytes v n) : Int) = v % ((256 ^ n : Nat) : Int) := by
  induction n with
  | zero => intro v; simp only [toBytes, fromBytes, Nat.pow_zero]; omega
  | succ n ih =>
    intro v
    simp only [toBytes, fromBytes]
    have h := ih (v / 256)
    have h1 : 0 < 256 ^ n := Nat.pow_pos (by decide)
    rw [Nat.pow_succ]
    generalize 256 ^ n = P at h h1 ⊢
    generalize fromBytes (toBytes (v / 256) n) = F at h ⊢
    have e2 : v / 256 % (P : Int) = v % (256 * (P : Int)) / 256 := by
      rw [Int.emod_def v, Int.emod_def (v / 256), ← Int.ediv_ediv_of_nonneg (by decide), Int.mul_assoc, Int.sub_mul_ediv_left _ _ (by decide)]
    have e3 : v % (256 * (P : Int)) % 256 = v % 256 := Int.emod_emod_of_dvd v ⟨P, rfl⟩
    have e4 : ((P * 256 : Nat) : Int) = 256 * (P : Int) := by omega
    rw [e4]; rw [e2] at h
    omega

section
variable {K : Contracts} {cn : Canon} {T : Prop} {m : moduleinst} {W : store → Blks → Prop}

/-- 쓰기의 결과: `[p, p+n)` 밖의 블록은 그대로이고, 새 블록이 `L'`이고, `H`가 선다 -/
def Post (m : moduleinst) (W : store → Blks → Prop) (s : store) (L : Blks) (p n : Nat) (H : List Nat → Blks → Prop) (s' : store) : Prop :=
  ∃ L', W s' (L' ++ L) ∧ mlen s m ≤ mlen s' m ∧ (∀ b ∈ L, ∀ a, b.1 ≤ a → a < b.1 + b.2 → Out p n a → (membytes s' m)[a]? = (membytes s m)[a]?) ∧ H (membytes s' m) L'

/-- `[p, p+n)`와 자기 블록만 읽는다 -/
def Stable (p n : Nat) (H : List Nat → Blks → Prop) : Prop :=
  ∀ M M' L, H M L → M.length ≤ M'.length → Win M M' p n → WinB M M' L → H M' L

/-- 자리 `[p, p+n)`가 블록 안이다 -/
def In (L : Blks) (p n : Nat) : Prop := ∃ b ∈ L, b.1 ≤ p ∧ p + n ≤ b.1 + b.2

theorem In.sub {L : Blks} {p n q k : Nat} (h : In L p n) (h1 : p ≤ q) (h2 : q + k ≤ p + n) : In L q k := by
  obtain ⟨b, hb, h3, h4⟩ := h; exact ⟨b, hb, by omega, by omega⟩
theorem In.app {L L' : Blks} {p n : Nat} (h : In L p n) : In (L' ++ L) p n := by
  obtain ⟨b, hb, h3⟩ := h; exact ⟨b, by simp [hb], h3⟩

theorem Post.mono {s s' : store} {L : Blks} {p n p' n' : Nat} {H H' : List Nat → Blks → Prop} (h : Post m W s L p n H s')
    (h1 : p' ≤ p) (h2 : p + n ≤ p' + n') (h3 : ∀ M L, H M L → H' M L) : Post m W s L p' n' H' s' := by
  obtain ⟨L', g1, g2, g3, g4⟩ := h
  exact ⟨L', g1, g2, fun b hb a ha hb' ho => g3 b hb a ha hb' (by unfold Out at *; omega), h3 _ _ g4⟩

/-- 떨어진 두 자리에 차례로 -/
theorem Post.seq (A : Arena K cn T m W) {s s1 s2 : store} {L L1 : Blks} {p n p1 n1 p2 n2 : Nat} {H1 H2 : List Nat → Blks → Prop}
    (w1 : W s1 (L1 ++ L)) (e1 : mlen s m ≤ mlen s1 m) (u1 : ∀ b ∈ L, ∀ a, b.1 ≤ a → a < b.1 + b.2 → Out p1 n1 a → (membytes s1 m)[a]? = (membytes s m)[a]?)
    (h1 : H1 (membytes s1 m) L1) (hst : Stable p1 n1 H1) (h2 : Post m W s1 (L1 ++ L) p2 n2 H2 s2) (hin : In L p n)
    (a1 : p ≤ p1 ∧ p1 + n1 ≤ p + n) (a2 : p ≤ p2 ∧ p2 + n2 ≤ p + n) (hd : p1 + n1 ≤ p2 ∨ p2 + n2 ≤ p1) :
    Post m W s L p n (fun M L' => ∃ L1 L2, L' = L1 ++ L2 ∧ H1 M L1 ∧ H2 M L2) s2 := by
  obtain ⟨L2, w2, e2, u2, g2⟩ := h2
  obtain ⟨b0, hb0, i1, i2⟩ := hin
  refine ⟨L1 ++ L2, A.perm w2 (by rw [← List.append_assoc]; exact List.perm_append_comm.append_right _), Nat.le_trans e1 e2, ?_, L1, L2, rfl, ?_, g2⟩
  · intro b hb a h3 h4 ho
    unfold Out at ho
    rw [u2 b (by simp [hb]) a h3 h4 (by unfold Out; omega), u1 b hb a h3 h4 (by unfold Out; omega)]
  · refine hst _ _ _ h1 (by simpa using e2) (fun a h3 h4 => u2 b0 (by simp [hb0]) a (by omega) (by omega) (by unfold Out; omega)) ?_
    intro b hb a h3 h4
    refine u2 b (by simp [hb]) a h3 h4 ?_
    have := (List.pairwise_append.mp (A.sep w1)).2.2 b hb b0 hb0
    unfold Apart at this; unfold Out; omega

theorem Arena.seq (A : Arena K cn T m W) {α β : Type} {s : store} {L : Blks} {p n p1 n1 p2 n2 : Nat} {H1 H2 : List Nat → Blks → Prop} {x : Prog α} {y : α → Prog β}
    (h1 : VWP K cn T x (fun _ s' => Post m W s L p1 n1 H1 s') s) (hst : Stable p1 n1 H1)
    (h2 : ∀ a s1 L1, W s1 (L1 ++ L) → VWP K cn T (y a) (fun _ s' => Post m W s1 (L1 ++ L) p2 n2 H2 s') s1) (hin : In L p n)
    (a1 : p ≤ p1 ∧ p1 + n1 ≤ p + n) (a2 : p ≤ p2 ∧ p2 + n2 ≤ p + n) (hd : p1 + n1 ≤ p2 ∨ p2 + n2 ≤ p1) :
    VWP K cn T (x.bind y) (fun _ s' => Post m W s L p n (fun M L' => ∃ L1 L2, L' = L1 ++ L2 ∧ H1 M L1 ∧ H2 M L2) s') s := by
  refine vwp_bind (vwp_mono ?_ h1)
  rintro a s1 ⟨L1, w1, e1, u1, g1⟩
  exact vwp_mono (fun _ s2 h => Post.seq A w1 e1 u1 g1 hst h hin a1 a2 hd) (h2 a s1 L1 w1)

/-- 바이트열 하나 쓰기 -/
theorem Arena.write (A : Arena K cn T m W) {s : store} {L : Blks} {p : Nat} {bs : List Nat} (w : W s L) (hin : In L p bs.length) :
    VWP K cn T (writeMem 0 p bs) (fun _ s' => Post m W s L p bs.length (fun M L' => L' = [] ∧ p + bs.length ≤ M.length ∧ (M.drop p).take bs.length = bs) s') s := by
  refine vwp_write A.mem0 fun hb => vwp_ret ?_
  obtain ⟨b, hb1, i1, i2⟩ := hin
  refine ⟨[], A.put w hb1 i1 i2, by rw [mlen_put hb]; exact Nat.le_refl _, fun b _ a _ _ ho => ?_, rfl, by rw [membytes_len, mlen_put hb]; exact hb, put_win hb⟩
  rw [membytes_put hb, if_neg (by unfold Out at ho; omega)]

theorem IntAt.stable {p n x : Nat} : Stable p n (fun M L => L = [] ∧ IntAt M p n x) :=
  fun _ _ _ h hl hw _ => ⟨h.1, h.2.win hl hw⟩

theorem Arena.int (A : Arena K cn T m W) {s : store} {L : Blks} {p n x : Nat} {v : Int} (w : W s L) (hin : In L p n) (hx : v % (256 ^ n : Nat) = (x : Int)) :
    VWP K cn T (storeInt 0 v p n) (fun _ s' => Post m W s L p n (fun M L' => L' = [] ∧ IntAt M p n x) s') s := by
  have := A.write (p := p) (bs := toBytes v n) w (by rw [toBytes_len]; exact hin)
  rw [toBytes_len] at this
  refine vwp_mono (fun _ _ h => h.mono (Nat.le_refl _) (Nat.le_refl _) fun M L' h => ⟨h.1, h.2.1, ?_⟩) this
  rw [h.2.2]; have := fromBytes_toBytes n v; omega

/-- 음이 아니고 폭에 드는 수 -/
theorem Arena.nat (A : Arena K cn T m W) {s : store} {L : Blks} {p n x : Nat} (w : W s L) (hin : In L p n) (hx : x < 256 ^ n) :
    VWP K cn T (storeInt 0 x p n) (fun _ s' => Post m W s L p n (fun M L' => L' = [] ∧ IntAt M p n x) s') s :=
  A.int w hin (Int.emod_eq_of_lt (by omega) (by exact_mod_cast hx))
end
end
end Jeongbon.Lib
