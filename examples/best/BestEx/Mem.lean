import Jeongbon.Lib.Realloc

/-! # 물건 목록이 메모리에 놓인 꼴 (16바이트씩: 이름의 주소와 길이, 단가, 수량) -/

namespace BestEx
open Jeongbon.Wasm Jeongbon.Rules Jeongbon.Lib

section
variable (S : store) (m : moduleinst) (p : Nat)

/-- `i`번째 물건의 이름 주소, 길이, 단가, 수량 -/
abbrev nmA (i : Nat) : Nat := sld32 S m x0 (p + 16 * i)
abbrev nmL (i : Nat) : Nat := sld32 S m x0 (p + 16 * i + 4)
abbrev prc (i : Nat) : Nat := sld32 S m x0 (p + 16 * i + 8)
abbrev qty (i : Nat) : Nat := sld32 S m x0 (p + 16 * i + 12)

/-- `i`번째부터 `k`개의 이름이 쥔 블록 -/
def nms : Nat → Nat → List (Nat × Nat) → List (Nat × Nat)
  | _, 0, L => L
  | i, k + 1, L => bk (nmA S m p i) (nmL S m p i) (nms (i + 1) k L)

/-- 앞 `k`개 가운데 값이 가장 큰 것 (같으면 앞의 것) -/
def bi : Nat → Nat
  | 0 => 0
  | k + 1 => if prc S m p (bi k) * qty S m p (bi k) < prc S m p k * qty S m p k then k else bi k
end

theorem bi_lt {S : store} {m : moduleinst} {p : Nat} : ∀ {k : Nat}, 0 < k → bi S m p k < k
  | k + 1, _ => by
    unfold bi; split
    · omega
    · rcases Nat.eq_zero_or_pos k with rfl | h
      · simp [bi]
      · have := bi_lt (S := S) (m := m) (p := p) h; omega

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]
variable {H : HL} {fs : List funcinst} {m : moduleinst} {S X : store} {g : Option val} {p n : Nat} {K L : List (Nat × Nat)}

/-- 목록의 자리가 쓰이는 동안 그 내용은 처음 그대로다 -/
theorem wd (e : Eff m S X (Kept H K)) (w : World H fs m X K g) (hp : (p, cls (n * 16)) ∈ K) (hn : p + n * 16 ≤ mlen S m)
    {j a o : Nat} (hj : j < n) (ha : a = p + 16 * j + o) (ho : o + 4 ≤ 16) : sld32 X m x0 a = sld32 S m x0 a :=
  e.ld _ (by omega) fun t ht => Kept.ofBlk w ⟨p, _, hp, by omega, by have := le_cls (n * 16); omega⟩

theorem mem_bk {A B : Nat} {b : Nat × Nat} (h : b ∈ L) : b ∈ bk A B L := by
  unfold bk; split
  · exact h
  · exact List.mem_cons_of_mem _ h

/-- 한 바퀴 뒤: 남은 블록이 (순서만 빼고) 새 으뜸의 이름, 목록, 아직 안 본 이름들이면 불변식의 꼴이다 -/
theorem next {i r A B c d : Nat} (e : Eff m S X (Kept H K)) (w : World H fs m X K g)
    (hK : K.Perm (bk A B ((p, cls (n * 16)) :: nms S m p (i + 1) (r + 1) L))) (hi : i + 1 < n) (hn : p + n * 16 ≤ mlen S m)
    (hc : c = p + 16 * (i + 1)) (hd : d = c + 4) :
    World H fs m X (bk A B ((p, cls (n * 16)) :: bk (sld32 X m x0 c) (sld32 X m x0 d) (nms S m p (i + 1 + 1) r L))) g ∧
      Eff m S X (Kept H (bk A B ((p, cls (n * 16)) :: bk (sld32 X m x0 c) (sld32 X m x0 d) (nms S m p (i + 1 + 1) r L)))) := by
  have hp : (p, cls (n * 16)) ∈ K := hK.mem_iff.mpr (mem_bk (List.mem_cons_self ..))
  rw [wd e w hp hn hi (o := 0) hc (by omega), wd e w hp hn hi (o := 4) (by omega) (by omega)]
  subst hd; subst hc
  exact ⟨w.perm hK, e.mono fun a ha => ⟨ha.1, ha.2.imp_right fun ⟨b, hb, h⟩ => ⟨b, hK.mem_iff.mpr hb, h⟩⟩⟩

theorem Kept.sub {K K' : List (Nat × Nat)} {a : Nat} (h : Kept H K' a) (hs : ∀ b ∈ K', b ∈ K) : Kept H K a :=
  ⟨h.1, h.2.imp_right fun ⟨b, hb, h⟩ => ⟨b, hs b hb, h⟩⟩

/-- 이번 물건이 더 값지거나(으뜸이 바뀐다), 아니거나 -/
def Now (S X : store) (m : moduleinst) (p i q r l a : Nat) : Prop :=
  (sld32 X m x0 (p + 16 * i + 12) * sld32 X m x0 (p + 16 * i + 8) > prc S m p (bi S m p i) * qty S m p (bi S m p i) ∧
    q = sld32 X m x0 (p + 16 * i + 12) ∧ r = sld32 X m x0 (p + 16 * i + 8) ∧ l = sld32 X m x0 (p + 16 * i + 4) ∧ a = sld32 X m x0 (p + 16 * i)) ∨
  (¬ sld32 X m x0 (p + 16 * i + 12) * sld32 X m x0 (p + 16 * i + 8) > prc S m p (bi S m p i) * qty S m p (bi S m p i) ∧
    q = qty S m p (bi S m p i) ∧ r = prc S m p (bi S m p i) ∧ l = nmL S m p (bi S m p i) ∧ a = nmA S m p (bi S m p i))

variable {i q r l a : Nat} {N : List (Nat × Nat)}

/-- 어느 쪽이든 새 으뜸의 값이다 -/
theorem Now.eq (h : Now S X m p i q r l a)
    (e : Eff m S X (Kept H (bk (nmA S m p (bi S m p i)) (nmL S m p (bi S m p i)) ((p, cls (n * 16)) :: N))))
    (w : World H fs m X (bk (nmA S m p (bi S m p i)) (nmL S m p (bi S m p i)) ((p, cls (n * 16)) :: N)) g)
    (hi : i < n) (hn : p + n * 16 ≤ mlen S m) :
    q = qty S m p (bi S m p (i + 1)) ∧ r = prc S m p (bi S m p (i + 1)) ∧ l = nmL S m p (bi S m p (i + 1)) ∧ a = nmA S m p (bi S m p (i + 1)) := by
  have hp := mem_bk (A := nmA S m p (bi S m p i)) (B := nmL S m p (bi S m p i)) (List.mem_cons_self (a := (p, cls (n * 16))) (l := N))
  unfold Now at h
  rw [wd e w hp hn hi (a := p + 16 * i) (o := 0) rfl (by omega), wd e w hp hn hi (o := 4) rfl (by omega),
    wd e w hp hn hi (o := 8) rfl (by omega), wd e w hp hn hi (o := 12) rfl (by omega)] at h
  rcases h with ⟨hc, h1, h2, h3, h4⟩ | ⟨hc, h1, h2, h3, h4⟩
  · rw [show bi S m p (i + 1) = i from if_pos (by rw [Nat.mul_comm (prc S m p i)]; exact hc)]; exact ⟨h1, h2, h3, h4⟩
  · rw [show bi S m p (i + 1) = bi S m p i from if_neg (by rw [Nat.mul_comm (prc S m p i)]; exact hc)]; exact ⟨h1, h2, h3, h4⟩

/-- 이번 물건을 처리하고 남은 블록은 처음 블록의 일부다 -/
theorem Now.sub {A B c d : Nat} {b : Nat × Nat} (h : (l = d ∧ a = c) ∨ (l = B ∧ a = A)) (hx : b ∈ bk a l N) : b ∈ bk A B (bk c d N) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact mem_bk hx
  · exact (bk_swap).mem_iff.mp (mem_bk hx)

theorem Now.la (h : Now S X m p i q r l a) :
    (l = sld32 X m x0 (p + 16 * i + 4) ∧ a = sld32 X m x0 (p + 16 * i)) ∨ (l = nmL S m p (bi S m p i) ∧ a = nmA S m p (bi S m p i)) := by
  rcases h with ⟨_, _, _, h3, h4⟩ | ⟨_, _, _, h3, h4⟩
  · exact .inl ⟨h3, h4⟩
  · exact .inr ⟨h3, h4⟩

/-- 다음 바퀴의 불변식 -/
theorem back {k u : Nat} {X' : store}
    (w : World H fs m X (bk (nmA S m p (bi S m p i)) (nmL S m p (bi S m p i)) ((p, cls ((k + 2) * 16)) ::
      bk (sld32 X m x0 (p + 16 * i)) (sld32 X m x0 (p + 16 * i + 4)) (nms S m p (i + 1) (k + 1 - i) L))) g)
    (e : Eff m S X (Kept H (bk (nmA S m p (bi S m p i)) (nmL S m p (bi S m p i)) ((p, cls ((k + 2) * 16)) ::
      bk (sld32 X m x0 (p + 16 * i)) (sld32 X m x0 (p + 16 * i + 4)) (nms S m p (i + 1) (k + 1 - i) L)))))
    (hn : p + (k + 2) * 16 ≤ mlen S m) (hu : u + i = k + 2) (hu2 : u < 2 ^ 32) (h1 : 1 ≤ i) (h2 : i < k + 2) (hz : ¬ (u + 4294967295) % 2 ^ 32 = 0)
    (e1 : Eff m X X' (Kept H K)) (w1 : World H fs m X' K g) (h : Now S X m p i q r l a)
    (hK : K.Perm (bk a l ((p, cls ((k + 2) * 16)) :: nms S m p (i + 1) (k + 1 - i) L))) :
    ∃ i' b, p + 16 * i + 16 = p + 16 * i' ∧ (u + 4294967295) % 2 ^ 32 + i' = k + 2 ∧ 1 ≤ i' ∧ i' < k + 2 ∧ b = bi S m p i' ∧ mlen S m ≤ mlen X' m ∧
      q = qty S m p b ∧ r = prc S m p b ∧ l = nmL S m p b ∧ a = nmA S m p b ∧
      World H fs m X' (bk a l ((p, cls ((k + 1 + 1) * 16)) :: bk (sld32 X' m x0 (p + 16 * i + 16)) (sld32 X' m x0 (p + 16 * i + 16 + 4)) (nms S m p (i' + 1) (k + 1 - i') L))) g ∧
      Eff m S X' (Kept H (bk a l ((p, cls ((k + 1 + 1) * 16)) :: bk (sld32 X' m x0 (p + 16 * i + 16)) (sld32 X' m x0 (p + 16 * i + 16 + 4)) (nms S m p (i' + 1) (k + 1 - i') L)))) := by
  obtain ⟨q1, q2, q3, q4⟩ := h.eq e w h2 hn
  have e2 : Eff m S X' (Kept H K) := e.trans' e1 fun x hx => ⟨Kept.sub hx fun b hb => by
    have hb := bk_cons.mem_iff.mp (hK.mem_iff.mp hb)
    refine bk_cons.mem_iff.mpr ?_
    rcases List.mem_cons.mp hb with rfl | hb
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (Now.sub h.la hb), hx⟩
  obtain ⟨r', hr⟩ : ∃ r', k + 1 - i = r' + 1 := ⟨k - i, by omega⟩
  rw [hr] at hK
  have := next (c := p + 16 * i + 16) (d := p + 16 * i + 16 + 4) e2 w1 hK (by omega) hn (by omega) rfl
  exact ⟨i + 1, _, by omega, by omega, by omega, by omega, rfl, Nat.le_trans e.len e1.len, q1, q2, q3, q4,
    by rw [show k + 1 - (i + 1) = r' by omega]; exact this.1, by rw [show k + 1 - (i + 1) = r' by omega]; exact this.2⟩

/-- 마지막 바퀴 뒤, 목록의 자리까지 치운 상태 -/
theorem done {k u : Nat} {X' X'' : store} {K' : List (Nat × Nat)}
    (w : World H fs m X (bk (nmA S m p (bi S m p i)) (nmL S m p (bi S m p i)) ((p, cls ((k + 2) * 16)) ::
      bk (sld32 X m x0 (p + 16 * i)) (sld32 X m x0 (p + 16 * i + 4)) (nms S m p (i + 1) (k + 1 - i) L))) g)
    (e : Eff m S X (Kept H (bk (nmA S m p (bi S m p i)) (nmL S m p (bi S m p i)) ((p, cls ((k + 2) * 16)) ::
      bk (sld32 X m x0 (p + 16 * i)) (sld32 X m x0 (p + 16 * i + 4)) (nms S m p (i + 1) (k + 1 - i) L)))))
    (hn : p + (k + 2) * 16 ≤ mlen S m) (hu : u + i = k + 2) (hu2 : u < 2 ^ 32) (h2 : i < k + 2) (hz : (u + 4294967295) % 2 ^ 32 = 0)
    (e1 : Eff m X X' (Kept H K)) (e2 : Eff m X' X'' (Kept H K')) (w2 : World H fs m X'' K' g) (h : Now S X m p i q r l a)
    (hK : K.Perm (bk a l ((p, cls ((k + 2) * 16)) :: nms S m p (i + 1) (k + 1 - i) L)))
    (hK' : K'.Perm (bk a l (nms S m p (i + 1) (k + 1 - i) L))) :
    q = qty S m p (bi S m p (k + 1 + 1)) ∧ r = prc S m p (bi S m p (k + 1 + 1)) ∧ l = nmL S m p (bi S m p (k + 1 + 1)) ∧ a = nmA S m p (bi S m p (k + 1 + 1)) ∧
      World H fs m X'' (bk a l L) g ∧ Eff m S X'' (Kept H (bk a l L)) := by
  obtain ⟨q1, q2, q3, q4⟩ := h.eq e w h2 hn
  obtain rfl : i = k + 1 := by omega
  rw [Nat.sub_self, nms] at hK hK' w e
  have hs : ∀ b, b ∈ bk a l L → b ∈ K := fun b hb => hK.mem_iff.mpr (bk_cons.mem_iff.mpr (List.mem_cons_of_mem _ hb))
  refine ⟨q1, q2, q3, q4, w2.perm hK', (e.trans' (e1.trans' (R := Kept H (bk a l L)) e2 fun x hx =>
    ⟨Kept.sub hx hs, Kept.sub hx fun b hb => hK'.mem_iff.mpr hb⟩) fun x hx => ⟨Kept.sub hx fun b hb => ?_, hx⟩)⟩
  exact bk_cons.mem_iff.mpr (List.mem_cons_of_mem _ (Now.sub h.la hb))

/-- 첫 물건만 본 때의 불변식 -/
theorem init {k : Nat} (hk : k + 2 < 2 ^ 32) (hm : MemOk S m x0)
    (w : World H fs m S ((p, cls ((k + 1 + 1) * 16)) :: bk (nmA S m p 0) (nmL S m p 0) (bk (nmA S m p (0 + 1)) (nmL S m p (0 + 1)) (nms S m p (0 + 1 + 1) k L))) g) :
    ∃ i b, p + 16 = p + 16 * i ∧ (k + 2 + 4294967295) % 2 ^ 32 + i = k + 2 ∧ 1 ≤ i ∧ i < k + 2 ∧ b = bi S m p i ∧ mlen S m ≤ mlen S m ∧
      sld32 S m x0 (p + 12) = qty S m p b ∧ sld32 S m x0 (p + 8) = prc S m p b ∧ sld32 S m x0 (p + 4) = nmL S m p b ∧ sld32 S m x0 p = nmA S m p b ∧
      World H fs m S (bk (sld32 S m x0 p) (sld32 S m x0 (p + 4)) ((p, cls ((k + 1 + 1) * 16)) :: bk (sld32 S m x0 (p + 16)) (sld32 S m x0 (p + 16 + 4)) (nms S m p (i + 1) (k + 1 - i) L))) g ∧
      Eff m S S (Kept H (bk (sld32 S m x0 p) (sld32 S m x0 (p + 4)) ((p, cls ((k + 1 + 1) * 16)) :: bk (sld32 S m x0 (p + 16)) (sld32 S m x0 (p + 16 + 4)) (nms S m p (i + 1) (k + 1 - i) L)))) :=
  ⟨1, 0, by omega, by omega, by omega, by omega, by simp [bi], Nat.le_refl _, rfl, rfl, rfl, rfl, w.perm bk_cons.symm, Eff.refl hm⟩
end

theorem bk_skip {A B : Nat} {M : List (Nat × Nat)} (h : B = 0) : (bk A B M).Perm M := by rw [bk_zero h]
theorem cps {P C : Prop} (h : P) (k : P → C) : C := k h

end BestEx
