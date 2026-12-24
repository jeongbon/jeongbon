import Jeongbon.Rules.Lanes

/-!
# 레인 하나의 연산은 언제나 정의된다 (무신뢰, design.md 8.13)

SIMD 연산이 막히지 않음을 보이는 데 필요한, 정수 레인 연산(폭 `N`)의 전체성이다. 새 레인 연산은 여기에 한 줄을 더한다.
-/
namespace Jeongbon.Rules
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Decode
set_option linter.unusedSectionVars false

/-- 결과가 있고 `P`를 만족한다 -/
def Tot {α : Type} (P : α → Prop) (o : Option α) : Prop := ∃ r, o = some r ∧ P r
theorem Tot.mk {α : Type} {P : α → Prop} {r : α} (h : P r) : Tot P (some r) := ⟨r, rfl, h⟩
/-- 결과 목록이 비지 않고 모두 `P` -/
def AllP {α : Type} (P : α → Prop) (l : List α) : Prop := l ≠ [] ∧ ∀ c ∈ l, P c
theorem AllP.one {α : Type} {P : α → Prop} {r : α} (h : P r) : AllP P [r] := ⟨by simp, by simpa using h⟩

/-- SIMD 정수 레인의 폭 -/
def IW (N : Nat) : Prop := N = 8 ∨ N = 16 ∨ N = 32 ∨ N = 64
theorem IW.pos {N : Nat} (h : IW N) : 0 < N := by rcases h with rfl | rfl | rfl | rfl <;> decide
theorem iw8 : IW 8 := .inl rfl
theorem iw16 : IW 16 := .inr (.inl rfl)
theorem iw32 : IW 32 := .inr (.inr (.inl rfl))
theorem iw64 : IW 64 := .inr (.inr (.inr rfl))

theorem mkuN_wf {N i : Nat} : uN.wf N (mkuN N i) := uNwf (Nat.mod_lt _ (Nat.two_pow_pos N))

section
variable {N : Nat} {a b : iN N}

theorem ulo {a : Nat} (h : uN.wf N (uN.«%» a)) : a < 2 ^ N := uval_lt h
theorem tot_ok {i : Nat} (h : i < 2 ^ N) : Tot (uN.wf N) ((@uN.«%».ok? N i) >>= fun _ => some (@uN.«%» N i)) := by
  rw [uok' h]; exact .mk (uNwf h)

theorem tmod_i2n {j : Int} {m : Nat} (h0 : 0 ≤ j) : intToNat (j.tmod (m : Int)) = some (j.toNat % m) := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  rw [show ((n : Int)).tmod (m : Int) = ((n % m : Nat) : Int) from rfl, i2n]; rfl

theorem modok {n : Nat} : n % 2 ^ N < 2 ^ N := Nat.mod_lt _ (Nat.two_pow_pos N)

theorem ineg_tot (ha : uN.wf N a) : Tot (uN.wf N) («$ineg_» N a) := by
  cases a with | «%» a => ?_
  have ha' : a < 2 ^ N := uval_lt ha
  have h0 : (((2 ^ N : Nat) : Int)) ≠ 0 := by have := Nat.two_pow_pos N; omega
  simp only [«$ineg_», intMod, ite_eq_left h0, obind]
  rw [tmod_i2n (by omega)]; simp only [obind]; rw [uok' modok]; exact .mk (uNwf modok)

theorem iadd_tot : Tot (uN.wf N) («$iadd_» N a b) := by
  have h0 : 2 ^ N ≠ 0 := by have := Nat.two_pow_pos N; omega
  simp only [«$iadd_», natMod, ite_eq_left h0, obind]
  rw [uok' modok]; exact .mk (uNwf modok)
theorem imul_tot : Tot (uN.wf N) («$imul_» N a b) := by
  have h0 : 2 ^ N ≠ 0 := by have := Nat.two_pow_pos N; omega
  simp only [«$imul_», natMod, ite_eq_left h0, obind]
  rw [uok' modok]; exact .mk (uNwf modok)
theorem isub_tot (hb : uN.wf N b) : Tot (uN.wf N) («$isub_» N a b) := by
  cases a with | «%» a => ?_
  cases b with | «%» b => ?_
  have hb' : b < 2 ^ N := uval_lt hb
  have h0 : (((2 ^ N : Nat) : Int)) ≠ 0 := by have := Nat.two_pow_pos N; omega
  simp only [«$isub_», intMod, ite_eq_left h0, obind]
  rw [tmod_i2n (by omega)]; simp only [obind]; rw [uok' modok]; exact .mk (uNwf modok)

theorem sat_u_tot {j : Int} : ∃ n, «$sat_u_» N j = some n ∧ n < 2 ^ N := by
  have hp := Nat.two_pow_pos N
  have h2 : (((2 : Nat) ^ N : Nat) : Int) - (((1 : Nat) : Nat) : Int) = ((2 ^ N - 1 : Nat) : Int) := by omega
  simp only [«$sat_u_», h2, i2n, obind, decide_eq_true_eq]
  split
  · exact ⟨_, rfl, hp⟩
  · split
    · exact ⟨_, rfl, by omega⟩
    · rename_i h1 h3
      obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ j)
      exact ⟨n, by rw [i2n]; rfl, by omega⟩
theorem sat_s_tot (hN : 0 < N) {j : Int} : ∃ r, «$sat_s_» N j = some r ∧ -((2 ^ (N - 1) : Nat) : Int) ≤ r ∧
    r < ((2 ^ (N - 1) : Nat) : Int) := by
  have hp := Nat.two_pow_pos (N - 1)
  simp only [«$sat_s_», nm1 hN, i2n, obind, decide_eq_true_eq]
  split
  · exact ⟨_, rfl, by omega, by omega⟩
  · split
    · exact ⟨_, rfl, by omega, by omega⟩
    · exact ⟨_, rfl, by omega, by omega⟩

theorem inv_signed_tot (hN : 0 < N) {j : Int} (h1 : -((2 ^ (N - 1) : Nat) : Int) ≤ j)
    (h2 : j < ((2 ^ (N - 1) : Nat) : Int)) : ∃ n, «$inv_signed_» N j = some n ∧ n < 2 ^ N :=
  ⟨_, inv_signed_eq hN h1 h2, unsgnN_lt _ _⟩

theorem iadd_sat_tot (hN : 0 < N) {s : sx} (ha : uN.wf N a) (hb : uN.wf N b) : Tot (uN.wf N) («$iadd_sat_» N s a b) := by
  cases a with | «%» a => ?_
  cases b with | «%» b => ?_
  cases s
  · obtain ⟨n, h1, h2⟩ := sat_u_tot (N := N) (j := ((a + b : Nat) : Int))
    simp only [«$iadd_sat_», h1, uok' h2, obind]; exact .mk (uNwf h2)
  · obtain ⟨j, h1, h2, h3⟩ := sat_s_tot hN (j := sgnN N a + sgnN N b)
    obtain ⟨n, h4, h5⟩ := inv_signed_tot hN h2 h3
    simp only [«$iadd_sat_», signed_eq hN (ulo ha), signed_eq hN (ulo hb), h1, h4, uok' h5, obind]; exact .mk (uNwf h5)
theorem isub_sat_tot (hN : 0 < N) {s : sx} (ha : uN.wf N a) (hb : uN.wf N b) : Tot (uN.wf N) («$isub_sat_» N s a b) := by
  cases a with | «%» a => ?_
  cases b with | «%» b => ?_
  cases s
  · obtain ⟨n, h1, h2⟩ := sat_u_tot (N := N) (j := ((a : Nat) : Int) - ((b : Nat) : Int))
    simp only [«$isub_sat_», h1, uok' h2, obind]; exact .mk (uNwf h2)
  · obtain ⟨j, h1, h2, h3⟩ := sat_s_tot hN (j := sgnN N a - sgnN N b)
    obtain ⟨n, h4, h5⟩ := inv_signed_tot hN h2 h3
    simp only [«$isub_sat_», signed_eq hN (ulo ha), signed_eq hN (ulo hb), h1, h4, uok' h5, obind]; exact .mk (uNwf h5)

theorem iabs_tot (hN : 0 < N) (ha : uN.wf N a) : Tot (uN.wf N) («$iabs_» N a) := by
  have hn := ineg_tot ha
  cases a with | «%» a => ?_
  obtain ⟨r, h1, h2⟩ := hn
  simp only [«$iabs_», signed_eq hN (ulo ha), h1, obind]
  split
  · exact .mk ha
  · exact .mk h2
theorem imin_tot (hN : 0 < N) {s : sx} (ha : uN.wf N a) (hb : uN.wf N b) : Tot (uN.wf N) («$imin_» N s a b) := by
  cases a with | «%» a => ?_
  cases b with | «%» b => ?_
  cases s
  · simp only [«$imin_», decide_eq_true_eq]
    split
    · exact .mk ha
    · rw [ite_eq_left (by omega)]; exact .mk hb
  · simp only [«$imin_», signed_eq hN (ulo ha), signed_eq hN (ulo hb), obind]
    split
    · exact .mk ha
    · exact .mk hb
theorem imax_tot (hN : 0 < N) {s : sx} (ha : uN.wf N a) (hb : uN.wf N b) : Tot (uN.wf N) («$imax_» N s a b) := by
  cases a with | «%» a => ?_
  cases b with | «%» b => ?_
  cases s
  · simp only [«$imax_», decide_eq_true_eq]
    split
    · exact .mk ha
    · rw [ite_eq_left (by omega)]; exact .mk hb
  · simp only [«$imax_», signed_eq hN (ulo ha), signed_eq hN (ulo hb), obind]
    split
    · exact .mk ha
    · exact .mk hb

theorem iq15_wf {s : sx} : uN.wf N («$iq15mulr_sat_» N s a b) := by unfold «$iq15mulr_sat_»; split <;> exact mkuN_wf
theorem iavgr_wf {s : sx} : uN.wf N («$iavgr_» N s a b) := by unfold «$iavgr_»; split <;> exact mkuN_wf
theorem ishr_wf {s : sx} {k : iN N} : uN.wf N («$ishr_» N s a k) := by unfold «$ishr_»; simp only; split <;> exact mkuN_wf
theorem extend_wf {M : Nat} {s : sx} {c : iN M} : uN.wf N («$extend__» M N s c) := by unfold «$extend__»; split <;> exact mkuN_wf
theorem narrow_wf {M : Nat} {s : sx} {c : iN M} : uN.wf N («$narrow__» M N s c) := by unfold «$narrow__»; split <;> exact mkuN_wf

/-! ## 비교: 0 또는 1 -/
theorem bool_le (b : Bool) : «$bool» b ≤ 1 := by cases b <;> decide
def B01 (r : u32) : Prop := uval r ≤ 1
theorem bl01 {b : Bool} : Tot B01 ((@uN.«%».ok? 32 («$bool» b)) >>= fun _ => some (@uN.«%» 32 («$bool» b))) := by
  have := bool_le b
  rw [uok' (by omega)]; exact .mk this
theorem bl01' {b : Bool} : Tot B01 (((@uN.«%».ok? 32 («$bool» b)) >>= fun _ => some (@uN.«%» 32 («$bool» b))) >>= fun v => some v) := by
  have := bool_le b
  rw [uok' (by omega)]; exact .mk this
theorem ieq_tot : Tot B01 («$ieq_» N a b) := bl01
theorem ine_tot : Tot B01 («$ine_» N a b) := bl01
theorem ilt_tot (hN : 0 < N) {s : sx} (ha : uN.wf N a) (hb : uN.wf N b) : Tot B01 («$ilt_» N s a b) := by
  cases s
  · exact bl01
  · cases a with | «%» a => ?_
    cases b with | «%» b => ?_
    simp only [«$ilt_», signed_eq hN (ulo ha), signed_eq hN (ulo hb), obind]; exact bl01'
theorem igt_tot (hN : 0 < N) {s : sx} (ha : uN.wf N a) (hb : uN.wf N b) : Tot B01 («$igt_» N s a b) := by
  cases s
  · exact bl01
  · cases a with | «%» a => ?_
    cases b with | «%» b => ?_
    simp only [«$igt_», signed_eq hN (ulo ha), signed_eq hN (ulo hb), obind]; exact bl01'
theorem ile_tot (hN : 0 < N) {s : sx} (ha : uN.wf N a) (hb : uN.wf N b) : Tot B01 («$ile_» N s a b) := by
  cases s
  · exact bl01
  · cases a with | «%» a => ?_
    cases b with | «%» b => ?_
    simp only [«$ile_», signed_eq hN (ulo ha), signed_eq hN (ulo hb), obind]; exact bl01'
theorem ige_tot (hN : 0 < N) {s : sx} (ha : uN.wf N a) (hb : uN.wf N b) : Tot B01 («$ige_» N s a b) := by
  cases s
  · exact bl01
  · cases a with | «%» a => ?_
    cases b with | «%» b => ?_
    simp only [«$ige_», signed_eq hN (ulo ha), signed_eq hN (ulo hb), obind]; exact bl01'
theorem mk01 {i : Nat} (h : i ≤ 1) : B01 (mkuN 32 i) := by show i % 2 ^ 32 ≤ 1; omega
macro "b01s" : tactic => `(tactic| ((repeat' split) <;> omega))
theorem feq_b {z1 z2 : fN N} : B01 («$feq_» N z1 z2) := mk01 (by first | (unfold fltN; b01s) | b01s)
theorem fne_b {z1 z2 : fN N} : B01 («$fne_» N z1 z2) := mk01 (by first | (unfold fltN; b01s) | b01s)
theorem flt_b {z1 z2 : fN N} : B01 («$flt_» N z1 z2) := mk01 (by first | (unfold fltN; b01s) | b01s)
theorem fgt_b {z1 z2 : fN N} : B01 («$fgt_» N z1 z2) := mk01 (by first | (unfold fltN; b01s) | b01s)
theorem fle_b {z1 z2 : fN N} : B01 («$fle_» N z1 z2) := mk01 (by first | (unfold fltN; b01s) | b01s)
theorem fge_b {z1 z2 : fN N} : B01 («$fge_» N z1 z2) := mk01 (by first | (unfold fltN; b01s) | b01s)

/-! ## 뒤섞기 -/
theorem swz_tot {cs : List (iN N)} (h : ∀ c ∈ cs, uN.wf N c) : Tot (uN.wf N) («$iswizzle_lane_» N cs a) := by
  cases a with | «%» a => ?_
  simp only [«$iswizzle_lane_», decide_eq_true_eq]
  split
  · rename_i hl; rw [List.getElem?_eq_getElem hl]; exact .mk (h _ (List.getElem_mem hl))
  · exact tot_ok (Nat.two_pow_pos N)

/-! ## 느슨한 연산 -/
variable [«$ND.Impl»]
theorem rlx_mem {α : Type} {P : α → Prop} {r : Nat} {xs : List α} {d : α} (h : ∀ x ∈ xs, P x) (hd : P d) : P (rlx r xs d) := by
  have key : ∀ i, P (xs.getD i d) := by
    intro i; rw [List.getD_eq_getElem?_getD]
    cases hx : xs[i]? with
    | none => exact hd
    | some x => exact h x (List.mem_of_getElem? hx)
  unfold rlx; split <;> exact key _
end
end Jeongbon.Rules
