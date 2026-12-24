import Jeongbon.Lib.RawVec

/-!
# `cabi_realloc` 코드의 계약 (무신뢰, design.md 8.12.1의 1)

`examples/best/src/abi.rs`의 `cabi_realloc`을 rustc가 옮긴 본문을 부르는 두 함수의 번호로 매개변수화했다.
성분을 만드는 프로그램은 모두 이 계약을 그대로 쓴다. 크기 0의 자리는 블록이 아니다(`bk`).
-/

set_option linter.unusedSectionVars false

namespace Jeongbon.Lib
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Rules Jeongbon.Elab

def reallocCode (fa fd : Nat) : List instr :=
  [(.BLOCK (.«_RESULT» none) [(.«LOCAL.GET» (.«%» 3)), (.TESTOP .I32 (testop_.inst0.EQZ : testop_.inst0 .I32)), (.BR_IF (.«%» 0)), (.«LOCAL.GET» (.«%» 3)), (.CALL (.«%» fa)),
    (.«LOCAL.TEE» (.«%» 2)), (.BR_IF (.«%» 0)), .UNREACHABLE]),
   (.BLOCK (.«_RESULT» none) [(.«LOCAL.GET» (.«%» 1)), (.BR_IF (.«%» 0)), (.«LOCAL.GET» (.«%» 2)), .RETURN]),
   (.BLOCK (.«_RESULT» none) [(.«LOCAL.GET» (.«%» 1)), (.«LOCAL.GET» (.«%» 3)), (.«LOCAL.GET» (.«%» 1)), (.«LOCAL.GET» (.«%» 3)), (.RELOP .I32 (relop_.inst0.LT .U : relop_.inst0 .I32)), (.SELECT none),
    (.«LOCAL.TEE» (.«%» 3)), (.TESTOP .I32 (testop_.inst0.EQZ : testop_.inst0 .I32)), (.BR_IF (.«%» 0)), (.«LOCAL.GET» (.«%» 2)), (.«LOCAL.GET» (.«%» 0)), (.«LOCAL.GET» (.«%» 3)), (.«MEMORY.COPY» x0 x0)]),
   (.«LOCAL.GET» (.«%» 0)), (.«LOCAL.GET» (.«%» 1)), (.CALL (.«%» fd)), (.«LOCAL.GET» (.«%» 2))]

/-- 크기 `n`의 자리 `p`를 더한 블록 목록: 크기 0은 자리가 없다 -/
def bk (p n : Nat) (L : List (Nat × Nat)) : List (Nat × Nat) := if n = 0 then L else (p, cls n) :: L

theorem bk_app {p n : Nat} {A B : List (Nat × Nat)} : bk p n (A ++ B) = bk p n A ++ B := by unfold bk; split <;> rfl
theorem bk_perm {p n : Nat} {A B : List (Nat × Nat)} (h : A.Perm B) : (bk p n A).Perm (bk p n B) := by
  unfold bk; split
  · exact h
  · exact h.cons _
theorem bk_swap {p n p' n' : Nat} {A : List (Nat × Nat)} : (bk p n (bk p' n' A)).Perm (bk p' n' (bk p n A)) := by
  unfold bk; split <;> split <;> first | exact .refl _ | exact .swap ..
theorem bk_cons {p n : Nat} {b : Nat × Nat} {A : List (Nat × Nat)} : (bk p n (b :: A)).Perm (b :: bk p n A) := by
  unfold bk; split
  · exact .refl _
  · exact .swap ..
theorem bk_zero {p n : Nat} {A : List (Nat × Nat)} (h : n = 0) : bk p n A = A := if_pos h
theorem bk_pos {p n : Nat} {A : List (Nat × Nat)} (h : n ≠ 0) : bk p n A = (p, cls n) :: A := if_neg h

/-- 비어 있지 않은 자리를 뗀다 -/
theorem Takes.bk {p n : Nat} {L : List (Nat × Nat)} (h : n ≠ 0) : Takes (bk p n L) (p, cls n) L := ⟨by rw [bk_pos h]⟩
theorem Takes.bkNext {p n : Nat} {b : Nat × Nat} {L L' : List (Nat × Nat)} (h : Takes L b L') : Takes (Lib.bk p n L) b (Lib.bk p n L') :=
  ⟨(bk_perm h.perm).trans bk_cons⟩
macro_rules
  | `(tactic| wpe_takes) => `(tactic| first
      | with_reducible exact Takes.here
      | (with_reducible apply Takes.bk; first | with_reducible assumption | omega)
      | (with_reducible apply Takes.bkNext; wpe_takes)
      | (with_reducible apply Takes.next; wpe_takes))

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]
variable {H : HL}

def reallocPre (H : HL) (fs : List funcinst) (m : moduleinst) (o os al n : Nat) (L : List (Nat × Nat)) (g : Option val) (S : store) (args : List val) : Prop :=
  args = [i32c o, i32c os, i32c al, i32c n] ∧ o < 2 ^ 32 ∧ os < 2 ^ 32 ∧ al < 2 ^ 32 ∧ n < 2 ^ 32 ∧ World H fs m S (bk o os L) g
/-- 나머지 블록은 그대로이고, 앞의 `min os n`바이트는 옮겨졌다 -/
def reallocPost (H : HL) (fs : List funcinst) (m : moduleinst) (o os al n : Nat) (L : List (Nat × Nat)) (g : Option val) (S : store) (_ : List val) (S' : store) (vs : List val) : Prop :=
  ∃ p, vs = [i32c p] ∧ p < 2 ^ 32 ∧ Eff m S S' (Kept H L) ∧ World H fs m S' (bk p n L) g ∧ (n = 0 → p = al) ∧ (n ≠ 0 → n ≤ 268435456 ∧ p + n ≤ mlen S' m) ∧
    Copied m S S' p o (min os n)

set_option maxHeartbeats 0 in
theorem realloc_ok {T : Prop} {d : Nat} (hT : T) {a aa ad : addr} {fi fia fid : funcinst} {x : idx} {t1 t2 : List valtype}
    {fs : List funcinst} {m : moduleinst} {fa fd : Nat} (hfa : fs[a]? = some fi) (hmod : fi.MODULE = m)
    (hF : FnFacts fi x [] (reallocCode fa fd) t1 t2 []) (h1 : t1.length = 4) (h2 : t2.length = 1)
    (ha : m.FUNCS[fa]? = some aa) (hfaa : fs[aa]? = some fia) (hka : fa < 2 ^ 32)
    (hd' : m.FUNCS[fd]? = some ad) (hfad : fs[ad]? = some fid) (hkd : fd < 2 ^ 32)
    (hCa : ∀ n L g, Contract (Ft T (d - 1)) aa 1 1 (allocPre H fs m n L g) (allocPost H fs m n L g))
    (hCd : ∀ p n L0 L g, Contract (Ft T (d - 1)) ad 2 0 (deallocPre H fs m p n L0 L g) (deallocPost H fs m L g))
    (o os al n : Nat) (L : List (Nat × Nat)) (g : Option val) :
    Contract (Ft T d) a 4 1 (reallocPre H fs m o os al n L g) (reallocPost H fs m o os al n L g) := by
  subst hmod
  refine contract_of_body' hF h1 h2 (.inr hT) (fun S args h => get_funcs h.2.2.2.2.2 hfa) ?_
  rintro S args ⟨rfl, ho, hos, hal, hn, hw⟩ hz
  have := H.h1; have := H.h2; have := hw.lo; have := hw.cap
  have hm := hw.mem
  have hcn := le_cls n
  by_cases h0 : os = 0
  · subst h0
    rw [bk, if_pos rfl] at hw
    by_cases h1 : n = 0
    · subst h1
      unfold callFrame reallocCode i32c reallocPost bk at *
      simp only [if_true, Nat.min_self]
      wpe
      all_goals wpe_cases
      all_goals wpe_fin
    · unfold callFrame reallocCode i32c reallocPost bk at *
      simp only [if_neg h1, Nat.zero_min]
      wpe
      all_goals wpe_cases
      all_goals wpe_fin
  rw [bk, if_neg h0] at hw
  have hb := hw.ai.nonzero (List.mem_cons_self ..)
  have hc := le_cls os
  have hub := two_ub hb.2.2.2.2
  obtain ⟨hb1, hb2, hb3, -, -⟩ := hb
  by_cases h1 : n = 0
  · subst h1
    unfold callFrame reallocCode i32c reallocPost bk at *
    simp only [if_true, Nat.min_zero]
    wpe
    all_goals wpe_cases
    all_goals wpe_fin
  · unfold callFrame reallocCode i32c reallocPost bk at *
    simp only [if_neg h1]
    wpe
    all_goals wpe_cases
    all_goals wpe_fin

end
end Jeongbon.Lib
