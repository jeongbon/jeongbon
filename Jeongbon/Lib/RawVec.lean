import Jeongbon.Lib.Alloc

/-!
# `alloc::raw_vec`의 계약: `Vec` 키우기 (무신뢰, design.md 단계 6)

rustc가 만든 `finish_grow`, `grow_amortized`, `grow_one` 본문을 호출 대상 번호로 매개변수화했다.
원소 크기 `e`는 실행 인자라 정렬 4인 모든 `Vec`이 같은 계약을 쓴다.
`Vec` 머리(용량·주소)는 정적 변수든 스택이든 힙 블록 안이든 좋다(`Reg`).
-/

set_option linter.unusedSectionVars false

namespace Jeongbon.Lib
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Rules Jeongbon.Elab

def finishGrowCode (fa fd : Nat) : List instr :=
  [(.CONST .I32 (.«%» 1)), (.«LOCAL.SET» (.«%» 5)), (.CONST .I32 (.«%» 4)), (.«LOCAL.SET» (.«%» 6)), 
    (.BLOCK (.«_RESULT» none) [(.BLOCK (.«_RESULT» none) [(.«LOCAL.GET» (.«%» 4)), 
    (.CVTOP .I64 .I32 (cvtop__.inst0.EXTEND .U : cvtop__.inst0 .I32 .I64)), (.«LOCAL.GET» (.«%» 3)), 
    (.CVTOP .I64 .I32 (cvtop__.inst0.EXTEND .U : cvtop__.inst0 .I32 .I64)), 
    (.BINOP .I64 (binop_.inst0.MUL : binop_.inst0 .I64)), (.«LOCAL.TEE» (.«%» 7)), (.CONST .I64 (.«%» 32)), 
    (.BINOP .I64 (binop_.inst0.SHR .U : binop_.inst0 .I64)), 
    (.CVTOP .I32 .I64 (cvtop__.inst0.WRAP : cvtop__.inst0 .I64 .I32)), (.BR_IF (.«%» 0)), (.«LOCAL.GET» (.«%» 7)), 
    (.CVTOP .I32 .I64 (cvtop__.inst0.WRAP : cvtop__.inst0 .I64 .I32)), (.«LOCAL.TEE» (.«%» 3)), 
    (.CONST .I32 (.«%» 2147483644)), (.RELOP .I32 (relop_.inst0.GT .U : relop_.inst0 .I32)), (.BR_IF (.«%» 0)), 
    (.BLOCK (.«_RESULT» none) [(.BLOCK (.«_RESULT» none) [(.BLOCK (.«_RESULT» none) [(.BLOCK (.«_RESULT» none) [(.«LOCAL.GET» (.«%» 1)), 
    (.TESTOP .I32 (testop_.inst0.EQZ : testop_.inst0 .I32)), (.BR_IF (.«%» 0)), (.«LOCAL.GET» (.«%» 3)), 
    (.CALL (.«%» fa)), (.«LOCAL.TEE» (.«%» 6)), (.TESTOP .I32 (testop_.inst0.EQZ : testop_.inst0 .I32)), 
    (.BR_IF (.«%» 1)), (.BLOCK (.«_RESULT» none) [(.«LOCAL.GET» (.«%» 1)), (.«LOCAL.GET» (.«%» 4)), 
    (.BINOP .I32 (binop_.inst0.MUL : binop_.inst0 .I32)), (.«LOCAL.TEE» (.«%» 5)), 
    (.TESTOP .I32 (testop_.inst0.EQZ : testop_.inst0 .I32)), (.BR_IF (.«%» 0)), (.«LOCAL.GET» (.«%» 6)), 
    (.«LOCAL.GET» (.«%» 2)), (.«LOCAL.GET» (.«%» 5)), (.«MEMORY.COPY» x0 x0)]), 
    (.«LOCAL.GET» (.«%» 2)), (.«LOCAL.GET» (.«%» 5)), (.CALL (.«%» fd)), (.BR (.«%» 2))]), 
    (.BLOCK (.«_RESULT» none) [(.«LOCAL.GET» (.«%» 3)), (.BR_IF (.«%» 0)), (.CONST .I32 (.«%» 4)), 
    (.«LOCAL.SET» (.«%» 6)), (.BR (.«%» 2))]), (.«LOCAL.GET» (.«%» 3)), (.CALL (.«%» fa)), (.«LOCAL.TEE» (.«%» 6)), 
    (.BR_IF (.«%» 1))]), (.«LOCAL.GET» (.«%» 0)), (.CONST .I32 (.«%» 4)), 
    (.STORE .I32 none x0 (.mk (.«%» 2) (.«%» 4))), (.BR (.«%» 1))]), (.«LOCAL.GET» (.«%» 0)), 
    (.«LOCAL.GET» (.«%» 6)), (.STORE .I32 none x0 (.mk (.«%» 2) (.«%» 4))), (.CONST .I32 (.«%» 0)), 
    (.«LOCAL.SET» (.«%» 5))]), (.CONST .I32 (.«%» 8)), (.«LOCAL.SET» (.«%» 6)), (.BR (.«%» 1))]), 
    (.CONST .I32 (.«%» 0)), (.«LOCAL.SET» (.«%» 3))]), (.«LOCAL.GET» (.«%» 0)), (.«LOCAL.GET» (.«%» 6)), 
    (.BINOP .I32 (binop_.inst0.ADD : binop_.inst0 .I32)), (.«LOCAL.GET» (.«%» 3)), 
    (.STORE .I32 none x0 (.mk (.«%» 2) (.«%» 0))), (.«LOCAL.GET» (.«%» 0)), (.«LOCAL.GET» (.«%» 5)), 
    (.STORE .I32 none x0 (.mk (.«%» 2) (.«%» 0)))]

def growAmortizedCode (ff : Nat) : List instr :=
  [(.«GLOBAL.GET» x0), (.CONST .I32 (.«%» 16)), (.BINOP .I32 (binop_.inst0.SUB : binop_.inst0 .I32)), 
    (.«LOCAL.TEE» (.«%» 4)), (.«GLOBAL.SET» x0), (.«LOCAL.GET» (.«%» 4)), (.CONST .I32 (.«%» 4)), 
    (.BINOP .I32 (binop_.inst0.ADD : binop_.inst0 .I32)), (.«LOCAL.GET» (.«%» 1)), 
    (.LOAD .I32 none x0 (.mk (.«%» 2) (.«%» 0))), (.«LOCAL.TEE» (.«%» 5)), (.«LOCAL.GET» (.«%» 1)), 
    (.LOAD .I32 none x0 (.mk (.«%» 2) (.«%» 4))), (.«LOCAL.GET» (.«%» 5)), (.CONST .I32 (.«%» 1)), 
    (.BINOP .I32 (binop_.inst0.SHL : binop_.inst0 .I32)), (.«LOCAL.TEE» (.«%» 5)), (.«LOCAL.GET» (.«%» 2)), 
    (.CONST .I32 (.«%» 1)), (.BINOP .I32 (binop_.inst0.ADD : binop_.inst0 .I32)), (.«LOCAL.TEE» (.«%» 2)), 
    (.«LOCAL.GET» (.«%» 5)), (.«LOCAL.GET» (.«%» 2)), (.RELOP .I32 (relop_.inst0.GT .U : relop_.inst0 .I32)), 
    (.SELECT none), (.«LOCAL.TEE» (.«%» 2)), 
    (.CONST .I32 (.«%» 4)), (.«LOCAL.GET» (.«%» 2)), (.CONST .I32 (.«%» 4)), 
    (.RELOP .I32 (relop_.inst0.GT .U : relop_.inst0 .I32)), 
    (.SELECT none), (.«LOCAL.TEE» (.«%» 2)), 
    (.«LOCAL.GET» (.«%» 3)), (.CALL (.«%» ff)), 
    (.BLOCK (.«_RESULT» none) [(.BLOCK (.«_RESULT» none) [(.«LOCAL.GET» (.«%» 4)), 
    (.LOAD .I32 none x0 (.mk (.«%» 2) (.«%» 4))), (.TESTOP .I32 (testop_.inst0.EQZ : testop_.inst0 .I32)), 
    (.BR_IF (.«%» 0)), (.«LOCAL.GET» (.«%» 4)), (.LOAD .I32 none x0 (.mk (.«%» 2) (.«%» 12))), 
    (.«LOCAL.SET» (.«%» 1)), (.«LOCAL.GET» (.«%» 4)), (.LOAD .I32 none x0 (.mk (.«%» 2) (.«%» 8))), 
    (.«LOCAL.SET» (.«%» 2)), (.BR (.«%» 1))]), (.«LOCAL.GET» (.«%» 4)), 
    (.LOAD .I32 none x0 (.mk (.«%» 2) (.«%» 8))), (.«LOCAL.SET» (.«%» 3)), (.«LOCAL.GET» (.«%» 1)), 
    (.«LOCAL.GET» (.«%» 2)), (.STORE .I32 none x0 (.mk (.«%» 2) (.«%» 0))), (.«LOCAL.GET» (.«%» 1)), 
    (.«LOCAL.GET» (.«%» 3)), (.STORE .I32 none x0 (.mk (.«%» 2) (.«%» 4))), (.CONST .I32 (.«%» 4294967295)), 
    (.«LOCAL.SET» (.«%» 2))]), (.«LOCAL.GET» (.«%» 0)), (.«LOCAL.GET» (.«%» 1)), 
    (.STORE .I32 none x0 (.mk (.«%» 2) (.«%» 4))), (.«LOCAL.GET» (.«%» 0)), (.«LOCAL.GET» (.«%» 2)), 
    (.STORE .I32 none x0 (.mk (.«%» 2) (.«%» 0))), (.«LOCAL.GET» (.«%» 4)), (.CONST .I32 (.«%» 16)), 
    (.BINOP .I32 (binop_.inst0.ADD : binop_.inst0 .I32)), (.«GLOBAL.SET» x0)]

def growOneCode (e fg fh : Nat) : List instr :=
  [(.«GLOBAL.GET» x0), (.CONST .I32 (.«%» 16)), (.BINOP .I32 (binop_.inst0.SUB : binop_.inst0 .I32)), 
    (.«LOCAL.TEE» (.«%» 1)), (.«GLOBAL.SET» x0), (.«LOCAL.GET» (.«%» 1)), (.CONST .I32 (.«%» 8)), 
    (.BINOP .I32 (binop_.inst0.ADD : binop_.inst0 .I32)), (.«LOCAL.GET» (.«%» 0)), (.«LOCAL.GET» (.«%» 0)), 
    (.LOAD .I32 none x0 (.mk (.«%» 2) (.«%» 0))), (.CONST .I32 (.«%» e)), (.CALL (.«%» fg)), 
    (.BLOCK (.«_RESULT» none) [(.«LOCAL.GET» (.«%» 1)), (.LOAD .I32 none x0 (.mk (.«%» 2) (.«%» 8))), 
    (.«LOCAL.TEE» (.«%» 0)), (.CONST .I32 (.«%» 4294967295)), (.RELOP .I32 (relop_.inst0.EQ : relop_.inst0 .I32)), 
    (.BR_IF (.«%» 0)), (.«LOCAL.GET» (.«%» 0)), (.«LOCAL.GET» (.«%» 1)), 
    (.LOAD .I32 none x0 (.mk (.«%» 2) (.«%» 12))), (.CALL (.«%» fh)), (.UNREACHABLE)]), 
    (.«LOCAL.GET» (.«%» 1)), (.CONST .I32 (.«%» 16)), (.BINOP .I32 (binop_.inst0.ADD : binop_.inst0 .I32)), 
    (.«GLOBAL.SET» x0)]

/-- 머리의 주소 `rv`가 상수인 `grow_one` (정적 `Vec`) -/
def growOneStCode (rv fg fh : Nat) : List instr :=
  [(.«GLOBAL.GET» x0), (.CONST .I32 (.«%» 16)), (.BINOP .I32 (binop_.inst0.SUB : binop_.inst0 .I32)), 
    (.«LOCAL.TEE» (.«%» 0)), (.«GLOBAL.SET» x0), (.«LOCAL.GET» (.«%» 0)), (.CONST .I32 (.«%» 8)), 
    (.BINOP .I32 (binop_.inst0.ADD : binop_.inst0 .I32)), (.CONST .I32 (.«%» rv)), (.CONST .I32 (.«%» 0)), 
    (.LOAD .I32 none x0 (.mk (.«%» 2) (.«%» rv))), (.CONST .I32 (.«%» 8)), (.CALL (.«%» fg)), 
    (.BLOCK (.«_RESULT» none) [(.«LOCAL.GET» (.«%» 0)), (.LOAD .I32 none x0 (.mk (.«%» 2) (.«%» 8))), 
    (.«LOCAL.TEE» (.«%» 1)), (.CONST .I32 (.«%» 4294967295)), (.RELOP .I32 (relop_.inst0.EQ : relop_.inst0 .I32)), 
    (.BR_IF (.«%» 0)), (.«LOCAL.GET» (.«%» 1)), (.«LOCAL.GET» (.«%» 0)), 
    (.LOAD .I32 none x0 (.mk (.«%» 2) (.«%» 12))), (.CALL (.«%» fh)), (.UNREACHABLE)]), 
    (.«LOCAL.GET» (.«%» 0)), (.CONST .I32 (.«%» 16)), (.BINOP .I32 (binop_.inst0.ADD : binop_.inst0 .I32)), 
    (.«GLOBAL.SET» x0)]

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]

variable {H : HL} {m : moduleinst} {S S' : store} {L : List (Nat × Nat)} {g : Option val}

/-- 용량 `cap`인 `Vec`이 가진 블록 -/
def own (cap e p : Nat) (L : List (Nat × Nat)) : List (Nat × Nat) :=
  if cap = 0 then L else (p, cls (cap * e)) :: L

@[wpe_unfold] def finishPre (H : HL) (fs : List funcinst) (m : moduleinst) (ret cap p n e : Nat) (L : List (Nat × Nat))
    (g : Option val) (S : store) (args : List val) : Prop :=
  args = [i32c ret, i32c cap, i32c p, i32c n, i32c e] ∧ n < 2 ^ 32 ∧ 0 < e ∧ e < 2 ^ 32 ∧ cap < n ∧ p < 2 ^ 32 ∧
    ret + 12 ≤ H.ta ∧ World H fs m S (own cap e p L) g

/-- `ret`에 0과 새 블록, 또는 오류 -/
@[wpe_unfold] def finishPost (H : HL) (fs : List funcinst) (m : moduleinst) (ret cap p n e : Nat) (L : List (Nat × Nat))
    (g : Option val) (S : store) (_ : List val) (S' : store) (vs : List val) : Prop :=
  vs = [] ∧ S'.FUNCS = fs ∧ sgval S' m x0 = g ∧ MemOk S' m x0 ∧
  mlen S m ≤ mlen S' m ∧ H.lo ≤ mlen S' m ∧ mlen S' m ≤ capB ∧
  Eff m S S' (fun a => Kept H L a ∧ (a < ret ∨ ret + 12 ≤ a)) ∧
  (¬ sld32 S' m x0 ret = 0 → sld32 S' m x0 (ret + 4) ≤ 4) ∧
  (sld32 S' m x0 ret = 0 → World H fs m S' ((sld32 S' m x0 (ret + 4), cls (n * e)) :: L) g ∧ n * e ≤ 268435456 ∧
    H.lo ≤ sld32 S' m x0 (ret + 4) ∧ n * e ≤ 2 ^ cls (n * e) ∧
    sld32 S' m x0 (ret + 4) + 2 ^ cls (n * e) ≤ mlen S' m ∧
    Copied m S S' (sld32 S' m x0 (ret + 4)) p (cap * e))

attribute [wpe_unfold] allocPre allocPost deallocPre deallocPost

set_option maxHeartbeats 0 in
theorem finish_ok {T : Prop} {d : Nat} (hd : 1 ≤ d ∨ T) {a aa ad : addr} {fi fia fid : funcinst} {x : idx} {t1 t2 : List valtype}
    {fs : List funcinst} {m : moduleinst} {fa fd : Nat} (hfa : fs[a]? = some fi) (hmod : fi.MODULE = m)
    (hF : FnFacts fi x [.I32, .I32, .I64] (finishGrowCode fa fd) t1 t2 [some (i32c 0), some (i32c 0), some (.CONST .I64 (.«%» 0))])
    (h1 : t1.length = 5) (h2 : t2.length = 0)
    (ha : m.FUNCS[fa]? = some aa) (hfaa : fs[aa]? = some fia) (hd' : m.FUNCS[fd]? = some ad) (hfad : fs[ad]? = some fid)
    (hka : fa < 2 ^ 32) (hkd : fd < 2 ^ 32)
    (hCa : ∀ n L g, Contract (Ft T (d - 1)) aa 1 1 (allocPre H fs m n L g) (allocPost H fs m n L g))
    (hCd : ∀ p n L0 L g, Contract (Ft T (d - 1)) ad 2 0 (deallocPre H fs m p n L0 L g) (deallocPost H fs m L g))
    (ret cap p n e : Nat) (L : List (Nat × Nat)) (g : Option val) :
    Contract (Ft T d) a 5 0 (finishPre H fs m ret cap p n e L g) (finishPost H fs m ret cap p n e L g) := by
  subst hmod
  refine contract_of_body' hF h1 h2 hd (fun S args h => get_funcs h.2.2.2.2.2.2.2 hfa) ?_
  rintro S args ⟨rfl, hn, he0, he, hcn, hp, hret, hw⟩ hz
  have := H.h1; have := H.h2; have := hw.lo; have := hw.cap
  have hcap : cap < 2 ^ 32 := by omega
  have hle : cap * e ≤ e * n := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left e (by omega)
  have hpos : 0 < e * n := Nat.mul_pos he0 (by omega)
  have hlt64 : e * n < 2 ^ 64 := Nat.lt_of_lt_of_le (Nat.mul_lt_mul'' he hn) (by decide)
  have hm := hw.mem
  have hne : n * e = e * n := Nat.mul_comm n e
  by_cases h0 : cap = 0
  · subst h0
    rw [own, if_pos rfl] at hw
    unfold callFrame finishGrowCode i32c finishPost at *
    simp only [hne]
    wpe
    all_goals wpe_cases
    all_goals wpe_fin
  rw [own, if_neg h0] at hw
  have hb := hw.ai.nonzero (List.mem_cons_self ..)
  have hc := le_cls (cap * e)
  have hub := two_ub hb.2.2.2.2
  have hcpos : 0 < cap * e := Nat.mul_pos (by omega) he0
  obtain ⟨hb1, hb2, hb3, -, -⟩ := hb
  unfold callFrame finishGrowCode i32c finishPost at *
  simp only [hne]
  wpe
  all_goals wpe_cases
  all_goals wpe_fin

/-! ## `grow_amortized` -/

/-- 새 용량: 두 배와 필요한 수 가운데 큰 것, 적어도 4 -/
def amort (cap len : Nat) : Nat := max (max (cap * 2) (len + 1)) 4

/-- `Vec` 머리 `rv`의 용량·주소가 `cap`·`p`이고 그 블록이 살아 있다 -/
structure Raw (H : HL) (fs : List funcinst) (m : moduleinst) (S : store) (rv e cap p : Nat) (L : List (Nat × Nat))
    (g : Option val) : Prop where
  world : World H fs m S (own cap e p L) g
  hcap : sld32 S m x0 rv = cap
  hptr : sld32 S m x0 (rv + 4) = p

theorem Raw.sg {rv e cap p : Nat} {v : val} {g' : Option val} {fs : List funcinst} (h : Raw H fs m S rv e cap p L g')
    (hv : g = some v) (hs : ∃ v, g' = some v) : Raw H fs m (sgSet S m x0 v) rv e cap p L g :=
  ⟨h.world.sg hv hs, (sld32_sgSet ..).trans h.hcap, (sld32_sgSet ..).trans h.hptr⟩

/-- `Raw` 목표 -/
syntax "wpe_raw" : tactic
macro_rules
  | `(tactic| wpe_raw) => `(tactic| first
      | with_reducible assumption
      | (with_reducible apply Raw.sg; (focus wpe_raw); all_goals first | rfl | exact ⟨_, rfl⟩))
macro_rules
  | `(tactic| wpe_hook) => `(tactic| wpe_raw)

@[wpe_unfold] def amortPre (H : HL) (fs : List funcinst) (m : moduleinst) (ret rv len e cap p sp : Nat) (L : List (Nat × Nat))
    (S : store) (args : List val) : Prop :=
  args = [i32c ret, i32c rv, i32c len, i32c e] ∧ Raw H fs m S rv e cap p L (some (i32c sp)) ∧ len + 1 < 2 ^ 32 ∧ 0 < e ∧ e < 2 ^ 32 ∧
    16 ≤ sp ∧ sp ≤ ret ∧ ret + 8 ≤ H.ta ∧ sp ≤ rv ∧ (ret + 8 ≤ rv ∨ rv + 8 ≤ ret) ∧ Reg H L rv 8

/-- 키우기가 끝난 상태: 용량 `n`, 새 블록에 옛 내용 -/
@[wpe_unfold] def Grown (H : HL) (fs : List funcinst) (m : moduleinst) (rv e cap p n sp : Nat) (L : List (Nat × Nat))
    (S S' : store) : Prop :=
  World H fs m S' ((sld32 S' m x0 (rv + 4), cls (n * e)) :: L) (some (i32c sp)) ∧ sld32 S' m x0 rv = n ∧ n * e ≤ 268435456 ∧
    H.lo ≤ sld32 S' m x0 (rv + 4) ∧ n * e ≤ 2 ^ cls (n * e) ∧ sld32 S' m x0 (rv + 4) + 2 ^ cls (n * e) ≤ mlen S' m ∧
    Copied m S S' (sld32 S' m x0 (rv + 4)) p (cap * e)

@[wpe_unfold] def amortPost (H : HL) (fs : List funcinst) (m : moduleinst) (ret rv len e cap p sp : Nat) (L : List (Nat × Nat))
    (S : store) (_ : List val) (S' : store) (vs : List val) : Prop :=
  vs = [] ∧ S'.FUNCS = fs ∧ sgval S' m x0 = some (i32c sp) ∧ MemOk S' m x0 ∧
  mlen S m ≤ mlen S' m ∧ H.lo ≤ mlen S' m ∧ mlen S' m ≤ capB ∧
  Eff m S S' (fun a => Kept H L a ∧ (a < sp - 16 ∨ sp ≤ a) ∧ (a < ret ∨ ret + 8 ≤ a) ∧ (a < rv ∨ rv + 8 ≤ a)) ∧
  (sld32 S' m x0 ret = 4294967295 → Grown H fs m rv e cap p (amort cap len) sp L S S')

set_option maxHeartbeats 0 in
theorem amort_ok {T : Prop} {d : Nat} (hd : 1 ≤ d ∨ T) {a af : addr} {fi fif : funcinst} {x : idx} {t1 t2 : List valtype}
    {fs : List funcinst} {m : moduleinst} {ff : Nat} (hfa : fs[a]? = some fi) (hmod : fi.MODULE = m)
    (hF : FnFacts fi x [.I32, .I32] (growAmortizedCode ff) t1 t2 [some (i32c 0), some (i32c 0)])
    (h1 : t1.length = 4) (h2 : t2.length = 0)
    (hf : m.FUNCS[ff]? = some af) (hfaf : fs[af]? = some fif) (hkf : ff < 2 ^ 32)
    (hC : ∀ ret cap p n e L g, Contract (Ft T (d - 1)) af 5 0 (finishPre H fs m ret cap p n e L g) (finishPost H fs m ret cap p n e L g))
    (ret rv len e cap p sp : Nat) (L : List (Nat × Nat)) :
    Contract (Ft T d) a 4 0 (amortPre H fs m ret rv len e cap p sp L) (amortPost H fs m ret rv len e cap p sp L) := by
  subst hmod
  refine contract_of_body' hF h1 h2 hd (fun S args h => get_funcs h.2.1.world hfa) ?_
  rintro S args ⟨rfl, ⟨hw, hcap, hptr⟩, hlen, he0, he, hsp, hret, hret', hrv, hdis, hreg⟩ hz
  have := H.h1; have := H.h2; have := hw.lo; have := hw.cap
  have hm := hw.mem
  have hg := hw.glob
  have hrb : rv + 8 ≤ mlen S fi.MODULE := by
    refine Reg.bound (L := own cap e p L) ?_ hw
    unfold own; split
    · exact hreg
    · exact hreg.cons
  have hpl : p < 2 ^ 32 := hptr ▸ sld32_lt _ _ hz
  have hcl : cap * 2 < 2 ^ 32 := by
    by_cases h0 : cap = 0
    · omega
    · rw [own, if_neg h0] at hw
      have hb := hw.ai.nonzero (List.mem_cons_self ..)
      have hc := le_cls (cap * e)
      have hub := two_ub hb.2.2.2.2
      have : cap * 1 ≤ cap * e := Nat.mul_le_mul_left cap he0
      omega
  have hgr : cap * e ≤ max (max (cap * 2) (len + 1)) 4 * e := Nat.mul_le_mul_right e (by omega)
  unfold callFrame growAmortizedCode i32c amortPost Grown amort at *
  wpe
  all_goals wpe_cases
  all_goals wpe_fin

/-! ## 패닉: 돌아오지 않는 함수 -/

/-- 돌아오지 않는다: 사후조건이 거짓이다. 사전조건은 함수 표뿐이다. -/
@[wpe_unfold] def panicPre (fs : List funcinst) (k : Nat) (S : store) (args : List val) : Prop := S.FUNCS = fs ∧ args.length = k
@[wpe_unfold] def panic2Pre (fs : List funcinst) (p q : Nat) (S : store) (args : List val) : Prop :=
  args = [i32c p, i32c q] ∧ p < 2 ^ 32 ∧ q < 2 ^ 32 ∧ S.FUNCS = fs
@[wpe_unfold] def panicPost (_ : store) (_ : List val) (_ : store) (_ : List val) : Prop := False

/-! ## `grow_one` -/

@[wpe_unfold] def growPre (H : HL) (fs : List funcinst) (m : moduleinst) (args0 : List val) (rv e cap p sp : Nat)
    (L : List (Nat × Nat)) (S : store) (args : List val) : Prop :=
  args = args0 ∧ Raw H fs m S rv e cap p L (some (i32c sp)) ∧ 32 ≤ sp ∧ sp ≤ H.ta ∧ sp ≤ rv ∧ rv < 2 ^ 32 ∧ cap + 1 < 2 ^ 32 ∧ Reg H L rv 8

@[wpe_unfold] def growPost (H : HL) (fs : List funcinst) (m : moduleinst) (rv e cap p sp : Nat)
    (L : List (Nat × Nat)) (S : store) (_ : List val) (S' : store) (vs : List val) : Prop :=
  vs = [] ∧ mlen S m ≤ mlen S' m ∧ H.lo ≤ mlen S' m ∧ mlen S' m ≤ capB ∧
  Eff m S S' (fun a => Kept H L a ∧ (a < sp - 32 ∨ sp ≤ a) ∧ (a < rv ∨ rv + 8 ≤ a)) ∧
  Grown H fs m rv e cap p (amort cap cap) sp L S S'

set_option maxHeartbeats 0 in
theorem growOne_ok {T : Prop} {d : Nat} (hT : T) {a ag ah : addr} {fi fig fih : funcinst} {x : idx} {t1 t2 : List valtype}
    {fs : List funcinst} {m : moduleinst} {e fg fh : Nat} (hfa : fs[a]? = some fi) (hmod : fi.MODULE = m)
    (he0 : 0 < e) (he : e < 2 ^ 32)
    (hF : FnFacts fi x [.I32] (growOneCode e fg fh) t1 t2 [some (i32c 0)])
    (h1 : t1.length = 1) (h2 : t2.length = 0)
    (hf : m.FUNCS[fg]? = some ag) (hfag : fs[ag]? = some fig) (hkg : fg < 2 ^ 32)
    (hh : m.FUNCS[fh]? = some ah) (hfah : fs[ah]? = some fih) (hkh : fh < 2 ^ 32)
    (hC : ∀ ret rv len e cap p sp L, Contract (Ft T (d - 1)) ag 4 0 (amortPre H fs m ret rv len e cap p sp L) (amortPost H fs m ret rv len e cap p sp L))
    (hP : ∀ p q, Contract (Ft T (d - 1)) ah 2 0 (panic2Pre fs p q) panicPost)
    (rv cap p sp : Nat) (L : List (Nat × Nat)) :
    Contract (Ft T d) a 1 0 (growPre H fs m [i32c rv] rv e cap p sp L) (growPost H fs m rv e cap p sp L) := by
  subst hmod
  refine contract_of_body' hF h1 h2 (.inr hT) (fun S args h => get_funcs h.2.1.world hfa) ?_
  rintro S args ⟨rfl, hraw, hsp, hsp', hrv, hrv', hcl, hreg⟩ hz
  obtain ⟨hw, hcap, hptr⟩ := id hraw
  have := H.h1; have := H.h2; have := hw.lo; have := hw.cap
  have hm := hw.mem
  have hg := hw.glob
  have hrb : rv + 8 ≤ mlen S fi.MODULE := by
    refine Reg.bound (L := own cap e p L) ?_ hw
    unfold own; split
    · exact hreg
    · exact hreg.cons
  unfold callFrame growOneCode i32c growPost Grown at *
  wpe
  all_goals wpe_cases
  all_goals wpe_fin

set_option maxHeartbeats 0 in
/-- 정적 `Vec`용 -/
theorem growOneSt_ok {T : Prop} {d : Nat} (hT : T) {a ag ah : addr} {fi fig fih : funcinst} {x : idx} {t1 t2 : List valtype}
    {fs : List funcinst} {m : moduleinst} {rv fg fh : Nat} (hfa : fs[a]? = some fi) (hmod : fi.MODULE = m)
    (hrw : rv < 2 ^ 32)
    (hF : FnFacts fi x [.I32, .I32] (growOneStCode rv fg fh) t1 t2 [some (i32c 0), some (i32c 0)])
    (h1 : t1.length = 0) (h2 : t2.length = 0)
    (hf : m.FUNCS[fg]? = some ag) (hfag : fs[ag]? = some fig) (hkg : fg < 2 ^ 32)
    (hh : m.FUNCS[fh]? = some ah) (hfah : fs[ah]? = some fih) (hkh : fh < 2 ^ 32)
    (hC : ∀ ret rv len e cap p sp L, Contract (Ft T (d - 1)) ag 4 0 (amortPre H fs m ret rv len e cap p sp L) (amortPost H fs m ret rv len e cap p sp L))
    (hP : ∀ p q, Contract (Ft T (d - 1)) ah 2 0 (panic2Pre fs p q) panicPost)
    (cap p sp : Nat) (L : List (Nat × Nat)) :
    Contract (Ft T d) a 0 0 (growPre H fs m [] rv 8 cap p sp L) (growPost H fs m rv 8 cap p sp L) := by
  subst hmod
  refine contract_of_body' hF h1 h2 (.inr hT) (fun S args h => get_funcs h.2.1.world hfa) ?_
  rintro S args ⟨rfl, hraw, hsp, hsp', hrv, hrv', hcl, hreg⟩ hz
  obtain ⟨hw, hcap, hptr⟩ := id hraw
  have := H.h1; have := H.h2; have := hw.lo; have := hw.cap
  have hm := hw.mem
  have hg := hw.glob
  have hrb : rv + 8 ≤ mlen S fi.MODULE := by
    refine Reg.bound (L := own cap 8 p L) ?_ hw
    unfold own; split
    · exact hreg
    · exact hreg.cons
  unfold callFrame growOneStCode i32c growPost Grown at *
  wpe
  all_goals wpe_cases
  all_goals wpe_fin

/-! ## 패닉 함수들 -/

theorem unreachable_ok {T : Prop} {d : Nat} (hT : T) {a : addr} {fi : funcinst} {x : idx} {t1 t2 : List valtype}
    {fs : List funcinst} (hfa : fs[a]? = some fi) (hF : FnFacts fi x [] [.UNREACHABLE] t1 t2 [])
    (h1 : t1.length = 0) (h2 : t2.length = 0) : Contract (Ft T d) a 0 0 (panicPre fs 0) panicPost := by
  refine contract_of_body' hF h1 h2 (.inr hT) (fun S args h => get_funcs' h.1 hfa) ?_
  rintro S args ⟨hs, hl⟩ hz
  obtain rfl := List.length_eq_zero_iff.mp hl
  unfold callFrame at *
  wpe

/-- 다른 패닉 함수를 부르기만 하는 패닉 함수 -/
theorem panicCall0_ok {T : Prop} {d : Nat} (hT : T) {a ap : addr} {fi fip : funcinst} {x : idx} {t1 t2 : List valtype}
    {fs : List funcinst} {m : moduleinst} {k : Nat} (hfa : fs[a]? = some fi) (hmod : fi.MODULE = m)
    (hF : FnFacts fi x [] [.CALL (.«%» k), .UNREACHABLE] t1 t2 []) (h1 : t1.length = 0) (h2 : t2.length = 0)
    (hp : m.FUNCS[k]? = some ap) (hfp : fs[ap]? = some fip) (hk : k < 2 ^ 32)
    (hP : Contract (Ft T (d - 1)) ap 0 0 (panicPre fs 0) panicPost) : Contract (Ft T d) a 0 0 (panicPre fs 0) panicPost := by
  subst hmod
  refine contract_of_body' hF h1 h2 (.inr hT) (fun S args h => get_funcs' h.1 hfa) ?_
  rintro S args ⟨hs, hl⟩ hz
  obtain rfl := List.length_eq_zero_iff.mp hl
  unfold callFrame at *
  wpe

theorem panicCall2_ok {T : Prop} {d : Nat} (hT : T) {a ap : addr} {fi fip : funcinst} {x : idx} {t1 t2 : List valtype}
    {fs : List funcinst} {m : moduleinst} {k : Nat} (hfa : fs[a]? = some fi) (hmod : fi.MODULE = m)
    (hF : FnFacts fi x [] [.CALL (.«%» k), .UNREACHABLE] t1 t2 []) (h1 : t1.length = 2) (h2 : t2.length = 0)
    (hp : m.FUNCS[k]? = some ap) (hfp : fs[ap]? = some fip) (hk : k < 2 ^ 32)
    (hP : Contract (Ft T (d - 1)) ap 0 0 (panicPre fs 0) panicPost) (p q : Nat) :
    Contract (Ft T d) a 2 0 (panic2Pre fs p q) panicPost := by
  subst hmod
  refine contract_of_body' hF h1 h2 (.inr hT) (fun S args h => get_funcs' h.2.2.2 hfa) ?_
  rintro S args ⟨rfl, hp, hq, hs⟩ hz
  unfold callFrame i32c at *
  wpe

def handleErrorCode (fn fc : Nat) : List instr :=
  [(.BLOCK (.«_RESULT» none) [(.«LOCAL.GET» (.«%» 0)), (.TESTOP .I32 (testop_.inst0.EQZ : testop_.inst0 .I32)), 
    (.BR_IF (.«%» 0)), (.CALL (.«%» fn)), (.UNREACHABLE)]), (.CALL (.«%» fc)), (.UNREACHABLE)]

theorem handleError_ok {T : Prop} {d : Nat} (hT : T) {a ap ac : addr} {fi fip fic : funcinst} {x : idx} {t1 t2 : List valtype}
    {fs : List funcinst} {m : moduleinst} {k kc : Nat} (hfa : fs[a]? = some fi) (hmod : fi.MODULE = m)
    (hF : FnFacts fi x [] (handleErrorCode k kc) t1 t2 []) (h1 : t1.length = 2) (h2 : t2.length = 0)
    (hp : m.FUNCS[k]? = some ap) (hfp : fs[ap]? = some fip) (hk : k < 2 ^ 32)
    (hc : m.FUNCS[kc]? = some ac) (hfc : fs[ac]? = some fic) (hkc : kc < 2 ^ 32)
    (hP : Contract (Ft T (d - 1)) ap 0 0 (panicPre fs 0) panicPost)
    (hC : Contract (Ft T (d - 1)) ac 0 0 (panicPre fs 0) panicPost) (p q : Nat) :
    Contract (Ft T d) a 2 0 (panic2Pre fs p q) panicPost := by
  subst hmod
  refine contract_of_body' hF h1 h2 (.inr hT) (fun S args h => get_funcs' h.2.2.2 hfa) ?_
  rintro S args ⟨rfl, hp, hq, hs⟩ hz
  unfold callFrame handleErrorCode i32c at *
  wpe
end
end Jeongbon.Lib
