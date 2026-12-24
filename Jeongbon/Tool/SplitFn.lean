import Jeongbon.Tool.SplitThm

/-! # 함수 안 분할: 명령 열을 조각으로 나눠 검사하는 정리들

큰 함수 하나를 선언 하나로 검사하면 커널 메모리가 함수 크기에 비례한다. 그래서 명령 열을 조각으로 나누고
조각마다 따로 선언한 정리를 아래 보조정리로 엮는다(`Jeongbon/Tool/Split.lean`이 나누는 자리를 고르고 선언을 만든다).

- 잎: 명령 열 하나를 `run`으로 끝까지 검사한다(`leafChk`).
- 이어 붙이기: `P ++ L`(`seq_ok`). 사이의 문맥 변화(지역 변수 초기화)는 `glueChk`가 확인한다.
- 큰 블록 명령 하나: 몸통은 따로 증명된 조각 나무에서 받고(`blockI` 등), 스택의 나머지는 틀로 붙인다(`bigI`).
- 함수 몸통: 위의 결과에서 `Expr_ok`(`expr_of`).

모든 조각 정리는 `IOK'` 꼴이다: 명령의 적격은 조건 없이, 도출은 문맥의 적격 아래.
-/

namespace Jeongbon.Tool
open Jeongbon.Wasm Jeongbon.Decode Jeongbon.Valid

/-- 조각 정리의 꼴 -/
def IOK' (C : context) (is : List instr) (t : instrtype) : Prop :=
  (∀ v ∈ is, instr.wf v) ∧ (context.wf C → Instrs_ok C is t)

/-! ## 잎 -/

def leafChk (C : context) (P : List instr) (a : List valtype) (x : List idx) (b g : List valtype) : Bool :=
  P.all wfB_instr && rokB C a &&
  match run fuelR C P a.reverse a.length g with
  | some ⟨(k, xs, out), _⟩ => k == 0 && decide (xs = x) && decide (out = b)
  | none => false

theorem leafChk_sound {C : context} {P : List instr} {a : List valtype} {x : List idx} {b g : List valtype}
    (h : leafChk C P a x b g = true) : IOK' C P (IT a x b) := by
  unfold leafChk at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hw, hr⟩, h⟩ := h
  have hwe : ∀ v ∈ P, instr.wf v := allL (fun v hv => wfB_instr_sound hv) hw
  refine ⟨hwe, fun hC => ?_⟩
  split at h
  · rename_i k xs out hrun e
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨hk, hx⟩, hb⟩ := h
    subst hk hx hb
    have := hrun hC (by simp) (by rw [List.reverse_reverse]; exact rokB_sound hC hr) hwe
    simpa [bots] using this
  · cases h

/-! ## 이어 붙이기 -/

def glueChk (C : context) (x1 : List idx) (C' : context) : Bool :=
  match lk C x1 with
  | some ps => vB (ps.map Prod.snd) && decide (withL C x1 ((ps.map Prod.snd).map (fun t => .«%%» .SET t)) = some C')
  | none => false

theorem seq_ok {C C' : context} {P L : List instr} {a b c : List valtype} {x1 x2 : List idx}
    (h1 : IOK' C P (IT a x1 b)) (h2 : IOK' C' L (IT b x2 c)) (hg : glueChk C x1 C' = true) :
    IOK' C (P ++ L) (IT a (x1 ++ x2) c) := by
  unfold glueChk at hg
  split at hg
  · rename_i ps hl
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
    obtain ⟨hv, hw⟩ := hg
    refine ⟨fun v hv => (List.mem_append.mp hv).elim (h1.1 v) (h2.1 v), fun hC => ?_⟩
    have d1 := h1.2 hC
    have hC' : context.wf C' := withL_wf hw hC (by
      intro l hl'
      simp only [List.map_map, List.mem_map, Function.comp] at hl'
      obtain ⟨p, hp, rfl⟩ := hl'
      exact localtype.wf.«%%» ((vB_sound hv).1 _ (List.mem_map_of_mem hp)))
    have d2 := h2.2 hC'
    obtain ⟨va, vx1, vb⟩ := instrs_inv' d1
    obtain ⟨_, vx2, vc⟩ := instrs_inv' d2
    exact der_seq hC h1.1 h2.1 va vb vc vx1 vx2 (vB_sound hv) hl hw d1 d2
  · cases hg

/-! ## 큰 명령 하나에 스택의 나머지를 붙이기 -/

def pieceChk (C : context) (t s I : List valtype) (x : List idx) (O : List valtype) : Bool :=
  vB t && vB s && vB I && vB O && xB x && vB (t ++ s) && vB (t ++ O) && rokB C t &&
  subRT C (okT C) (fuelC C) s I && subRT C (okT C) (fuelC C) O O && (sol_Instrtype_ok C (IT s x O)).isSome

theorem bigI {C : context} {i : instr} {t s I O : List valtype} {x : List idx}
    (hi : instr.wf i ∧ (context.wf C → Instr_ok C i (IT I x O))) (hc : pieceChk C t s I x O = true) :
    IOK' C [i] (IT (t ++ s) x (t ++ O)) := by
  unfold pieceChk at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩ := hc
  have hws : ∀ v ∈ [i], instr.wf v := by simpa using hi.1
  refine ⟨hws, fun hC => ?_⟩
  have d1 := der_one hC hi.1 (vB_sound h3) (xB_sound h5) (vB_sound h4) (hi.2 hC)
  have d2 := der_sub hC hws (vB_sound h3) (vB_sound h2) (vB_sound h4) (vB_sound h4) (xB_sound h5) (xB_sound h5)
    (fun w hw => hw) h9 h10 h11 d1
  exact der_frame hC hws (vB_sound h1) (vB_sound h2) (xB_sound h5) (vB_sound h4) (vB_sound h6) (vB_sound h7)
    (rokB_sound hC h8) d2

/-! ## 블록의 몸통 -/

/-- 몸통의 결과(출력 `out`, 초기화 `xs`)를 블록 타입 `a → b`로 맞춘다(`bodyS`와 같은 검사). -/
def bodyChk (C : context) (a out b : List valtype) (xs : List idx) : Bool :=
  vB a && vB out && vB b && xB xs && subRT C (okT C) (fuelC C) a a && subRT C (okT C) (fuelC C) out b &&
    (sol_Instrtype_ok C (IT a [] b)).isSome

theorem body_ok {C : context} {is : List instr} {a out b : List valtype} {xs : List idx}
    (h : IOK' C is (IT a xs out)) (hc : bodyChk C a out b xs = true) : IOK' C is (IT a [] b) := by
  refine ⟨h.1, fun hC => ?_⟩
  unfold bodyChk at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hc
  exact der_sub hC h.1 (vB_sound h1) (vB_sound h1) (vB_sound h2) (vB_sound h3) (xB_sound h4)
    (fun v hv => by simp at hv) (fun w hw => by simp at hw) h5 h6 h7 (h.2 hC)

def blkChk (C : context) (bt : blocktype) (t1 t2 : List valtype) : Bool :=
  match sol_Blocktype_ok C bt with
  | some ⟨it, _⟩ => decide (it = IT t1 [] t2)
  | none => false

theorem blkChk_sound {C : context} {bt : blocktype} {t1 t2 : List valtype} (h : blkChk C bt t1 t2 = true) :
    context.wf C → Blocktype_ok C bt (IT t1 [] t2) := by
  unfold blkChk at h
  split at h
  · rename_i it hit _
    simp only [decide_eq_true_eq] at h
    subst h
    exact hit
  · cases h

theorem blockI {C C' : context} {bt : blocktype} {is : List instr} {t1 t2 : List valtype}
    (hk : blkChk C bt t1 t2 = true)
    (hc : (vB t1 && vB t2 && xB [] && wfB_blocktype bt && wfB_context (lblC0 t2)) = true)
    (hl : lblE C t2 = some C') (hb : IOK' C' is (IT t1 [] t2)) :
    instr.wf (.BLOCK bt is) ∧ (context.wf C → Instr_ok C (.BLOCK bt is) (IT t1 [] t2)) := by
  have hw : instr.wf (.BLOCK bt is) := by
    simp only [Bool.and_eq_true] at hc
    exact instr.wf.BLOCK (wfB_blocktype_sound hc.1.2) hb.1
  exact ⟨hw, fun hC => W_block hc (blkChk_sound hk) hl (fun hC' _ => hb.2 hC') hC hw⟩

theorem loopI {C C' : context} {bt : blocktype} {is : List instr} {t1 t2 : List valtype}
    (hk : blkChk C bt t1 t2 = true)
    (hc : (vB t1 && vB t2 && xB [] && wfB_blocktype bt && wfB_context (lblC0 t1)) = true)
    (hl : lblE C t1 = some C') (hb : IOK' C' is (IT t1 [] t2)) :
    instr.wf (.LOOP bt is) ∧ (context.wf C → Instr_ok C (.LOOP bt is) (IT t1 [] t2)) := by
  have hw : instr.wf (.LOOP bt is) := by
    simp only [Bool.and_eq_true] at hc
    exact instr.wf.LOOP (wfB_blocktype_sound hc.1.2) hb.1
  exact ⟨hw, fun hC => W_loop hc (blkChk_sound hk) hl (fun hC' _ => hb.2 hC') hC hw⟩

theorem ifI {C C' : context} {bt : blocktype} {is1 is2 : List instr} {t1 t2 : List valtype}
    (hk : blkChk C bt t1 t2 = true)
    (hc : (vB t1 && vB t2 && xB [] && xB [] && wfB_blocktype bt && wfB_context (lblC0 t2) &&
                vB (t1 ++ [.I32])) = true)
    (hl : lblE C t2 = some C') (hb1 : IOK' C' is1 (IT t1 [] t2)) (hb2 : IOK' C' is2 (IT t1 [] t2)) :
    instr.wf (.«IF%%ELSE%» bt is1 is2) ∧
      (context.wf C → Instr_ok C (.«IF%%ELSE%» bt is1 is2) (IT (t1 ++ [.I32]) [] t2)) := by
  have hw : instr.wf (.«IF%%ELSE%» bt is1 is2) := by
    simp only [Bool.and_eq_true] at hc
    exact instr.wf.«IF%%ELSE%» (wfB_blocktype_sound hc.1.1.2) hb1.1 hb2.1
  exact ⟨hw, fun hC => W_if hc (blkChk_sound hk) hl (fun hC' _ => hb1.2 hC') (fun hC' _ => hb2.2 hC') hC hw⟩

/-! ## 함수 몸통 -/

def exprChk (C : context) (xs : List idx) (out t : List valtype) : Bool :=
  vB out && vB t && xB xs && subRT C (okT C) (fuelC C) out t && (sol_Instrtype_ok C (IT [] [] t)).isSome

theorem expr_of {C : context} {e : List instr} {xs : List idx} {out t : List valtype}
    (h : IOK' C e (IT [] xs out)) (hc : exprChk C xs out t = true) :
    expr.wf e ∧ (context.wf C → Expr_ok C e (.«%» t)) := by
  refine ⟨h.1, fun hC => ?_⟩
  unfold exprChk at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h5⟩, h6⟩ := hc
  have d := h.2 hC
  have d2 := der_sub (a := []) (a' := []) (x' := []) hC h.1 ⟨fun v hv => by simp at hv, by simp⟩
    ⟨fun v hv => by simp at hv, by simp⟩ (vB_sound h1) (vB_sound h2) (xB_sound h3) (fun v hv => by simp at hv)
    (fun w hw => by simp at hw) (by simp [subRT, allZ]) h5 h6 d
  obtain ⟨w2, l2⟩ := vB_sound h2
  refine Expr_ok.rule0 (by simp [okL l2]) hC h.1 w2 (by simp [okL l2, okL (l := ([] : List valtype)) (by decide)]) ?_
  intro v ev
  simp [okL l2, okL (l := ([] : List valtype)) (by decide)] at ev
  subst ev
  exact d2

end Jeongbon.Tool
