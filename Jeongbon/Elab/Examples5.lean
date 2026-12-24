import Jeongbon.Elab.VC

/-! # 단계 3 예제: 트레이트 객체 호출과 스택 프레임 (`examples/loops`)

`areas(a, b) = Sq(a).area() + Rect(a, b).area()`를 `&dyn Shape`로 부른다 (rustc -O).
- `Sq::area`, `Rect::area`: 메모리에서 필드를 읽는다.
- `area_of(s: &dyn Shape) = s.area()`: vtable의 함수 색인으로 `call_indirect`.
- `areas`: `__stack_pointer`를 16 내려 두 객체를 스택에 쓰고, `area_of`를 두 번 부른 뒤 되돌린다.
-/
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab Jeongbon.Rules

namespace Jeongbon.Elab.Ex5

def lg (k : Nat) : instr := .«LOCAL.GET» (uN.«%» k)
def ls (k : Nat) : instr := .«LOCAL.SET» (uN.«%» k)
def lt (k : Nat) : instr := .«LOCAL.TEE» (uN.«%» k)
def ci (a : Nat) : instr := .CONST .I32 (uN.«%» a)
def i32v (a : Nat) : val := .CONST .I32 (uN.«%» a)
def ma (o : Nat) : memarg := ⟨uN.«%» 2, uN.«%» o⟩
def ld (o : Nat) : instr := .LOAD .I32 none (uN.«%» 0) (ma o)
def st (o : Nat) : instr := .STORE .I32 none (uN.«%» 0) (ma o)
def add : instr := .BINOP .I32 binop_.inst0.ADD
def sub : instr := .BINOP .I32 binop_.inst0.SUB
def mul : instr := .BINOP .I32 binop_.inst0.MUL

/-- `Sq::area` (모듈 함수 2번) -/
def sqAreaBody : List instr := [lg 0, ld 0, lt 0, lg 0, mul]
/-- `Rect::area` (모듈 함수 3번) -/
def rectAreaBody : List instr := [lg 0, ld 4, lg 0, ld 0, mul]
/-- `area_of(data, vtable_index)` (모듈 함수 1번): 형 0으로 테이블 0을 간접 호출 -/
def areaOfBody : List instr := [lg 0, lg 1, .CALL_INDIRECT (uN.«%» 0) (._IDX (uN.«%» 0))]
def gg : instr := .«GLOBAL.GET» (uN.«%» 0)
def gs : instr := .«GLOBAL.SET» (uN.«%» 0)
/-- `areas(a, b)` (모듈 함수 4번): 스택에 `Sq(a)`(sp-12)와 `Rect(a, b)`(sp-8)를 만들고
`area_of(sp-12, 1) `, `area_of(sp-8, 2)`를 부른다. 전역 0이 `__stack_pointer`. -/
def areasBody : List instr :=
  [gg, ci 16, sub, lt 2, gs,
   lg 2, lg 0, st 4, lg 2, lg 1, st 12, lg 2, lg 0, st 8,
   lg 2, ci 4, add, ci 1, .CALL (uN.«%» 1), ls 0,
   lg 2, ci 8, add, ci 2, .CALL (uN.«%» 1), ls 1,
   lg 2, ci 16, add, gs,
   lg 1, lg 0, add]
/-- 간접 호출의 형 변환 목표 -/
def vty : reftype := .REF (some .NULL) (typeuse._IDX (uN.«%» 0)).to_heaptype

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]

def sqPre (a : addr) (fi : funcinst) (m : moduleinst) (p : Nat) (S : store) (args : List val) : Prop :=
  args = [i32v p] ∧ S.FUNCS[a]? = some fi ∧ p < 2^32 ∧ p + 4 ≤ (smbytes S m (uN.«%» 0)).length
def sqPost (m : moduleinst) (p : Nat) (S : store) (_ : List val) (S' : store) (vs : List val) : Prop :=
  S' = S ∧ vs = [i32v (sld32 S m (uN.«%» 0) p * sld32 S m (uN.«%» 0) p % 2^32)]

def rectPre (a : addr) (fi : funcinst) (m : moduleinst) (p : Nat) (S : store) (args : List val) : Prop :=
  args = [i32v p] ∧ S.FUNCS[a]? = some fi ∧ p < 2^32 ∧ p + 8 ≤ (smbytes S m (uN.«%» 0)).length
def rectPost (m : moduleinst) (p : Nat) (S : store) (_ : List val) (S' : store) (vs : List val) : Prop :=
  S' = S ∧ vs = [i32v (sld32 S m (uN.«%» 0) (p + 4) * sld32 S m (uN.«%» 0) p % 2^32)]

theorem sq_area_contract {R : Foot} (hT : R.trap) (hA : ∀ y, R.acc y) {a : addr} {fi : funcinst} {x : idx}
    {t1 t2 : List valtype} (hF : FnFacts fi x [] sqAreaBody t1 t2 []) (h1 : t1.length = 1)
    (h2 : t2.length = 1) (p : Nat) :
    Contract R a 1 1 (sqPre a fi fi.MODULE p) (sqPost fi.MODULE p) := by
  refine contract_of_body hF h1 h2 (.inr hT) (fun S args h => h.2.1) ?_
  rintro S args - ⟨rfl, -, hp, hlen⟩ hS -
  have hz : state.wf (.«%;%» S (callFrame fi [i32v p] [])) := .«%;%» hS (callFrame_wf hF.hfiw
    (by intro w hw; simp [i32v] at hw; subst hw; exact val.wf.CONST (Jeongbon.Rules.u32wf p hp))
    (by simp))
  unfold callFrame sqAreaBody lg ld lt mul ma sqPost i32v at *
  wpe

theorem rect_area_contract {R : Foot} (hT : R.trap) (hA : ∀ y, R.acc y) {a : addr} {fi : funcinst} {x : idx}
    {t1 t2 : List valtype} (hF : FnFacts fi x [] rectAreaBody t1 t2 []) (h1 : t1.length = 1)
    (h2 : t2.length = 1) (p : Nat) :
    Contract R a 1 1 (rectPre a fi fi.MODULE p) (rectPost fi.MODULE p) := by
  refine contract_of_body hF h1 h2 (.inr hT) (fun S args h => h.2.1) ?_
  rintro S args - ⟨rfl, -, hp, hlen⟩ hS -
  have hz : state.wf (.«%;%» S (callFrame fi [i32v p] [])) := .«%;%» hS (callFrame_wf hF.hfiw
    (by intro w hw; simp [i32v] at hw; subst hw; exact val.wf.CONST (Jeongbon.Rules.u32wf p hp))
    (by simp))
  unfold callFrame rectAreaBody lg ld mul ma rectPost i32v at *
  wpe

/-- 동적 호출 계약: vtable 색인 `i`의 테이블 칸이 `tgt i`이고 형 변환이 되며, 그 함수의 사전조건 `P i p`가 서면,
결과는 그 함수의 사후조건 `Q i p`. (`tgt`, `P`, `Q`가 트레이트의 구현 표) -/
def aoPre (a : addr) (fi : funcinst) (m : moduleinst) (tgt : Nat → addr)
    (P : Nat → Nat → store → List val → Prop) (i p : Nat) (S : store) (args : List val) : Prop :=
  args = [i32v p, i32v i] ∧ S.FUNCS[a]? = some fi ∧ p < 2^32 ∧ i < 2^32 ∧
  (∃ t, stable S m (uN.«%» 0) = some t ∧ t.REFS[i]? = some (.«REF.FUNC_ADDR» (tgt i))) ∧
  CastOk S m (.«REF.FUNC_ADDR» (tgt i)) vty ∧ P i p S [i32v p]
def aoPost (Q : Nat → Nat → store → List val → store → List val → Prop) (i p : Nat)
    (S : store) (_ : List val) (S' : store) (vs : List val) : Prop :=
  Q i p S [i32v p] S' vs

theorem area_of_contract {R : Foot} (hT : R.trap) (hA : ∀ y, R.acc y) {a : addr} {fi : funcinst} {x : idx}
    {t1 t2 : List valtype} (hF : FnFacts fi x [] areaOfBody t1 t2 []) (h1 : t1.length = 2)
    (h2 : t2.length = 1) {tgt : Nat → addr} {P : Nat → Nat → store → List val → Prop}
    {Q : Nat → Nat → store → List val → store → List val → Prop}
    (hC : ∀ i p, Contract R.down (tgt i) 1 1 (P i p) (Q i p)) (i p : Nat) :
    Contract R a 2 1 (aoPre a fi fi.MODULE tgt P i p) (aoPost Q i p) := by
  refine contract_of_body hF h1 h2 (.inr hT) (fun S args h => h.2.1) ?_
  rintro S args - ⟨rfl, -, hp, hi, ⟨t, ht, hr⟩, hok, hP⟩ hS -
  have hz : state.wf (.«%;%» S (callFrame fi [i32v p, i32v i] [])) := .«%;%» hS (callFrame_wf hF.hfiw
    (by intro w hw; simp [i32v] at hw
        rcases hw with rfl | rfl
        · exact val.wf.CONST (Jeongbon.Rules.u32wf p hp)
        · exact val.wf.CONST (Jeongbon.Rules.u32wf i hi))
    (by simp))
  unfold callFrame areaOfBody lg aoPost i32v vty at *
  wpe

/-- `Shape`의 구현 표: vtable 색인 1 = `Sq::area`, 2 = `Rect::area` -/
@[wpe_unfold] def shTgt (aSq aRect : addr) : Nat → addr
  | 1 => aSq
  | 2 => aRect
  | _ => aRect
@[wpe_unfold] def shP (aSq : addr) (fiSq : funcinst) (aRect : addr) (fiRect : funcinst) (m : moduleinst) :
    Nat → Nat → store → List val → Prop
  | 1 => sqPre aSq fiSq m
  | 2 => rectPre aRect fiRect m
  | _ => fun _ _ _ => False
@[wpe_unfold] def shQ (m : moduleinst) : Nat → Nat → store → List val → store → List val → Prop
  | 1 => sqPost m
  | 2 => rectPost m
  | _ => fun _ _ _ _ _ => False

attribute [wpe_unfold] aoPre aoPost sqPre sqPost rectPre rectPost i32v vty

set_option maxHeartbeats 4000000 in
theorem areas_body {aA aSq aRect : addr} {fiA fiSq fiRect : funcinst} (S : store) (m : moduleinst)
    (x y sp : Nat) (t : tableinst) (hx : x < 2^32) (hy : y < 2^32)
    (hsp : sgval S m (uN.«%» 0) = some (i32v sp)) (h16 : 16 ≤ sp) (hsp32 : sp < 2^32)
    (hmem : sp ≤ (smbytes S m (uN.«%» 0)).length)
    (hm : m.FUNCS[1]? = some aA) (hfi : S.FUNCS[aA]? = some fiA)
    (hfS : S.FUNCS[aSq]? = some fiSq) (hfR : S.FUNCS[aRect]? = some fiRect)
    (ht : stable S m (uN.«%» 0) = some t) (hr1 : t.REFS[1]? = some (.«REF.FUNC_ADDR» aSq))
    (hr2 : t.REFS[2]? = some (.«REF.FUNC_ADDR» aRect))
    (hok1 : CastOk S m (.«REF.FUNC_ADDR» aSq) vty) (hok2 : CastOk S m (.«REF.FUNC_ADDR» aRect) vty)
    (hAO : ∀ i p, Contract Foot.top aA 2 1
      (aoPre aA fiA m (shTgt aSq aRect) (shP aSq fiSq aRect fiRect m) i p) (aoPost (shQ m) i p))
    (hz : state.wf (.«%;%» S ⟨[some (i32v x), some (i32v y), some (i32v 0)], m⟩)) :
    WPK Foot.top
      (fun z l => l = [.CONST .I32 (uN.«%» ((y * x % 2^32 + x * x % 2^32) % 2^32))] ∧
        sgval («$sof» z) m (uN.«%» 0) = some (i32v sp))
      (.«%;%» S ⟨[some (i32v x), some (i32v y), some (i32v 0)], m⟩) areasBody := by
  unfold areasBody gg gs lg ls lt ci st add sub ma i32v vty at *
  wpe

/-- 사전조건이 거짓인 계약은 늘 선다 (구현 표의 빈 칸) -/
theorem contract_false {R : Foot} {a : addr} {k n : Nat}
    {Post : store → List val → store → List val → Prop} :
    Contract R a k n (fun _ _ => False) Post := by
  intro S args _ h; exact h.elim

/-- `Shape`의 vtable: 표의 각 칸이 자기 계약을 지킨다 -/
theorem shape_vtable {R : Foot} (hT : R.trap) (hA : ∀ y, R.acc y) {aSq aRect : addr} {fiSq fiRect : funcinst}
    {m : moduleinst} {xS xR : idx} {s1 s2 r1 r2 : List valtype}
    (hFS : FnFacts fiSq xS [] sqAreaBody s1 s2 []) (hs1 : s1.length = 1) (hs2 : s2.length = 1)
    (hFR : FnFacts fiRect xR [] rectAreaBody r1 r2 []) (hr1 : r1.length = 1) (hr2 : r2.length = 1)
    (hmS : fiSq.MODULE = m) (hmR : fiRect.MODULE = m) :
    ∀ i p, Contract R (shTgt aSq aRect i) 1 1 (shP aSq fiSq aRect fiRect m i p) (shQ m i p) := by
  intro i p
  rcases i with _ | _ | _ | i
  · exact contract_false
  · subst hmS; exact sq_area_contract hT hA hFS hs1 hs2 p
  · subst hmR; exact rect_area_contract hT hA hFR hr1 hr2 p
  · exact contract_false

def areasPre (a : addr) (fi : funcinst) (m : moduleinst) (aSq aRect : addr) (x y sp : Nat) (t : tableinst)
    (S : store) (args : List val) : Prop :=
  args = [i32v x, i32v y] ∧ S.FUNCS[a]? = some fi ∧ x < 2^32 ∧ y < 2^32 ∧
  sgval S m (uN.«%» 0) = some (i32v sp) ∧ 16 ≤ sp ∧ sp < 2^32 ∧ sp ≤ (smbytes S m (uN.«%» 0)).length ∧
  stable S m (uN.«%» 0) = some t ∧ t.REFS[1]? = some (.«REF.FUNC_ADDR» aSq) ∧
  t.REFS[2]? = some (.«REF.FUNC_ADDR» aRect) ∧
  CastOk S m (.«REF.FUNC_ADDR» aSq) vty ∧ CastOk S m (.«REF.FUNC_ADDR» aRect) vty
def areasPost (m : moduleinst) (x y sp : Nat) (_ : store) (_ : List val) (S' : store) (vs : List val) : Prop :=
  vs = [i32v ((y * x % 2^32 + x * x % 2^32) % 2^32)] ∧ sgval S' m (uN.«%» 0) = some (i32v sp)

set_option maxHeartbeats 4000000 in
/-- `areas`의 계약: 구현 함수들의 함수 사실만 주면, 스택 프레임과 동적 호출을 지나 결과와 스택 포인터 복원이 선다 -/
theorem areas_contract {aA aSq aRect aAr : addr} {fiA fiSq fiRect fiAr : funcinst} {m : moduleinst}
    {xA xS xR xAr : idx} {a1 a2 s1 s2 r1 r2 q1 q2 : List valtype}
    (hFA : FnFacts fiA xA [] areaOfBody a1 a2 []) (ha1 : a1.length = 2) (ha2 : a2.length = 1)
    (hFS : FnFacts fiSq xS [] sqAreaBody s1 s2 []) (hs1 : s1.length = 1) (hs2 : s2.length = 1)
    (hFR : FnFacts fiRect xR [] rectAreaBody r1 r2 []) (hr1 : r1.length = 1) (hr2 : r2.length = 1)
    (hF : FnFacts fiAr xAr [.I32] areasBody q1 q2 [some (i32v 0)]) (hq1 : q1.length = 2) (hq2 : q2.length = 1)
    (hmA : fiA.MODULE = m) (hmS : fiSq.MODULE = m) (hmR : fiRect.MODULE = m) (hm : fiAr.MODULE = m)
    (hm1 : m.FUNCS[1]? = some aA)
    (x y sp : Nat) (t : tableinst) :
    Contract Foot.top aAr 2 1 (fun S args => areasPre aAr fiAr m aSq aRect x y sp t S args ∧
        S.FUNCS[aA]? = some fiA ∧ S.FUNCS[aSq]? = some fiSq ∧ S.FUNCS[aRect]? = some fiRect)
      (areasPost m x y sp) := by
  have hAO : ∀ i p, Contract Foot.top aA 2 1
      (aoPre aA fiA m (shTgt aSq aRect) (shP aSq fiSq aRect fiRect m) i p) (aoPost (shQ m) i p) := by
    intro i p; subst hmA; exact area_of_contract trivial (fun _ => trivial) hFA ha1 ha2 (shape_vtable trivial (fun _ => trivial) hFS hs1 hs2 hFR hr1 hr2 hmS hmR) i p
  refine contract_of_body hF hq1 hq2 (.inr trivial) (fun S args h => h.1.2.1) ?_
  rintro S args - ⟨⟨rfl, -, hx, hy, hsp, h16, hsp32, hmem, ht, hr1', hr2', hok1, hok2⟩, hfi, hfS, hfR⟩ hS -
  have hz : state.wf (.«%;%» S (callFrame fiAr [i32v x, i32v y] [some (i32v 0)])) := .«%;%» hS (callFrame_wf hF.hfiw
    (by intro w hw; simp [i32v] at hw
        rcases hw with rfl | rfl
        · exact val.wf.CONST (Jeongbon.Rules.u32wf x hx)
        · exact val.wf.CONST (Jeongbon.Rules.u32wf y hy))
    (by simpa [i32v] using hF.hdsw))
  subst hm
  unfold callFrame areasBody gg gs lg ls lt ci st add sub ma areasPost i32v vty at *
  wpe

end

#print axioms areas_contract
#print axioms areas_body
#print axioms area_of_contract
#print axioms sq_area_contract
#print axioms rect_area_contract

end Jeongbon.Elab.Ex5
