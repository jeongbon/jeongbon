import Jeongbon.Rules.LockRun
import Jeongbon.Lib.Mem

/-!
# 스레드 함수의 계약 (무신뢰, design.md 8.6)

원자 명령을 품은 함수는 순차 계약(`Contract`)으로 적을 수 없다: 그 안에서 다른 스레드와 만난다. 그래서 "부른 뒤에 이어질 증명 `k`를
주면 부르기 전부터의 증명을 준다"로 적는다(`ThrFn`). 껍질 `E`와 사후조건 `Φ`에 대해 모두 성립하므로 부르는 자리마다 다시 증명하지 않는다.
- `Ev`: 모든 스레드 함수가 기대는 환경 (저장소의 공유되지 않은 부분과 메모리의 크기)
- `Rdy`, `Has`: 락을 얻기 전과 쥔 동안의 자원. `lockC`, `unlockC`: 락 함수들의 표준 계약
-/

namespace Jeongbon.Logic.Conc
open Jeongbon.Wasm Jeongbon.Wasm.ScDrf Relaxed RA Obl Jeongbon.Assemble Jeongbon.Rules Jeongbon.Elab Jeongbon.Lib
set_option linter.unusedSectionVars false

theorem virt_fs {s s' : store} (h : Virt s s') : s'.FUNCS = s.FUNCS := by rw [h.pm]

/-- 이어질 증명: 갈래, 자원, 저장소, 결과 값들 -/
abbrev TCont (S : ConcSpec) (U : Type) [RA U] := Option Cls → TR S.A U → store → List val → Prop
/-- 스레드 함수의 계약: 인자, 갈래, 자원, 저장소에서 `k`로 이어질 수 있는가 -/
abbrev TCon (S : ConcSpec) (U : Type) [RA U] := List val → Option Cls → TR S.A U → store → TCont S U → Prop

/-- 함수 표 `Fs`의 주소 `a`에 있는 함수(인자 `k`개, 쌓는 깊이 `d`)가 계약 `P`를 지킨다. `gl`이면 전역 변수(섀도 스택 포인터 따위)를 고치는 함수다: 전역 변수가 인스턴스마다의 것일 때(`kp = False`)만 부를 수 있다. -/
def ThrFn (S : ConcSpec) {U : Type} [RA U] (I : Impl) (K : Nat → Meaning (GG S.A U)) (busy : Bz) (Fs : List funcinst) (a : addr) (k d : Nat) (P : TCon S U) (gl : Bool := false) : Prop :=
  ∃ fi x ts body t1 t2 ds, Fs[a]? = some fi ∧ FnFacts fi x ts body t1 t2 ds ∧ t1.length = k ∧ 1 ≤ d ∧
    ∀ (kp : Prop) (Φ : TR S.A U → state → List instr → Prop) (c : Option Cls) (r : TR S.A U) (S0 : store) (f0 : frame) (E : Cx) (args : List val),
      (gl = true → kp = False) → CxFits E d S.depth → frame.wf f0 → S0.FUNCS = Fs → state.wf (.«%;%» S0 (callFrame fi args ds)) → args.length = k →
      P args c r S0 (fun c' r' S' vs => TW S I K busy kp Φ c' r' (.«%;%» S' f0) (plug E (vs.map val.to_instr))) →
      TW S I K busy kp Φ c r (.«%;%» S0 f0) (plug E [.«FRAME_%{%}%» t2.length (callFrame fi args ds) [.«LABEL_%{%}%» t2.length [] body]])

section
variable {S : ConcSpec} {U : Type} [RA U] {I : Impl} {K : Nat → Meaning (GG S.A U)} {busy : Bz}
  {kp : Prop} {Φ : TR S.A U → state → List instr → Prop} {c : Option Cls} {r : TR S.A U} {f0 f : frame} {n : Nat} {b : List instr} {S0 S1 : store}
  {E : Cx} {dp : Nat}

/-- 맨 바깥에서 시작한다 -/
theorem tw_top {z : state} {l : List instr} (h : TW S I K busy kp Φ c r z (plug .nil l)) : TW S I K busy kp Φ c r z l := by rwa [plug_nil] at h

/-- **스레드 함수 부르기** -/
theorem tw_callT {Fs : List funcinst} {a : addr} {y : idx} {k dq : Nat} {P : TCon S U} {gl : Bool} (hT : ThrFn S I K busy Fs a k dq P gl)
    (E' : List Lay) (V R : List instr) (args : List val) (hE : CxFits E dp S.depth) (hz : state.wf (.«%;%» S0 f)) (hf0 : frame.wf f0)
    (hE' : CxFitsL (.fr n f [] [] :: E') dq dp) (hV : AllVal V) (wV : WfL V) (wR : WfL R) (dR : sdepth R ≤ dq)
    (hb : b = plugL E' (V ++ (args.map val.to_instr ++ [.CALL y]) ++ R)) (hfs : S0.FUNCS = Fs) (hy : idx.wf y)
    (hx : (inFrL f E').MODULE.FUNCS[uval y]? = some a) (hargs : ∀ v ∈ args, val.wf v) (hl : args.length = k)
    (h : P args c r S0 fun c' r' S' vs => TW S I K busy kp Φ c' r' (.«%;%» S' f0) (plug E [.«FRAME_%{%}%» n f (plugL E' (V ++ vs.map val.to_instr ++ R))]))
    (hg : gl = true → kp = False := by first | exact fun _ => rfl | assumption | (intro h; cases h)) :
    TW S I K busy kp Φ c r (.«%;%» S0 f0) (plug E [.«FRAME_%{%}%» n f b]) := by
  obtain ⟨fi, x, ts, body, t1, t2, ds, h1, hF, h2, h3, h4⟩ := hT
  have hS : store.wf S0 := by cases hz; assumption
  refine tw_call E' V R args dq hE hE' hV wV wR dR hb hF hS hf0 hy hx (by rw [hfs]; exact h1) hargs (hl.trans h2.symm) h3 fun hE2 hz2 => ?_
  refine h4 kp Φ c r S0 f0 _ args hg hE2 hf0 hfs hz2 hl ?_
  simp only [plug_push]
  exact h

/-- 바깥에서 들어온 호출 (`REF.FUNC_ADDR; CALL_REF`) -/
theorem tw_enterT {Fs : List funcinst} {a : addr} {k dq : Nat} {P : TCon S U} {yy : typeuse} {args : List val} {gl : Bool} (hT : ThrFn S I K busy Fs a k dq P gl)
    (hd : dq ≤ S.depth) (hS : store.wf S0) (hf0 : frame.wf f0) (hyy : typeuse.wf yy) (hfs : S0.FUNCS = Fs) (hargs : ∀ v ∈ args, val.wf v) (hl : args.length = k)
    (h : P args c r S0 fun c' r' S' vs => TW S I K busy kp Φ c' r' (.«%;%» S' f0) (vs.map val.to_instr))
    (hg : gl = true → kp = False := by first | exact fun _ => rfl | assumption | (intro h; cases h)) :
    TW S I K busy kp Φ c r (.«%;%» S0 f0) (args.map val.to_instr ++ [.«REF.FUNC_ADDR» a, .CALL_REF yy]) := by
  obtain ⟨fi, x, ts, body, t1, t2, ds, h1, hF, h2, h3, h4⟩ := hT
  have hE : CxFits .nil dq S.depth := .nil hd
  have := tw_enter_fn (args := args) (I := I) (K := K) (busy := busy) (kp := kp) (Φ := Φ) (c := c) (r := r) hE hF hS hf0 (by rw [hfs]; exact h1) hyy hargs (hl.trans h2.symm) h3 fun hz2 => by
    refine h4 kp Φ c r S0 f0 _ args hg hE hf0 hfs hz2 hl ?_
    simpa only [plug_nil] using h
  simpa only [plug_nil] using this

/-- 계약은 넓은 깊이로 옮겨진다 -/
theorem ThrFn.mk' {Fs : List funcinst} {a : addr} {k d : Nat} {P : TCon S U} {fi : funcinst} {x : idx} {ts : List valtype} {body : List instr} {t1 t2 : List valtype}
    {ds : List (Option val)} (h1 : Fs[a]? = some fi) (hF : FnFacts fi x ts body t1 t2 ds) (hk : t1.length = k) (hd : 1 ≤ d)
    (h : ∀ (kp : Prop) (Φ : TR S.A U → state → List instr → Prop) (c : Option Cls) (r : TR S.A U) (S0 : store) (f0 : frame) (E : Cx) (args : List val),
      CxFits E d S.depth → frame.wf f0 → S0.FUNCS = Fs → state.wf (.«%;%» S0 (callFrame fi args ds)) → args.length = k →
      P args c r S0 (fun c' r' S' vs => TW S I K busy kp Φ c' r' (.«%;%» S' f0) (plug E (vs.map val.to_instr))) →
      TW S I K busy kp Φ c r (.«%;%» S0 f0) (plug E [.«FRAME_%{%}%» t2.length (callFrame fi args ds) [.«LABEL_%{%}%» t2.length [] body]])) :
    ThrFn S I K busy Fs a k d P := ⟨fi, x, ts, body, t1, t2, ds, h1, hF, hk, hd, fun kp Φ c r S0 f0 E args _ => h kp Φ c r S0 f0 E args⟩

/-- 전역 변수를 고치는 함수 -/
theorem ThrFn.mkG {Fs : List funcinst} {a : addr} {k d : Nat} {P : TCon S U} {fi : funcinst} {x : idx} {ts : List valtype} {body : List instr} {t1 t2 : List valtype}
    {ds : List (Option val)} (h1 : Fs[a]? = some fi) (hF : FnFacts fi x ts body t1 t2 ds) (hk : t1.length = k) (hd : 1 ≤ d)
    (h : ∀ (Φ : TR S.A U → state → List instr → Prop) (c : Option Cls) (r : TR S.A U) (S0 : store) (f0 : frame) (E : Cx) (args : List val),
      CxFits E d S.depth → frame.wf f0 → S0.FUNCS = Fs → state.wf (.«%;%» S0 (callFrame fi args ds)) → args.length = k →
      P args c r S0 (fun c' r' S' vs => TW S I K busy False Φ c' r' (.«%;%» S' f0) (plug E (vs.map val.to_instr))) →
      TW S I K busy False Φ c r (.«%;%» S0 f0) (plug E [.«FRAME_%{%}%» t2.length (callFrame fi args ds) [.«LABEL_%{%}%» t2.length [] body]])) :
    ThrFn S I K busy Fs a k d P true := ⟨fi, x, ts, body, t1, t2, ds, h1, hF, hk, hd, fun _ Φ c r S0 f0 E args hg => by rw [hg rfl]; exact h Φ c r S0 f0 E args⟩

end

/-! ## 환경 -/

/-- 스레드 함수가 기대는 저장소의 사실: 모듈 `mi`의 메모리 0은 주소 `a`에 있고 공유되며 크기가 `N`이다. 함수 표는 `Fs`다. -/
structure Ev (mi : moduleinst) (a N : Nat) (Fs : List funcinst) (S : store) : Prop where
  wf : store.wf S
  mem : mi.MEMS[0]? = some a
  sh : Shr S a
  len : (smbytes S mi x0).length = N
  fs : S.FUNCS = Fs

theorem Ev.virt {mi : moduleinst} {a N : Nat} {Fs : List funcinst} {S S' : store} (h : Ev mi a N Fs S) (hV : Virt S S') (hw : store.wf S') : Ev mi a N Fs S' := by
  have hx : maddr ⟨[], mi⟩ x0 = some a := by unfold maddr; rw [uNval_uval]; exact h.mem
  refine ⟨hw, h.mem, (shr_virt hV).2 h.sh, ?_, (virt_fs hV).trans h.fs⟩
  have e1 := smbytes_bytesOf hx (S := S)
  have e2 := smbytes_bytesOf hx (S := S')
  simp only at e1 e2
  have := h.len
  rw [e1] at this; rw [e2, ← this]; exact (virt_len hV a).symm

/-! ## 락의 자원 -/

section
variable {A U : Type} [RA U]

/-- 락 `ι`를 얻으러 갈 수 있다 -/
structure Rdy (r : TR A U) (y : ILoc) (D : Nat × Nat → Bool) (ι cb : Nat) (tk : Bool := true) : Prop where
  kn : r.kn ι = some (y, cb)
  πy : ∀ i, inY y i → r.π (y.a, i) = none
  πs : ∀ a k q, r.π (a, k) = some q → a = y.a
  πD : ∀ c, D c = true → r.π c = none
  hho : ∀ i ∈ r.hold, i < ι
  tok : tk = true → r.tok = none
  debt : r.debt = []

/-- 락 `ι`를 쥐고 있다. `tk`이면 추상 상태의 열쇠 `s`도 갖는다. -/
structure Has (r : TR A U) (y : ILoc) (D : Nat × Nat → Bool) (ι cb : Nat) (s : A) (tk : Bool := true) : Prop where
  kn : r.kn ι = some (y, cb)
  πy : ∀ i, inY y i → r.π (y.a, i) = none
  πs : ∀ a k q, r.π (a, k) = some q → a = y.a
  πD : ∀ c, D c = true → r.π c = some 1
  tok : tk = true → r.tok = some s
  debt : r.debt = []

end

section
variable {S : ConcSpec} {U : Type} [RA U] {K : Nat → Meaning (GG S.A U)} {busy : Bz} {r : TR S.A U}
  {ι cb : Nat} {D : Nat × Nat → Bool} {Inv : S.A → store → Prop} {C : Nat → Prop} {tk : Bool} {y : ILoc} {s : S.A}

theorem Rdy.lock (h : Rdy r y D ι cb tk) (L : LockAt K busy ι y D Inv C tk) (s : S.A) : Has (r.lock D s ι tk) y D ι cb s tk where
  kn := h.kn
  πy i hi := by show (if D (y.a, i) = true then _ else _) = none; rw [L.off i hi]; exact h.πy i hi
  πs a k q hq := by
    change (if D (a, k) = true then some 1 else r.π (a, k)) = some q at hq
    split at hq
    · exact L.mem _ ‹_›
    · exact h.πs a k q hq
  πD c hc := if_pos hc
  tok ht := by subst ht; rfl
  debt := h.debt

/-- 얻었다가 놓으면 원래대로 (부른 상태는 바뀔 수 있다) -/
theorem Rdy.back (h : Rdy r y D ι cb tk) (s : S.A) (st : CallSt) : (r.lock D s ι tk).unlock D st ι tk = { r with st := st } := by
  have h1 : (fun c => if D c = true then none else if D c = true then some 1 else r.π c) = r.π := by
    funext c; by_cases hc : D c = true
    · rw [if_pos hc, h.πD c hc]
    · rw [if_neg hc, if_neg hc]
  have h2 : (bif tk then none else bif tk then some s else r.tok) = r.tok := by
    cases tk with
    | false => rfl
    | true => exact (h.tok rfl).symm
  simp only [TR.lock, TR.unlock, h1, h2, List.erase_cons_head]

/-- 다른 락의 이름과 영역에는 영향이 없다: 락 `ι`를 쥔 채로 더 큰 이름의 보조 락 `ι'`을 얻으러 갈 수 있다 -/
theorem Rdy.lock_other {y' : ILoc} {D' : Nat × Nat → Bool} {ι' cb' : Nat} (h : Rdy r y' D' ι' cb' false) (hlt : ι < ι')
    (hy : ∀ i, inY y' i → D (y'.a, i) = false) (hD : ∀ c, D' c = true → D c = false) (ha : ∀ c, D c = true → c.1 = y'.a) (s : S.A) (tk : Bool) :
    Rdy (r.lock D s ι tk) y' D' ι' cb' false where
  kn := h.kn
  πy i hi := by show (if D (y'.a, i) = true then _ else _) = none; rw [hy i hi]; exact h.πy i hi
  πs a k q hq := by
    change (if D (a, k) = true then some 1 else r.π (a, k)) = some q at hq
    split at hq
    · exact ha _ ‹_›
    · exact h.πs a k q hq
  πD c hc := by show (if D c = true then _ else _) = none; rw [hD c hc]; exact h.πD c hc
  hho i hi := by
    rcases List.mem_cons.1 hi with rfl | hi
    · exact hlt
    · exact h.hho i hi
  tok h := by cases h
  debt := h.debt

/-- 락 함수의 계약: 얻고 돌아온다 -/
def lockC (Env : store → Prop) (y : ILoc) (D : Nat × Nat → Bool) (Inv : S.A → store → Prop) (ι cb : Nat) (tk : Bool := true) : TCon S U := fun args c r S0 k =>
  args = [] ∧ c = none ∧ Rdy r y D ι cb tk ∧ Env S0 ∧
    ∀ S' s, Env S' → Virt S0 S' → SameOut D y S0 S' → Inv s S' → k none (r.lock D s ι tk) S' []

/-- 푸는 함수의 계약: 불변식을 돌려주고 돌아온다. 이 순간에 호출이 일어난 것으로 할 수 있다. -/
def unlockC (Env : store → Prop) (y : ILoc) (D : Nat × Nat → Bool) (Inv : S.A → store → Prop) (ι cb : Nat) (tk : Bool := true) : TCon S U := fun args _ r S0 k =>
  args = [] ∧ ∃ s s' st', Has r y D ι cb s tk ∧ Env S0 ∧ (if tk = true then Lin S s s' r.st st' else st' = r.st) ∧ Inv s' S0 ∧
    ∀ S', Env S' → Virt S0 S' → SameOut (fun _ => false) y S0 S' → k none (r.unlock D st' ι tk) S' []

end
end Jeongbon.Logic.Conc
