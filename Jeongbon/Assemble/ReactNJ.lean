import Jeongbon.Assemble.ReactNA

/-!
# 맡긴 일: import와 채널이 함께 나아간다 (무신뢰, design.md 8.12.1의 2)

부른 import도 채널의 한 종류이다. 끝은 하나(그 일의 객체 `o`)이고, 장부에는 그 일이 어디까지 갔는지(`JLed`)가 적힌다.
그래서 스트림, 퓨처, 다른 import가 몇 개든 함께 나아갈 수 있다.

- `Jf`: 부른 모습 (이름, 인자, 결과를 놓는 법). `JobL`: 명세가 그 일의 시작, 답, 취소를 장부로 적는 법.
- `jIn`: 아직 전해 듣지 못한 일. `jD`: 답을 전해 들은 일. `jT`: 명세가 잊은 일.
- `run_async`: 비동기로 부르기. `run_call`: 동기로 부르기(답이 늦으면 잔다). `run_takeJ`: 사건을 받는다.
  `run_joinJ`, `run_unjoinJ`: 묶음에 넣고 뺀다. `run_jcancel`: 취소. `run_jdrop`: 핸들을 버린다. `Run.jend`: 장부에서 지운다.
-/

set_option linter.unusedSectionVars false

namespace Jeongbon.Assemble.React.Multi
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Logic.Conc Jeongbon.Wasm.ScDrf Jeongbon.Rules Jeongbon.Abi Jeongbon.Decode Jeongbon.Assemble Jeongbon.Valid Jeongbon.Lib

/-- 맡긴 일의 진행 -/
inductive JSt where
  | idle | run | ret (rs : List Val) | cxl

/-- 맡긴 일의 장부: 진행과, 취소를 청했는지 -/
structure JLed where
  st : JSt
  cr : Bool := false

/-- 장부가 `j`이다. 아무 일도 없으면 비어 있어도 된다 -/
def LJ {Λ : Type} (mk : JLed → Λ) (l : Option Λ) (j : JLed) : Prop := l = some (mk j) ∨ (l = none ∧ j = ⟨.idle, false⟩)

/-- 부른 모습. `pre`: 저장소가 지킬 것, `fl`: 결과의 평탄 값, `wr`: 결과를 쓴 뒤의 저장소 -/
structure Jf where
  name : String
  ft : FuncType
  c : Canon
  xs : List (CoreValType × Nat)
  maxP : Nat
  maxR : Nat
  args : List Val
  out : Iter
  pre : store → Prop
  fl : List Val → List Nat → Prop
  wr : List Val → store → store → Prop

def Jf.site (F : Jf) : LowerSite := ⟨F.name, F.ft, F.c, F.xs, F.maxP, F.maxR⟩

/-- 인자를 올리고 결과를 내릴 수 있다 -/
structure Jf.Ok (K : Contracts) (F : Jf) : Prop where
  lift : ∀ (T : Prop) o s, F.pre s → VWP K F.c T (liftFlatValues { F.c.cx with direction := .lift, scope := o } F.maxP F.ft.params F.xs) (fun a s' => a = (F.args, F.out) ∧ s' = s) s
  plain : PlainTs F.ft.result = true
  lower : ∀ (T : Prop) o rs s, F.pre s → FitsL AnyH F.ft.result rs → VWP K F.c T (lowerFlatValues { F.c.cx with direction := .lower, scope := o } F.maxR rs F.ft.result (some F.out)) (fun a s' => F.fl rs a ∧ F.wr rs s s') s

/-- 성분이 이 일에 대해 아는 것 -/
structure Jb where
  /-- 받은 핸들 번호 -/
  ix : Option Nat := none
  /-- 시작했다고 들었다 -/
  run : Bool := false
  /-- 취소를 청했다 -/
  cr : Bool := false
  sw : Bool := false
  ws : Option Nat := none

section
variable {Λ : Type}

/-- 진행마다의 모습 -/
inductive Jp (mk : JLed → Λ) (F : Jf) (P : List Val → Prop) (R : Jb) (x : SubtaskObj) : Option Λ → List Val → Prop
  | idle {l} : R.run = false → LJ mk l ⟨.idle, R.cr⟩ → x.state = .STARTING → x.site.flatArgs = F.xs → x.w.pending = none → Jp mk F P R x l []
  | run : x.state = .STARTED → x.site.flatArgs = F.out → x.w.pending = (if R.run then none else R.ix.map .subtask) → Jp mk F P R x (some (mk ⟨.run, R.cr⟩)) []
  | ret {rs} : FitsL AnyH F.ft.result rs → P rs → x.state = .RETURNED → F.fl rs x.flat → x.w.pending = R.ix.map .subtask → Jp mk F P R x (some (mk ⟨.ret rs, R.cr⟩)) rs
  | cxl : R.cr = true → (x.state = .CANCELLED_BEFORE_STARTED ∨ x.state = .CANCELLED_BEFORE_RETURNED) → x.w.pending = R.ix.map .subtask → Jp mk F P R x (some (mk ⟨.cxl, true⟩)) []

/-- 진행과 상관없는 부분 -/
structure Jw (F : Jf) (R : Jb) (x : SubtaskObj) : Prop where
  ix : x.progress = R.ix
  cr : x.cancelReq = R.cr
  ws : x.w.wset = R.ws
  sw : x.w.hasSyncWaiter = R.sw
  len : x.lenders = some []
  site : x.site = { F.site with flatArgs := x.site.flatArgs }

/-- 아직 답을 전해 듣지 못한 일 -/
def jIn (mk : JLed → Λ) (F : Jf) (P : List Val → Prop) (R : Jb) (o : Nat) (nd : List (Nat × (Option Λ → Prop)) := []) : Chan Λ where
  a := o
  b := o
  S := fun _ _ _ _ => False
  J := some fun l g x => Jw F R x ∧ Jp mk F P R x l g
  jab := .inr ⟨rfl, fun _ _ _ _ h => h⟩
  nd := nd

/-- 답이나 취소를 전해 들은 일. `j`는 그때의 장부 -/
def jD (mk : JLed → Λ) (P : JLed → Prop) (j : JLed) (ws : Option Nat) (o : Nat) (kn : Option Λ → Prop := fun _ => True) (hk : kn (some (mk j)) := by trivial) (nd : List (Nat × (Option Λ → Prop)) := []) : Chan Λ where
  a := o
  b := o
  S := fun _ _ _ _ => False
  J := some fun l g x => g = [] ∧ x.state.resolved = true ∧ x.lenders = none ∧ x.w.wset = ws ∧ x.w.hasSyncWaiter = false ∧ l = some (mk j) ∧ P j
  jab := .inr ⟨rfl, fun _ _ _ _ h => h⟩
  kn := kn
  nd := nd
  ks := fun _ _ _ _ h => h.elim
  kj := by intro _ h; cases h; rintro l g x ⟨-, -, -, -, -, rfl, -⟩; exact hk

/-- 명세가 잊은 일 -/
def jT (o : Nat) : Chan Λ where
  a := o
  b := o
  S := fun _ _ _ _ => False
  J := some fun l g x => g = [] ∧ x.state.resolved = true ∧ l = none
  jab := .inr ⟨rfl, fun _ _ _ _ h => h⟩

/-- 명세가 일 `o`의 시작, 답, 취소를 장부로 적는다 -/
structure JobL (C : RSpec) (sts : (Nat → Option Λ) → C.W) (mk : JLed → Λ) (F : Jf) (P : List Val → Prop) (A : (Nat → Option Λ) → Prop) (o : Nat) : Prop where
  call : ∀ f cr, A f → LJ mk (f o) ⟨.idle, cr⟩ → C.ok (sts f) (.importCall o F.name F.args) ∧ C.next (sts f) (.importCall o F.name F.args) = sts (upd f o (some (mk ⟨.run, cr⟩)))
  ret : ∀ f cr rs, A f → f o = some (mk ⟨.run, cr⟩) → C.req (sts f) (.importRet o rs) → FitsL AnyH F.ft.result rs → P rs ∧ C.next (sts f) (.importRet o rs) = sts (upd f o (some (mk ⟨.ret rs, cr⟩)))
  cxl : ∀ f, A f → (LJ mk (f o) ⟨.idle, true⟩ ∨ f o = some (mk ⟨.run, true⟩)) → C.req (sts f) (.importCancelled o) → C.next (sts f) (.importCancelled o) = sts (upd f o (some (mk ⟨.cxl, true⟩)))

/-- 취소를 청할 수 있다 -/
def JobC (C : RSpec) (sts : (Nat → Option Λ) → C.W) (mk : JLed → Λ) (A : (Nat → Option Λ) → Prop) (o : Nat) : Prop :=
  ∀ f st, A f → (st = .idle ∨ st = .run) → LJ mk (f o) ⟨st, false⟩ → C.ok (sts f) (.importCancel o) ∧ C.next (sts f) (.importCancel o) = sts (upd f o (some (mk ⟨st, true⟩)))
end

theorem pend_eq (x : SubtaskObj) : (pend x).state = x.state ∧ (pend x).lenders = x.lenders ∧ (pend x).cancelReq = x.cancelReq ∧ (pend x).site = x.site ∧ (pend x).progress = x.progress ∧ (pend x).flat = x.flat ∧
    (pend x).w.wset = x.w.wset ∧ (pend x).w.hasSyncWaiter = x.w.hasSyncWaiter ∧ (x.w.pending = none ∨ x.w.pending = x.progress.map .subtask → (pend x).w.pending = x.progress.map .subtask) := by
  unfold pend
  cases h : x.progress with
  | none => refine ⟨rfl, rfl, rfl, rfl, h, rfl, rfl, rfl, fun h => ?_⟩; rcases h with h | h <;> simpa using h
  | some i => exact ⟨rfl, rfl, rfl, rfl, by first | rfl | exact h, rfl, rfl, rfl, fun _ => rfl⟩

section
variable {E : Env0} {K : Contracts} {G : Type} [Sy G] {Λ : Type} {sts : (Nat → Option Λ) → E.C.W} {pr : Nat → List Nat} {M : Mp} {mk : JLed → Λ} {F : Jf} {P : List Val → Prop} {R : Jb} {o : Nat} {nd : List (Nat × (Option Λ → Prop))}

theorem okJ_done {c : Chan Λ} {J : Option Λ → List Val → SubtaskObj → Prop} (hj : c.J = some J) (h : ∀ l g x, J l g x → x.state.resolved = true) : c.Ok E K G sts pr M :=
  ⟨fun hne => (hne (Chan.ab hj)).elim, fun J' hj' φ W s f got x _ _ _ _ hr hx _ _ => by rw [hj] at hj'; cases hj'; rw [h _ _ _ hx] at hr; cases hr⟩

/-- **바깥이 하는 모든 일이 맡긴 일의 모습을 지킨다** -/
theorem jIn_ok {A : (Nat → Option Λ) → Prop} (hF : F.Ok K) (hA : ∀ f, (∀ p ∈ nd, p.2 (f p.1)) → A f) (hS : JobL E.C sts mk F P A o) (hp : ∀ got s, M got s → got o = [] → F.pre s)
    (hw : ∀ got rs s s', M got s → got o = [] → FitsL AnyH F.ft.result rs → P rs → F.wr rs s s' → M (upd got o rs) s') : (jIn mk F P R o nd).Ok E K G sts pr M := by
  refine ⟨fun hne => (hne rfl).elim, ?_⟩
  rintro _ ⟨⟩ φ W s f got x e1 hn hnd hob hres ⟨w, hx⟩ hM hφ
  have hA := hA f hnd
  dsimp only [jIn] at hob hx hφ
  show Jq E K φ W s o x
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9⟩ := pend_eq x
  have s1 : x.site.canon = F.c := by rw [w.site]; rfl
  have s2 : x.site.ft = F.ft := by rw [w.site]; rfl
  have s3 : x.site.name = F.name := by rw [w.site]; rfl
  have s4 : x.site.maxParams = F.maxP := by rw [w.site]; rfl
  have s5 : x.site.maxResults = F.maxR := by rw [w.site]; rfl
  have mg : ∀ {g : List Val}, got o = g → upd got o g = got := fun h => upd_self h
  refine ⟨fun hst => ?_, fun rs hst hrq hgv => ?_, fun hcr hun hrq => ?_⟩
  · -- 시작
    generalize hg : got o = g at hx
    generalize hl' : f o = l at hx
    cases hx with
    | idle r1 hl h1 h2 h3 =>
      obtain ⟨o1, o2⟩ := hS.call f _ hA (hl' ▸ hl)
      refine ⟨by rw [e1]; exact hn f, ?_⟩
      unfold lowerCx
      rw [s1, s2, s4, h2]
      refine (UWP.of (V := _) (hF.lift _ o s (hp _ _ hM hg))).mono ?_
      rintro _ _ _ ⟨rfl, rfl, rfl⟩
      refine ⟨{ pend x with state := .STARTED }, by simp [upd], by rw [e1, s3]; exact o1, ?_⟩
      dsimp only
      rw [upd_upd, e1, s3, o2]
      refine hφ _ [] _ _ ⟨⟨by exact p5.trans w.ix, by exact p3.trans w.cr, by exact p7.trans w.ws, by exact p8.trans w.sw, by exact p2.trans w.len, ?_⟩, ?_⟩ (by rw [mg hg]; exact hM)
      · show { (pend x).site with flatArgs := F.out } = _
        rw [p4, w.site]
      · refine .run rfl rfl ?_
        rw [r1]
        show (pend x).w.pending = _
        rw [p9 (.inl h3), w.ix]; rfl
    | run h1 _ _ => rw [h1] at hst; cases hst
    | ret _ _ h1 _ _ => rw [h1] at hst; cases hst
    | cxl _ h1 _ => rcases h1 with h1 | h1 <;> (rw [h1] at hst; cases hst)
  · -- 답
    generalize hg : got o = g at hx
    generalize hl : f o = l at hx
    have hf : FitsL AnyH F.ft.result rs := by obtain ⟨hs, -, h⟩ := hgv; rw [s2] at h; exact given_fits h hF.plain
    cases hx with
    | idle _ _ h1 _ _ => rw [h1] at hst; cases hst
    | run h1 h2 h3 =>
      rw [e1] at hrq
      obtain ⟨o1, o2⟩ := hS.ret f _ rs hA hl hrq hf
      dsimp only
      rw [e1, o2]
      refine ⟨hn _, ?_⟩
      unfold lowerCx
      rw [s1, s2, s5, h2]
      refine (UWP.of (V := _) (hF.lower _ o rs s (hp _ _ hM hg) hf)).mono ?_
      rintro flat _ s' ⟨rfl, c1, c2⟩
      refine ⟨pend x, by simp [upd], ?_⟩
      dsimp only
      rw [upd_upd]
      refine hφ _ rs _ s' ⟨⟨by exact p5.trans w.ix, by exact p3.trans w.cr, by exact p7.trans w.ws, by exact p8.trans w.sw, by exact p2.trans w.len, ?_⟩, .ret hf o1 rfl c1 ?_⟩ (hw _ _ _ _ hM hg hf o1 c2)
      · show (pend x).site = _
        rw [p4]; exact w.site
      · show (pend x).w.pending = _
        rw [p9 (by rw [h3, w.ix]; cases R.run <;> simp), w.ix]
    | ret _ _ h1 _ _ => rw [h1] at hst; cases hst
    | cxl _ h1 _ => rcases h1 with h1 | h1 <;> (rw [h1] at hst; cases hst)
  · -- 취소
    have hr : R.cr = true := w.cr.symm.trans hcr
    generalize hg : got o = g at hx
    have key : (LJ mk (f o) ⟨.idle, true⟩ ∨ f o = some (mk ⟨.run, true⟩)) ∧ g = [] ∧ (x.w.pending = none ∨ x.w.pending = x.progress.map .subtask) := by
      generalize f o = l at hx
      cases hx with
      | idle _ h1 _ _ h2 => exact ⟨.inl (hr ▸ h1), rfl, .inl h2⟩
      | run _ _ h2 => exact ⟨.inr (by rw [hr]), rfl, by rw [h2, w.ix]; cases R.run <;> simp⟩
      | ret _ _ h1 _ _ => rw [h1] at hres; cases hres
      | cxl _ h1 _ => rcases h1 with h1 | h1 <;> (rw [h1] at hres; cases hres)
    obtain ⟨k1, rfl, k2⟩ := key
    rw [e1] at hrq ⊢
    rw [hS.cxl f hA k1 hrq]
    refine hφ _ [] _ s ⟨⟨by exact p5.trans w.ix, by exact p3.trans w.cr, by exact p7.trans w.ws, by exact p8.trans w.sw, by exact p2.trans w.len, ?_⟩, .cxl hr ?_ ?_⟩ (by rw [mg hg]; exact hM)
    · show (pend x).site = _
      rw [p4]; exact w.site
    · dsimp only; split <;> simp
    · show (pend x).w.pending = _
      rw [p9 k2, w.ix]
end
end Jeongbon.Assemble.React.Multi
