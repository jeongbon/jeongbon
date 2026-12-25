import Jeongbon.Lib.Heap
import Jeongbon.Elab.VC

/-!
# 힙을 쓰는 프로그램의 공통 불변식 `World` (무신뢰, design.md 단계 6)

`World H fs m S L`: 저장소 `S`의 함수 표가 `fs`이고, 메모리 꼴이 맞고, 할당자가 건강하며 쓰이는 블록이 `L`이다.
함수 계약의 사전·사후조건은 모두 이것 하나로 힙을 말한다. `wpe_hook`이 쓰기·전역 쓰기를 지나 `World`를 옮긴다.
-/

set_option linter.unusedSectionVars false

namespace Jeongbon.Lib
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Rules Jeongbon.Elab

abbrev i32c (a : Nat) : val := .CONST .I32 (uN.«%» a)

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]

structure World (H : HL) (fs : List funcinst) (m : moduleinst) (S : store) (L : List (Nat × Nat)) (g : Option val) : Prop where
  funcs : S.FUNCS = fs
  glob : sgval S m x0 = g
  mem : MemOk S m x0
  ai : AI H m S L

variable {H : HL} {fs : List funcinst} {m : moduleinst} {S S' : store} {L : List (Nat × Nat)} {P : Nat → Prop} {g : Option val}

theorem World.lo (h : World H fs m S L g) : H.lo ≤ mlen S m := by obtain ⟨F, h⟩ := h.ai; exact h.lo
theorem World.cap (h : World H fs m S L g) : mlen S m ≤ capB := by obtain ⟨F, h⟩ := h.ai; exact h.cap

theorem World.eff (h : World H fs m S L g) (e : Eff m S S' P) (hg : sgval S' m x0 = g)
    (hp : ∀ a, (Meta H a ∨ (H.lo ≤ a ∧ ¬ InL L a)) → P a) : World H fs m S' L g :=
  ⟨e.funcs.trans h.funcs, hg, e.mem, h.ai.eff e hp⟩

theorem World.perm {L' : List (Nat × Nat)} (h : World H fs m S L g) (hp : L.Perm L') : World H fs m S L' g :=
  ⟨h.funcs, h.glob, h.mem, h.ai.perm hp⟩

/-- 정적 자리(할당자의 자리 밖)나 스택에 쓴다 -/
theorem World.set {ea : Nat} {bs : List byte} (h : World H fs m S L g)
    (hr : ea + bs.length ≤ H.ta ∨ (H.ta + 4 ≤ ea ∧ ea + bs.length ≤ H.fb) ∨ (H.fb + 128 ≤ ea ∧ ea + bs.length ≤ H.lo)) :
    World H fs m (smemSet S m x0 ea bs) L g := by
  have := H.h1; have := H.h2; have := h.lo
  refine h.eff (Eff.set h.mem ea bs (by omega)) (by rw [sgval_smemSet]; exact h.glob) fun a ha => ?_
  rcases ha with ha | ⟨ha, -⟩
  · unfold Meta at ha; omega
  · omega

/-- 쓰이는 블록 안에 쓴다 -/
theorem World.setIn {ea p c : Nat} {bs : List byte} (h : World H fs m S L g) (hb : (p, c) ∈ L)
    (hr : p ≤ ea ∧ ea + bs.length ≤ p + 2 ^ c) : World H fs m (smemSet S m x0 ea bs) L g := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h.ai.nonzero hb
  have := H.h1; have := H.h2
  refine h.eff (Eff.set h.mem ea bs (by omega)) (by rw [sgval_smemSet]; exact h.glob) fun a ha => ?_
  rcases ha with ha | ⟨ha, hn⟩
  · unfold Meta at ha; omega
  · by_cases hin : p ≤ a ∧ a < p + 2 ^ c
    · exact absurd ⟨(p, c), hb, hin⟩ hn
    · omega

theorem World.sg {v : val} {g' : Option val} (h : World H fs m S L g') (hv : g = some v) (hs : ∃ v, g' = some v) :
    World H fs m (sgSet S m x0 v) L g := by
  refine ⟨by rw [sgSet_FUNCS]; exact h.funcs, ?_, by rw [memOk_sgSet]; exact h.mem, ?_⟩
  · obtain ⟨w, hs⟩ := hs
    rw [sgval_sgSet_same (by rw [h.glob, hs]; rfl)]; exact hv.symm
  obtain ⟨F, a⟩ := h.ai
  exact ⟨F, a.congr (by rw [smbytes_sgSet]; exact Nat.le_refl _) (by rw [smbytes_sgSet]; exact id) (sld32_sgSet ..)
    (fun _ _ _ => sld32_sgSet ..) (fun _ _ _ _ _ => sld32_sgSet ..)⟩

theorem get_funcs' {a : addr} {fi : funcinst} (h : S.FUNCS = fs) (hf : fs[a]? = some fi) : S.FUNCS[a]? = some fi := by
  rw [h]; exact hf

theorem get_funcs {a : addr} {fi : funcinst} (h : World H fs m S L g) (hf : fs[a]? = some fi) : S.FUNCS[a]? = some fi := by
  rw [h.funcs]; exact hf

/-- `[ea, ea+k)`가 `L`의 어떤 블록 안에 있다 -/
def InBlk (L : List (Nat × Nat)) (ea k : Nat) : Prop := ∃ p c, (p, c) ∈ L ∧ p ≤ ea ∧ ea + k ≤ p + 2 ^ c

theorem InBlk.here {p c ea k : Nat} (h1 : p ≤ ea) (h2 : ea + k ≤ p + 2 ^ c) : InBlk ((p, c) :: L) ea k :=
  ⟨p, c, List.mem_cons_self .., h1, h2⟩
theorem InBlk.next {b : Nat × Nat} {ea k : Nat} (h : InBlk L ea k) : InBlk (b :: L) ea k := by
  obtain ⟨p, c, h, h'⟩ := h; exact ⟨p, c, List.mem_cons_of_mem _ h, h'⟩

theorem World.setBlk {ea : Nat} {bs : List byte} (h : World H fs m S L g) (hb : InBlk L ea bs.length) :
    World H fs m (smemSet S m x0 ea bs) L g := by
  obtain ⟨p, c, hb, h'⟩ := hb; exact h.setIn hb h'

/-- `L`에서 블록 `b`를 떼면 `L'`. (정의를 드러내면 `simp`가 자리를 멋대로 정하므로 감싼다) -/
structure Takes (L : List (Nat × Nat)) (b : Nat × Nat) (L' : List (Nat × Nat)) : Prop where
  perm : L.Perm (b :: L')

theorem Takes.here {b : Nat × Nat} : Takes (b :: L) b L := ⟨.refl _⟩
theorem Takes.next {b c : Nat × Nat} {L' : List (Nat × Nat)} (h : Takes L b L') : Takes (c :: L) b (c :: L') :=
  ⟨(h.perm.cons c).trans (.swap b c L')⟩

/-! ## 자리(region): 스택·정적 변수·힙 블록 안의 구간 -/

/-- 할당자가 없는 모듈의 메모리: 함수 표가 그대로이고, 메모리가 적격하고 적어도 `n`바이트다 -/
@[wpe_unfold] def MemS (fs : List funcinst) (m : moduleinst) (S : store) (n : Nat) : Prop :=
  S.FUNCS = fs ∧ MemOk S m x0 ∧ n ≤ mlen S m ∧ mlen S m ≤ capB

/-- `[a, a+k)`가 할당자 자리와 겹치지 않는 낮은 주소이거나 쓰이는 블록 하나 안에 있다 -/
def Reg (H : HL) (L : List (Nat × Nat)) (a k : Nat) : Prop :=
  a + k ≤ H.ta ∨ (H.ta + 4 ≤ a ∧ a + k ≤ H.fb) ∨ (H.fb + 128 ≤ a ∧ a + k ≤ H.lo) ∨ ∃ p c, (p, c) ∈ L ∧ p ≤ a ∧ a + k ≤ p + 2 ^ c

theorem Reg.kept {a k x : Nat} (h : Reg H L a k) (hA : World H fs m S L g) (h1 : a ≤ x) (h2 : x < a + k) : Kept H L x := by
  have := H.h1; have := H.h2
  unfold Kept Meta
  rcases h with h | h | h | ⟨p, c, hb, h3, h4⟩
  · exact ⟨by omega, .inl (by omega)⟩
  · exact ⟨by omega, .inl (by omega)⟩
  · exact ⟨by omega, .inl (by omega)⟩
  · have := (hA.ai.nonzero hb).1
    exact ⟨by omega, .inr ⟨(p, c), hb, by dsimp only; omega, by dsimp only; omega⟩⟩

theorem Reg.bound {a k : Nat} (h : Reg H L a k) (hA : World H fs m S L g) : a + k ≤ mlen S m := by
  have := H.h1; have := H.h2; have := hA.lo
  rcases h with h | h | h | ⟨p, c, hb, h3, h4⟩
  · omega
  · omega
  · omega
  · have := (hA.ai.nonzero hb).2.1; omega

theorem Reg.cons {a k : Nat} {b : Nat × Nat} (h : Reg H L a k) : Reg H (b :: L) a k := by
  rcases h with h | h | h | ⟨p, c, hb, h3⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr ⟨p, c, List.mem_cons_of_mem _ hb, h3⟩))

theorem Reg.perm {L' : List (Nat × Nat)} {a k : Nat} (h : Reg H L a k) (hp : L.Perm L') : Reg H L' a k := by
  rcases h with h | h | h | ⟨p, c, hb, h3⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr ⟨p, c, hp.mem_iff.mp hb, h3⟩))

theorem World.setReg {ea a k : Nat} {bs : List byte} (h : World H fs m S L g) (hr : Reg H L a k)
    (h1 : a ≤ ea) (h2 : ea + bs.length ≤ a + k) : World H fs m (smemSet S m x0 ea bs) L g := by
  rcases hr with hr | hr | hr | ⟨p, c, hb, h3, h4⟩
  · exact h.set (.inl (by omega))
  · exact h.set (.inr (.inl (by omega)))
  · exact h.set (.inr (.inr (by omega)))
  · exact h.setIn hb (by omega)

/-- 새 블록은 자리와 겹치지 않는다 -/
theorem Reg.sep {a k p c : Nat} (h : Reg H L a k) (hA : World H fs m S ((p, c) :: L) g) (hk : 0 < k) :
    a + k ≤ p ∨ p + 2 ^ c ≤ a := by
  have := H.h1; have := H.h2
  have h0 := (hA.ai.nonzero (List.mem_cons_self ..)).1
  rcases h with h | h | h | ⟨p', c', hb, h3, h4⟩
  · omega
  · omega
  · omega
  · obtain ⟨F, hF⟩ := hA.ai
    have := (List.pairwise_cons.mp hF.sepL).1 _ hb
    unfold Sep at this; simp only at this; omega

theorem Kept.cons {a : Nat} {b : Nat × Nat} (h : Kept H L a) : Kept H (b :: L) a := by
  refine ⟨h.1, h.2.imp_right ?_⟩
  rintro ⟨c, hc, h⟩; exact ⟨c, List.mem_cons_of_mem _ hc, h⟩

/-- 지켜지는 주소를 수로: 할당자 자리 밖이고, 새 블록 밖 -/
theorem Kept.meta {a : Nat} (h : Kept H L a) : (a < H.ta ∨ H.ta + 4 ≤ a) ∧ (a < H.fb ∨ H.fb + 128 ≤ a) := by
  have := h.1; unfold Meta at this; omega

theorem Kept.sep {a p c : Nat} (h : Kept H L a) (hA : World H fs m S ((p, c) :: L) g) : a < p ∨ p + 2 ^ c ≤ a := by
  have h0 := (hA.ai.nonzero (List.mem_cons_self ..)).1
  rcases h.2 with h | h
  · omega
  · exact hA.ai.sep h

/-- 새 블록들과 겹치지 않는다 -/
theorem Kept.sepAll {a : Nat} (h : Kept H L a) {pre : List (Nat × Nat)} (hA : World H fs m S (pre ++ L) g) :
    ∀ b ∈ pre, a < b.1 ∨ b.1 + 2 ^ b.2 ≤ a := by
  intro b hb
  have h0 := (hA.ai.nonzero (List.mem_append_left _ hb)).1
  rcases h.2 with h | ⟨c, hc, h1, h2⟩
  · omega
  · obtain ⟨F, hF⟩ := hA.ai
    have := (List.pairwise_append.mp hF.sepL).2.2 b hb c hc
    unfold Sep at this; omega

theorem Reg.sepAll {a k : Nat} (h : Reg H L a k) (hk : 0 < k) {pre : List (Nat × Nat)} (hA : World H fs m S (pre ++ L) g) :
    ∀ b ∈ pre, a + k ≤ b.1 ∨ b.1 + 2 ^ b.2 ≤ a := by
  intro b hb
  have := H.h1; have := H.h2
  have h0 := (hA.ai.nonzero (List.mem_append_left _ hb)).1
  rcases h with h | h | h | ⟨p', c', hc, h3, h4⟩
  · omega
  · omega
  · omega
  · obtain ⟨F, hF⟩ := hA.ai
    have := (List.pairwise_append.mp hF.sepL).2.2 b hb _ hc
    unfold Sep at this; simp only at this; omega

theorem Kept.ofBlk {a : Nat} (hA : World H fs m S L g) (hb : InBlk L a 1) : Kept H L a := by
  obtain ⟨p, c, hb, h1, h2⟩ := hb
  exact Reg.kept (.inr (.inr (.inr ⟨p, c, hb, Nat.le_refl _, Nat.le_refl _⟩))) hA h1 (by omega)

theorem World.bnd (h : World H fs m S L g) : H.lo ≤ mlen S m ∧ mlen S m ≤ capB := ⟨h.lo, h.cap⟩

/-! ### 복사된 내용을 뒤의 변화 너머로 -/

theorem Copied.zero {p q n : Nat} (h : n = 0) : Copied m S S' p q n := fun i hi => by omega

theorem Copied.step {S'' : store} {p q n : Nat} (h : Copied m S S' p q n) (e : Eff m S' S'' P) (hb : p + n ≤ mlen S' m)
    (hp : ∀ i, i < n → P (p + i)) : Copied m S S'' p q n :=
  fun i hi => (e.same _ (by omega) (hp i hi)).trans (h i hi)

theorem Copied.stepH {S'' : store} {p q n : Nat} (e : Eff m S' S'' P) (h : Copied m S S' p q n) (hb : p + n ≤ mlen S' m)
    (hp : ∀ i, i < n → P (p + i)) : Copied m S S'' p q n := h.step e hb hp

theorem Copied.stepSet {ea p q n : Nat} {bs : List byte} (h : Copied m S S' p q n) (hm : MemOk S' m x0)
    (hb : ea + bs.length ≤ mlen S' m) (hn : p + n ≤ mlen S' m) (hd : p + n ≤ ea ∨ ea + bs.length ≤ p) :
    Copied m S (smemSet S' m x0 ea bs) p q n := h.step (Eff.set hm ea bs hb) hn fun i hi => by omega

theorem Copied.stepSg {p q n : Nat} {m' : moduleinst} {x : idx} {v : val} (h : Copied m S S' p q n) :
    Copied m S (sgSet S' m' x v) p q n := fun i hi => by rw [smbytes_sgSet]; exact h i hi

/-- 전역 쓰기는 메모리 사실과 무관하다: 호출 전에 스택 포인터를 내린 저장소를 원래 저장소로 -/
@[wpe_unfold] theorem copied_sg {p q n : Nat} {m' : moduleinst} {x : idx} {v : val} :
    Copied m (sgSet S m' x v) S' p q n ↔ Copied m S S' p q n := by unfold Copied; rw [smbytes_sgSet]
@[wpe_unfold] theorem eff_sg {m' : moduleinst} {x : idx} {v : val} : Eff m (sgSet S m' x v) S' P ↔ Eff m S S' P := by
  constructor <;> intro h
  · exact ⟨h.funcs.trans (sgSet_FUNCS ..), h.mem, by have := h.len; rwa [smbytes_sgSet] at this,
      by have := h.cap; rwa [smbytes_sgSet] at this, by have := h.same; rwa [smbytes_sgSet] at this⟩
  · exact ⟨h.funcs.trans (sgSet_FUNCS ..).symm, h.mem, by rw [smbytes_sgSet]; exact h.len,
      by rw [smbytes_sgSet]; exact h.cap, by rw [smbytes_sgSet]; exact h.same⟩
attribute [wpe_unfold] smbytes_sgSet

/-- `memory.copy` 직후: 출발지는 처음 상태와 같다 -/
theorem Copied.copy {p q n : Nat} (e : Eff m S S' P) (hq : q + n ≤ mlen S m) (hp : p + n ≤ mlen S' m)
    (hk : ∀ i, i < n → P (q + i)) : Copied m S (smemSet S' m x0 p (((smbytes S' m x0).drop q).take n)) p q n := by
  intro i hi
  have hl := e.len
  have hlen : (((smbytes S' m x0).drop q).take n).length = n := by rw [List.length_take, List.length_drop]; omega
  rw [get_set _ _ (by omega) _ (by omega), window_get, if_pos hi]
  exact e.same _ (by omega) (hk i hi)

end

/-- `Takes` 목표: 목록에서 주소가 겉모양으로 같은 블록을 찾는다 -/
syntax "wpe_takes" : tactic
macro_rules
  | `(tactic| wpe_takes) => `(tactic| first
      | with_reducible exact Takes.here
      | (with_reducible apply Takes.next; wpe_takes))

/-- 주소 범위: 쓴 바이트 수를 셈하고 omega -/
macro "wpe_rng" : tactic => `(tactic| first
  | wpe_omega
  | ((simp only [leb_length, List.length_take, List.length_drop]); done)
  | ((try simp only [leb_length, List.length_take, List.length_drop]); wpe_omega))

/-- 메모리 길이가 든 범위 -/
macro "wpe_mrng" : tactic => `(tactic| first
  | wpe_omega
  | ((simp only [smbytes_set, smbytes_sgSet, splice_length, leb_length, List.length_take, List.length_drop]); done)
  | ((simp only [smbytes_set, smbytes_sgSet, splice_length, leb_length, List.length_take, List.length_drop]); wpe_omega)
  | ((try simp only [smbytes_set, smbytes_sgSet, splice_length, leb_length, List.length_take, List.length_drop] at *); wpe_omega))

/-- 겉모양만 다른 셈이 든 등식: 바깥부터 조금씩 벗겨 omega로 -/
syntax "wpe_congr" : tactic
macro_rules
  | `(tactic| wpe_congr) => `(tactic| first
      | ((with_reducible congr 1); all_goals wpe_omega; done) | ((with_reducible congr 2); all_goals wpe_omega; done) | ((with_reducible congr 3); all_goals wpe_omega; done)
      | ((with_reducible congr 4); all_goals wpe_omega; done) | ((with_reducible congr 5); all_goals wpe_omega; done) | ((with_reducible congr 6); all_goals wpe_omega; done))

/-- `InBlk` 목표: 블록을 차례로 견준다 -/
syntax "wpe_inblk" : tactic
macro_rules
  | `(tactic| wpe_inblk) => `(tactic| first
      | (with_reducible apply InBlk.here <;> wpe_rng)
      | (with_reducible apply InBlk.next; wpe_inblk))

/-- `Reg` 가정에서, 블록이 늘어난 목록으로도 -/
syntax "wpe_reg" : tactic
macro_rules
  | `(tactic| wpe_reg) => `(tactic| first
      | with_reducible assumption
      | (with_reducible apply Reg.cons; wpe_reg))

/-- `World` 목표: 가정에서, 쓰기·전역 쓰기를 지나 -/
syntax "wpe_world" : tactic
macro_rules
  | `(tactic| wpe_world) => `(tactic| first
      | with_reducible assumption
      | (with_reducible apply World.sg; (focus wpe_world); all_goals first | rfl | exact ⟨_, rfl⟩)
      | (with_reducible apply World.setBlk; (focus wpe_world); wpe_inblk)
      | (with_reducible apply World.set; (focus wpe_world); wpe_rng)
      | (with_reducible apply World.setReg; (focus wpe_world); (focus wpe_reg); all_goals wpe_rng))

macro_rules
  | `(tactic| wpe_hook) => `(tactic| first
      | wpe_world
      | (with_reducible apply get_funcs; (focus wpe_world); wpe_look)
      | (with_reducible apply World.mem; wpe_world)
      | (with_reducible apply World.glob; wpe_world)
      | (with_reducible apply World.funcs; (with_reducible assumption))
      | (with_reducible apply get_funcs'; (with_reducible assumption); wpe_look)
      | wpe_takes)

open Lean Meta Elab Tactic in
/-- `World` 가정마다, 그 목록이 `b₁ :: … :: L`이면 `[b₁, …]`과 `World … ([b₁, …] ++ L)` -/
def worldPrefixes (L : Expr) : MetaM (Array (Expr × Expr)) := do
  let mut out := #[]
  for w in ← getLCtx do
    if w.isImplementationDetail then continue
    let tw ← instantiateMVars w.type
    unless tw.getAppFn.isConstOf ``World do continue
    let mut pre := #[]
    let mut l := tw.appFn!.appArg!
    let mut ok := false
    for _ in [:64] do
      if ← withNewMCtxDepth (withReducible (isDefEq l L)) then ok := true; break
      unless l.isAppOfArity ``List.cons 3 do break
      pre := pre.push (l.getArg! 1); l := l.getArg! 2
    if ok && !pre.isEmpty then
      let bt ← mkAppM ``Prod #[mkConst ``Nat, mkConst ``Nat]
      let preE ← mkListLit bt pre.toList
      let app ← mkAppM ``HAppend.hAppend #[preE, L]
      out := out.push (preE, ← mkExpectedTypeHint (mkFVar w.fvarId) (mkApp2 tw.appFn!.appFn! app tw.appArg!))
  return out

open Lean Meta Elab Tactic in
/-- 정리 `n`에 뒤에서부터 명시 인자를 채운다 (앞의 암묵 인자는 통합으로) -/
def applyKept (n : Name) (h : Expr) (mid : Array Expr) (pre w : Expr) : MetaM Expr := do
  let f ← mkConstWithFreshMVarLevels n
  -- 결론 `∀ b, b ∈ pre → …`의 두 자리는 남긴다
  let arity ← forallTelescope (← inferType f) fun xs _ => pure (xs.size - 2)
  let (ms, bis, _) ← forallMetaBoundedTelescope (← inferType f) arity
  let mut ex := #[]
  for m in ms, bi in bis do if bi.isExplicit then ex := ex.push m
  let args := #[h] ++ mid ++ #[w]
  unless ex.size == args.size do throwError "applyKept: 인자 수"
  for m in ex, a in args do
    unless ← isDefEq (← inferType m) (← inferType a) do throwError "applyKept: 형"
    m.mvarId!.assign a
  for m in ms, bi in bis do
    if bi.isInstImplicit then
      unless ← m.mvarId!.isAssigned do m.mvarId!.assign (← synthInstance (← inferType m))
  let _ := pre
  let pf ← instantiateMVars (mkAppN f ms)
  if pf.hasExprMVar then throwError "applyKept: 남은 구멍"
  return pf

open Lean Meta Elab Tactic in
/-- `Kept H L a`, `Reg H L a k` 가정마다 수 사실을 더한다: 할당자 자리 밖, `World` 가정에 있는 새 블록들 밖 -/
elab "wpe_kept_facts" : tactic => do
  let g ← getMainGoal
  let pfs ← g.withContext do
    let mut pfs : Array Expr := #[]
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let t ← instantiateMVars d.type
      if t.isAppOfArity ``Kept 3 then
        pfs := pfs.push (← mkAppM ``Kept.meta #[mkFVar d.fvarId])
        for (pre, w) in ← worldPrefixes (t.getArg! 1) do
          pfs := pfs.push (← applyKept ``Kept.sepAll (mkFVar d.fvarId) #[] pre w)
      else if t.isAppOfArity ``Reg 4 then
        for (pre, w) in ← worldPrefixes (t.getArg! 1) do
          let hk ← mkDecideProof (← mkAppM ``LT.lt #[mkNatLit 0, t.getArg! 3])
          pfs := pfs.push (← applyKept ``Reg.sepAll (mkFVar d.fvarId) #[hk] pre w)
    return pfs
  if pfs.isEmpty then return
  let mut g := g
  let mut hs : Array Ident := #[]
  for pf in pfs do
    let n := Name.mkSimple s!"_kf{hs.size}"
    let (_, g') ← (← g.assert n (← g.withContext (inferType pf)) pf).intro1P
    g := g'
    hs := hs.push (mkIdent n)
  replaceMainGoal [g]
  evalTactic (← `(tactic| (try simp only [List.forall_mem_cons, List.forall_mem_nil, and_true, List.not_mem_nil, false_implies, implies_true] at $hs:ident*)))

open Lean Meta Elab Tactic in
/-- `World` 가정마다 그 저장소의 기본 사실(함수표, 메모리 적격성, 길이의 범위)을 더한다 -/
elab "wpe_world_facts" : tactic => do
  let mut g ← getMainGoal
  let pfs ← g.withContext do
    let mut have_ : Array Expr := #[]
    for d in ← getLCtx do
      unless d.isImplementationDetail do have_ := have_.push (← instantiateMVars d.type)
    let mut pfs : Array Expr := #[]
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      unless (← instantiateMVars d.type).isAppOf ``World do continue
      for th in [``World.funcs, ``World.glob, ``World.mem, ``World.lo, ``World.cap] do
        let pf ← mkAppM th #[mkFVar d.fvarId]
        let t ← instantiateMVars (← inferType pf)
        unless have_.contains t do
          have_ := have_.push t
          pfs := pfs.push pf
    return pfs
  for pf in pfs do
    let (_, g') ← (← g.assert `_wf (← g.withContext (inferType pf)) pf).intro1P
    g := g'
  replaceMainGoal [g]
macro_rules
  | `(tactic| wpe_facts) => `(tactic| wpe_world_facts)

/-- 정적 자리의 주소 -/
theorem Kept.low {H : HL} {L : List (Nat × Nat)} {a : Nat} (h : a < H.lo) (h1 : a < H.ta ∨ H.ta + 4 ≤ a) (h2 : a < H.fb ∨ H.fb + 128 ≤ a) : Kept H L a :=
  ⟨by unfold Meta; omega, .inl h⟩

/-- 주소 조건 `∀ a, R a → P a` / `∀ i, i < n → P (p + i)` -/
macro "wpe_addr" : tactic => `(tactic| (
  intro _a _ha
  (try obtain ⟨_ha, _hb⟩ : _ ∧ _ := _ha)
  first
    -- 겉모양으로 맞는 것과 셈이 먼저다: 정의를 펴서 견주면 주소의 큰 상수를 하나씩 펴다가 재귀 상한에 걸린다
    | with_reducible exact True.intro
    | with_reducible exact _ha
    | with_reducible exact Kept.cons _ha
    | with_reducible exact Kept.cons (Kept.cons _ha)
    | wpe_rng
    | trivial
    | exact _ha
    | exact Kept.cons _ha
    | exact Kept.cons (Kept.cons _ha)
    | (apply Kept.ofBlk (by assumption); wpe_inblk)
    | exact Kept.low (by wpe_omega) (by wpe_omega) (by wpe_omega)
    | (wpe_kept_facts
       first
        | wpe_rng
        | exact ⟨by first | exact _ha | exact Kept.cons _ha | exact Kept.cons (Kept.cons _ha), by wpe_rng⟩)))

/-- `Eff m S X P` 목표: `X`의 쓰기를 바깥부터 벗기고, 앞선 호출의 `Eff` 가정을 잇는다. 주소 조건은 목표로 남긴다. -/
syntax "wpe_eff" : tactic
macro_rules
  | `(tactic| wpe_eff) => `(tactic| first
      | (with_reducible exact Eff.refl (by first | assumption | exact World.mem (by assumption) | wpe_memok))
      | with_reducible assumption
      | (with_reducible apply Eff.stepSg; wpe_eff)
      | (with_reducible apply Eff.stepSet; (focus wpe_eff; done); wpe_mrng; wpe_addr)
      | (with_reducible apply Eff.mono; (with_reducible assumption); (focus wpe_addr); done)
      | (with_reducible apply Eff.stepH; (with_reducible assumption); (focus wpe_eff; done); wpe_addr))

/-- `Copied` 목표 -/
syntax "wpe_copied" : tactic
macro_rules
  | `(tactic| wpe_copied) => `(tactic| first
      | with_reducible assumption
      | (with_reducible apply Copied.zero; first | wpe_omega | (simp; done))
      | (with_reducible apply Copied.copy; (with_reducible assumption); wpe_mrng; wpe_mrng; wpe_addr)
      | (with_reducible apply Copied.stepSg; wpe_copied)
      | (with_reducible apply Copied.stepSet; (focus wpe_copied; done); (focus wpe_memok; done); all_goals wpe_mrng)
      | (with_reducible apply Copied.stepH; (with_reducible assumption); (focus wpe_copied; done); wpe_mrng; wpe_addr))

/-- 라이브러리가 넓히는 가정 정리 (사후조건을 닫기 전에) -/
syntax "wpe_norm_hook" : tactic
macro_rules
  | `(tactic| wpe_norm_hook) => `(tactic| skip)

open Lean Elab Tactic in
/-- 재귀 상한에 걸리면 보통의 실패로 바꾼다. `first`와 `macro_rules`는 재귀 상한을 잡지 않아서, 후보 하나가
걸리면 뒤의 후보를 시도하지 못하고 전체가 멈춘다. -/
elab "wpe_safe " "(" t:tacticSeq ")" : tactic => do
  let s ← saveState
  tryCatchRuntimeEx (evalTactic t) fun e => do
    if e.isMaxRecDepth then s.restore; throwError "wpe_safe: 재귀 상한" else throw e

/-- 라이브러리가 넓히는 사후조건 조각 풀이 -/
syntax "wpe_fin_hook" : tactic
macro_rules
  | `(tactic| wpe_fin_hook) => `(tactic| fail "wpe_fin_hook")

theorem mod_facts (x y : Nat) : x % y ≤ x ∧ (y = 0 ∨ x % y < y) :=
  ⟨Nat.mod_le x y, (Nat.eq_zero_or_pos y).imp id (Nat.mod_lt x)⟩

open Lean Meta Elab Tactic in
/-- 나누는 수가 변수인 `x % y`, `x / y`의 크기를 `omega`에게 알린다 -/
elab "wpe_divmod" : tactic => withMainContext do
  let g ← getMainGoal
  let ty ← instantiateMVars (← g.getType)
  let isVar := fun (e : Expr) => (e.isAppOfArity ``HMod.hMod 6 || e.isAppOfArity ``HDiv.hDiv 6) &&
    (e.getArg! 0).isConstOf ``Nat && !e.hasLooseBVars && (e.getArg! 5).nat?.isNone && (e.getArg! 5).rawNatLit?.isNone
  let some e := ty.find? isVar | throwError "나누는 수가 변수인 자리가 없다"
  let x := e.getArg! 4; let y := e.getArg! 5
  let pf := if e.isAppOfArity ``HMod.hMod 6 then mkApp2 (mkConst ``mod_facts) x y else mkApp2 (mkConst ``Nat.div_le_self) x y
  let (_, g) ← (← g.assert `_dm (← inferType pf) pf).intro1P
  replaceMainGoal [g]
  evalTactic (← `(tactic| wpe_omega))
macro_rules
  | `(tactic| wpe_fin_hook) => `(tactic| wpe_safe (wpe_divmod))

/-- 사후조건 닫기: ∧와 →를 나누고, 저장소에 관한 조각을 꼴마다 닫는다. 갈래마다 `wpe_safe`: 하나가 재귀 상한에 걸려도 다음 갈래로 간다. -/
macro "wpe_fin" : tactic => `(tactic| (
  (try simp only [wpe_unfold])
  (try wpe_kept_facts)
  (try simp (disch := wpe_mrng) only [wpe_ld, List.append_assoc, List.cons_append, List.nil_append, Nat.reduceMod, Nat.reduceDiv, Nat.reducePow])
  (try wpe_ldnorm)
  (try wpe_norm_hook)
  repeat' (first
    | (wpe_is_and; constructor)
    | (with_reducible refine ⟨_, And.intro rfl ?_⟩)
    | (wpe_forall; intro _h; try (exfalso; simp only [not_true_eq_false] at _h; done))
    | wpe_safe (wpe_rfl)
    | (with_reducible assumption)
    | wpe_safe (wpe_omega)
    | wpe_safe (wpe_world)
    | wpe_safe ((try simp only [wpe_keep]); first | (with_reducible assumption) | (with_reducible apply World.funcs; with_reducible assumption))
    | wpe_safe (wpe_memok; done)
    | wpe_safe (wpe_glob; done)
    | wpe_safe (wpe_eff; done)
    | wpe_safe (wpe_copied)
    | (wpe_fin_hook; done)
    | wpe_safe (simp (disch := wpe_mrng) only [wpe_ld]; first | done | (with_reducible assumption) | wpe_omega)
    | wpe_safe (wpe_mrng)
    | wpe_safe (wpe_congr; done))))

end Jeongbon.Lib
