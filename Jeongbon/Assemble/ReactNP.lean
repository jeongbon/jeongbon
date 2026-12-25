import Jeongbon.Assemble.ReactNS

/-!
# 채널이 태어나고 건너간다 (무신뢰, design.md 8.12.1의 2)

- `chs_new`: `stream.new`, `future.new`. `chs_ret`: 끝 하나를 `task.return`으로 건넨다. `chs_rets`: 스칼라를 돌려준다.
- `ArgsC`: 스칼라와 끝이 섞인 인자. `lower_args`: 내리면 끝마다 새 핸들이 붙는다. `enter_chs`: 그런 인자를 받는 콜백 export의 호출.
- `Chs.grab`: 바깥이 건넨 끝은 손을 떠난 채널 가운데 하나이다.
-/

set_option linter.unusedSectionVars false

namespace Jeongbon.Assemble.React
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Logic.Conc Jeongbon.Wasm.ScDrf Jeongbon.Rules Jeongbon.Abi Jeongbon.Decode Jeongbon.Assemble Jeongbon.Valid Jeongbon.Lib

section
variable {E : Env0} {K : Contracts} {G : Type} [Sy G] {Λ : Type} {sts : (Nat → Option Λ) → E.C.W} {Os : Chan Λ → Prop} {cs : List (Chan Λ)} {c c' : Chan Λ} {W Wb : CW E.C G} {s : store} {M : (Nat → List Val) → store → Prop}

/-- 맨 앞 채널을 더 잘 아는 채널로 본다 -/
theorem Chs.head (h : Chs sts Os (c :: cs) Wb M W s) (ha : c'.a = c.a) (hb : c'.b = c.b) (hS : ∀ f g x y, W.w = sts f → c.S (f c.b) g x y → c'.S (f c.b) g x y) : Chs sts Os (c' :: cs) Wb M W s := by
  obtain ⟨f, ob, got, os, h1, h2, h3, h4, h5, h6, h7, rfl⟩ := h
  have he : ends (c' :: cs ++ os) = ends (c :: cs ++ os) := by
    show c'.a :: c'.b :: ends (cs ++ os) = _; rw [ha, hb]; rfl
  refine ⟨f, ob, got, os, by unfold Dj; rw [he]; exact h1, h2, h3, fun d hd => ?_, h5, by rw [he]; exact h6, ⟨fun u h => h7.1 u fun d hd => ?_, h7.2⟩, rfl⟩
  rotate_left
  · rcases List.mem_cons.mp hd with rfl | hd
    · rw [← hb]; exact h c' (List.mem_cons_self ..)
    · exact h d (List.mem_cons_of_mem _ hd)
  rcases List.mem_cons.mp hd with rfl | hd
  · obtain ⟨x, y, a1, a2, a3⟩ := h4 c (List.mem_cons_self ..)
    exact ⟨x, y, by rw [ha]; exact a1, by rw [hb]; exact a2, by rw [hb]; exact hS f _ x y rfl a3⟩
  · exact h4 d (List.mem_cons_of_mem _ hd)

/-- 바깥이 쥔 끝 `o`는 아는 채널의 것이거나 손을 떠난 채널 하나의 것이다 -/
theorem Chs.grab (h : Chs sts Os cs Wb M W s) {o : Nat} {z : End} (hz : W.V.ob o = some (.send z)) (hout : z.outside = true) (ho : o ∉ ends cs) (hO : ∀ c, Os c → ∀ l g x y, c.S l g x y → g = []) :
    ∃ c, Os c ∧ (o = c.a ∨ o = c.b) ∧ Chs sts Os (c :: cs) Wb M W s ∧ ∃ f x y, W.w = sts f ∧ c.S (f c.b) [] x y ∧ (o = c.a → z = x) ∧ (o = c.b → z = y) := by
  obtain ⟨f, ob, got, os, h1, h2, h3, h4, h5, h6, h7, rfl⟩ := h
  dsimp only at hz
  have hu : o ∈ ends (cs ++ os) := Classical.byContradiction fun hu => by rw [h6 o z hu hz] at hout; cases hout
  obtain ⟨c, hcm, hoc⟩ := mem_ends.mp hu
  have hcm : c ∈ os := (List.mem_append.mp hcm).elim (fun h => (ho (mem_ends.mpr ⟨c, h, hoc⟩)).elim) id
  obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hcm
  obtain ⟨x, y, a1, a2, a3⟩ := h5 c hcm
  have hp : (cs ++ (l1 ++ c :: l2)).Perm (c :: cs ++ (l1 ++ l2)) :=
    ((List.perm_middle (l₁ := l1)).append_left cs).trans (List.perm_middle (l₁ := cs))
  have hP : (ends (cs ++ (l1 ++ c :: l2))).Perm (ends (c :: cs ++ (l1 ++ l2))) := hp.flatMap_right _
  have h1' := hP.nodup_iff.mp h1
  have hg : got c.b = [] := h7.1 _ fun d hd h => by
    have := (show Dj (c :: (cs ++ (l1 ++ l2))) from h1').ne (List.mem_append_left _ hd)
    exact this.2.2.2 h.symm
  refine ⟨c, h2 c hcm, hoc, ⟨f, ob, got, l1 ++ l2, h1', fun d hd => h2 d ?_, h3, fun d hd => ?_, fun d hd => h5 d ?_, fun u x hu => h6 u x fun h => hu (hP.mem_iff.mp h), ?_, rfl⟩, f, x, y, rfl, a3, ?_, ?_⟩
  · rcases List.mem_append.mp hd with h | h <;> simp [h]
  · rcases List.mem_cons.mp hd with rfl | hd
    · exact ⟨x, y, a1, a2, by rw [hg]; exact a3⟩
    · exact h4 d hd
  · rcases List.mem_append.mp hd with h | h <;> simp [h]
  · exact ⟨fun u h => h7.1 u fun d hd => h d (List.mem_cons_of_mem _ hd), h7.2⟩
  · rintro rfl; exact Obj.send.inj (Option.some.inj (hz.symm.trans a1))
  · rintro rfl; exact Obj.send.inj (Option.some.inj (hz.symm.trans a2))
end

/-! ## 인자 -/

/-- 인자로 오는 끝: 내리기 전의 채널과, 핸들 `i`가 붙은 뒤의 채널 -/
structure InCh (Λ : Type) where
  c : Chan Λ
  c' : Nat → Chan Λ

def InCh.Ok {Λ : Type} (x : InCh Λ) : Prop := ∀ i, (x.c' i).a = x.c.a ∧ (x.c' i).b = x.c.b ∧ ∀ l g a b, x.c.S l g a b → (x.c' i).S l g { a with owned := true, index := some i } b

/-- 스칼라와 끝이 섞인 인자. 끝마다 채널이 하나씩 있다. -/
inductive ArgsC {Λ : Type} : List ValType → List Val → List (InCh Λ) → Prop
  | nil : ArgsC [] [] []
  | one {t v ts vs cl} : isOne t → Fits AnyH t v → ArgsC ts vs cl → ArgsC (t :: ts) (v :: vs) cl
  | stream {t x ts vs cl} : ArgsC ts vs cl → ArgsC (.stream t :: ts) (.stream x.c.a :: vs) (x :: cl)
  | future {t x ts vs cl} : ArgsC ts vs cl → ArgsC (.future t :: ts) (.future x.c.a :: vs) (x :: cl)

/-- 코어가 받는 값: 끝은 핸들로 온다 -/
def coreA : List ValType → List Val → List Nat → List val
  | .stream _ :: ts, _ :: vs, i :: is => i32c i :: coreA ts vs is
  | .future _ :: ts, _ :: vs, i :: is => i32c i :: coreA ts vs is
  | t :: ts, v :: vs, is => Lib.one t v :: coreA ts vs is
  | _, _, _ => []

/-- 내린 뒤의 채널들 -/
def insC {Λ : Type} : List (InCh Λ) → List Nat → List (Chan Λ) → List (Chan Λ)
  | x :: cl, i :: is, cs => insC cl is (x.c' i :: cs)
  | _, _, cs => cs
/-- 내린 뒤의 핸들 표 -/
def hdC {Λ : Type} : List (InCh Λ) → List Nat → (Nat → Option Nat) → Nat → Option Nat
  | x :: cl, i :: is, hd => hdC cl is (upd hd i (some x.c.a))
  | _, _, hd => hd
/-- 새 핸들들은 비어 있던 것이고 서로 다르다 -/
def FrC {Λ : Type} : List (InCh Λ) → List Nat → (Nat → Option Nat) → Prop
  | x :: cl, i :: is, hd => 0 < i ∧ i < 2 ^ 28 ∧ hd i = none ∧ FrC cl is (upd hd i (some x.c.a))
  | [], [], _ => True
  | _, _, _ => False

theorem coreA_one {t : ValType} (h : isOne t) {ts v vs is} : coreA (t :: ts) (v :: vs) is = Lib.one t v :: coreA ts vs is := by
  cases t <;> first | rfl | (simp [isOne] at h)

theorem car32 {x : Nat} {v : val} (h : Carries (.i32, x) v) : v = i32c x := by
  obtain ⟨-, h⟩ := h
  unfold valNat at h
  split at h <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq, false_and, true_and] at h
  subst h; rfl
theorem car64 {x : Nat} {v : val} (h : Carries (.i64, x) v) : v = .CONST .I64 (.«%» x) := by
  obtain ⟨-, h⟩ := h
  unfold valNat at h
  split at h <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq, false_and, true_and] at h
  subst h; rfl
theorem car_cons {c : CoreValType} {x : Nat} {xs : List (CoreValType × Nat)} {vs : List val} (h : CarriesAll ((c, x) :: xs) vs) : ∃ w ws, vs = w :: ws ∧ Carries (c, x) w ∧ CarriesAll xs ws := by
  cases vs with
  | nil => cases h.1
  | cons w ws => exact ⟨w, ws, rfl, h.2 ((c, x), w) (by simp), by simpa using h.1, fun p hp => h.2 p (by simp [hp])⟩

/-- 스칼라 하나를 내린다 -/
theorem low_one {cx : Opts} {t : ValType} (h : isOne t) {v : Val} (hf : Fits AnyH t v) : ∃ x, lowerFlat cx t v = .ret [x] ∧ ∀ w, Carries (cellOf t, x) w → w = Lib.one t v := by
  cases t <;> simp only [isOne, Bool.false_eq_true] at h <;> cases v <;> simp only [Fits] at hf <;>
    refine ⟨_, by simp only [lowerFlat]; rfl, fun w hw => ?_⟩ <;> first
      | (rw [car32 hw]; rfl)
      | (rw [car64 hw]; rfl)
      | (rw [car32 hw]; exact congrArg i32c (by split <;> omega))
      | (rw [car64 hw]; exact congrArg (fun n : Nat => val.CONST .I64 (.«%» n)) (by split <;> omega))

theorem args_ends {Λ : Type} : ∀ {ts : List ValType} {vs : List Val} {cl : List (InCh Λ)}, ArgsC ts vs cl → Val.endsList vs = cl.map (·.c.a)
  | _, _, _, .nil => rfl
  | _, _, _, .one h hf hA => by
    have := args_ends hA
    rename_i t v ts vs
    cases t <;> simp only [isOne, Bool.false_eq_true] at h <;> cases v <;> simp only [Fits] at hf <;> simpa [Val.endsList, Val.ends] using this
  | _, _, _, .stream hA => by have := args_ends hA; simp [Val.endsList, Val.ends, this]
  | _, _, _, .future hA => by have := args_ends hA; simp [Val.endsList, Val.ends, this]

section
variable {E : Env0} {K : Contracts} {G : Type} [Sy G] {Λ : Type} {sts : (Nat → Option Λ) → E.C.W} {Os : Chan Λ → Prop} {M : (Nat → List Val) → store → Prop} {cn : Canon} {T : Prop} {tk : Nat → Prop} {cx : Opts}

/-- 끝 하나를 내린다 -/
theorem low_end {x : InCh Λ} (hx : x.Ok) {cs : List (Chan Λ)} {W Wb : CW E.C G} {s : store} (h : Chs sts Os (x.c :: cs) Wb M W s) (hn : T ∨ Wb.V.n < TMAX) {op : HandleOp} (hop : ∀ V : HV, ∀ T tk Q, V.op T tk op Q = V.op T tk (.lowerStream none x.c.a) Q) :
    UWP K cn T tk (fun i V' s' => s' = s ∧ 0 < i ∧ i < 2 ^ 28 ∧ Wb.V.hd i = none ∧ Chs sts Os (x.c' i :: cs) { Wb with V := { Wb.V with hd := upd Wb.V.hd i (some x.c.a), n := Wb.V.n + 1 } } M { W with V := V' } s) (handleOp op) W.V s := by
  obtain ⟨f, ob, got, os, h1, h2, h3, h4, h5, h6, h7, rfl⟩ := h
  obtain ⟨y, z, a1, a2, a3⟩ := h4 x.c (List.mem_cons_self ..)
  have hne := h1.head.1
  rw [← bind_ret (handleOp op)]
  refine .op (fun i V' => 0 < i ∧ i < 2 ^ 28 ∧ Wb.V.hd i = none ∧ V' = two { Wb.V with ob := ob, hd := upd Wb.V.hd i (some x.c.a), n := Wb.V.n + 1 } x.c.a x.c.b { y with owned := true, index := some i } z) ?_ ?_
  · rw [hop]
    refine ⟨y, a1, hn, fun i i1 i2 i3 => ⟨i1, i2, i3, ?_⟩⟩
    refine hv_ext (fun _ => rfl) rfl (fun j => ?_) (fun _ => rfl) rfl rfl
    simp only [two, upd]
    by_cases hj : j = x.c.a
    · subst hj; simp [hne]
    · by_cases hj' : j = x.c.b
      · subst hj'; simp [hj, a2]
      · simp [hj, hj']
  rintro i _ ⟨i1, i2, i3, rfl⟩
  obtain ⟨o1, o2, o3⟩ := hx i
  exact .ret ⟨rfl, i1, i2, i3, chs_set (Wb := { Wb with V := { Wb.V with hd := upd Wb.V.hd i (some x.c.a), n := Wb.V.n + 1 } }) h1 h2 h3 (fun d hd => h4 d (List.mem_cons_of_mem _ hd)) h5 h6 a1 a2 o1 o2 (o3 _ _ _ _ a3) h7.1 (by rw [upd_self rfl]; exact h7.2) _ rfl⟩

/-- **인자를 내린다**: 끝마다 새 핸들이 붙는다 -/
theorem lower_args : ∀ {ts : List ValType} {vs : List Val} {cl : List (InCh Λ)}, ArgsC ts vs cl → (∀ x ∈ cl, x.Ok) → ∀ {cs : List (Chan Λ)} {W Wb : CW E.C G} {s : store}, Chs sts Os (cl.map (·.c) ++ cs) Wb M W s → (T ∨ Wb.V.n + cl.length ≤ TMAX) →
    UWP K cn T tk (fun ys V' s' => s' = s ∧ ∃ is, (∀ us, CarriesAll ((flattenTypes cx ts).zip ys) us → us = coreA ts vs is) ∧ FrC cl is Wb.V.hd ∧
      Chs sts Os (insC cl is cs) { Wb with V := { Wb.V with hd := hdC cl is Wb.V.hd, n := Wb.V.n + cl.length } } M { W with V := V' } s) ((List.zip vs ts).flatMapM fun (v, t) => lowerFlat cx t v) W.V s := by
  intro ts vs cl hA
  induction hA with
  | nil =>
    intro _ cs W Wb s h _
    rw [List.zip_nil_left, List.flatMapM_nil]
    exact .ret ⟨rfl, [], fun us hu => by simp only [flattenTypes, List.flatMap_nil, List.zip_nil_left] at hu; exact List.eq_nil_of_length_eq_zero hu.1.symm, trivial, h⟩
  | @one t v ts vs cl ht hf hA ih =>
    intro hx cs W Wb s h hn
    obtain ⟨x, e1, e2⟩ := low_one (cx := cx) ht hf
    rw [List.zip_cons_cons, List.flatMapM_cons]
    dsimp only
    rw [e1]
    show UWP K cn T tk _ (Prog.bind (List.flatMapM (fun (v, t) => lowerFlat cx t v) (vs.zip ts)) _) _ _
    refine UWP.bind ((ih hx h hn).mono ?_)
    rintro ys V' _ ⟨rfl, is, b1, b2, b3⟩
    refine .ret ⟨rfl, is, fun us hu => ?_, b2, b3⟩
    have e : flattenTypes cx (t :: ts) = cellOf t :: flattenTypes cx ts := by unfold flattenTypes; rw [List.flatMap_cons, flat_one ht]; rfl
    rw [e] at hu
    simp only [List.cons_append, List.nil_append, List.zip_cons_cons] at hu
    cases us with
    | nil => cases hu.1
    | cons u us =>
      rw [coreA_one ht, e2 u (hu.2 ((cellOf t, x), u) (by simp)), b1 us ⟨by simpa using hu.1, fun p hp => hu.2 p (by simp [hp])⟩]
  | @stream t x ts vs cl hA ih =>
    intro hx cs W Wb s h hn
    rw [List.zip_cons_cons, List.flatMapM_cons]
    simp only [lowerFlat]
    simp only [List.length_cons] at hn ⊢
    show UWP K cn T tk _ (Prog.bind (Prog.bind (handleOp (.lowerStream t x.c.a)) _) _) _ s
    rw [prog_assoc]
    refine UWP.bind ((low_end (hx x (List.mem_cons_self ..)) h (hn.imp id fun h => by omega) (op := .lowerStream t x.c.a) fun _ _ _ _ => rfl).mono ?_)
    rintro i V1 _ ⟨rfl, i1, i2, i3, h1⟩
    have h2 := h1.perm (List.perm_middle (a := x.c' i) (l₁ := cl.map (·.c)) (l₂ := cs)).symm
    show UWP K cn T tk _ (Prog.bind (List.flatMapM (fun (v, t) => lowerFlat cx t v) (vs.zip ts)) _) _ _
    refine UWP.bind ((ih (fun y hy => hx y (List.mem_cons_of_mem _ hy)) h2 (hn.imp id fun h => by dsimp only; omega)).mono ?_)
    rintro ys V' _ ⟨rfl, is, b1, b2, b3⟩
    refine .ret ⟨rfl, i :: is, fun us hu => ?_, ⟨i1, i2, i3, b2⟩, by dsimp only at b3; rw [show Wb.V.n + 1 + cl.length = Wb.V.n + (cl.length + 1) by omega] at b3; exact b3⟩
    have e : flattenTypes cx (.stream t :: ts) = .i32 :: flattenTypes cx ts := by unfold flattenTypes; rw [List.flatMap_cons]; simp only [flattenType]; rfl
    rw [e] at hu
    have hu : CarriesAll ((.i32, i) :: (flattenTypes cx ts).zip ys) us := hu
    obtain ⟨w, ws, rfl, hw, hu⟩ := car_cons hu
    rw [car32 hw, b1 ws hu]; rfl
  | @future t x ts vs cl hA ih =>
    intro hx cs W Wb s h hn
    rw [List.zip_cons_cons, List.flatMapM_cons]
    simp only [lowerFlat]
    simp only [List.length_cons] at hn ⊢
    show UWP K cn T tk _ (Prog.bind (Prog.bind (handleOp (.lowerFuture t x.c.a)) _) _) _ s
    rw [prog_assoc]
    refine UWP.bind ((low_end (hx x (List.mem_cons_self ..)) h (hn.imp id fun h => by omega) (op := .lowerFuture t x.c.a) fun _ _ _ _ => rfl).mono ?_)
    rintro i V1 _ ⟨rfl, i1, i2, i3, h1⟩
    have h2 := h1.perm (List.perm_middle (a := x.c' i) (l₁ := cl.map (·.c)) (l₂ := cs)).symm
    show UWP K cn T tk _ (Prog.bind (List.flatMapM (fun (v, t) => lowerFlat cx t v) (vs.zip ts)) _) _ _
    refine UWP.bind ((ih (fun y hy => hx y (List.mem_cons_of_mem _ hy)) h2 (hn.imp id fun h => by dsimp only; omega)).mono ?_)
    rintro ys V' _ ⟨rfl, is, b1, b2, b3⟩
    refine .ret ⟨rfl, i :: is, fun us hu => ?_, ⟨i1, i2, i3, b2⟩, by dsimp only at b3; rw [show Wb.V.n + 1 + cl.length = Wb.V.n + (cl.length + 1) by omega] at b3; exact b3⟩
    have e : flattenTypes cx (.future t :: ts) = .i32 :: flattenTypes cx ts := by unfold flattenTypes; rw [List.flatMap_cons]; simp only [flattenType]; rfl
    rw [e] at hu
    have hu : CarriesAll ((.i32, i) :: (flattenTypes cx ts).zip ys) us := hu
    obtain ⟨w, ws, rfl, hw, hu⟩ := car_cons hu
    rw [car32 hw, b1 ws hu]; rfl
end
end Jeongbon.Assemble.React
