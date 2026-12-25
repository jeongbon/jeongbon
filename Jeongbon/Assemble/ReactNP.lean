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

/-- 채널이 기대는 것을 `cs`의 채널들이 보증한다 -/
def Ln {Λ : Type} (cs : List (Chan Λ)) (nd : List (Nat × (Option Λ → Prop))) : Prop := ∀ p ∈ nd, ∃ d ∈ cs, d.b = p.1 ∧ ∀ l, d.kn l → p.2 l
theorem Ln.nil {Λ : Type} {cs : List (Chan Λ)} : Ln cs [] := fun _ h => by cases h
theorem Ln.app {Λ : Type} {cs cs' : List (Chan Λ)} {nd : List (Nat × (Option Λ → Prop))} (h : Ln cs nd) : Ln (cs ++ cs') nd := fun p hp => by
  obtain ⟨d, h1, h2⟩ := h p hp; exact ⟨d, List.mem_append_left _ h1, h2⟩

/-- 맨 앞 채널을 다르게 본다. 새로 기대는 것은 다른 채널이 보증한다 -/
theorem Chs.link (h : Chs sts Os (c :: cs) Wb M W s) (ha : c'.a = c.a) (hb : c'.b = c.b) (hk : ∀ l, c'.kn l → c.kn l) (hn : ∀ p ∈ c'.nd, p ∈ c.nd ∨ ∃ d ∈ cs, d.b = p.1 ∧ ∀ l, d.kn l → p.2 l)
    (hS : ∀ f g x y, W.w = sts f → c.S (f c.b) g x y → c'.S (f c.b) g x y)
    (hj : c'.J.isSome = c.J.isSome := by rfl) (hJ : ∀ f J J', W.w = sts f → c.J = some J → c'.J = some J' → ∀ g x, J (f c.b) g x → J' (f c.b) g x := by (intro _ _ _ _ h; cases h)) : Chs sts Os (c' :: cs) Wb M W s := by
  obtain ⟨f, ob, got, os, h1, h2, h3, h4, h5, h6, hnl, h7, rfl⟩ := h
  have he : ends (c' :: cs ++ os) = ends (c :: cs ++ os) := ends_cb ha hb hj
  refine ⟨f, ob, got, os, by unfold Dj; rw [he]; exact h1, h2, h3, fun d hd => ?_, h5, by rw [he]; exact h6, hnl.link hb hk (fun p hp => (hn p hp).imp id fun ⟨d, h1, h2⟩ => ⟨d, List.mem_append_left _ h1, h2⟩), ⟨fun u h => h7.1 u fun d hd => ?_, h7.2⟩, rfl⟩
  rotate_left
  · rcases List.mem_cons.mp hd with rfl | hd
    · rw [← hb]; exact h c' (List.mem_cons_self ..)
    · exact h d (List.mem_cons_of_mem _ hd)
  rcases List.mem_cons.mp hd with rfl | hd
  · have hA := h4 c (List.mem_cons_self ..)
    cases h1 : c.J with
    | none =>
      obtain ⟨x, y, a1, a2, a3⟩ := hA.e h1
      exact .of ⟨x, y, by rw [ha]; exact a1, by rw [hb]; exact a2, by rw [hb]; exact hS f _ x y rfl a3⟩
    | some J =>
      obtain ⟨x, a1, a2⟩ := hA.s h1
      cases h2 : d.J with
      | none => rw [h1, h2] at hj; cases hj
      | some J' => exact .ofJ h2 ⟨x, by rw [hb]; exact a1, by rw [hb]; exact hJ f J J' rfl h1 h2 _ x a2⟩
  · exact h4 d (List.mem_cons_of_mem _ hd)

/-- 맨 앞 채널을 더 잘 아는 채널로 본다 -/
theorem Chs.head (h : Chs sts Os (c :: cs) Wb M W s) (ha : c'.a = c.a) (hb : Cb c c') (hS : ∀ f g x y, W.w = sts f → c.S (f c.b) g x y → c'.S (f c.b) g x y)
    (hJ : ∀ f J J', W.w = sts f → c.J = some J → c'.J = some J' → ∀ g x, J (f c.b) g x → J' (f c.b) g x := by (intro _ _ _ _ h; cases h)) : Chs sts Os (c' :: cs) Wb M W s :=
  h.link ha hb.b hb.kn (fun p hp => .inl (hb.nd p hp)) hS hb.j hJ

/-- 바깥이 쥔 끝 `o`는 아는 채널의 것이거나 손을 떠난 채널 하나의 것이다 -/
theorem Chs.grab (h : Chs sts Os cs Wb M W s) {o : Nat} {z : End} (hz : W.V.ob o = some (.send z)) (hout : z.outside = true) (ho : o ∉ ends cs) (hO : ∀ c, Os c → ∀ l g, c.Sg l g → g = []) :
    ∃ c, Os c ∧ (o = c.a ∨ o = c.b) ∧ Chs sts Os (c :: cs) Wb M W s ∧ ∃ f x y, W.w = sts f ∧ c.S (f c.b) [] x y ∧ (o = c.a → z = x) ∧ (o = c.b → z = y) := by
  obtain ⟨f, ob, got, os, h1, h2, h3, h4, h5, h6, hnl, h7, rfl⟩ := h
  dsimp only at hz
  have hu : o ∈ ends (cs ++ os) := Classical.byContradiction fun hu => by rw [show z.outside = false from h6 o (.send z) hu hz] at hout; cases hout
  obtain ⟨c, hcm, hoc⟩ := mem_ends.mp hu
  have hcm : c ∈ os := (List.mem_append.mp hcm).elim (fun h => (ho (mem_ends.mpr ⟨c, h, hoc⟩)).elim) id
  obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hcm
  have hj : c.J = none := by
    cases hj : c.J with
    | none => rfl
    | some J =>
      obtain ⟨x, a1, -⟩ := (h5 c hcm).s hj
      rw [Chan.ab hj, or_self] at hoc; subst hoc
      exact absurd (hz.symm.trans a1) (by simp)
  obtain ⟨x, y, a1, a2, a3⟩ := (h5 c hcm).e hj
  have hp : (cs ++ (l1 ++ c :: l2)).Perm (c :: cs ++ (l1 ++ l2)) :=
    ((List.perm_middle (l₁ := l1)).append_left cs).trans (List.perm_middle (l₁ := cs))
  have hP : (ends (cs ++ (l1 ++ c :: l2))).Perm (ends (c :: cs ++ (l1 ++ l2))) := hp.flatMap_right _
  have h1' := hP.nodup_iff.mp h1
  have hg : got c.b = [] := h7.1 _ fun d hd h => by
    have := (show Dj (c :: (cs ++ (l1 ++ l2))) from h1').ne (List.mem_append_left _ hd)
    exact this.2.2.2 h.symm
  refine ⟨c, h2 c hcm, hoc, ⟨f, ob, got, l1 ++ l2, h1', fun d hd => h2 d ?_, h3, fun d hd => ?_, fun d hd => h5 d ?_, fun u x hu => h6 u x fun h => hu (hP.mem_iff.mp h), hnl.perm hp, ?_, rfl⟩, f, x, y, rfl, a3, ?_, ?_⟩
  · rcases List.mem_append.mp hd with h | h <;> simp [h]
  · rcases List.mem_cons.mp hd with rfl | hd
    · exact .of ⟨x, y, a1, a2, by rw [hg]; exact a3⟩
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

def InCh.Ok {Λ : Type} (x : InCh Λ) : Prop := x.c.J = none ∧ ∀ i, (x.c' i).a = x.c.a ∧ Cb x.c (x.c' i) ∧ ∀ l g a b, x.c.S l g a b → (x.c' i).S l g { a with owned := true, index := some i } b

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
  obtain ⟨f, ob, got, os, h1, h2, h3, h4, h5, h6, hnl, h7, rfl⟩ := h
  obtain ⟨y, z, a1, a2, a3⟩ := (h4 x.c (List.mem_cons_self ..)).e hx.1
  have hne := h1.head.1 hx.1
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
  obtain ⟨o1, o2, o3⟩ := hx.2 i
  exact .ret ⟨rfl, i1, i2, i3, chs_set (Wb := { Wb with V := { Wb.V with hd := upd Wb.V.hd i (some x.c.a), n := Wb.V.n + 1 } }) h1 h2 h3 (fun d hd => h4 d (List.mem_cons_of_mem _ hd)) h5 h6 hnl a1 a2 o1 o2 (o3 _ _ _ _ a3) h7.1 (by rw [upd_self rfl]; exact h7.2) _ rfl⟩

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

/-- 끝마다 코어 값 하나 -/
theorem args_len {ts : List ValType} {vs : List Val} {cl : List (InCh Λ)} (hA : ArgsC ts vs cl) : (flattenTypes cx ts).length = ts.length := by
  induction hA with
  | nil => rfl
  | @one t v ts vs cl ht hf hA ih => unfold flattenTypes at ih ⊢; rw [List.flatMap_cons, flat_one ht, List.length_append, ih]; simp; omega
  | @stream t x ts vs cl hA ih => unfold flattenTypes at ih ⊢; rw [List.flatMap_cons, List.length_append, ih]; simp [flattenType]; omega
  | @future t x ts vs cl hA ih => unfold flattenTypes at ih ⊢; rw [List.flatMap_cons, List.length_append, ih]; simp [flattenType]; omega

theorem lower_argv {ts : List ValType} {vs : List Val} {cl : List (InCh Λ)} {max : Nat} (hl : (flattenTypes cx ts).length ≤ max) (hA : ArgsC ts vs cl) (hx : ∀ x ∈ cl, x.Ok) {cs : List (Chan Λ)} {W Wb : CW E.C G} {s : store}
    (h : Chs sts Os (cl.map (·.c) ++ cs) Wb M W s) (hn : T ∨ Wb.V.n + cl.length ≤ TMAX) :
    UWP K cn T tk (fun ys V' s' => s' = s ∧ ∃ is, (∀ us, CarriesAll ((flattenTypes cx ts).zip ys) us → us = coreA ts vs is) ∧ FrC cl is Wb.V.hd ∧
      Chs sts Os (insC cl is cs) { Wb with V := { Wb.V with hd := hdC cl is Wb.V.hd, n := Wb.V.n + cl.length } } M { W with V := V' } s) (lowerFlatValues cx max vs ts) W.V s := by
  unfold lowerFlatValues
  dsimp only
  rw [if_neg (Nat.not_lt.mpr hl)]
  exact lower_args hA hx h hn

/-- 건네기로 한 끝의 표시를 지운다 -/
theorem Chs.clr {cs : List (Chan Λ)} {W Wb : CW E.C G} {s : store} (h : Chs sts Os cs Wb M W s) (o : Nat) (es : List Nat) :
    Chs sts Os cs { Wb with V := Wb.V.clr o es } M { W with V := W.V.clr o es } s := by
  obtain ⟨f, ob, got, os, h1, h2, h3, h4, h5, h6, hnl, h7, rfl⟩ := h
  refine ⟨f, ob, got, os, h1, h2, ?_, h4, h5, h6, hnl, h7, ?_⟩
  · unfold HV.clr; split <;> exact h3
  · dsimp only; unfold HV.clr; split <;> rfl
end

section
variable {E : Env0} {K : Contracts} {G : Type} [Sy (WT G)] {I : CW E.C (WT G) → store → Prop} {Λ : Type} {sts : (Nat → Option Λ) → E.C.W} {Os : Chan Λ → Prop} {cs : List (Chan Λ)} {W Wb : CW E.C (WT G)} {s : store}
  {M : (Nat → List Val) → store → Prop} {cn : Canon} {r : CS} {Q : AnsP E.C G}

/-- 새로 태어난 쓰는 끝과 읽는 끝 -/
def bornW (st : Bool) (t : Option ValType) (h j : Nat) : End := { t := t, stream := st, readable := false, owned := true, other := some h, index := some j }
def bornR (st : Bool) (t : Option ValType) (g i : Nat) : End := { t := t, stream := st, readable := true, owned := true, other := some g, index := some i }

/-- **`stream.new`, `future.new`**: `c' g h i j`는 두 끝 `g`(쓰는 쪽), `h`(읽는 쪽)와 핸들 `j`, `i`로 태어난 채널이다 -/
theorem chs_new {st : Bool} {t : Option ValType} {c' : Nat → Nat → Nat → Nat → Chan Λ} (hW : Chs sts Os cs Wb M W s) (hr : Room E W) (hn : CanTrap E W ∨ Wb.V.n + 1 < TMAX)
    (hc : ∀ g h i j, (c' g h i j).a = g ∧ (c' g h i j).b = h ∧ Ln cs (c' g h i j).nd ∧ (c' g h i j).S none [] (bornW st t h j) (bornR st t g i))
    (hk : ∀ g h i j W', g ≠ h → 0 < i → i < 2 ^ 28 → 0 < j → j < 2 ^ 28 → i ≠ j → Wb.V.hd i = none → Wb.V.hd j = none →
      Chs sts Os (c' g h i j :: cs) { Wb with V := { Wb.V with hd := upd (upd Wb.V.hd i (some h)) j (some g), n := Wb.V.n + 2 } } M W' s → Q [(.i64, i ||| (j <<< 32))] r W' s) :
    EndsNewOk E K cn st t r W s Q := by
  obtain ⟨f, ob, got, os, h1, h2, h3, h4, h5, h6, hnl, h7, rfl⟩ := hW
  refine ⟨hr, ?_⟩
  unfold endsNewP
  refine u_new ntt_send fun h a1 => u_new ntt_send fun g a2 => ?_
  have hne : g ≠ h := by rintro rfl; simp [upd] at a2
  have a2 : ob g = none := by simpa [upd, hne] using a2
  have e0 : ∀ (V : HV) (x y : End), ({ ({ V with ob := upd V.ob h (some (.send y)) } : HV) with ob := upd (upd V.ob h (some (.send y))) g (some (.send x)) } : HV) = two V g h x y := by
    intro V x y
    refine hv_ext (fun _ => rfl) rfl (fun j => ?_) (fun _ => rfl) rfl rfl
    simp only [two, upd]
    by_cases h3 : j = g
    · subst h3; simp [hne]
    · simp [h3]
  dsimp only
  rw [show ∀ x y : End, ({ hd := Wb.V.hd, n := Wb.V.n, ob := upd (upd ob h (some (.send y))) g (some (.send x)), nb := Wb.V.nb, bp := Wb.V.bp, nw := Wb.V.nw, cq := Wb.V.cq, pr := Wb.V.pr } : HV) = two { Wb.V with ob := ob } g h x y from
    fun x y => e0 { Wb.V with ob := ob } x y]
  refine t_modE ?_
  refine u_hadd (hn.imp id fun h => by show Wb.V.n < TMAX; omega) fun i b1 b2 b3 => ?_
  show UWP K cn _ _ _ _ (two { Wb.V with ob := ob, hd := upd Wb.V.hd i (some h), n := Wb.V.n + 1 } g h _ _) _
  refine t_modE (u_hadd (hn.imp id fun h => h) fun j c1 c2 c3 => ?_)
  show UWP K cn _ _ _ _ (two { Wb.V with ob := ob, hd := upd (upd Wb.V.hd i (some h)) j (some g), n := Wb.V.n + 2 } g h _ _) _
  have c3 : upd Wb.V.hd i (some h) j = none := c3
  have hij : i ≠ j := by rintro rfl; simp [upd] at c3
  have c3 : Wb.V.hd j = none := by simpa [upd, Ne.symm hij] using c3
  obtain ⟨k1, k2, k0, k3⟩ := hc g h i j
  have hl : ∀ d ∈ cs ++ os, (∃ z, ob d.a = some z) ∧ ∃ z, ob d.b = some z := by
    intro d hd
    rcases List.mem_append.mp hd with hd | hd
    · exact (h4 d hd).ob
    · exact (h5 d hd).ob
  have cj := Chan.jn k3
  have fr : ∀ u, ob u = none → u ∉ ends (cs ++ os) := by
    intro u hu hm
    obtain ⟨d, hd, hm⟩ := mem_ends.mp hm
    obtain ⟨⟨x, e1⟩, y, e2⟩ := hl d hd
    rcases hm with rfl | rfl
    · rw [hu] at e1; cases e1
    · rw [hu] at e2; cases e2
  have hm : ∀ d ∈ cs ++ os, d.a ≠ (c' g h i j).a ∧ d.a ≠ (c' g h i j).b ∧ d.b ≠ (c' g h i j).a ∧ d.b ≠ (c' g h i j).b := by
    intro d hd
    rw [k1, k2]
    exact ⟨fun h => fr g a2 (mem_ends.mpr ⟨d, hd, .inl h.symm⟩), fun h' => fr h a1 (mem_ends.mpr ⟨d, hd, .inl h'.symm⟩), fun h => fr g a2 (mem_ends.mpr ⟨d, hd, .inr h.symm⟩), fun h' => fr h a1 (mem_ends.mpr ⟨d, hd, .inr h'.symm⟩)⟩
  have hD : Dj (c' g h i j :: (cs ++ os)) := by
    show (ends (c' g h i j :: (cs ++ os))).Nodup
    rw [ends_none cj, k1, k2, List.nodup_cons, List.nodup_cons, List.mem_cons]
    exact ⟨fun h' => h'.elim hne (fr g a2), fr h a1, h1⟩
  have gh : got h = [] := h7.1 h fun d hd h' => (hm d (List.mem_append_left _ hd)).2.2.2 (h'.symm.trans k2.symm)
  have fe : f = upd f (c' g h i j).b (f (c' g h i j).b) := (upd_self rfl).symm
  refine t_modO hne (.ret ?_)
  refine hk g h i j _ hne b1 b2 c1 c2 hij b3 c3 ⟨f, upd (upd ob g (some (.send (bornW st t h j)))) h (some (.send (bornR st t g i))), got, os, hD, h2, ?_, fun d hd => ?_, fun d hd => ?_, fun u x hu hx => ?_, hnl.add k0.app, ⟨fun u hu => h7.1 u fun d hd => hu d (List.mem_cons_of_mem _ hd), h7.2⟩, rfl⟩
  · exact (h3.born a2 (.inl ⟨_, rfl⟩)).born (by simp only [upd, if_neg (Ne.symm hne)]; exact a1) (.inl ⟨_, rfl⟩)
  · rcases List.mem_cons.mp hd with rfl | hd
    · refine .of ⟨bornW st t h j, bornR st t g i, by rw [k1]; simp [upd, hne], by rw [k2]; simp [upd], ?_⟩
      rw [k2, gh, show f h = none from hnl.1 h fun d hd e => fr h a1 (mem_ends.mpr ⟨d, hd, .inr e⟩)]; exact k3
    · have := (h4 d hd).set (l := f (c' g h i j).b) (x := some (.send (bornW st t h j))) (y := some (.send (bornR st t g i))) (hm d (List.mem_append_left _ hd))
      rw [← fe, k1, k2] at this; exact this
  · have := (h5 d hd).set (l := f (c' g h i j).b) (x := some (.send (bornW st t h j))) (y := some (.send (bornR st t g i))) (hm d (List.mem_append_right _ hd))
    rw [← fe, k1, k2] at this; exact this
  · have hu : u ∉ (c' g h i j).a :: (c' g h i j).b :: ends (cs ++ os) := by rw [← ends_none cj]; exact hu
    rw [k1, k2, List.mem_cons, List.mem_cons, not_or, not_or] at hu
    simp only [upd, if_neg hu.1, if_neg hu.2.1] at hx
    exact h6 u x hu.2.2 hx

/-- **끝 하나를 `task.return`으로 건넨다**: 채널 `c`가 `c1`이 되고, 명세의 상태는 `sts'`로 적힌다 -/
theorem chs_ret {c0 : Canon} {i : Nat} {a : CoreValType} {st : Bool} {t : Option ValType} {rts : List ValType} {v : Nat → Val} {sts' : (Nat → Option Λ) → E.C.W} {c c1 : Chan Λ}
    (hw : NwOk E sts' Os) (ho : OsOk E K (WT G) sts' Wb.V.pr Os) (hc : ∀ d ∈ c1 :: cs, d.Ok E K (WT G) sts' Wb.V.pr M) (hty : rts = [if st then .stream t else .future t] ∧ v = if st then .stream else .future)
    (hrt : ValType.beqList rts r.ex.ft.result = true) (hft : r.ex.ft.result = rts)
    (h1 : r.ex.canon.cx.async_ = true ∧ c0.cx.stringEncoding = r.ex.canon.cx.stringEncoding ∧ c0.cx.mem = r.ex.canon.cx.mem) (ha : a = .i32)
    (hn : ∀ f, Wb.nt < TMAX ∨ E.C.ok (sts f) .trap) (hn' : ∀ f, Wb.nt < TMAX ∨ E.C.ok (sts' f) .trap) (hh : Wb.V.hd i = some c.b)
    (hW : Chs sts Os (c :: cs) Wb M W s) (hrf : r.ret = false) (hnb : Wb.V.nb r.task = 0) (hso : r.solo = true)
    (hj : c.J = none) (hca : c1.a = c.a) (hcb : Cb c c1) {l1 : Option Λ} (hS : ∀ l g x y, c.S l g x y → EndOk y st t ∧ c1.S l1 g x { y with owned := false, index := none })
    (hok : ∀ f, (∃ g x y, c.S (f c.b) g x y) → E.C.ok (sts f) (.ret (r.task + 1) [v c.b]) ∧ E.C.next (sts f) (.ret (r.task + 1) [v c.b]) = sts' (upd f c.b l1))
    (hk : ∀ W s, Chs sts' Os (c1 :: cs) { Wb with V := { Wb.V with hd := upd Wb.V.hd i none, n := Wb.V.n - 1 } } M W s → Q [] { r with ret := true } W s) :
    TaskRetOk E K cn rts c0 [(a, i)] r W s Q := by
  subst ha
  obtain ⟨rfl, rfl⟩ := hty
  obtain ⟨f, ob, got, os, g1, g2, g3, g4, g5, g6, hnl, g7, rfl⟩ := hW
  obtain ⟨x, y, a1, a2, a3⟩ := (g4 c (List.mem_cons_self ..)).e hj
  obtain ⟨b1, b2⟩ := hS _ _ _ _ a3
  have hok := hok f ⟨_, x, y, a3⟩
  have hne := g1.head.1 hj
  refine ⟨h1.1, hrt, h1.2.1, h1.2.2, hn f, ?_⟩
  rw [hft]
  -- 핸들을 떼고 나면
  have fin : ∀ V2 : HV, V2 = two { Wb.V with ob := ob, hd := upd Wb.V.hd i none, n := Wb.V.n - 1 } c.a c.b x { y with owned := false, index := none } →
      Trn E K { ({ Wb with w := sts f, V := V2 } : CW E.C (WT G)) with w := E.C.next (sts f) (.ret (r.task + 1) [(if st then Val.stream else Val.future) c.b]) } s fun W3 s3 => Q [] { r with ret := true } (W3.rtS r) s3 := by
    rintro _ rfl
    refine ⟨Chs sts' Os (c1 :: cs) { Wb with V := { Wb.V with hd := upd Wb.V.hd i none, n := Wb.V.n - 1 } } M,
      chs_moves (Wb := { Wb with V := { Wb.V with hd := upd Wb.V.hd i none, n := Wb.V.n - 1 } }) hw ho hc hn', ?_, fun W3 s3 h3 => by dsimp only; rw [CW.rtS_solo hso]; exact hk _ _ h3⟩
    rw [hok.2]
    have hf : ∀ d ∈ cs ++ os, ∀ g, d.At f ob g → d.At (upd f c.b l1) ob g := by
      intro d hd g h
      exact h.keep rfl rfl (by simp [upd, (g1.ne hd).2.2.2])
    exact chs_set (sts := sts') (f := upd f c.b l1) (Wb := { Wb with V := { Wb.V with hd := upd Wb.V.hd i none, n := Wb.V.n - 1 } }) g1 g2 g3 (fun d hd => hf d (List.mem_append_left _ hd) _ (g4 d (List.mem_cons_of_mem _ hd))) (fun d hd => hf d (List.mem_append_right _ hd) _ (g5 d hd)) g6 (hnl.set (List.mem_cons_self ..)) a1 a2 hca hcb (by rw [show upd f c.b l1 c.b = l1 by simp [upd]]; exact b2) g7.1 (by rw [upd_self rfl]; exact g7.2) _ rfl
  have hvv : ∀ V2 : HV, V2 = ({ Wb.V with ob := upd ob c.b (some (.send { y with owned := false, index := none })), hd := upd Wb.V.hd i none, n := Wb.V.n - 1 } : HV) → V2 = two { Wb.V with ob := ob, hd := upd Wb.V.hd i none, n := Wb.V.n - 1 } c.a c.b x { y with owned := false, index := none } := by
    rintro _ rfl
    refine hv_ext (fun _ => rfl) rfl (fun j => ?_) (fun _ => rfl) rfl rfl
    simp only [two, upd]
    by_cases hj : j = c.b
    · simp [hj]
    · by_cases hj' : j = c.a
      · subst hj'; simp [hj, a1]
      · simp [hj, hj']
  cases st with
  | true =>
    unfold liftFlatValues
    dsimp only
    rw [if_neg (by simp [flattenTypes, flattenType, MAX_FLAT_PARAMS])]
    simp only [if_true]
    rw [List.mapM_cons, List.mapM_nil]
    unfold liftFlat
    show UWP K cn _ _ _ (Prog.bind (Prog.bind (Prog.bind (handleOp (.liftStream t i)) _) _) _) _ s
    rw [prog_assoc, prog_assoc]
    refine UWP.op (fun o V2 => c.b = o ∧ V2 = two { Wb.V with ob := ob, hd := upd Wb.V.hd i none, n := Wb.V.n - 1 } c.a c.b x { y with owned := false, index := none }) ⟨c.b, y, hh, a2, b1, rfl, hvv _ rfl⟩ ?_
    rintro _ _ ⟨rfl, hv2⟩
    refine .ret ?_
    exact ⟨by rw [CS.rt_solo hso]; exact hrf, by rw [hv2]; exact hnb, hok.1, fin _ hv2⟩
  | false =>
    unfold liftFlatValues
    dsimp only
    rw [if_neg (by simp [flattenTypes, flattenType, MAX_FLAT_PARAMS])]
    simp only [Bool.false_eq_true, if_false]
    rw [List.mapM_cons, List.mapM_nil]
    unfold liftFlat
    show UWP K cn _ _ _ (Prog.bind (Prog.bind (Prog.bind (handleOp (.liftFuture t i)) _) _) _) _ s
    rw [prog_assoc, prog_assoc]
    refine UWP.op (fun o V2 => c.b = o ∧ V2 = two { Wb.V with ob := ob, hd := upd Wb.V.hd i none, n := Wb.V.n - 1 } c.a c.b x { y with owned := false, index := none }) ⟨c.b, y, hh, a2, b1, rfl, hvv _ rfl⟩ ?_
    rintro _ _ ⟨rfl, hv2⟩
    refine .ret ?_
    exact ⟨by rw [CS.rt_solo hso]; exact hrf, by rw [hv2]; exact hnb, hok.1, fin _ hv2⟩

/-- **스칼라와 끝이 섞인 인자를 받는 콜백 export의 호출**. `W`는 인자의 끝들을 건네기로 표시한 세상이다. -/
theorem enter_chs {e : Export} {cb : String} (h1 : e.ft.async_ = true) (h2 : e.canon.cx.async_ = true) (h3 : e.canon.callback = some cb) (h4 : e.ft.params.length ≤ 16)
    {args : List Val} {cl : List (InCh Λ)} (hA : ArgsC e.ft.params args cl) (hx : ∀ x ∈ cl, x.Ok) (hr : r.ex = e) (hr1 : Room E W)
    (hw : NwOk E sts Os) (ho : OsOk E K (WT G) sts Wb.V.pr Os) (hc : ∀ c ∈ cl.map (·.c) ++ cs, c.Ok E K (WT G) sts Wb.V.pr M) (hn : ∀ f, Wb.nt < TMAX ∨ E.C.ok (sts f) .trap)
    (hT : (∀ f, E.C.ok (sts f) .trap) ∨ Wb.V.n + cl.length ≤ TMAX) (hW : Chs sts Os (cl.map (·.c) ++ cs) Wb M { W with nt := W.nt + 1, ex := some (r.task + 2) } s)
    (hk : ∀ is W' s', FrC cl is Wb.V.hd → Chs sts Os (insC cl is cs) { Wb with V := ({ Wb.V with hd := hdC cl is Wb.V.hd, n := Wb.V.n + cl.length } : HV).clr r.task (cl.map (·.c.a)) } M W' s' →
      CoreC E K I e.core (coreA e.ft.params args is) r W' s' (Back1 E K I)) : EnterOk E K I r args W s := by
  useI E.I, noHost
  subst hr
  have he : Exc r.ex = true := by unfold Exc; rw [h1, h3]; simp
  refine ⟨hr1, ?_⟩
  unfold BodyOk
  dsimp only
  rw [he, if_pos rfl]
  refine ⟨_, chs_moves hw ho hc hn, hW, fun W1 s1 hp1 => ⟨hp1.room hn, ?_⟩⟩
  have e1 : (flattenFunctype { r.ex.canon.cx with direction := .lift, scope := r.task } r.ex.ft).params = flattenTypes { r.ex.canon.cx with direction := .lower, scope := r.task } r.ex.ft.params := by
    unfold flattenFunctype
    dsimp only
    rw [if_neg (by rw [h2]; simp)]
    exact if_neg (by rw [show Opts.reverseDirection { r.ex.canon.cx with direction := .lift, scope := r.task } = { r.ex.canon.cx with direction := .lower, scope := r.task } from rfl, args_len hA]; exact Nat.not_lt.mpr h4)
  rw [e1, args_ends hA]
  have hl : (flattenTypes { r.ex.canon.cx with direction := .lower, scope := r.task } r.ex.ft.params).length ≤ MAX_FLAT_PARAMS := by rw [args_len hA]; exact h4
  refine (lower_argv (cx := { r.ex.canon.cx with direction := .lower, scope := r.task }) hl hA hx hp1 (hT.imp (fun h => by obtain ⟨f, _, _, _, -, -, -, -, -, -, -, -, rfl⟩ := hp1; exact h f) id)).mono ?_
  rintro flat V2 s2 ⟨rfl, is, k1, k2, k3⟩ vs hv
  rw [k1 vs hv]
  refine (hk is _ _ k2 (k3.clr r.task (cl.map (·.c.a)))).mono fun _ _ _ _ _ _ _ h rs hrs => ?_
  rw [if_neg (by rw [h2]; simp), h3]
  exact h.rs rs hrs
end
end Jeongbon.Assemble.React
