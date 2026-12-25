import Jeongbon.Assemble.ReactNO

/-!
# 호출이 들어오고 콜백이 깨어난다 (무신뢰, design.md 8.12.1의 2)

- `grabs`: 바깥이 건넨 끝마다 그 채널을 찾아 인자의 채널로 본다.
- `Bk.push`, `Bk.pop`: 줄을 서고 줄에서 나온다. `enter_run`: 인자를 내리고 코어를 부른다.
- `run_wset`, `run_wsnew`, `run_wsdrop`, `run_join`, `run_unjoin`: `waitable-set`.
- `rinv_cf`: 컴포넌트가 코어 함수마다의 의무(`CfFn`)를 다하면 `RInv`.
-/

set_option linter.unusedSectionVars false

namespace Jeongbon.Assemble.React.Multi
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Logic.Conc Jeongbon.Wasm.ScDrf Jeongbon.Rules Jeongbon.Abi Jeongbon.Decode Jeongbon.Assemble Jeongbon.Valid Jeongbon.Lib

section
variable {E : Env0} {K : Contracts} {G : Type} [Sy G] {Λ : Type} {sts : (Nat → Option Λ) → E.C.W} {Os : Chan Λ → Prop} {cs : List (Chan Λ)} {c c' : Chan Λ} {W Wb : CW E.C G} {s : store} {M : (Nat → List Val) → store → Prop}

/-- 아는 채널의 두 끝 -/
theorem chs_at (h : Chs sts Os cs Wb M W s) (hc : c ∈ cs) (hj : c.J = none) : ∃ f g x y, W.w = sts f ∧ W.V.ob c.a = some (.send x) ∧ W.V.ob c.b = some (.send y) ∧ c.S (f c.b) g x y := by
  obtain ⟨f, ob, got, os, h1, h2, h3, h4, h5, h6, hnl, h7, rfl⟩ := h
  obtain ⟨x, y, a, b, c⟩ := (h4 c hc).e hj
  exact ⟨f, _, x, y, rfl, a, b, c⟩

/-- 맡긴 일의 모습 -/
theorem chs_atJ {J : Option Λ → List Val → SubtaskObj → Prop} (h : Chs sts Os cs Wb M W s) (hc : c ∈ cs) (hj : c.J = some J) : ∃ f g x, W.w = sts f ∧ W.V.ob c.b = some (.subtask x) ∧ J (f c.b) g x := by
  obtain ⟨f, ob, got, os, h1, h2, h3, h4, h5, h6, hnl, h7, rfl⟩ := h
  obtain ⟨x, a, b⟩ := (h4 c hc).s hj
  exact ⟨f, _, x, rfl, a, b⟩

/-- 끝이 있는 자리의 채널은 맡긴 일이 아니다 -/
theorem chs_isE (h : Chs sts Os cs Wb M W s) (hc : c ∈ cs) {o : Nat} (ho : o = c.a ∨ o = c.b) {z : End} (hz : W.V.ob o = some (.send z)) : c.J = none := by
  cases hj : c.J with
  | none => rfl
  | some J =>
    obtain ⟨f, g, x, -, a, -⟩ := chs_atJ h hc hj
    rw [Chan.ab hj, or_self] at ho; subst ho
    exact absurd (hz.symm.trans a) (by simp)

/-- 끝도 일도 아닌 자리 -/
def Pl (z : Option Obj) : Prop := (∀ x, z ≠ some (.send x)) ∧ ∀ x, z ≠ some (.subtask x)

/-- 끝도 일도 아닌 객체를 바꾼다 -/
theorem chs_obj (h : Chs sts Os cs Wb M W s) {w : Nat} (hw : Pl (W.V.ob w)) {z : Option Obj} (hz : Pl z) {hd : Nat → Option Nat} {n : Nat} :
    Chs sts Os cs { Wb with V := { Wb.V with hd := hd, n := n, ob := upd Wb.V.ob w z } } M { W with V := { W.V with hd := hd, n := n, ob := upd W.V.ob w z } } s := by
  obtain ⟨f, ob, got, os, h1, h2, h3, h4, h5, h6, hnl, h7, rfl⟩ := h
  have ha : ∀ {l : List (Chan Λ)} {gt : Chan Λ → List Val}, (∀ c ∈ l, c.At f ob (gt c)) → ∀ c ∈ l, c.At f (upd ob w z) (gt c) := by
    intro l gt h c hc
    have hA := h c hc
    have e : c.a ≠ w ∧ c.b ≠ w := by
      cases hj : c.J with
      | none => obtain ⟨x, y, a, b, -⟩ := hA.e hj; exact ⟨fun e => hw.1 x (e ▸ a), fun e => hw.1 y (e ▸ b)⟩
      | some J => obtain ⟨x, a, -⟩ := hA.s hj; rw [Chan.ab hj]; exact ⟨fun e => hw.2 x (e ▸ a), fun e => hw.2 x (e ▸ a)⟩
    exact hA.keep (by simp only [upd, if_neg e.1]) (by simp only [upd, if_neg e.2]) rfl
  refine ⟨f, upd ob w z, got, os, h1, h2, fun u => ?_, ha (gt := fun c => got c.b) h4, ha (gt := fun _ => []) h5, fun u x hu hx => ?_, hnl, h7, rfl⟩
  · simp only [upd]
    by_cases hu : u = w
    · simp [hu]
    · simp only [if_neg hu]; exact h3 u
  · simp only [upd] at hx
    split at hx
    · cases x with
      | send x => exact (hz.1 x hx).elim
      | subtask x => exact (hz.2 x hx).elim
      | _ => trivial
    · exact h6 u x hu hx

/-- 끝도 일도 아닌 객체는 바탕에서도 그대로다 -/
theorem chs_base (h : Chs sts Os cs Wb M W s) {w : Nat} (hw : Pl (W.V.ob w)) : W.V.ob w = Wb.V.ob w := by
  obtain ⟨f, ob, got, os, h1, h2, h3, h4, h5, h6, hnl, h7, rfl⟩ := h
  rcases h3 w with h | ⟨-, ⟨y, h⟩ | ⟨y, h⟩⟩
  · exact h
  · exact (hw.1 y h).elim
  · exact (hw.2 y h).elim
theorem chs_wset (h : Chs sts Os cs Wb M W s) {w : Nat} {es : List Nat} {k : Nat} (hw : Wb.V.ob w = some (.wset es k)) : W.V.ob w = some (.wset es k) := by
  obtain ⟨f, ob, got, os, h1, h2, h3, h4, h5, h6, hnl, h7, rfl⟩ := h
  rcases h3 w with h | ⟨h, -⟩
  · exact h.trans hw
  · rw [hw] at h; rcases h with h | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h

/-- 성분 쪽 끝을 바꾼다 -/
theorem chs_setA (h : Chs sts Os (c :: cs) Wb M W s) {x : End} (hx : W.V.ob c.a = some (.send x)) (ha : c'.a = c.a) (hb : Cb c c') {x' : End} (hS : ∀ l g y, c.S l g x y → c'.S l g x' y) :
    Chs sts Os (c' :: cs) Wb M { W with V := { W.V with ob := upd W.V.ob c.a (some (.send x')) } } s := by
  obtain ⟨f, ob, got, os, h1, h2, h3, h4, h5, h6, hnl, h7, rfl⟩ := h
  have hj : c.J = none := by
    cases hj : c.J with
    | none => rfl
    | some J =>
      obtain ⟨z, e, -⟩ := (h4 c (List.mem_cons_self ..)).s hj
      rw [← Chan.ab hj] at e
      exact absurd (hx.symm.trans e) (by simp)
  obtain ⟨x0, y, a1, a2, a3⟩ := (h4 c (List.mem_cons_self ..)).e hj
  obtain rfl : x0 = x := by rw [show ob c.a = some (.send x) from hx] at a1; cases a1; rfl
  refine chs_set (sts := sts) (Wb := Wb) (c' := c') (g' := got c.b) h1 h2 h3 (fun d hd => h4 d (List.mem_cons_of_mem _ hd)) h5 h6 hnl a1 a2 ha hb (hS _ _ _ a3) h7.1 (by rw [upd_self rfl]; exact h7.2) _ ?_
  refine hv_ext (fun _ => rfl) rfl (fun j => ?_) (fun _ => rfl) rfl rfl
  have hne := h1.head.1 hj
  simp only [two, upd]
  by_cases e : j = c.b
  · subst e; simp [Ne.symm hne, a2]
  · simp [e]
end

/-- 인자마다 온 새 핸들 -/
def hsC {Λ : Type} : List (InCh Λ) → List Nat → List (Nat × Nat) → List (Nat × Nat)
  | x :: cl, i :: is, hs => hsC cl is ((i, x.c.a) :: hs)
  | _, _, hs => hs

section
variable {Λ : Type}
theorem hsC_app : ∀ {cl : List (InCh Λ)} {is : List Nat} {a b : List (Nat × Nat)}, hsC cl is (a ++ b) = hsC cl is a ++ b
  | [], _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | x :: cl, i :: is, a, b => by simp only [hsC]; rw [← List.cons_append]; exact hsC_app
theorem insC_app : ∀ {cl : List (InCh Λ)} {is : List Nat} {a b : List (Chan Λ)}, insC cl is (a ++ b) = insC cl is a ++ b
  | [], _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | x :: cl, i :: is, a, b => by simp only [insC]; rw [← List.cons_append]; exact insC_app
theorem insC_mem : ∀ {cl : List (InCh Λ)} {is : List Nat} {a : List (Chan Λ)} {c : Chan Λ}, c ∈ insC cl is a → c ∈ a ∨ ∃ x ∈ cl, ∃ i, c = x.c' i
  | [], _, _, _, h => .inl h
  | _ :: _, [], _, _, h => .inl h
  | x :: cl, i :: is, a, c, h => by
    rcases insC_mem (cl := cl) (is := is) h with h | ⟨y, h1, h2⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact .inr ⟨x, List.mem_cons_self .., i, rfl⟩
      · exact .inl h
    · exact .inr ⟨y, List.mem_cons_of_mem _ h1, h2⟩
theorem argsC_len : ∀ {ts : List ValType} {vs : List Val} {cl : List (InCh Λ)}, ArgsC ts vs cl → cl.length ≤ ts.length
  | _, _, _, .nil => Nat.le_refl _
  | _, _, _, .one _ _ h => Nat.le_succ_of_le (argsC_len h)
  | _, _, _, .stream h => Nat.succ_le_succ (argsC_len h)
  | _, _, _, .future h => Nat.succ_le_succ (argsC_len h)
theorem Hk.ins : ∀ {cl : List (InCh Λ)} {is : List Nat} {hs : List (Nat × Nat)} {hd : Nat → Option Nat} {n : Nat}, Hk hs hd n → FrC cl is hd → Hk (hsC cl is hs) (hdC cl is hd) (n + cl.length)
  | [], [], _, _, _, h, _ => h
  | [], _ :: _, _, _, _, _, h => h.elim
  | _ :: _, [], _, _, _, _, h => h.elim
  | x :: cl, i :: is, hs, hd, n, h, ⟨_, _, h1, h2⟩ => by
    have := Hk.ins (h.add (o := x.c.a) h1) h2
    simp only [List.length_cons]; rw [show n + (cl.length + 1) = n + 1 + cl.length by omega]; exact this
theorem FrC.lt : ∀ {cl : List (InCh Λ)} {is : List Nat} {hd : Nat → Option Nat}, FrC cl is hd → is.length = cl.length ∧ ∀ i ∈ is, 0 < i ∧ i < 2 ^ 28
  | [], [], _, _ => ⟨rfl, fun _ h => by cases h⟩
  | [], _ :: _, _, h => h.elim
  | _ :: _, [], _, h => h.elim
  | x :: cl, i :: is, hd, ⟨h1, h2, _, h3⟩ => by
    obtain ⟨a, b⟩ := FrC.lt h3
    refine ⟨by simp [a], fun j hj => ?_⟩
    rcases List.mem_cons.mp hj with rfl | hj
    · exact ⟨h1, h2⟩
    · exact b j hj
end

theorem prm_eq {V : HV} {t : Nat} {es : List Nat} (h : V.pr t = []) : V.prm t es = { V with pr := upd V.pr t es } := by
  unfold HV.prm; split
  · rename_i e; subst e; rw [upd_self h]
  · rfl
theorem clr_eq {V : HV} {t : Nat} {es : List Nat} (h : V.pr t = es) : V.clr t es = { V with pr := upd V.pr t [] } := by
  unfold HV.clr; split
  · rename_i e; subst e; rw [upd_self h]
  · rfl

theorem agC_one {Λ : Type} {Ag : Bool → Option ValType → InCh Λ → Prop} {t : ValType} (h : isOne t) {ts : List ValType} {cl : List (InCh Λ)} : AgC Ag (t :: ts) cl = AgC Ag ts cl := by
  cases t <;> first | rfl | (simp [isOne] at h)

/-- 건넨 끝의 객체 -/
theorem typed_end {hs : HState} {st : Bool} {t : Option ValType} {v : Val} (h : Typed hs (if st then .stream t else .future t) v) : ∃ e, v = (if st then .stream e else .future e) ∧ OutsideEnd hs st t e := by
  cases st
  · cases h with
    | special h _ => exact (h rfl).elim
    | int _ h => simp [intRange] at h
    | future _ e h => exact ⟨e, rfl, h⟩
  · cases h with
    | special h _ => exact (h rfl).elim
    | int _ h => simp [intRange] at h
    | stream _ e h => exact ⟨e, rfl, h⟩

theorem given_cons {hs : HState} {t : ValType} {ts : List ValType} {vs : List Val} (h : Given hs (t :: ts) vs) : ∃ v vs', vs = v :: vs' ∧ Typed hs t v ∧ Given hs [t] [v] ∧ Given hs ts vs' ∧ (∀ o ∈ Val.ends v, o ∉ Val.endsList vs') := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  match vs, h1 with
  | v :: vs, h1 =>
    have e : Val.endsList (v :: vs) = Val.ends v ++ Val.endsList vs := by simp [Val.endsList]
    rw [e] at h3 h4
    have h0 := h2 0 (by simp) (by simp)
    obtain ⟨n1, n2, n3⟩ := List.nodup_append.mp h3
    refine ⟨v, vs, rfl, h0, ⟨⟨rfl, fun i a b => ?_⟩, by simpa [Val.endsList] using n1, fun o ho => h4 o ?_⟩, ⟨⟨by simpa using h1, fun i a b => ?_⟩, n2, fun o ho => h4 o (List.mem_append_right _ ho)⟩, fun o h5 h6 => n3 o h5 o h6 rfl⟩
    · obtain rfl : i = 0 := by simp at a; exact a
      exact h0
    · exact List.mem_append_left _ (by simpa [Val.endsList] using ho)
    · have := h2 (i + 1) (by simp; exact a) (by simp; exact b)
      simpa using this

theorem end_typed (E : Env0) {hs : HState} : ∀ {ts : List ValType} {vs : List Val} {o : Nat}, (∀ t ∈ ts, isArg t) → Given hs ts vs → o ∈ Val.endsList vs → ∃ st u, OutsideEnd hs st u o
  | [], vs, o, _, hg, h => by
    obtain rfl : vs = [] := List.length_eq_zero_iff.mp hg.1.1
    simp [Val.endsList] at h
  | t :: ts, vs, o, ht, hg, h => by
    useI E.I, noHost
    obtain ⟨v, vs, rfl, g1, g2, g3, g4⟩ := given_cons hg
    have e : Val.endsList (v :: vs) = Val.ends v ++ Val.endsList vs := by simp [Val.endsList]
    rw [e] at h
    rcases List.mem_append.mp h with h | h
    · rcases ht t (List.mem_cons_self ..) with h1 | ⟨u, rfl | rfl⟩
      · have := fits_ends (given_fits g2 (ones_plain (by simpa using h1)))
        have hv : v.ends = [] := by simpa [Val.endsList] using this
        rw [hv] at h; cases h
      · obtain ⟨o', rfl, hoe⟩ := typed_end (st := true) g1
        obtain rfl : o = o' := by simpa [Val.ends] using h
        exact ⟨_, _, hoe⟩
      · obtain ⟨o', rfl, hoe⟩ := typed_end (st := false) g1
        obtain rfl : o = o' := by simpa [Val.ends] using h
        exact ⟨_, _, hoe⟩
    · exact end_typed E (fun t h => ht t (List.mem_cons_of_mem _ h)) g3 h

/-- 스칼라만 받는 export의 인자에는 끝이 없다 -/
theorem given_none (E : Env0) {hs : HState} {ts : List ValType} {vs : List Val} (h : Given hs ts vs) (h1 : ts.all isOne) : Val.endsList vs = [] := by
  useI E.I, noHost
  exact fits_ends (given_fits h (ones_plain h1))

/-- `u32` 인자 -/
theorem fits_u32 {v : Val} (h : Fits AnyH .u32 v) : ∃ n : Nat, v = .int (n : Nat) ∧ n < 2 ^ 32 := by
  cases v with
  | int z => obtain ⟨h1, h2⟩ := h; exact ⟨z.toNat, by rw [Int.toNat_of_nonneg h1], by omega⟩
  | _ => exact h.elim

section
variable {E : Env0} {K : Contracts} {Λ X D U : Type} {cf : Cf E Λ X D U} {d d' : D} {m m' m1 : Mp} {ex : Option Nat} {Q : List (WT (Gh Λ X D U))} {calls calls' : Nat → Option X}
  {W Wb Wb' : CW E.C (WT (Gh Λ X D U))} {s : store} {t : Nat} {rs rs' : Rs Λ X} {c c1 cw : Chan Λ} {rest : List (Chan Λ)}

variable (K cf) in
/-- 인자의 채널이 갖추는 것 -/
def ArgOk (a : InCh Λ) : Prop := a.Ok ∧ (∀ d m rs, a.c.a ∈ rs.pr → Good K cf d m rs a.c) ∧ ∀ i d m rs, Good K cf d m rs (a.c' i)

/-- 끝 하나를 찾는다 -/
theorem grab1 (ho : CfOk K cf) {hs : HState} (hr : Rel W.V hs) {st : Bool} {t : Option ValType} {o : Nat} (hoe : OutsideEnd hs st t o) {cs : List (Chan Λ)} (hn : o ∉ ends cs) (hq : ∀ f, W.w = cf.sts d calls f → ¬ cf.Own (f o))
    (h : Chs (cf.sts d calls) cf.Os cs Wb m W s) : ∃ a : InCh Λ, a.c.a = o ∧ cf.Ag st t a ∧ ArgOk K cf a ∧ Chs (cf.sts d calls) cf.Os (a.c :: cs) Wb m W s := by
  useI E.I, noHost
  obtain ⟨z, h1, rfl, h3, h4, h5, h6⟩ := hoe
  have hz : W.V.ob o = some (.send z) := (hr.dead _ _ h1).resolve_right (fun h => h)
  obtain ⟨c, c1, c2, c3, f, x, y, c4, c5, c6, c7⟩ := h.grab hz h6 hn fun c hc => (ho.os d calls (fun _ => []) c hc).1
  rcases c2 with rfl | rfl
  · obtain rfl := c6 rfl
    obtain ⟨a, a1, a2, a3, a4, a5, a6, a7⟩ := ho.argA c _ _ _ t c1 c5 h3 h4 h5 h6
    refine ⟨a, a1, a4, ⟨a5, a6, a7⟩, c3.headI a1 a2 (fun l g x y hx hS => ?_) (Chan.jn c5)⟩
    rw [hz] at hx; cases hx; exact a3 _ _ _ hS
  · obtain rfl := c7 rfl
    exact (hq f c4 (ho.argB c _ _ _ c1 c5 h6 h3)).elim

/-- **인자의 끝을 모두 찾는다** -/
theorem grabs (ho : CfOk K cf) {hs : HState} (hr : Rel W.V hs) : ∀ {ts : List ValType} {vs : List Val} {cs : List (Chan Λ)}, (∀ t ∈ ts, isArg t) → Given hs ts vs → (∀ o ∈ Val.endsList vs, o ∉ ends cs) → (∀ f, W.w = cf.sts d calls f → ∀ o ∈ Val.endsList vs, ¬ cf.Own (f o)) →
    Chs (cf.sts d calls) cf.Os cs Wb m W s → ∃ cl, ArgsC ts vs cl ∧ AgC cf.Ag ts cl ∧ (∀ a ∈ cl, ArgOk K cf a) ∧ Chs (cf.sts d calls) cf.Os (cl.map (·.c) ++ cs) Wb m W s
  | [], vs, cs, _, hg, _, _, h => by
    obtain rfl : vs = [] := List.length_eq_zero_iff.mp hg.1.1
    exact ⟨[], .nil, rfl, (fun _ h => by cases h), h⟩
  | t :: ts, vs, cs, ht, hg, hn, hq, h => by
    useI E.I, noHost
    obtain ⟨v, vs, rfl, g1, g2, g3, g4⟩ := given_cons hg
    have e : Val.endsList (v :: vs) = Val.ends v ++ Val.endsList vs := by simp [Val.endsList]
    rw [e] at hn hq
    have ht' : ∀ t ∈ ts, isArg t := fun t h => ht t (List.mem_cons_of_mem _ h)
    -- 끝 하나를 찾고 나머지로 간다
    have key : ∀ (st : Bool) (u : Option ValType) (o : Nat), v.ends = [o] → OutsideEnd hs st u o → ∃ a cl, a.c.a = o ∧ cf.Ag st u a ∧ ArgsC ts vs cl ∧ AgC cf.Ag ts cl ∧ (∀ b ∈ a :: cl, ArgOk K cf b) ∧ Chs (cf.sts d calls) cf.Os ((a :: cl).map (·.c) ++ cs) Wb m W s := by
      intro st u o ev hoe
      rw [ev] at hn hq g4
      obtain ⟨a, rfl, a2, a3, a4⟩ := grab1 ho hr hoe (hn o (by simp)) (fun f hf => hq f hf o (by simp)) h
      have hne : ∀ o' ∈ Val.endsList vs, o' ∉ ends (a.c :: cs) := by
        intro o' ho' hm
        obtain ⟨c, hc, hoc⟩ := mem_ends.mp hm
        rcases List.mem_cons.mp hc with rfl | hc
        · rcases hoc with rfl | rfl
          · exact g4 _ (by simp) ho'
          · -- 쓰는 끝은 읽는 끝이 아니다
            obtain ⟨st', u', z, o1, o2, o3, o4, o5, o6⟩ := end_typed E ht' g3 ho'
            have hz : W.V.ob a.c.b = some (.send z) := (hr.dead _ _ o1).resolve_right (fun h => h)
            obtain ⟨f, g, x, y, b1, b2, b3, b4⟩ := chs_at a4 (List.mem_cons_self ..) (chs_isE a4 (List.mem_cons_self ..) (.inr rfl) hz)
            rw [hz] at b3; cases b3
            exact hq f b1 a.c.b (by simp [ho']) (((a3.2.1 d m { pr := [a.c.a] } (by simp)).1 _ _ _ _ b4).2 o6 o3)
        · exact hn o' (by simp [ho']) (mem_ends.mpr ⟨c, hc, hoc⟩)
      obtain ⟨cl, b1, b2, b3, b4⟩ := grabs ho hr ht' g3 hne (fun f hf o ho => hq f hf o (by simp [ho])) a4
      refine ⟨a, cl, rfl, a2, b1, b2, fun b hb => (List.mem_cons.mp hb).elim (fun e => e ▸ a3) (b3 b), b4.perm ?_⟩
      exact List.perm_middle
    rcases ht t (List.mem_cons_self ..) with h1 | ⟨u, rfl | rfl⟩
    · have hf : Fits AnyH t v := (given_fits g2 (ones_plain (by simpa using h1))).1
      have hv : v.ends = [] := by
        have := fits_ends (ts := [t]) (vs := [v]) ⟨hf, trivial⟩
        simpa [Val.endsList] using this
      rw [hv] at hn hq
      obtain ⟨cl, b1, b2, b3, b4⟩ := grabs ho hr ht' g3 (by simpa using hn) (by simpa using hq) h
      exact ⟨cl, .one h1 hf b1, by rw [agC_one h1]; exact b2, b3, b4⟩
    · obtain ⟨o, rfl, hoe⟩ := typed_end (st := true) g1
      obtain ⟨a, cl, rfl, b2, b3, b4, b5, b6⟩ := key true u o rfl hoe
      exact ⟨a :: cl, .stream b3, ⟨b2, b4⟩, b5, b6⟩
    · obtain ⟨o, rfl, hoe⟩ := typed_end (st := false) g1
      obtain ⟨a, cl, rfl, b2, b3, b4, b5, b6⟩ := key false u o rfl hoe
      exact ⟨a :: cl, .future b3, ⟨b2, b4⟩, b5, b6⟩

/-! ## 줄을 서고 들어온다 -/

/-- 호출 `f`가 줄 끝에 선다 -/
theorem Bk.push (h : Bk K cf d m ex [] Q calls Wb) {f : WT (Gh Λ X D U)} (hL : Wb.L (f.r.task + 2) = none) (hs : Slpg K cf d m ex f) (hl : lv f = false) (hh : f.g.rs.hs = [] ∧ f.g.rs.ws = []) {nw : Nat} :
    Bk K cf d m ex [] (f :: Q) (upd calls (f.r.task + 1) f.g.rs.x) { Wb with V := { Wb.V with nw := nw, pr := upd Wb.V.pr f.r.task f.g.rs.pr }, L := upd Wb.L (f.r.task + 2) (some f) } := by
  have ht : ∀ g ∈ Q, g.r.task ≠ f.r.task := fun g hg he => by have := h.L g hg; rw [he, hL] at this; cases this
  have ht' : ∀ a ∈ Q.map kv, a.1 ≠ f.r.task := by
    intro a ha; obtain ⟨g, hg, rfl⟩ := List.mem_map.mp ha; exact ht g hg
  refine ⟨?_, ?_, List.nodup_cons.mpr ⟨fun hm => ?_, h.tk⟩, fun a ha => ?_, fun a ha => ?_, fun u hu => ?_, fun g hg => ?_, fun i g hg => ?_, ?_, h.exv, h.q0, fun g hg => ?_, (fun a ha => by cases ha), h.fit⟩
  · show Hk (f.g.rs.hs ++ _) _ _; rw [hh.1]; exact h.hk
  · show Sk (f.g.rs.ws ++ _) _; rw [hh.2]; exact h.sk
  · obtain ⟨a, ha, e⟩ := List.mem_map.mp hm; exact ht' a ha e
  · rcases List.mem_cons.mp ha with rfl | ha
    · simp [kv, upd]
    · have := ht' a ha
      simp only [upd]; rw [if_neg (by omega)]; exact h.xs a ha
  · rcases List.mem_cons.mp ha with rfl | ha
    · simp [kv, upd]
    · simp only [upd, if_neg (ht' a ha)]; exact h.pr a ha
  · have h1 : u ≠ f.r.task := hu (kv f) (List.mem_cons_self ..)
    simp only [upd, if_neg h1]; exact h.prn u fun a ha => hu a (List.mem_cons_of_mem _ ha)
  · rcases List.mem_cons.mp hg with rfl | hg
    · simp [upd]
    · have := ht g hg
      simp only [upd]; rw [if_neg (by omega)]; exact h.L g hg
  · simp only [upd] at hg
    split at hg
    · cases hg; exact ⟨List.mem_cons_self .., ‹_›⟩
    · exact ⟨List.mem_cons_of_mem _ (h.Ln i g hg).1, (h.Ln i g hg).2⟩
  · rw [List.filter_cons, if_neg (by rw [hl]; decide)]; exact h.nt
  · rcases List.mem_cons.mp hg with rfl | hg
    · exact hs
    · exact h.slp g hg

/-- 줄을 섰던 호출이 들어온다 -/
theorem Bk.pop {f : WT (Gh Λ X D U)} (h : Bk K cf d m none [] (f :: Q) calls Wb) (hl : lv f = false) (hgd : ∀ c ∈ f.g.rs.cs, Good K cf d m f.g.rs c) {nw : Nat} :
    Bk K cf d m (some (f.r.task + 2)) [(f.r.task, f.g.rs)] Q calls { Wb with V := { Wb.V with nw := nw }, L := upd Wb.L (f.r.task + 2) none, nt := Wb.nt + 1, ex := some (f.r.task + 2) } := by
  have ht : ∀ g ∈ Q, g.r.task ≠ f.r.task := fun g hg he => (List.nodup_cons.mp h.tk).1 (List.mem_map.mpr ⟨kv g, List.mem_map.mpr ⟨g, hg, rfl⟩, he⟩)
  refine ⟨h.hk, h.sk, h.tk, h.xs, h.pr, h.prn, fun g hg => ?_, fun i g hg => ?_, ?_, rfl, h.q0, fun g hg => ?_, fun a ha => ?_, h.fit⟩
  · have := ht g hg
    simp only [upd]; rw [if_neg (by omega)]; exact h.L g (List.mem_cons_of_mem _ hg)
  · simp only [upd] at hg
    split at hg
    · cases hg
    · obtain ⟨h1, h2⟩ := h.Ln i g hg
      rcases List.mem_cons.mp h1 with rfl | h1
      · exact (‹¬ _› h2).elim
      · exact ⟨h1, h2⟩
  · have := h.nt; rw [List.filter_cons, if_neg (by rw [hl]; decide)] at this; simp only [this, List.length_cons, List.length_nil]; omega
  · have h1 := h.slp g (List.mem_cons_of_mem _ hg)
    refine ⟨h1.1, h1.2.1, ?_⟩
    have h2 := h1.2.2
    split at h2
    · exact h2
    · cases h2.1
    · exact h2
    · exact h2
    · exact h2
  · obtain rfl := List.mem_singleton.mp ha
    exact hgd

variable (K cf) in
/-- **코어 함수가 할 일**: 들어온 호출과 콜백 -/
structure CfFn : Prop where
  core : ∀ nm e, E.C.iface.exports nm = some e → ∀ d t args cl is x W s, cf.En nm args cl x → ArgsC e.ft.params args cl → AgC cf.Ag e.ft.params cl → is.length = cl.length → (∀ i ∈ is, 0 < i ∧ i < 2 ^ 28) →
    Run K cf d (cf.M d) t { hs := hsC cl is [], cs := insC cl is [], x := some x } W s → CoreC E K (Inv K cf) e.core (coreA e.ft.params args is) { task := t, ex := e } W s (Back1 E K (Inv K cf))
  /-- 기다리던 `waitable-set`에서 사건이 왔다 -/
  set : ∀ nm e cb, E.C.iface.exports nm = some e → e.canon.callback = some cb → ∀ d g r w es n ws W s, cf.par = true → cf.Fk d ⟨g, r, .set w⟩ → r.ex = e → r.me = none → r.solo = true → g.rs.ws = (w, es, n) :: ws →
    Run K cf d (cf.M d) r.task { g.rs with ws := (w, es, n - 1) :: ws } W s →
    ∀ o ∈ es, TakeEv W.V (CanTrap E W) (· = r.task) o fun ev V => CoreC E K (Inv K cf) cb [i32c ev.1, i32c ev.2.1, i32c ev.2.2] r { W with V := V } s (Back1 E K (Inv K cf))
  /-- 양보했다가 돌아왔다 -/
  yld : ∀ nm e cb, E.C.iface.exports nm = some e → e.canon.callback = some cb → ∀ d g r W s, cf.par = true → cf.Fk d ⟨g, r, .yield⟩ → r.ex = e → r.me = none → r.solo = true → Run K cf d (cf.M d) r.task g.rs W s →
    CoreC E K (Inv K cf) cb [i32c EventCode.NONE, i32c 0, i32c 0] r W s (Back1 E K (Inv K cf))

/-- **인자를 내리고 코어를 부른다** -/
theorem enter_run (ho : CfOk K cf) (hf : CfFn K cf) {nm : String} {e : Export} (hx : E.C.iface.exports nm = some e) {args : List Val} {cl : List (InCh Λ)} {x : X} (h1 : cf.En nm args cl x) (h2 : ArgsC e.ft.params args cl) (h3 : AgC cf.Ag e.ft.params cl) (h4 : ∀ a ∈ cl, ArgOk K cf a)
    (hW : Wd K cf d (cf.M d) (some (t + 2)) [(t, { cs := cl.map (·.c), pr := cl.map (·.c.a), x := some x })] Q calls { W with nt := W.nt + 1, ex := some (t + 2) } s) (hr1 : Room E W) :
    EnterOk E K (Inv K cf) { task := t, ex := e } args W s := by
  useI E.I, noHost
  have hcb := ho.exps _ _ hx
  obtain ⟨cb, hcb3⟩ := hcb.cb
  obtain ⟨Wb, b1, b2⟩ := hW
  have hR : ([(t, ({ cs := cl.map (·.c), pr := cl.map (·.c.a), x := some x } : Rs Λ X))] = [] ∨ ∃ t' rs', [(t, ({ cs := cl.map (·.c), pr := cl.map (·.c.a), x := some x } : Rs Λ X))] = [(t', rs')] ∧ some (t + 2) = some (t' + 2)) := .inr ⟨_, _, rfl, rfl⟩
  refine enter_chs (cs := (Q.map kv).flatMap fun a : Nat × Rs Λ X => a.2.cs) (sts := cf.sts d calls) (M := cf.M d) (Wb := Wb) hcb.as hcb.cx hcb3 hcb.len h2 (fun a ha => (h4 a ha).1) rfl hr1 (ho.nw _ _) (ho.os _ _ _) (fun c hc => b1.goods c hc) (b1.room ho hR) ?_ b2 ?_
  · cases hp : cf.par with
    | true =>
      have e2 : cl.length ≤ e.ft.params.length := argsC_len h2
      have := hcb.len
      rcases Nat.lt_or_ge (Wb.V.n + cl.length) TMAX with h6 | h6
      · exact .inr (Nat.le_of_lt h6)
      · exact .inl fun f => (b1.seats ho (k := cl.length) (by show 0 + cl.length ≤ _; omega) hp f).elim id fun h => by omega
    | false =>
      refine .inr ?_
      have e1 := (b1.few1 hp).2
      have e2 : cl.length ≤ e.ft.params.length := argsC_len h2
      have := hcb.len
      have : (16 : Nat) ≤ TMAX := by decide
      simp only [List.length_nil] at e1
      omega
  · intro is W' s' k1 k2
    obtain ⟨k3, k4⟩ := FrC.lt k1
    refine hf.core _ _ hx d t args cl is x W' s' h1 h2 h3 k3 k4 ⟨Q, calls, { Wb with V := ({ Wb.V with hd := hdC cl is Wb.V.hd, n := Wb.V.n + cl.length } : HV).clr t (cl.map (·.c.a)) }, ?_, ?_⟩
    rotate_left
    · show Chs _ _ (insC cl is [] ++ (Q.map kv).flatMap (·.2.cs)) _ _ _ _
      rw [← insC_app]; exact k2
    have hpt : Wb.V.pr t = cl.map (·.c.a) := b1.pr _ (List.mem_cons_self ..)
    rw [clr_eq (V := { Wb.V with hd := hdC cl is Wb.V.hd, n := Wb.V.n + cl.length }) hpt]
    refine b1.res (rs' := { hs := hsC cl is [], cs := insC cl is [], x := some x }) ?_ b1.sk (b1.xs _ (List.mem_cons_self ..)) (fun _ _ => rfl) (by simp [upd]) (fun u hu => by simp [upd, hu]) rfl rfl rfl ⟨rfl, rfl, rfl⟩ (fun _ _ => id) ⟨fun c hc => ?_, b1.fit⟩
    · show Hk (hsC cl is [] ++ (Q.map kv).flatMap (·.2.hs)) _ _
      rw [← hsC_app]; exact Hk.ins b1.hk k1
    · rcases insC_mem hc with hc | ⟨a, ha, i, rfl⟩
      · cases hc
      · exact (h4 a ha).2.2 i d _ _

/-- 부른 뒤 줄을 섰다고 본 세상 -/
theorem arrive (ho : CfOk K cf) (hI : Inv K cf W s) {nm : String} {e : Export} (hx : E.C.iface.exports nm = some e) {args : List Val} (hL : W.L (t + 2) = none) (hreq : E.C.req W.w (.call (t + 1) nm args))
    {hs : HState} (hr : Rel W.V hs) (hg : Given hs e.ft.params args) (u : U) : ∃ (gh : Gh Λ X D U) (cl : List (InCh Λ)) (x : X) (d : D) (m : Mp) (Q : List (WT (Gh Λ X D U))) (calls : Nat → Option X), (W.ex = none → m = cf.M d) ∧ (∀ i, W.ex = some i → ∃ f ∈ Q, i = f.r.task + 2 ∧ ∃ rdy, f.k = .on rdy) ∧
      cf.En nm args cl x ∧ ArgsC e.ft.params args cl ∧ AgC cf.Ag e.ft.params cl ∧ (∀ a ∈ cl, ArgOk K cf a) ∧ gh.rs = { cs := cl.map (·.c), pr := cl.map (·.c.a), x := some x } ∧
      ∀ nw, Wd K cf d m W.ex [] (⟨gh, { task := t, ex := e }, .enter nm args⟩ :: Q) calls { W with w := E.C.next W.w (.call (t + 1) nm args), V := { W.V.prm t (Val.endsList args) with nw := nw }, L := upd W.L (t + 2) (some ⟨gh, { task := t, ex := e }, .enter nm args⟩) } s := by
  useI E.I, noHost
  obtain ⟨d, m, ex, Q, calls, i1, i2, Wb, b1, b2⟩ := hI
  have hex : W.ex = ex := b2.L.2.2.1.trans b1.exv
  subst hex
  have hLb : Wb.L (t + 2) = none := by rw [← b2.L.1]; exact hL
  have hfree : ∀ o ∈ Val.endsList args, ∀ u, o ∉ W.V.pr u := fun o h u => hr.free (hg.2.2 o h) u
  have hq : ∀ f, W.w = cf.sts d calls f → ∀ o ∈ Val.endsList args, ¬ cf.Own (f o) := by
    intro f hf; rw [hf] at hreq; exact (ho.call _ _ hx d calls f t args hreq ⟨hs, hg⟩).1
  have hn : ∀ o ∈ Val.endsList args, o ∉ ends (([] ++ Q.map kv).flatMap fun a : Nat × Rs Λ X => a.2.cs) := by
    intro o h hm
    obtain ⟨c, hc, hoc⟩ := mem_ends.mp hm
    obtain ⟨st, u, z, o1, o2, o3, o4, o5, o6⟩ := end_typed E (ho.exps _ _ hx).args hg h
    have hz : W.V.ob o = some (.send z) := (hr.dead _ _ o1).resolve_right (fun h => h)
    obtain ⟨f, g, x, y, c1, c2, c3, c4⟩ := chs_at b2 hc (chs_isE b2 hc hoc hz)
    obtain ⟨a, ha, hca⟩ := List.mem_flatMap.mp hc
    have hgd : ∃ m', Good K cf d m' a.2 c := by
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp ha
      have hca : c ∈ f.g.rs.cs := hca
      obtain ⟨-, -, hs⟩ := b1.slp f hf
      split at hs
      · obtain ⟨cl, x, -, -, -, h5, -, h6, -⟩ := hs
        have hc' : c ∈ cl.map (·.c) := by rw [h6] at hca; exact hca
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hc'
        exact ⟨m, (h5 y hy).2.1 d m f.g.rs (by rw [h6]; exact List.mem_map.mpr ⟨y, hy, rfl⟩)⟩
      · exact ⟨m, hs.2.2.2 c hca⟩
      · exact ⟨m, b1.fit f hs.2.1 c hca⟩
      · exact ⟨m, b1.fit f hs.2 c hca⟩
      · exact hs.elim
    obtain ⟨m', hgd⟩ := hgd
    rcases hoc with rfl | rfl
    · rw [hz] at c2; cases c2
      have := (hgd.1 _ _ _ _ c4).1 o6
      refine hfree _ h a.1 ?_
      rw [b2.L.2.2.2.2.2.2.1, b1.pr a ha]; exact this
    · rw [hz] at c3; cases c3
      exact hq f c1 _ h ((hgd.1 _ _ _ _ c4).2 o6 o3)
  obtain ⟨cl, a1, a2, a3, a4⟩ := grabs ho hr (ho.exps _ _ hx).args hg hn hq b2
  have hcl := args_ends a1
  obtain ⟨f, ob, got, os, g1, g2, g3, g4, g5, g6, hnl, g7, rfl⟩ := a4
  obtain ⟨x, x1, x2⟩ := (ho.call _ _ hx d calls f t args hreq ⟨hs, hg⟩).2 cl a1 a2
  have hpr : Wb.V.pr t = [] := b1.prn t fun a ha he => by
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp ha
    have := b1.L f hf
    rw [show f.r.task = t from he.symm, hLb] at this; cases this
  let gh : Gh Λ X D U := ⟨d, { cs := cl.map (·.c), pr := cl.map (·.c.a), x := some x }, m, u⟩
  refine ⟨gh, cl, x, d, m, Q, upd calls (t + 1) (some x), i1, i2, x2, a1, a2, a3, rfl, fun nw => ⟨_, b1.push (f := ⟨gh, { task := t, ex := e }, .enter nm args⟩) (nw := nw) hLb ⟨rfl, rfl, cl, x, hx, rfl, a1, a3, a2, rfl, x2⟩ rfl ⟨rfl, rfl⟩, f, ob, got, os, g1, g2, g3, g4, g5, g6, hnl, g7, ?_⟩⟩
  rw [prm_eq (V := { Wb.V with ob := ob }) hpr, hcl]
  dsimp only
  rw [x1]

/-- 콜백이 돌아올 자리 -/
theorem wake_run {f : WT (Gh Λ X D U)} (h : Inv K cf W s) (h1 : W.L (f.r.task + 2) = some f) (hx : W.ex = none) (hl : lv f = true) (hc : ∀ d ex, Slpg K cf d (cf.M d) ex f → cf.Fk d f) :
    ∃ d, Slpg K cf d (cf.M d) none f ∧ Run K cf d (cf.M d) f.r.task f.g.rs { W with L := upd W.L (f.r.task + 2) none, ex := some (f.r.task + 2) } s := by
  obtain ⟨d, m, ex, Q, calls, i1, -, h2⟩ := h
  obtain ⟨-, Q', Wb, h3, h4⟩ := wd_find h2 h1
  have : ex = none := h3.exv.symm.trans (h4.L.2.2.1.symm.trans hx)
  subst this
  obtain rfl := i1 rfl
  have hs := h3.slp _ (List.mem_cons_self ..)
  refine ⟨d, hs, Q', calls, _, h3.wake (.inl rfl) hl fun c hc' => h3.fit f (hc d _ hs) c hc', ?_⟩
  obtain ⟨g, ob, got, os, a1, a2, a3, a4, a5, a6, hnl, a7, rfl⟩ := h4
  exact ⟨g, ob, got, os, a1, a2, a3, a4, a5, a6, hnl, a7, rfl⟩

/-! ## `waitable-set` -/

/-- 묶음의 내용을 바꾼다 -/
theorem run_wset {w : Nat} {es es' : List Nat} {k k' : Nat} {ws : List (Nat × List Nat × Nat)} (h : Run K cf d m t { rs with ws := (w, es, k) :: ws } W s) :
    W.V.ob w = some (.wset es k) ∧ Run K cf d m t { rs with ws := (w, es', k') :: ws } { W with V := { W.V with ob := upd W.V.ob w (some (.wset es' k')) } } s := by
  obtain ⟨Q, calls, Wb, h1, h2⟩ := h
  have hsk : Sk ((w, es, k) :: (ws ++ (Q.map kv).flatMap (·.2.ws))) Wb.V.ob := h1.sk
  have hw := chs_wset h2 hsk.top
  refine ⟨hw, Q, calls, { Wb with V := { Wb.V with ob := upd Wb.V.ob w (some (.wset es' k')) } }, ?_, ?_⟩
  rotate_left
  · have := chs_obj h2 (w := w) (by rw [hw]; constructor <;> (intro x h; cases h)) (z := some (.wset es' k')) (by constructor <;> (intro x h; cases h)) (hd := Wb.V.hd) (n := Wb.V.n)
    have e1 := h2.L.2.2.2.2.2.2.2.1
    have e2 := h2.L.2.2.2.2.2.2.2.2
    have e : ({ W.V with ob := upd W.V.ob w (some (.wset es' k')) } : HV) = { W.V with hd := Wb.V.hd, n := Wb.V.n, ob := upd W.V.ob w (some (.wset es' k')) } := by rw [← e1, ← e2]
    rw [e]; exact this
  exact h1.res (rs' := { rs with ws := (w, es', k') :: ws }) h1.hk hsk.set (h1.xs _ (List.mem_cons_self ..)) (fun _ _ => rfl) (h1.pr _ (List.mem_cons_self ..)) (fun _ _ => rfl) rfl rfl rfl ⟨rfl, rfl, rfl⟩ (fun _ _ => id) h1.gds

section
variable {r : CS} {Q0 : AnsP E.C (Gh Λ X D U)} {cn : Canon}

/-- 핸들이 가리키는 객체 -/
theorem run_hd (h : Run K cf d m t rs W s) {p : Nat × Nat} (hp : p ∈ rs.hs) : W.V.hd p.1 = some p.2 := by
  obtain ⟨Q, calls, Wb, h1, h2⟩ := h
  rw [h2.L.2.2.2.2.2.2.2.1]; exact h1.hd1 p hp

/-- **`waitable-set.new`** -/
theorem run_wsnew (ho : CfOk K cf) (h : Run K cf d m t rs W s) (hn : rs.hs.length ≤ cf.hm + 16 ∧ cf.par = true ∨ cf.par = false ∧ rs.hs.length < TMAX)
    (hk : ∀ w i W, 0 < i → i < 2 ^ 28 → Run K cf d m t { rs with hs := (i, w) :: rs.hs, ws := (w, [], 0) :: rs.ws } W s → Q0 [(.i32, i)] r W s) : WsNewOk E r W s Q0 := by
  obtain ⟨Q, calls, Wb, h1, h2⟩ := h
  intro o ho1
  have hd := h2.L
  have e1 : W.V.hd = Wb.V.hd := hd.2.2.2.2.2.2.2.1
  have e2 : W.V.n = Wb.V.n := hd.2.2.2.2.2.2.2.2
  refine ⟨?_, fun i i1 i2 i3 => hk o i _ i1 i2 ⟨Q, calls, { Wb with V := { Wb.V with hd := upd Wb.V.hd i (some o), n := Wb.V.n + 1, ob := upd Wb.V.ob o (some (.wset [] 0)) } }, ?_, ?_⟩⟩
  · show _ ∨ W.V.n < TMAX
    rw [e2]
    obtain ⟨f, _, _, _, -, -, -, -, -, -, -, -, rfl⟩ := h2
    exact h1.hroom ho (k := 0) hn f
  · have hbo : Wb.V.ob o = none := by rw [← chs_base h2 (by rw [ho1]; constructor <;> (intro x h; cases h))]; exact ho1
    exact h1.res (rs' := { rs with hs := (i, o) :: rs.hs, ws := (o, [], 0) :: rs.ws }) (h1.hk.add (by rw [← e1]; exact i3)) (h1.sk.add hbo) (h1.xs _ (List.mem_cons_self ..)) (fun _ _ => rfl) (h1.pr _ (List.mem_cons_self ..)) (fun _ _ => rfl) rfl rfl rfl ⟨rfl, rfl, rfl⟩ (fun _ _ => id) h1.gds
  · have := chs_obj h2 (w := o) (by rw [ho1]; constructor <;> (intro x h; cases h)) (z := some (.wset [] 0)) (by constructor <;> (intro x h; cases h)) (hd := upd Wb.V.hd i (some o)) (n := Wb.V.n + 1)
    rw [← e1, ← e2] at this ⊢
    exact this

/-- **`waitable-set.drop`**: 비었고 기다리는 이가 없다 -/
theorem run_wsdrop {i w : Nat} {hs : List (Nat × Nat)} {ws : List (Nat × List Nat × Nat)} (h : Run K cf d m t { rs with hs := (i, w) :: hs, ws := (w, [], 0) :: ws } W s) {ty : CoreValType}
    (hk : ∀ W, Run K cf d m t { rs with hs := hs, ws := ws } W s → Q0 [] r W s) : WsDropOk E [(ty, i)] r W s Q0 := by
  useI E.I, noHost
  obtain ⟨Q, calls, Wb, h1, h2⟩ := h
  have hd := h2.L
  have e1 : W.V.hd = Wb.V.hd := hd.2.2.2.2.2.2.2.1
  have e2 : W.V.n = Wb.V.n := hd.2.2.2.2.2.2.2.2
  have hsk : Sk ((w, [], 0) :: (ws ++ (Q.map kv).flatMap (·.2.ws))) Wb.V.ob := h1.sk
  have hhk : Hk ((i, w) :: (hs ++ (Q.map kv).flatMap (·.2.hs))) Wb.V.hd Wb.V.n := h1.hk
  have hw := chs_wset h2 hsk.top
  refine ws_drop (by rw [e1]; exact hhk.top) hw (hk _ ⟨Q, calls, { Wb with V := { Wb.V with hd := upd Wb.V.hd i none, n := Wb.V.n - 1, ob := upd Wb.V.ob w none } }, ?_, ?_⟩)
  · exact h1.res (rs' := { rs with hs := hs, ws := ws }) hhk.rem hsk.rem (h1.xs _ (List.mem_cons_self ..)) (fun _ _ => rfl) (h1.pr _ (List.mem_cons_self ..)) (fun _ _ => rfl) rfl rfl rfl ⟨rfl, rfl, rfl⟩ (fun _ _ => id) h1.gds
  · have := chs_obj h2 (w := w) (by rw [hw]; constructor <;> (intro x h; cases h)) (z := none) (by constructor <;> (intro x h; cases h)) (hd := upd Wb.V.hd i none) (n := Wb.V.n - 1)
    rw [← e1, ← e2] at this ⊢
    exact this

/-- 성분 쪽 끝을 바꾼다 -/
theorem run_setA (h : Run K cf d m t { rs with cs := c :: rest } W s) {x : End} (hx : W.V.ob c.a = some (.send x)) (ha : c1.a = c.a) (hb : Cb c c1) {x' : End} (hS : ∀ l g y, c.S l g x y → c1.S l g x' y) (hg : Good K cf d m rs c1) :
    Run K cf d m t { rs with cs := c1 :: rest } { W with V := { W.V with ob := upd W.V.ob c.a (some (.send x')) } } s := by
  obtain ⟨Q, calls, Wb, h1, h2⟩ := h
  refine ⟨Q, calls, Wb, h1.chan (rs := { rs with cs := c :: rest }) ⟨fun e he => ?_, h1.fit⟩, chs_setA (cs := rest ++ (Q.map kv).flatMap (·.2.cs)) h2 hx ha hb hS⟩
  rcases List.mem_cons.mp he with rfl | he
  · exact hg.pr rfl
  · exact h1.gds.1 e (List.mem_cons_of_mem _ he)

theorem run_at (h : Run K cf d m t { rs with cs := c :: rest } W s) (hj : c.J = none) : ∃ l g x y, W.V.ob c.a = some (.send x) ∧ c.S l g x y := by
  obtain ⟨Q, calls, Wb, h1, h2⟩ := h
  obtain ⟨f, g, x, y, -, a, -, b⟩ := chs_at h2 (List.mem_append_left _ (List.mem_cons_self ..)) hj
  exact ⟨_, g, x, y, a, b⟩

/-- **`waitable.join`**: 채널의 끝을 묶음에 넣는다 -/
theorem run_join {ws : List (Nat × List Nat × Nat)} {w : Nat} {es : List Nat} {k : Nat} (h : Run K cf d m t { rs with cs := c :: rest, ws := (w, es, k) :: ws } W s) {ty ty' : CoreValType} {i si : Nat} (h1 : (i, c.a) ∈ rs.hs) (h2 : (si, w) ∈ rs.hs) (h3 : si ≠ 0)
    (ha : c1.a = c.a) (hb : Cb c c1) (hS : ∀ l g x y, c.S l g x y → x.w.wset = none ∧ x.w.hasSyncWaiter = false ∧ c1.S l g { x with w := { x.w with wset := some w } } y) (hg : Good K cf d m rs c1)
    (hk : ∀ W, Run K cf d m t { rs with cs := c1 :: rest, ws := (w, es ++ [c.a], k) :: ws } W s → Q0 [] r W s) (hj : c.J = none := by rfl) : JoinOk E [(ty, i), (ty', si)] r W s Q0 := by
  obtain ⟨l, g, x, y, x1, x2⟩ := run_at (rs := { rs with ws := (w, es, k) :: ws }) h hj
  obtain ⟨y1, y2, -⟩ := hS _ _ _ _ x2
  have e1 : W.V.wt c.a = some x.w := by unfold HV.wt; rw [x1]
  have e2 := (run_wset (rs := { rs with cs := c :: rest }) (es' := []) (k' := 0) h).1
  have hne : w ≠ c.a := fun e => by rw [e, x1] at e2; cases e2
  refine ⟨ty, i, ty', si, c.a, x.w, rfl, rfl, run_hd h h1, e1, y2, ?_⟩
  rw [if_neg h3]
  refine ⟨w, es, k, run_hd h h2, e2, x.w, e1, ?_⟩
  rw [y1]
  refine ⟨es, k, e2, ?_⟩
  unfold HV.setW HV.setO
  rw [x1]
  have a1 := run_setA (rs := { rs with ws := (w, es, k) :: ws }) (c1 := c1) h x1 ha hb (x' := { x with w := { x.w with wset := some w } }) (fun l g y h => (hS l g x y h).2.2) (hg.pr rfl)
  exact hk _ (run_wset (rs := { rs with cs := c1 :: rest }) (es' := es ++ [c.a]) (k' := k) a1).2

/-- **`waitable.join` 0**: 묶음에서 뺀다 -/
theorem run_unjoin {ws : List (Nat × List Nat × Nat)} {w : Nat} {es : List Nat} {k : Nat} (h : Run K cf d m t { rs with cs := c :: rest, ws := (w, es, k) :: ws } W s) {ty ty' : CoreValType} {i : Nat} (h1 : (i, c.a) ∈ rs.hs)
    (ha : c1.a = c.a) (hb : Cb c c1) (hS : ∀ l g x y, c.S l g x y → x.w.wset = some w ∧ x.w.hasSyncWaiter = false ∧ c1.S l g { x with w := { x.w with wset := none } } y) (hg : Good K cf d m rs c1)
    (hk : ∀ W, Run K cf d m t { rs with cs := c1 :: rest, ws := (w, es.erase c.a, k) :: ws } W s → Q0 [] r W s) (hj : c.J = none := by rfl) : JoinOk E [(ty, i), (ty', 0)] r W s Q0 := by
  obtain ⟨l, g, x, y, x1, x2⟩ := run_at (rs := { rs with ws := (w, es, k) :: ws }) h hj
  obtain ⟨y1, y2, -⟩ := hS _ _ _ _ x2
  have e1 : W.V.wt c.a = some x.w := by unfold HV.wt; rw [x1]
  have e2 := (run_wset (rs := { rs with cs := c :: rest }) (es' := []) (k' := 0) h).1
  have hne : c.a ≠ w := fun e => by rw [← e, x1] at e2; cases e2
  refine ⟨ty, i, ty', 0, c.a, x.w, rfl, rfl, run_hd h h1, e1, y2, ?_⟩
  rw [if_pos rfl]
  refine ⟨x.w, e1, ?_⟩
  rw [y1]
  refine ⟨es, k, e2, ?_⟩
  have a1 := (run_wset (rs := { rs with cs := c :: rest }) (es' := es.erase c.a) (k' := k) h).2
  have x1' : (W.V.setO w (some (.wset (es.erase c.a) k))).ob c.a = some (.send x) := by simp [HV.setO, upd, hne, x1]
  unfold HV.join2 HV.setW
  rw [x1']
  exact hk _ (run_setA (rs := { rs with ws := (w, es.erase c.a, k) :: ws }) (c1 := c1) a1 x1' ha hb (x' := { x with w := { x.w with wset := none } }) (fun l g y h => (hS l g x y h).2.2) (hg.pr rfl))
end

/-! ## `RInv` -/

/-- **컴포넌트의 불변식이 모든 의무를 진다** -/
theorem rinv_cf [Inhabited U] (ho : CfOk K cf) (hf : CfFn K cf) (hst : K.syn → Stuck E (Inv K cf)) : RInv E K (Inv K cf) where
  moves := inv_moves ho
  exps nm e hx := by
    have hcb := ho.exps _ _ hx
    refine ⟨fun h => (by rw [hcb.as] at h; cases h), fun W s t args hI hL hnb hreq ⟨hs, hr, hg⟩ => ?_⟩
    obtain ⟨gh, cl, x, d, m, Q, calls, i1, i2, a1, a2, a3, a4, a5, a6⟩ := arrive ho hI hx hL hreq hr hg default
    have hnw : (W.V.prm t (Val.endsList args)).nw = W.V.nw ∧ (W.V.prm t (Val.endsList args)).bp = W.V.bp := by unfold HV.prm; split <;> exact ⟨rfl, rfl⟩
    refine ⟨fun hb => ?_, fun _ _ => ⟨gh, d, m, W.ex, _ :: Q, calls, i1, fun i h => ?_, a6 _⟩⟩
    · have hb := hb hcb.as
      have hex : W.ex = none := by
        cases h : W.ex with
        | none => rfl
        | some i =>
          obtain ⟨cb, h3⟩ := hcb.cb
          exact (hb (.inr (.inl ⟨by unfold NeedEx; rw [h3]; simp, by simp [h]⟩))).elim
      obtain rfl := i1 hex
      obtain ⟨Wb, b1, b2⟩ := a6 W.V.nw
      rw [hex] at b1
      have hgd : ∀ c ∈ gh.rs.cs, Good K cf d (cf.M d) gh.rs c := by
        rw [a5]; intro c hc
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
        exact (a4 a ha).2.1 _ _ _ (List.mem_map.mpr ⟨a, ha, rfl⟩)
      have b3 := b1.pop rfl hgd (nw := Wb.V.nw)
      dsimp only at b3
      have hw : Wd K cf d (cf.M d) (some (t + 2)) [(t, { cs := cl.map (·.c), pr := cl.map (·.c.a), x := some x })] Q calls { W with w := E.C.next W.w (.call (t + 1) nm args), V := W.V.prm t (Val.endsList args), nt := W.nt + 1, ex := some (t + 2) } s := by
        rw [← a5]
        refine ⟨_, b3, ?_⟩
        obtain ⟨f, ob, got, os, g1, g2, g3, g4, g5, g6, hnl, g7, g8⟩ := b2
        refine ⟨f, ob, got, os, g1, g2, g3, g4, g5, g6, hnl, g7, ?_⟩
        have q := g8
        rw [CW.mk.injEq] at q
        obtain ⟨q1, q2, q3, q4, q5, q6⟩ := q
        have hL2 : upd Wb.L (t + 2) none = W.L := by rw [← q3]; funext u; simp only [upd]; split <;> simp_all
        have q2' : W.V.prm t (Val.endsList args) = { Wb.V with ob := ob } := by rw [← q2]; rw [← hnw.1]
        dsimp only
        rw [hL2, q1, q2', q4]
        simp only [q6]
      have hroom : Room E { W with w := E.C.next W.w (.call (t + 1) nm args), V := W.V.prm t (Val.endsList args) } := by
        have := b2.room (b1.room ho (.inl rfl))
        exact this
      exact enter_run ho hf hx a1 a2 a3 a4 hw hroom
    · obtain ⟨f, hf', h1⟩ := i2 i h
      exact ⟨f, List.mem_cons_of_mem _ hf', h1⟩
  ents nm e hx has := by
    have hcb := ho.exps _ _ hx
    rintro W s g r args hI h1 h2 h3 h4 h5 - - hex
    have hex : W.ex = none := hex (by obtain ⟨cb, h3⟩ := hcb.cb; unfold NeedEx; rw [h3]; simp)
    obtain ⟨d, m, ex, Q, calls, i1, -, hw⟩ := hI
    obtain ⟨-, Q', Wb, b1, b2⟩ := wd_find hw h1
    have : ex = none := b1.exv.symm.trans (b2.L.2.2.1.symm.trans hex)
    subst this
    obtain rfl := i1 rfl
    obtain ⟨-, -, cl, x, c1, c2, c3, c4, c5, c6, c7⟩ := b1.slp _ (List.mem_cons_self ..)
    dsimp only at c1 c2 c3 c4 c5 c6 c7
    obtain ⟨tk, ex', _, _, _, _, _⟩ := r
    dsimp only at h2
    subst h2
    rw [CS.mk.injEq] at c2
    obtain ⟨-, -, rfl, rfl, rfl, rfl, rfl⟩ := c2
    have hgd : ∀ c ∈ g.rs.cs, Good K cf d (cf.M d) g.rs c := by
      rw [c6]; intro c hc
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
      exact (c4 a ha).2.1 _ _ _ (List.mem_map.mpr ⟨a, ha, rfl⟩)
    have b3 := b1.pop rfl hgd (nw := Wb.V.nw - 1)
    dsimp only at b3
    refine enter_run (d := d) (calls := calls) (Q := Q') ho hf hx c7 c3 c5 c4 ?_ (by have := b2.room (b1.room ho (.inl rfl)); exact this)
    rw [← c6]
    refine ⟨_, b3, ?_⟩
    obtain ⟨f, ob, got, os, g1, g2, g3, g4, g5, g6, hnl, g7, rfl⟩ := b2
    exact ⟨f, ob, got, os, g1, g2, g3, g4, g5, g6, hnl, g7, rfl⟩
  cxls nm e hx has := by
    intro W s g r args hI _ _ _ _ _ h
    rw [(inv_no hI).1] at h; cases h
  cancel W s c hI h := by
    obtain ⟨d, m, ex, Q, calls, -, -, Wb, -, f, _, _, _, -, -, -, -, -, -, -, -, rfl⟩ := hI
    exact (ho.cxl _ _ _ _ h).elim
  cbs nm e cb hx h1 has := by
    useI E.I, noHost
    refine cb_ok (fun W s h => inv_no h) ?_
    rintro W s g r hI rfl hme hex
    refine ⟨fun h2 => ?_, fun w h2 => ?_⟩
    · obtain ⟨d, ⟨-, a1, a2, a3⟩, a4⟩ := wake_run (f := ⟨g, r, .yield⟩) hI h2 hex rfl fun d ex h => h.2.2.2
      exact hf.yld _ _ _ hx h1 d g r _ s a2 a3 rfl hme a1 a4
    · obtain ⟨d, ⟨-, a1, a2, a3, es, n, ws, a5⟩, a4⟩ := wake_run (f := ⟨g, r, .set w⟩) hI h2 hex rfl fun d ex h => h.2.2.2.1
      dsimp only at a1 a5 a4
      have a4' : Run K cf d (cf.M d) r.task { g.rs with ws := (w, es, n) :: ws } { W with L := upd W.L (r.task + 2) none, ex := some (r.task + 2) } s := by rw [← a5]; exact a4
      obtain ⟨b1, b2⟩ := run_wset (es' := es) (k' := n - 1) a4'
      exact ⟨es, n, b1, hf.set _ _ _ hx h1 d g r w es n ws _ s a2 a3 rfl hme a1 a5 b2⟩
  stuck := hst

/-- 처음 세상 -/
theorem inv_init (ho : CfOk K cf) (d : D) {w : E.C.W} {s : store} (hw : w = cf.sts d (fun _ => none) fun _ => none) (hm : cf.M d (fun _ => []) s) : Inv K cf { w := w } s := by
  refine ⟨d, cf.M d, none, [], fun _ => none, fun _ => rfl, (fun _ h => by cases h), { w := w }, ?_, fun _ => none, fun _ => none, fun _ => [], [], List.nodup_nil, (fun _ h => by cases h), fun u => .inl rfl, (fun _ h => by cases h), (fun _ h => by cases h), (fun _ _ _ h => by cases h), (⟨fun _ _ => rfl, fun _ h => by cases h⟩), ⟨fun _ _ => rfl, hm⟩, by rw [hw]⟩
  exact ⟨⟨(fun _ h => by cases h), List.nodup_nil, rfl⟩, ⟨(fun _ h => by cases h), List.nodup_nil, (fun _ _ h => by cases h)⟩, List.nodup_nil, (fun _ h => by cases h), (fun _ h => by cases h), fun _ _ => rfl, (fun _ h => by cases h), (fun _ _ h => by cases h), rfl, rfl, ⟨rfl, rfl, rfl⟩, (fun _ h => by cases h), (fun _ h => by cases h), ho.fit d⟩
end
end Jeongbon.Assemble.React.Multi
