import Jeongbon.Assemble.ReactNH

/-!
# 호출 여럿이 저마다 채널을 쥔다 (무신뢰, design.md 8.12.1의 2)

비동기 export의 호출 하나가 가진 것은 핸들, 채널, `waitable-set`, 건네받기로 한 끝, 명세의 기록이다 (`Rs`).
줄을 선 호출, import 안에서 자는 호출, 콜백으로 자는 호출이 몇이든 있는 세상을 `Bk`가 말하고, 채널의 모습은 `Chs`가 말한다.

- `Cf`: 컴포넌트가 정하는 것. `Inv`: 그 컴포넌트의 불변식. `Run`: 호출 하나가 도는 동안의 세상.
- `inv_moves`, `run_moves`: 바깥 차례. `run_sleep`, `inv_wake`: 자고 깬다. `rinv_cf`: `RInv`.
-/

set_option linter.unusedSectionVars false

namespace Jeongbon.Assemble.React.Multi
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Logic.Conc Jeongbon.Wasm.ScDrf Jeongbon.Rules Jeongbon.Abi Jeongbon.Decode Jeongbon.Assemble Jeongbon.Valid Jeongbon.Lib

/-- 메모리에 대한 사실. `got b`는 끝 `b`의 채널에서 지금 하는 읽기가 놓은 값이다 -/
abbrev Mp := (Nat → List Val) → store → Prop

/-- 호출 하나가 가진 것 -/
structure Rs (Λ X : Type) where
  /-- 핸들과 그것이 가리키는 객체 -/
  hs : List (Nat × Nat) := []
  cs : List (Chan Λ) := []
  /-- `waitable-set`: 객체, 든 것, 기다리는 수 -/
  ws : List (Nat × List Nat × Nat) := []
  /-- 건네받기로 한 끝 -/
  pr : List Nat := []
  /-- 명세가 이 호출을 적어 둔 것 -/
  x : Option X := none

/-- 자는 호출의 메모. `d`, `m`은 import 안에서 자는 동안 그대로인 공유 상태와 메모리의 사실이다 -/
structure Gh (Λ X D U : Type) where
  d : D
  rs : Rs Λ X
  m : Mp
  u : U

/-- 핸들 표 -/
structure Hk (hs : List (Nat × Nat)) (hd : Nat → Option Nat) (n : Nat) : Prop where
  at_ : ∀ p ∈ hs, hd p.1 = some p.2
  nd : (hs.map (·.1)).Nodup
  len : n = hs.length

/-- `waitable-set`들 -/
structure Sk (ws : List (Nat × List Nat × Nat)) (ob : Nat → Option Obj) : Prop where
  at_ : ∀ z ∈ ws, ob z.1 = some (.wset z.2.1 z.2.2)
  nd : (ws.map (·.1)).Nodup
  sub : ∀ u x, ob u = some (.subtask x) → x.state.resolved = true

section
variable {hs hs' : List (Nat × Nat)} {hd : Nat → Option Nat} {n i o : Nat} {ws ws' : List (Nat × List Nat × Nat)} {ob : Nat → Option Obj}

theorem Hk.perm (h : Hk hs hd n) (hp : hs.Perm hs') : Hk hs' hd n :=
  ⟨fun p hm => h.at_ p (hp.mem_iff.mpr hm), (hp.map _).nodup_iff.mp h.nd, h.len.trans hp.length_eq⟩
theorem Hk.add (h : Hk hs hd n) (hi : hd i = none) : Hk ((i, o) :: hs) (upd hd i (some o)) (n + 1) := by
  have hn : ∀ p ∈ hs, p.1 ≠ i := fun p hp e => by have := h.at_ p hp; rw [e, hi] at this; cases this
  refine ⟨fun p hp => ?_, List.nodup_cons.mpr ⟨fun hm => ?_, h.nd⟩, by rw [h.len]; rfl⟩
  · rcases List.mem_cons.mp hp with rfl | hp
    · simp [upd]
    · simp only [upd, if_neg (hn p hp)]; exact h.at_ p hp
  · obtain ⟨p, hp, e⟩ := List.mem_map.mp hm; exact hn p hp e
theorem Hk.rem (h : Hk ((i, o) :: hs) hd n) : Hk hs (upd hd i none) (n - 1) := by
  have h2 := List.nodup_cons.mp h.nd
  refine ⟨fun p hp => ?_, h2.2, by rw [h.len]; rfl⟩
  have : p.1 ≠ i := fun e => h2.1 (List.mem_map.mpr ⟨p, hp, e⟩)
  simp only [upd, if_neg this]; exact h.at_ p (List.mem_cons_of_mem _ hp)
theorem Hk.top (h : Hk ((i, o) :: hs) hd n) : hd i = some o := h.at_ (i, o) (List.mem_cons_self ..)

theorem Sk.perm (h : Sk ws ob) (hp : ws.Perm ws') : Sk ws' ob :=
  ⟨fun p hm => h.at_ p (hp.mem_iff.mpr hm), (hp.map _).nodup_iff.mp h.nd, h.sub⟩
theorem Sk.add (h : Sk ws ob) (hi : ob i = none) {es : List Nat} {k : Nat} : Sk ((i, es, k) :: ws) (upd ob i (some (.wset es k))) := by
  have hn : ∀ p ∈ ws, p.1 ≠ i := fun p hp e => by have := h.at_ p hp; rw [e, hi] at this; cases this
  refine ⟨fun p hp => ?_, List.nodup_cons.mpr ⟨fun hm => ?_, h.nd⟩, fun u x hu => ?_⟩
  · rcases List.mem_cons.mp hp with rfl | hp
    · simp [upd]
    · simp only [upd, if_neg (hn p hp)]; exact h.at_ p hp
  · obtain ⟨p, hp, e⟩ := List.mem_map.mp hm; exact hn p hp e
  · simp only [upd] at hu
    split at hu
    · cases hu
    · exact h.sub u x hu
theorem Sk.rem {es : List Nat} {k : Nat} (h : Sk ((i, es, k) :: ws) ob) : Sk ws (upd ob i none) := by
  have h2 := List.nodup_cons.mp h.nd
  refine ⟨fun p hp => ?_, h2.2, fun u x hu => ?_⟩
  · have : p.1 ≠ i := fun e => h2.1 (List.mem_map.mpr ⟨p, hp, e⟩)
    simp only [upd, if_neg this]; exact h.at_ p (List.mem_cons_of_mem _ hp)
  · simp only [upd] at hu
    split at hu
    · cases hu
    · exact h.sub u x hu
theorem Sk.set {es es' : List Nat} {k k' : Nat} (h : Sk ((i, es, k) :: ws) ob) : Sk ((i, es', k') :: ws) (upd ob i (some (.wset es' k'))) := by
  have h2 := List.nodup_cons.mp h.nd
  refine ⟨fun p hp => ?_, h.nd, fun u x hu => ?_⟩
  · rcases List.mem_cons.mp hp with rfl | hp
    · simp [upd]
    · have : p.1 ≠ i := fun e => h2.1 (List.mem_map.mpr ⟨p, hp, e⟩)
      simp only [upd, if_neg this]; exact h.at_ p (List.mem_cons_of_mem _ hp)
  · simp only [upd] at hu
    split at hu
    · cases hu
    · exact h.sub u x hu
theorem Sk.top {es : List Nat} {k : Nat} (h : Sk ((i, es, k) :: ws) ob) : ob i = some (.wset es k) := h.at_ (i, es, k) (List.mem_cons_self ..)
end

/-- 비동기 export가 받는 것: 한 칸짜리 값이거나 스트림이나 퓨처의 끝 -/
def isArg (t : ValType) : Prop := isOne t ∨ ∃ u, t = .stream u ∨ t = .future u

/-- 콜백으로 올린 비동기 export -/
structure IsCb (e : Export) : Prop where
  as : e.ft.async_ = true
  cx : e.canon.cx.async_ = true
  cb : ∃ cb, e.canon.callback = some cb
  len : e.ft.params.length ≤ 16
  args : ∀ t ∈ e.ft.params, isArg t

/-- 인자의 채널들이 타입에 맞는 종류다 -/
def AgC {Λ : Type} (Ag : Bool → Option ValType → InCh Λ → Prop) : List ValType → List (InCh Λ) → Prop
  | .stream t :: ts, a :: cl => Ag true t a ∧ AgC Ag ts cl
  | .future t :: ts, a :: cl => Ag false t a ∧ AgC Ag ts cl
  | .stream _ :: _, [] => False
  | .future _ :: _, [] => False
  | _ :: ts, cl => AgC Ag ts cl
  | [], cl => cl = []

/-- 컴포넌트가 정하는 것 -/
structure Cf (E : Env0) (Λ X D U : Type) where
  /-- 명세의 상태: 공유 상태, 호출마다의 기록, 채널마다의 장부 -/
  sts : D → (Nat → Option X) → (Nat → Option Λ) → E.C.W
  /-- 성분의 손을 떠난 채널의 종류 -/
  Os : Chan Λ → Prop
  /-- 성분이 내보낸 채널의 장부인가. 바깥은 이런 끝을 성분에 되돌려 주지 않는다 (명세의 `req`) -/
  Own : Option Λ → Prop
  /-- 스트림이나 퓨처 인자가 되는 채널의 모습 -/
  Ag : Bool → Option ValType → InCh Λ → Prop
  /-- 배타 자리가 비었을 때 메모리의 사실 -/
  M : D → Mp
  /-- 콜백으로 자는 호출이 있을 수 있는가. 그러면 호출이 몇이든 겹치므로, 아주 많이 부른 뒤에는(`Crowd`) 명세가 trap을 허락해야 한다 -/
  par : Bool := false
  /-- 콜백으로 자는 호출 하나가 쥐는 핸들의 수의 한계 -/
  hm : Nat := 0
  /-- 콜백으로 자는 호출의 모습 -/
  Fk : D → WT (Gh Λ X D U) → Prop := fun _ _ => False
  /-- 줄을 선 호출의 인자와 명세의 기록 -/
  En : String → List Val → List (InCh Λ) → X → Prop

/-- 부른 적이 있고 기록이 남은 호출이, 핸들을 `h`개씩 쥐어 표를 채울 만큼 많다 -/
def Crowd {X : Type} (h : Nat) (calls : Nat → Option X) : Prop := ∃ l : List Nat, l.Nodup ∧ (∀ t ∈ l, (calls (t + 1)).isSome = true) ∧ TMAX ≤ l.length * (h + 1) + h + 17

section
variable {E : Env0} (K : Contracts) {Λ X D U : Type} (cf : Cf E Λ X D U)

/-- 공유 상태가 `d`이고 메모리의 사실이 `m`일 때, `rs`를 가진 호출의 채널 `c`가 지켜진다 -/
def Good (d : D) (m : Mp) (rs : Rs Λ X) (c : Chan Λ) : Prop :=
  (∀ l g x y, c.S l g x y → (x.outside = true → c.a ∈ rs.pr) ∧ (y.outside = true → y.readable = true → cf.Own l)) ∧
  ∀ calls pr, (∀ o ∈ rs.pr, ∃ u, o ∈ pr u) → c.Ok E K (WT (Gh Λ X D U)) (cf.sts d calls) pr m

/-- 콜백으로 자는 호출들의 채널은 메모리의 사실이 `m`이어도 지켜진다 -/
def Fit (d : D) (m : Mp) : Prop := ∀ f, cf.Fk d f → ∀ c ∈ f.g.rs.cs, Good K cf d m f.g.rs c

/-- 자는 호출 -/
def Slpg (d : D) (m : Mp) (ex : Option Nat) (f : WT (Gh Λ X D U)) : Prop :=
  f.r.me = none ∧ f.r.solo = true ∧ match f.k with
  | .enter nm args => ∃ cl x, E.C.iface.exports nm = some f.r.ex ∧ f.r = { task := f.r.task, ex := f.r.ex } ∧ ArgsC f.r.ex.ft.params args cl ∧
      (∀ x ∈ cl, x.Ok ∧ (∀ d m rs, x.c.a ∈ rs.pr → Good K cf d m rs x.c) ∧ ∀ i d m rs, Good K cf d m rs (x.c' i)) ∧ AgC cf.Ag f.r.ex.ft.params cl ∧ f.g.rs = { cs := cl.map (·.c), pr := cl.map (·.c.a), x := some x } ∧ cf.En nm args cl x
  | .on _ => ex = some (f.r.task + 2) ∧ f.g.d = d ∧ f.g.m = m ∧ ∀ c ∈ f.g.rs.cs, Good K cf d m f.g.rs c
  | .set w => cf.par = true ∧ cf.Fk d f ∧ ∃ es n ws, f.g.rs.ws = (w, es, n) :: ws
  | .yield => cf.par = true ∧ cf.Fk d f
  | _ => False

def lv (f : WT (Gh Λ X D U)) : Bool := match f.k with | .enter .. => false | _ => true
def kv (f : WT (Gh Λ X D U)) : Nat × Rs Λ X := (f.r.task, f.g.rs)

/-- 채널을 뺀 세상 `Wb`에 호출들이 있다. `R`은 도는 호출, `Q`는 자는 호출들 -/
structure Bk (d : D) (m : Mp) (ex : Option Nat) (R : List (Nat × Rs Λ X)) (Q : List (WT (Gh Λ X D U))) (calls : Nat → Option X) (Wb : CW E.C (WT (Gh Λ X D U))) : Prop where
  hk : Hk ((R ++ Q.map kv).flatMap (·.2.hs)) Wb.V.hd Wb.V.n
  sk : Sk ((R ++ Q.map kv).flatMap (·.2.ws)) Wb.V.ob
  tk : ((R ++ Q.map kv).map (·.1)).Nodup
  xs : ∀ a ∈ R ++ Q.map kv, calls (a.1 + 1) = a.2.x
  pr : ∀ a ∈ R ++ Q.map kv, Wb.V.pr a.1 = a.2.pr
  prn : ∀ u, (∀ a ∈ R ++ Q.map kv, u ≠ a.1) → Wb.V.pr u = []
  L : ∀ f ∈ Q, Wb.L (f.r.task + 2) = some f
  Ln : ∀ i f, Wb.L i = some f → f ∈ Q ∧ i = f.r.task + 2
  nt : Wb.nt = R.length + (Q.filter lv).length
  exv : Wb.ex = ex
  q0 : Wb.V.nb = (fun _ => 0) ∧ Wb.V.bp = 0 ∧ Wb.V.cq = fun _ => false
  slp : ∀ f ∈ Q, Slpg K cf d m ex f
  good : ∀ a ∈ R, ∀ c ∈ a.2.cs, Good K cf d m a.2 c
  fit : Fit K cf d m

/-- 호출들과 그 채널들 -/
def Wd (d : D) (m : Mp) (ex : Option Nat) (R : List (Nat × Rs Λ X)) (Q : List (WT (Gh Λ X D U))) (calls : Nat → Option X) (W : CW E.C (WT (Gh Λ X D U))) (s : store) : Prop :=
  ∃ Wb, Bk K cf d m ex R Q calls Wb ∧ Chs (cf.sts d calls) cf.Os ((R ++ Q.map kv).flatMap (·.2.cs)) Wb m W s

/-- **불변식**: 배타 자리가 비었거나, 한 호출이 import 안에서 잔다 -/
def Inv (W : CW E.C (WT (Gh Λ X D U))) (s : store) : Prop :=
  ∃ d m ex Q calls, (ex = none → m = cf.M d) ∧ (∀ i, ex = some i → ∃ f ∈ Q, i = f.r.task + 2 ∧ ∃ rdy, f.k = .on rdy) ∧ Wd K cf d m ex [] Q calls W s

/-- **호출 `t`가 돈다**. `rs`를 가졌다. -/
def Run (d : D) (m : Mp) (t : Nat) (rs : Rs Λ X) (W : CW E.C (WT (Gh Λ X D U))) (s : store) : Prop :=
  ∃ Q calls, Wd K cf d m (some (t + 2)) [(t, rs)] Q calls W s

/-- 컴포넌트가 지켜야 하는 것 -/
structure CfOk : Prop where
  nw : ∀ d calls, NwOk E (cf.sts d calls) cf.Os
  os : ∀ d calls pr, OsOk E K (WT (Gh Λ X D U)) (cf.sts d calls) pr cf.Os
  /-- 호출이 겹치는 성분이면, 아주 많이 불린 뒤에는 trap해도 된다. 기록을 지우지 않아야 이것을 말할 수 있다 -/
  trap : cf.par = true → ∀ d calls f, Crowd cf.hm calls → E.C.ok (cf.sts d calls f) .trap
  /-- 콜백으로 자는 호출에는 기록이 남아 있고, 쥔 핸들이 많지 않다 -/
  fk : ∀ d f, cf.Fk d f → f.g.rs.x.isSome = true ∧ f.g.rs.hs.length ≤ cf.hm
  cxl : ∀ d calls f c, ¬ E.C.req (cf.sts d calls f) (.cancel c)
  exps : ∀ nm e, E.C.iface.exports nm = some e → IsCb e
  /-- 바깥이 쥔 읽는 끝은 인자가 될 수 있다 -/
  argA : ∀ c l x y t, cf.Os c → c.S l [] x y → x.readable = true → ValType.beqOpt x.t t = true → x.state = .IDLE → x.outside = true →
    ∃ a : InCh Λ, a.c.a = c.a ∧ Cb c a.c ∧ (∀ l g y, c.S l g x y → a.c.S l g x y) ∧ cf.Ag x.stream t a ∧ a.Ok ∧ (∀ d m rs, a.c.a ∈ rs.pr → Good K cf d m rs a.c) ∧ ∀ i d m rs, Good K cf d m rs (a.c' i)
  /-- 성분이 내보낸 끝의 장부는 그렇게 적혀 있다 -/
  argB : ∀ c l x y, cf.Os c → c.S l [] x y → y.outside = true → y.readable = true → cf.Own l
  /-- 부름은 호출의 기록만 남긴다 -/
  call : ∀ nm e, E.C.iface.exports nm = some e → ∀ d calls f t args, E.C.req (cf.sts d calls f) (.call (t + 1) nm args) → (∃ hs, Given hs e.ft.params args) → (∀ o ∈ Val.endsList args, ¬ cf.Own (f o)) ∧
    ∀ cl, ArgsC e.ft.params args cl → AgC cf.Ag e.ft.params cl → ∃ x, E.C.next (cf.sts d calls f) (.call (t + 1) nm args) = cf.sts d (upd calls (t + 1) (some x)) f ∧ cf.En nm args cl x
  fit : ∀ d, Fit K cf d (cf.M d)
end

section
variable {E : Env0} {K : Contracts} {Λ X D U : Type} {cf : Cf E Λ X D U} {d : D} {m : Mp} {ex : Option Nat} {R : List (Nat × Rs Λ X)} {Q Q' : List (WT (Gh Λ X D U))} {calls : Nat → Option X}
  {W Wb : CW E.C (WT (Gh Λ X D U))} {s : store} {t : Nat} {rs rs' : Rs Λ X}

theorem Bk.perm (h : Bk K cf d m ex R Q calls Wb) (hp : Q.Perm Q') : Bk K cf d m ex R Q' calls Wb := by
  have hA : (R ++ Q.map kv).Perm (R ++ Q'.map kv) := (hp.map kv).append_left R
  exact ⟨h.hk.perm (hA.flatMap_right _), h.sk.perm (hA.flatMap_right _), (hA.map _).nodup_iff.mp h.tk, fun a ha => h.xs a (hA.mem_iff.mpr ha), fun a ha => h.pr a (hA.mem_iff.mpr ha),
    fun u hu => h.prn u fun a ha => hu a (hA.mem_iff.mp ha), fun f hf => h.L f (hp.mem_iff.mpr hf), fun i f hf => ⟨hp.mem_iff.mp (h.Ln i f hf).1, (h.Ln i f hf).2⟩,
    by rw [h.nt, (hp.filter lv).length_eq], h.exv, h.q0, fun f hf => h.slp f (hp.mem_iff.mpr hf), h.good, h.fit⟩

/-- 살아 있는 채널은 모두 지켜진다 -/
theorem Bk.goods (h : Bk K cf d m ex R Q calls Wb) : ∀ c ∈ (R ++ Q.map kv).flatMap (·.2.cs), c.Ok E K (WT (Gh Λ X D U)) (cf.sts d calls) Wb.V.pr m := by
  intro c hc
  obtain ⟨a, ha, hc⟩ := List.mem_flatMap.mp hc
  have hpr : ∀ o ∈ a.2.pr, ∃ u, o ∈ Wb.V.pr u := fun o ho => ⟨a.1, by rw [h.pr a ha]; exact ho⟩
  rcases List.mem_append.mp ha with ha | ha
  · exact (h.good a ha c hc).2 calls _ hpr
  · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp ha
    obtain ⟨-, -, hs⟩ := h.slp f hf
    have hc : c ∈ f.g.rs.cs := hc
    split at hs
    · obtain ⟨cl, x, -, -, -, h5, -, h6, -⟩ := hs
      have hc' : c ∈ cl.map (·.c) := by rw [h6] at hc; exact hc
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hc'
      exact ((h5 y hy).2.1 d m f.g.rs (by rw [h6]; exact List.mem_map.mpr ⟨y, hy, rfl⟩)).2 calls _ hpr
    · exact (hs.2.2.2 c hc).2 calls _ hpr
    · exact (h.fit f hs.2.1 c hc).2 calls _ hpr
    · exact (h.fit f hs.2 c hc).2 calls _ hpr
    · exact hs.elim

/-- 태스크가 같은 자는 호출은 하나뿐이다 -/
theorem Bk.uniq (h : Bk K cf d m ex R Q calls Wb) {f g : WT (Gh Λ X D U)} (hf : f ∈ Q) (hg : g ∈ Q) (he : f.r.task = g.r.task) : f = g :=
  Option.some.inj ((h.L f hf).symm.trans (by rw [he]; exact h.L g hg))
theorem Bk.nin (h : Bk K cf d m ex [(t, rs)] Q calls Wb) {f : WT (Gh Λ X D U)} (hf : f ∈ Q) : f.r.task ≠ t := by
  intro he
  have := (List.nodup_cons.mp h.tk).1
  exact this (List.mem_map.mpr ⟨kv f, List.mem_map.mpr ⟨f, hf, rfl⟩, he⟩)

theorem len_one {α : Type} {l : List α} (hn : l.Nodup) (h : ∀ a ∈ l, ∀ b ∈ l, a = b) : l.length ≤ 1 := by
  match l with
  | [] => exact Nat.zero_le _
  | [_] => exact Nat.le_refl _
  | a :: b :: l =>
    exact ((List.nodup_cons.mp hn).1 (by rw [h a (by simp) b (by simp)]; exact List.mem_cons_self ..)).elim

/-- 겹치지 않는 컴포넌트에서 들어와 있는 호출은 하나뿐이다 -/
theorem Bk.few (h : Bk K cf d m ex [] Q calls Wb) (hp : cf.par = false) : Wb.nt ≤ 1 := by
  rw [h.nt, List.length_nil, Nat.zero_add]
  have hn : Q.Nodup := by
    have := h.tk
    rw [List.nil_append, List.map_map] at this
    exact List.Pairwise.imp (fun h e => h (by rw [e])) (List.pairwise_map.mp this)
  have key : ∀ f ∈ Q.filter lv, ex = some (f.r.task + 2) := by
    intro f hf
    obtain ⟨hf, hl⟩ := List.mem_filter.mp hf
    obtain ⟨-, -, hs⟩ := h.slp f hf
    unfold lv at hl
    split at hs
    · rename_i he; rw [he] at hl; cases hl
    · exact hs.1
    · rw [hp] at hs; cases hs.1
    · rw [hp] at hs; cases hs.1
    · exact hs.elim
  refine len_one (hn.filter _) fun f hf g hg => ?_
  have := (key f hf).symm.trans (key g hg)
  exact h.uniq (List.mem_filter.mp hf).1 (List.mem_filter.mp hg).1 (by simpa using this)

/-- 도는 호출이 있으면 겹치지 않는 컴포넌트에서 나머지는 모두 줄을 섰다 -/
theorem Bk.alone (h : Bk K cf d m (some (t + 2)) [(t, rs)] Q calls Wb) (hp : cf.par = false) : (∀ f ∈ Q, lv f = false) ∧ ∀ f ∈ Q, f.g.rs.hs = [] ∧ f.g.rs.ws = [] := by
  have key : ∀ f ∈ Q, lv f = false ∧ f.g.rs.hs = [] ∧ f.g.rs.ws = [] := by
    intro f hf
    obtain ⟨-, -, hs⟩ := h.slp f hf
    unfold lv
    split at hs
    · rename_i he; obtain ⟨cl, x, -, -, -, -, -, h6, -⟩ := hs; rw [he, h6]; exact ⟨rfl, rfl, rfl⟩
    · exact (h.nin hf (by simpa using hs.1.symm)).elim
    · rw [hp] at hs; cases hs.1
    · rw [hp] at hs; cases hs.1
    · exact hs.elim
  exact ⟨fun f hf => (key f hf).1, fun f hf => (key f hf).2⟩

theorem Bk.few1 (h : Bk K cf d m (some (t + 2)) [(t, rs)] Q calls Wb) (hp : cf.par = false) : Wb.nt = 1 ∧ Wb.V.n = rs.hs.length := by
  obtain ⟨h1, h2⟩ := h.alone hp
  constructor
  · rw [h.nt, List.filter_eq_nil_iff.mpr fun f hf => by rw [h1 f hf]; simp]; rfl
  · rw [h.hk.len]
    have : (Q.map kv).flatMap (·.2.hs) = [] := by
      rw [List.flatMap_eq_nil_iff]
      intro a ha
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp ha
      exact (h2 f hf).1
    show (rs.hs ++ (Q.map kv).flatMap (·.2.hs)).length = _
    rw [this, List.append_nil]

theorem len_hs {h : Nat} : ∀ {l : List (WT (Gh Λ X D U))}, (∀ f ∈ l, f.g.rs.hs.length ≤ h) → ((l.map kv).flatMap (·.2.hs)).length ≤ l.length * h
  | [], _ => Nat.zero_le _
  | f :: l, hl => by
    have h1 := hl f (List.mem_cons_self ..)
    have h2 := len_hs fun g hg => hl g (List.mem_cons_of_mem _ hg)
    simp only [List.map_cons, List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
    have : (kv f).2.hs.length = f.g.rs.hs.length := rfl
    omega

/-- 자는 호출들에는 저마다 기록이 남아 있다. import 안에서 자는 하나는 빼고 센다 -/
theorem Bk.many (ho : CfOk K cf) (h : Bk K cf d m ex R Q calls Wb) : ∃ l : List Nat, l.Nodup ∧ (∀ t ∈ l, (calls (t + 1)).isSome = true) ∧ Q.length ≤ l.length + 1 ∧
    ((∀ f ∈ Q, ex ≠ some (f.r.task + 2)) → Q.length = l.length ∧ ((Q.map kv).flatMap (·.2.hs)).length ≤ l.length * cf.hm) := by
  have ht : (Q.map (·.r.task)).Nodup := by
    have := h.tk
    rw [List.map_append, List.map_map] at this
    exact (List.nodup_append.mp this).2.1
  have key : ∀ f ∈ Q, ex ≠ some (f.r.task + 2) → f.g.rs.x.isSome = true ∧ f.g.rs.hs.length ≤ cf.hm := by
    intro f hf hne
    obtain ⟨-, -, hs⟩ := h.slp f hf
    split at hs
    · obtain ⟨cl, x, -, -, -, -, -, h6, -⟩ := hs; rw [h6]; exact ⟨rfl, Nat.zero_le _⟩
    · exact (hne hs.1).elim
    · exact ho.fk _ _ hs.2.1
    · exact ho.fk _ _ hs.2
    · exact hs.elim
  have hx : ∀ f ∈ Q, calls (f.r.task + 1) = f.g.rs.x := fun f hf => h.xs (kv f) (List.mem_append_right _ (List.mem_map.mpr ⟨f, hf, rfl⟩))
  let p : WT (Gh Λ X D U) → Bool := fun f => decide (ex ≠ some (f.r.task + 2))
  refine ⟨(Q.filter p).map (·.r.task), ht.sublist (List.filter_sublist.map _), fun t ht => ?_, ?_, fun hall => ?_⟩
  · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp ht
    obtain ⟨hf, hp⟩ := List.mem_filter.mp hf
    rw [hx f hf]; exact (key f hf (of_decide_eq_true hp)).1
  · have h1 : (Q.filter fun f => !p f).length ≤ 1 := by
      refine len_one ((List.Pairwise.imp (fun h e => h (by rw [e])) (List.pairwise_map.mp ht)).filter _) fun f hf g hg => ?_
      obtain ⟨hf, hf'⟩ := List.mem_filter.mp hf
      obtain ⟨hg, hg'⟩ := List.mem_filter.mp hg
      have a : ex = some (f.r.task + 2) := by simpa [p] using hf'
      have b : ex = some (g.r.task + 2) := by simpa [p] using hg'
      exact h.uniq hf hg (by simpa using a.symm.trans b)
    have h2 := List.length_eq_countP_add_countP p (l := Q)
    rw [List.countP_eq_length_filter, List.countP_eq_length_filter] at h2
    rw [List.length_map]
    have h3 : (Q.filter fun a => decide ¬ p a = true) = Q.filter fun f => !p f := List.filter_congr fun f _ => by cases p f <;> rfl
    rw [h3] at h2
    omega
  · have h1 : Q.filter p = Q := List.filter_eq_self.mpr fun f hf => decide_eq_true (hall f hf)
    rw [h1, List.length_map]
    exact ⟨rfl, len_hs fun f hf => (key f hf (hall f hf)).2⟩

/-- 핸들을 `k`개 더 만들 자리가 있거나, 아주 많이 불렸다 -/
theorem Bk.seats (ho : CfOk K cf) (h : Bk K cf d m (some (t + 2)) [(t, rs)] Q calls Wb) {k : Nat} (hn : rs.hs.length + k ≤ cf.hm + 16) (hp : cf.par = true) (f : Nat → Option Λ) : E.C.ok (cf.sts d calls f) .trap ∨ Wb.V.n + k < TMAX := by
  obtain ⟨l, h1, h2, -, h3⟩ := h.many ho
  obtain ⟨h4, h5⟩ := h3 fun f hf e => h.nin hf (by simpa using e.symm)
  rcases Nat.lt_or_ge (Wb.V.n + k) TMAX with h6 | h6
  · exact .inr h6
  · refine .inl (ho.trap hp _ _ _ ⟨l, h1, h2, ?_⟩)
    have h7 : Wb.V.n = rs.hs.length + ((Q.map kv).flatMap (·.2.hs)).length := by rw [h.hk.len]; exact List.length_append
    rw [Nat.mul_add, Nat.mul_one]; omega

theorem Bk.room (ho : CfOk K cf) (h : Bk K cf d m ex R Q calls Wb) (hR : R = [] ∨ (∃ t rs, R = [(t, rs)] ∧ ex = some (t + 2))) : ∀ f, Wb.nt < TMAX ∨ E.C.ok (cf.sts d calls f) .trap := by
  intro f
  cases hp : cf.par with
  | true =>
    obtain ⟨l, h1, h2, h3, -⟩ := h.many ho
    rcases Nat.lt_or_ge Wb.nt TMAX with h6 | h6
    · exact .inl h6
    · refine .inr (ho.trap hp _ _ _ ⟨l, h1, h2, ?_⟩)
      have h7 := h.nt
      have h8 : (Q.filter lv).length ≤ Q.length := List.length_filter_le ..
      have h9 : R.length ≤ 1 := by rcases hR with rfl | ⟨_, _, rfl, -⟩ <;> simp
      rw [Nat.mul_add, Nat.mul_one]; omega
  | false =>
    refine .inl ?_
    have : (1 : Nat) < TMAX := by decide
    rcases hR with rfl | ⟨t, rs, rfl, rfl⟩
    · have := h.few hp; omega
    · have := (h.few1 hp).1; omega

/-- **바깥 차례** -/
theorem wd_moves (ho : CfOk K cf) (hR : R = [] ∨ (∃ t rs, R = [(t, rs)] ∧ ex = some (t + 2))) : Moves E K (Wd K cf d m ex R Q calls) := by
  useI E.I, noHost
  refine moves_cover ?_
  rintro W s ⟨Wb, h1, h2⟩
  exact ⟨_, chs_moves (ho.nw _ _) (ho.os _ _ _) h1.goods (h1.room ho hR) h1.sk.sub, h2, fun _ _ h => ⟨Wb, h1, h⟩⟩

theorem inv_moves (ho : CfOk K cf) : Moves E K (Inv K cf) := by
  useI E.I, noHost
  refine moves_cover ?_
  rintro W s ⟨d, m, ex, Q, calls, h1, h2, h3⟩
  exact ⟨_, wd_moves ho (.inl rfl), h3, fun _ _ h => ⟨d, m, ex, Q, calls, h1, h2, h⟩⟩

theorem run_moves (ho : CfOk K cf) : Moves E K (Run K cf d m t rs) := by
  useI E.I, noHost
  refine moves_cover ?_
  rintro W s ⟨Q, calls, h⟩
  exact ⟨_, wd_moves ho (.inr ⟨t, rs, rfl, rfl⟩), h, fun _ _ h => ⟨Q, calls, h⟩⟩

theorem run_room (ho : CfOk K cf) (h : Run K cf d m t rs W s) : Room E W := by
  obtain ⟨Q, calls, Wb, h1, h2⟩ := h
  exact h2.room (h1.room ho (.inr ⟨t, rs, rfl, rfl⟩))

/-- `Wb`의 줄은 `W`의 줄이다 -/
theorem _root_.Jeongbon.Assemble.React.Chs.L {cs : List (Chan Λ)} {sts : (Nat → Option Λ) → E.C.W} {Os : Chan Λ → Prop} (h : Chs sts Os cs Wb m W s) : W.L = Wb.L ∧ W.nt = Wb.nt ∧ W.ex = Wb.ex ∧ W.V.nb = Wb.V.nb ∧ W.V.bp = Wb.V.bp ∧ W.V.cq = Wb.V.cq ∧ W.V.pr = Wb.V.pr ∧ W.V.hd = Wb.V.hd ∧ W.V.n = Wb.V.n := by
  obtain ⟨f, ob, got, os, -, -, -, -, -, -, -, -, rfl⟩ := h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem kv_mem {a : Nat × Rs Λ X} : a ∈ Q.map kv ↔ ∃ f ∈ Q, kv f = a := List.mem_map

/-- 도는 호출이 잔다 -/
theorem Bk.sleep (h : Bk K cf d m (some (t + 2)) [(t, rs)] Q calls Wb) {g : Gh Λ X D U} {r : CS} {k : WK} {ex' : Option Nat} (hr : r.task = t) (hg : g.rs = rs) (hl : lv ⟨g, r, k⟩ = true) (hs : Slpg K cf d m ex' ⟨g, r, k⟩) (hex : ex' = some (t + 2) ∨ ex' = none) :
    Bk K cf d m ex' [] (⟨g, r, k⟩ :: Q) calls { Wb with L := upd Wb.L (t + 2) (some ⟨g, r, k⟩), ex := ex' } := by
  subst hr
  have e : [] ++ (⟨g, r, k⟩ :: Q).map kv = [(r.task, rs)] ++ Q.map kv := by rw [← hg]; rfl
  refine ⟨by rw [e]; exact h.hk, by rw [e]; exact h.sk, by rw [e]; exact h.tk, by rw [e]; exact h.xs, by rw [e]; exact h.pr, by rw [e]; exact h.prn, fun f hf => ?_, fun i f hf => ?_, ?_, rfl, h.q0, fun f hf => ?_, (fun a ha => by cases ha), h.fit⟩
  · rcases List.mem_cons.mp hf with rfl | hf
    · simp [upd]
    · have := h.nin hf
      simp only [upd]; rw [if_neg (by omega)]; exact h.L f hf
  · simp only [upd] at hf
    split at hf
    · cases hf; exact ⟨List.mem_cons_self .., ‹_›⟩
    · exact ⟨List.mem_cons_of_mem _ (h.Ln i f hf).1, (h.Ln i f hf).2⟩
  · rw [List.filter_cons, if_pos hl]; simp only [h.nt, List.length_cons, List.length_nil]; omega
  · rcases List.mem_cons.mp hf with rfl | hf
    · exact hs
    · have h1 := h.slp f hf
      refine ⟨h1.1, h1.2.1, ?_⟩
      have h2 := h1.2.2
      split at h2
      · exact h2
      · exact (h.nin hf (by simpa using h2.1.symm)).elim
      · exact h2
      · exact h2
      · exact h2

/-- 자던 호출이 깬다 -/
theorem Bk.wake {f : WT (Gh Λ X D U)} (h : Bk K cf d m ex [] (f :: Q) calls Wb) (hex : ex = none ∨ ex = some (f.r.task + 2)) (hl : lv f = true) (hgd : ∀ c ∈ f.g.rs.cs, Good K cf d m f.g.rs c) :
    Bk K cf d m (some (f.r.task + 2)) [(f.r.task, f.g.rs)] Q calls { Wb with L := upd Wb.L (f.r.task + 2) none, ex := some (f.r.task + 2) } := by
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
  · have := h.nt; rw [List.filter_cons, if_pos hl] at this; simp only [this, List.length_cons, List.length_nil]; omega
  · have h1 := h.slp g (List.mem_cons_of_mem _ hg)
    refine ⟨h1.1, h1.2.1, ?_⟩
    have h2 := h1.2.2
    split at h2
    · exact h2
    · rcases hex with rfl | rfl
      · cases h2.1
      · exact (ht g hg (by simpa using h2.1.symm)).elim
    · exact h2
    · exact h2
    · exact h2
  · obtain rfl := List.mem_singleton.mp ha
    exact hgd

/-- import 안에서 잔다 -/
theorem run_sleep [Inhabited U] (h : Run K cf d m t rs W s) {r : CS} {rdy : Ready} (hr : r.task = t) (h1 : r.me = none) (h2 : r.solo = true) :
    Inv K cf { W with L := upd W.L r.a (some ⟨⟨d, rs, m, default⟩, r, .on rdy⟩) } s := by
  obtain ⟨Q, calls, Wb, h3, h4⟩ := h
  subst hr
  rw [CS.a_main h1]
  have hb := h3.sleep (g := ⟨d, rs, m, default⟩) (r := r) (k := .on rdy) (ex' := some (r.task + 2)) rfl rfl rfl ⟨h1, h2, rfl, rfl, rfl, fun c hc => h3.good _ (List.mem_singleton.mpr rfl) c hc⟩ (.inl rfl)
  refine ⟨d, m, some (r.task + 2), _ :: Q, calls, (fun h => by cases h), fun i hi => ⟨_, List.mem_cons_self .., (Option.some.inj hi).symm, rdy, rfl⟩, _, hb, ?_⟩
  obtain ⟨f, ob, got, os, a1, a2, a3, a4, a5, a6, hnl, a7, rfl⟩ := h4
  refine ⟨f, ob, got, os, a1, a2, a3, a4, a5, a6, hnl, a7, ?_⟩
  have := h3.exv
  dsimp only
  rw [← this]

/-- 자던 호출을 찾는다 -/
theorem wd_find (h : Wd K cf d m ex [] Q calls W s) {i : Nat} {f : WT (Gh Λ X D U)} (h1 : W.L i = some f) : i = f.r.task + 2 ∧ ∃ Q', Wd K cf d m ex [] (f :: Q') calls W s := by
  obtain ⟨Wb, h2, h3⟩ := h
  rw [h3.L.1] at h1
  obtain ⟨h4, h5⟩ := h2.Ln _ _ h1
  obtain ⟨l1, l2, rfl⟩ := List.append_of_mem h4
  have hp : (l1 ++ f :: l2).Perm (f :: (l1 ++ l2)) := List.perm_middle
  exact ⟨h5, l1 ++ l2, Wb, h2.perm hp, h3.perm (((hp.map kv).append_left []).flatMap_right _)⟩

/-- 깬다 -/
theorem inv_wake (h : Inv K cf W s) {r : CS} {g : Gh Λ X D U} {rdy : Ready} (hme : r.me = none) (h1 : W.L r.a = some ⟨g, r, .on rdy⟩) :
    Run K cf g.d g.m r.task g.rs { W with L := upd W.L r.a none } s := by
  obtain ⟨d, m, ex, Q, calls, -, -, h2⟩ := h
  rw [CS.a_main hme] at h1 ⊢
  obtain ⟨-, Q', Wb, h3, h4⟩ := wd_find h2 h1
  obtain ⟨-, -, b1, b2, b3, b4⟩ := h3.slp _ (List.mem_cons_self ..)
  dsimp only at b1 b2 b3 b4
  subst b2 b3
  refine ⟨Q', calls, _, h3.wake (.inr b1) rfl b4, ?_⟩
  obtain ⟨f, ob, got, os, a1, a2, a3, a4, a5, a6, hnl, a7, rfl⟩ := h4
  refine ⟨f, ob, got, os, a1, a2, a3, a4, a5, a6, hnl, a7, ?_⟩
  have := h3.exv
  dsimp only
  rw [← b1, ← this]

/-- 취소는 없고, 취소를 전하려고 자는 자리도 없다 -/
theorem inv_no (h : Inv K cf W s) : (∀ t, W.V.cq t = false) ∧ ∀ i g r, W.L i ≠ some ⟨g, r, .cxl⟩ := by
  obtain ⟨d, m, ex, Q, calls, -, -, h2⟩ := h
  refine ⟨fun t => ?_, fun i g r hi => ?_⟩
  · obtain ⟨Wb, h3, h4⟩ := h2
    rw [h4.L.2.2.2.2.2.1, h3.q0.2.2]
  · obtain ⟨-, Q', Wb, h3, h4⟩ := wd_find h2 hi
    exact (h3.slp _ (List.mem_cons_self ..)).2.2
end
end Jeongbon.Assemble.React.Multi
