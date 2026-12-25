import Jeongbon.Assemble.ReactNF

/-!
# 채널 종류: 퓨처 (무신뢰, design.md 8.12.1의 2)

- `fIn`: 바깥이 쓰고 성분이 읽는 퓨처. `FiL`: 명세가 그 일을 적는 방식. `fInD`: 성분이 읽는 끝을 버린 뒤.
- `fOut`: 성분이 쓰고 바깥이 읽는 퓨처. `FoL`: 명세가 그 일을 적는 방식. `fOutD`: 성분이 쓰는 끝을 버린 뒤.

값의 타입 `t`가 `none`이면 값 없는 퓨처이다.
-/

set_option linter.unusedSectionVars false

namespace Jeongbon.Assemble.React
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Logic.Conc Jeongbon.Wasm.ScDrf Jeongbon.Rules Jeongbon.Abi Jeongbon.Decode Jeongbon.Assemble Jeongbon.Valid Jeongbon.Lib

/-- 바깥이 쓰는 퓨처를 두고 명세가 아는 것 -/
structure FLed where
  /-- 건넸다고 바깥이 확인한 값 -/
  done : Option Val := none
  /-- 바깥이 지금 쓰는 값 -/
  cur : Option Val := none
  /-- 바깥이 쓰는 끝을 닫았다 -/
  closed : Bool := false
  /-- 성분에 건네기 전에 바깥이 스스로 읽는 끝에서 닫힘을 보았다 -/
  seen : Bool := false

/-- 명세가 퓨처 (`o`, `e`)에 바깥이 쓰는 일을 적는 방식 -/
structure FiL (C : RSpec) {Λ : Type} (sts : (Nat → Option Λ) → C.W) (mk : FLed → Λ) (o e : Nat) : Prop where
  write : ∀ f b v, f e = some (mk ⟨none, none, false, b⟩) → C.next (sts f) (.write e [v]) = sts (upd f e (some (mk ⟨none, some v, false, b⟩)))
  sent : ∀ f b v c, f e = some (mk ⟨none, some v, false, b⟩) → C.ok (sts f) (.copied e c 0 []) ∧ C.next (sts f) (.copied e c 0 []) = sts (upd f e (some (mk ⟨some v, none, false, b⟩)))
  unsent : ∀ f b v c, f e = some (mk ⟨none, some v, false, b⟩) → C.ok (sts f) (.copied e c 2 []) ∧ C.next (sts f) (.copied e c 2 []) = sts (upd f e (some (mk ⟨none, none, false, b⟩)))
  cancel : ∀ f b v, f e = some (mk ⟨none, some v, false, b⟩) → C.next (sts f) (.cancelCopy e) = sts f
  drop : ∀ f d b, f e = some (mk ⟨d, none, false, b⟩) → C.next (sts f) (.dropEnd e) = sts (upd f e (some (mk ⟨d, none, true, b⟩)))
  /-- 바깥이 제가 쥔 읽는 끝에서 닫힘을 본다 -/
  seen : ∀ f c, f o = none → f e = some (mk ⟨none, none, true, false⟩) → C.ok (sts f) (.copied o c 1 []) ∧ C.next (sts f) (.copied o c 1 []) = sts (upd f e (some (mk ⟨none, none, true, true⟩)))
  /-- 읽는 끝은 건네기만 한다 -/
  noRead : ∀ f l n, f o = none → f e = some (mk l) → ¬ C.req (sts f) (.read o n)
  noDrop : ∀ f l, f o = none → f e = some (mk l) → ¬ C.req (sts f) (.dropEnd o)

/-- 성분이 읽는 끝을 먼저 버릴 수 있으면: 바깥이 그 소식을 받는다 -/
def FiG (C : RSpec) {Λ : Type} (sts : (Nat → Option Λ) → C.W) (mk : FLed → Λ) (e : Nat) : Prop :=
  ∀ f v b c, f e = some (mk ⟨none, v, false, b⟩) → C.ok (sts f) (.copied e c 1 []) ∧ C.next (sts f) (.copied e c 1 []) = sts (upd f e (some (mk ⟨none, none, false, b⟩)))

/-- 성분이 쓰는 퓨처를 두고 명세가 아는 것. `p`는 성분이 정한 그 퓨처의 뜻이다 -/
structure HF (P : Type) where
  p : P
  /-- 바깥이 받은 값 -/
  took : Option Val := none
  /-- 바깥이 읽는 중 -/
  want : Bool := false

/-- 명세가 퓨처의 읽기를 적는 방식. `al p v`: `v`를 건네도 된다 -/
structure FoL (C : RSpec) {Λ P : Type} (al : P → Val → Prop) (sts : (Nat → Option Λ) → C.W) (mk : HF P → Λ) (J : (Nat → Option Λ) → Prop := fun _ => True) : Prop where
  read : ∀ f h p, f h = some (mk ⟨p, none, false⟩) → C.next (sts f) (.read h 1) = sts (upd f h (some (mk ⟨p, none, true⟩)))
  took : ∀ f h p v c, J f → f h = some (mk ⟨p, none, true⟩) → al p v → C.ok (sts f) (.copied h c 0 [v]) ∧ C.next (sts f) (.copied h c 0 [v]) = sts (upd f h (some (mk ⟨p, some v, false⟩)))
  unread : ∀ f h p c, f h = some (mk ⟨p, none, true⟩) → C.ok (sts f) (.copied h c 2 []) ∧ C.next (sts f) (.copied h c 2 []) = sts (upd f h (some (mk ⟨p, none, false⟩)))
  cancel : ∀ f h p, f h = some (mk ⟨p, none, true⟩) → C.next (sts f) (.cancelCopy h) = sts f
  drop : ∀ f h p d, f h = some (mk ⟨p, d, false⟩) → C.next (sts f) (.dropEnd h) = sts (upd f h none)

/-- 바깥의 것 -/
def hR : Rd := { own := false }

/-- 값이 타입에 맞는다 -/
def FitO : Option ValType → Val → Prop
  | some t, v => Fits AnyH t v
  | none, v => v = unitVal

/-- 바깥이 쓰는 끝이 하는 일과 장부 -/
def PbL (pb : Ph) (l : FLed) (z : Option Val) : Prop := match l.cur with
  | some v => l.done = none ∧ (∃ c, pb = .busy (.host [v] 0 1) c) ∧ (z = none ∨ z = some v)
  | none => z = l.done ∧ (pb = .fin ∨ (pb = .idle ∧ z = none))

/-- 바깥이 읽는 끝이 하는 일과 장부 -/
def PrL {P : Type} (pb : Ph) (l : HF P) (z : Option Val) : Prop :=
  if l.want then l.took = none ∧ ∃ c, pb = .busy (.host [] 0 1) c else z = l.took ∧ (pb = .fin ∨ (pb = .idle ∧ z = none))

section
variable {Λ P : Type}

/-- 성분이 아직 받지 않은 읽는 끝이 하는 일은 장부가 정한다 -/
def phI (F : Rd) (pa : Ph) (l : FLed) : Ph := if F.own || F.pm then pa else if l.seen then .fin else .idle

/-- 받은 값은 바깥이 쓴 값이다. `cl`: 바깥이 값 없이 닫은 것을 보았다 -/
def fInK (mk : FLed → Λ) (rcv : Option Val) (cl : Prop) (l : Option Λ) : Prop :=
  ∃ l0, l = some (mk l0) ∧ (∀ v, rcv = some v → l0.done = some v ∨ l0.cur = some v) ∧ (cl → l0.closed = true ∧ l0.done = none ∧ l0.cur = none)
theorem PbL.kn {pb : Ph} {l : FLed} {v : Val} (h : PbL pb l (some v)) : l.done = some v ∨ l.cur = some v := by
  unfold PbL at h
  split at h
  · rename_i hc; obtain ⟨-, -, h | h⟩ := h
    · cases h
    · exact .inr (hc.trans h.symm)
  · exact .inl h.1.symm

/-- 바깥이 쓰고 성분이 읽는 퓨처. `pa`: 읽는 끝이 하는 일. `rcv`: 이미 받은 값 -/
def fIn (mk : FLed → Λ) (t : Option ValType) (F : Rd) (pa : Ph) (rcv : Option Val) (o e : Nat) : Chan Λ :=
  { a := o, b := e, S := fun l got x y => ∃ l0 z, l = some (mk l0) ∧ (phI F pa l0 = .fin → rcv = z) ∧ ((rcv = none ∧ got = z.toList) ∨ (rcv = z ∧ got = [])) ∧ (∀ v, l0.cur = some v ∨ z = some v → FitO t v) ∧ FS t true F e (phI F pa l0) l0.closed z x ∧
    ((l0.closed = true ∧ y.outside = false ∧ l0.cur = none ∧ z = l0.done) ∨ (l0.closed = false ∧ ∃ pb, FS t false hR o pb false z y ∧ PbL pb l0 z))
    kn := fInK mk rcv (F.own = true ∧ pa = .fin ∧ rcv = none)
    ks := by
      rintro l got x y ⟨l0, z, h1, hz, h2, -, h4, h3⟩
      refine ⟨l0, h1, ?_, ?_⟩
      rotate_left
      · rintro ⟨ho, rfl, rfl⟩
        obtain rfl := hz (by unfold phI; rw [ho]; rfl)
        have hcl : l0.closed = true := by
          unfold phI at h4
          rw [ho, Bool.true_or, if_pos rfl] at h4
          generalize l0.closed = c at h4 ⊢
          cases h4; rfl
        rcases h3 with ⟨-, -, a, b⟩ | ⟨h, -⟩
        · exact ⟨hcl, b.symm, a⟩
        · rw [hcl] at h; cases h
      rintro v rfl
      rcases h2 with ⟨h, -⟩ | ⟨rfl, -⟩
      · cases h
      · rcases h3 with ⟨-, -, -, h⟩ | ⟨-, pb, -, h⟩
        · exact .inl h.symm
        · exact h.kn }

/-- 성분이 읽는 끝을 버린 퓨처. `rcv`: 버리기 전에 받은 값. `cl`: 버리기 전에 바깥이 값 없이 닫은 것을 보았다 -/
def fInD (mk : FLed → Λ) (t : Option ValType) (o e : Nat) (rcv : Option Val := none) (cl : Prop := False) : Chan Λ :=
  { a := o, b := e, S := fun l got x y => got = [] ∧ x.outside = false ∧ ∃ l0 z, l = some (mk l0) ∧ ((∀ v, rcv = some v → z = some v) ∧ (cl → l0.closed = true ∧ z = none)) ∧ ((l0.closed = true ∧ y.outside = false ∧ l0.cur = none ∧ z = l0.done) ∨ (l0.closed = false ∧ ∃ pb, FS t false hR o pb true z y ∧ PbL pb l0 z))
    kn := fInK mk rcv cl
    ks := by
      rintro l got x y ⟨-, -, l0, z, h1, ⟨h2, h4⟩, h3⟩
      refine ⟨l0, h1, fun v hv => ?_, fun hc => ?_⟩
      rotate_left
      · obtain ⟨hcl, rfl⟩ := h4 hc
        rcases h3 with ⟨-, -, a, b⟩ | ⟨h, -⟩
        · exact ⟨hcl, b.symm, a⟩
        · rw [hcl] at h; cases h
      obtain rfl := h2 v hv
      rcases h3 with ⟨-, -, -, h⟩ | ⟨-, pb, -, h⟩
      · exact .inl h.symm
      · exact h.kn }

/-- 내보내는 퓨처의 읽는 끝 -/
inductive RfS (t : Option ValType) (g : Nat) (p : P) : Option Nat → End → Option (HF P) → Bool → Option Val → Prop
  /-- 아직 성분이 핸들 `i`로 쥐고 있다 -/
  | mine {i l y} : FS t true { ix := some i } g .idle false none y → RfS t g p (some i) y l false none
  | own {y pb d w z} : FS t true hR g pb false z y → PrL pb (⟨p, d, w⟩ : HF P) z → RfS t g p none y (some ⟨p, d, w⟩) false z
  | gone {y z} : y.outside = false → RfS t g p none y none true z

def Ph.isBusy : Ph → Prop
  | .busy .. => True
  | _ => False

/-- 성분이 쓰고 바깥이 읽는 퓨처. `mi`: 읽는 끝을 아직 성분이 쥐고 있으면 그 핸들. `snt`: 지금 보내거나 이미 보낸 값 -/
def fOut (mk : HF P → Λ) (t : Option ValType) (F : Rd) (p : P) (mi : Option Nat) (pa : Ph) (snt : Option Val) (g h : Nat) (nd : List (Nat × (Option Λ → Prop)) := []) : Chan Λ :=
  { a := g, b := h, nd := nd, S := fun l got x y => got = [] ∧ ∃ l0 z gone, l = lgO mi (l0.map mk) ∧ FS t false F h pa gone z x ∧ (z = snt ∨ (pa.isBusy ∧ z = none)) ∧ RfS t g p mi y l0 gone z }

/-- 성분이 쓰는 끝을 버린 퓨처 -/
def fOutD (mk : HF P → Λ) (al : P → Val → Prop) (t : Option ValType) (g h : Nat) (nd : List (Nat × (Option Λ → Prop)) := []) : Chan Λ :=
  { a := g, b := h, nd := nd, S := fun l got x y => got = [] ∧ x.outside = false ∧ (y.outside = false ∨ ∃ l0 v pb, l = some (mk l0) ∧ FS t true hR g pb true (some v) y ∧ PrL pb l0 (some v) ∧ al l0.p v) }
end

/-! ## 두 버퍼 사이 -/

section
variable {K : Contracts} {c : Canon} {cx : Opts} {ptr : Nat} {v : Val}

theorem at_zero {t : ValType} : (Buf.at ⟨c, cx, ptr, 1⟩ t 0) = .guest (some t) c cx ptr 0 1 := by simp [Buf.at]

/-- 바깥이 쓴 값이 성분의 메모리에 놓인다 -/
theorem xf_in {t : ValType} {Mm : List Val → store → Prop} (hD : Dst K t ⟨c, cx, ptr, 1⟩ Mm) (hf : Fits AnyH t v) : Xf K (.host [v] 0 1) (.guest (some t) c cx ptr 0 1) v (Mm []) (Mm [v]) := by
  refine ⟨rfl, rfl, fun _ _ _ _ _ _ => .ret ⟨rfl, rfl, rfl, rfl, rfl⟩, fun cn T tk V s hM => ?_⟩
  rw [← at_zero]
  refine (t_fill (got := []) hD [v] s hM (Nat.le_refl _) (by simpa using hf)).mono ?_
  rintro _ _ s' ⟨rfl, rfl, h⟩
  exact ⟨rfl, h, rfl, rfl, _, _, _, _, _, _, rfl⟩

/-- 값 없는 퓨처 -/
theorem xf_unit {M0 : store → Prop} : Xf K (.host [unitVal] 0 1) (.guest none c cx ptr 0 1) unitVal M0 M0 :=
  ⟨rfl, rfl, fun _ _ _ _ _ _ => .ret ⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ _ _ _ h => .ret ⟨rfl, h, rfl, rfl, _, _, _, _, _, _, rfl⟩⟩

/-- 성분이 쓴 값을 바깥이 받는다 -/
theorem xf_out {t : ValType} {Mm : store → Prop} (hL : Lds K t ⟨c, cx, ptr, 1⟩ [v] Mm) : Xf K (.guest (some t) c cx ptr 0 1) (.host [] 0 1) v Mm Mm := by
  refine ⟨rfl, rfl, fun cn T tk V s hM => ?_, fun _ _ _ _ _ h => .ret ⟨rfl, h, rfl, rfl, _, _, rfl⟩⟩
  rw [← at_zero]
  refine (t_rd hL hM (j := 0) (m := 1) (Nat.le_refl _)).mono ?_
  rintro _ _ _ ⟨rfl, rfl, rfl⟩
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem xf_outU {M0 : store → Prop} : Xf K (.guest none c cx ptr 0 1) (.host [] 0 1) unitVal M0 M0 :=
  ⟨rfl, rfl, fun _ _ _ _ _ _ => .ret ⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ _ _ _ h => .ret ⟨rfl, h, rfl, rfl, _, _, rfl⟩⟩
end

/-! ## 바깥 차례 -/

section
variable {E : Env0} {K : Contracts} {G : Type} [Sy G] {Λ P : Type} {sts : (Nat → Option Λ) → E.C.W} {pr : Nat → List Nat} {M : (Nat → List Val) → store → Prop} {t : Option ValType} {F : Rd} {o e g h : Nat}

theorem FS.out {t r F oth ph gone z x} (h : FS t r F oth ph gone z x) : x.outside = !F.own := by obtain ⟨_, _, _, _, _, rfl⟩ := h.fe; simp [End.outside, fE]
theorem cst_ne {c : Bool} : cst c ≠ .IDLE := by cases c <;> simp [cst]
theorem FS.st_idle {t r F oth ph gone z x} (h : FS t r F oth ph gone z x) (hs : x.state = .IDLE) : ph = .idle ∧ z = none := by
  cases h with
  | idle => exact ⟨rfl, rfl⟩
  | shut => exact ⟨rfl, rfl⟩
  | fin => cases hs
  | over => cases hs
  | wait => exact (cst_ne hs).elim
  | stop => exact (cst_ne hs).elim
  | sent => exact (cst_ne hs).elim
theorem FS.st_cp {t r F oth ph gone z x} (h : FS t r F oth ph gone z x) (hs : x.state = .COPYING) : ∃ b, ph = .busy b false := by
  cases h with
  | idle => cases hs
  | shut => cases hs
  | fin => cases hs
  | over => cases hs
  | @wait b c => cases c with | false => exact ⟨_, rfl⟩ | true => cases hs
  | @stop b c => cases c with | false => exact ⟨_, rfl⟩ | true => cases hs
  | @sent b c => cases c with | false => exact ⟨_, rfl⟩ | true => cases hs
theorem FS.st_no {t r F oth ph gone z x} (h : FS t r F oth ph gone z x) (h1 : x.state ≠ .COPYING) (h2 : x.state ≠ .CANCELLING_COPY) : ph = .fin ∨ ph = .idle := by
  cases h with
  | idle => exact .inr rfl
  | shut => exact .inr rfl
  | fin => exact .inl rfl
  | over => exact .inl rfl
  | @wait b c => cases c with | false => exact (h1 rfl).elim | true => exact (h2 rfl).elim
  | @stop b c => cases c with | false => exact (h1 rfl).elim | true => exact (h2 rfl).elim
  | @sent b c => cases c with | false => exact (h1 rfl).elim | true => exact (h2 rfl).elim

/-- 바깥이 사건을 받는 프로그램 -/
theorem f_outTake {T : Prop} {tk : Nat → Prop} {cn : Canon} {V : HV} {u : Nat} {x x' : End} {ev : Nat × Nat × Nat} {s : store} {Q : Nat × Nat × List Val → HV → store → Prop} (h1 : V.ob u = some (.send x)) (h2 : ({ x with got := [] } : End).taken = some (ev, x'))
    (h3 : Q (ev.1, ev.2.2, x.got) (one V u x') s) : UWP K cn T tk Q (outTake u) V s := by
  rw [← one_self h1]
  unfold outTake
  refine o_end' (o_mod' (u_takeEnd one_u h2 ?_))
  rw [one_set]
  exact .ret h3

theorem two_two {V : HV} {a b : Nat} {x y x' y' : End} : two (two V a b x y) a b x' y' = two V a b x' y' := by
  refine hv_ext (fun _ => rfl) rfl (fun j => ?_) (fun _ => rfl) rfl rfl
  simp only [two, upd]; split <;> (try split) <;> rfl

/-- 받는 퓨처의 바깥 차례 -/
theorem fIn_ok {mk : FLed → Λ} {pa : Ph} {rcv : Option Val} (hS : FiL E.C sts mk o e) (ht : ∀ t', t = some t' → PlainTs [t'] = true) (hpm : F.pm = true → ∃ u, o ∈ pr u)
    (hD : ∀ bb c, pa = .busy bb c → ∀ got v, FitO t v → Xf K (.host [v] 0 1) bb v (fun s => M (upd got e []) s) (fun s => M (upd got e [v]) s)) :
    (fIn mk t F pa rcv o e).Ok E K G sts pr M := by
  refine .of ?_
  rintro hne φ W s f got rd wr hw hp hn hoo hnd a1 a2 ⟨l, z, hl, hfz, hg, hfit, hr, hwr⟩ hM hφ
  dsimp only [fIn] at hne a1 a2 hl hg hr hwr hφ ⊢
  have eV := two_eq (V := W.V) a1 a2
  have eV' : two W.V e o wr rd = W.V := (two_comm hne).symm.trans eV
  have back : ∀ l' got' x' y' s', (fIn mk t F pa rcv o e).S (some (mk l')) got' x' y' → M (upd got e got') s' → φ { W with w := sts (upd f e (some (mk l'))), V := two W.V o e x' y' } s' := fun l' got' x' y' s' h1 h2 => hφ _ _ _ _ _ h1 h2
  have hMg : ∀ s, M got s → M (upd got e (got e)) s := fun s h => by rw [upd_self rfl]; exact h
  refine ⟨fun h2 hz => ⟨fun b ev h3 h4 h5 => ?_, fun h3 h5 => ?_, fun h3 h4 h5 => ?_, fun h3 => ?_⟩, fun h2 hz => ⟨fun b ev h3 h4 h5 => ?_, fun h3 h5 => ?_, fun h3 h4 h5 => ?_, fun h3 => ?_⟩⟩
  · obtain ⟨_, _, _, _, _, rfl⟩ := hr.fe
    rcases h4 with ⟨h, -⟩ | ⟨-, k, -, -, rfl⟩
    · cases h
    · rw [hw] at h5; exact (hS.noRead _ _ _ hoo hl h5).elim
  · have ho : F.own = false := by rw [hr.out] at h2; simpa using h2
    have hq : F.pm = false := by cases hq : F.pm <;> first | rfl | (obtain ⟨u', hu'⟩ := hpm hq; exact (hz u' hu').elim)
    obtain ⟨b, hb⟩ := hr.st_cp h3
    unfold phI at hb
    rw [ho, hq, if_neg (by simp)] at hb
    split at hb <;> cases hb
  · rw [hw] at h5; exact (hS.noDrop _ _ hoo hl h5).elim
  · have ho : F.own = false := by rw [hr.out] at h2; simpa using h2
    have hq : F.pm = false := by cases hq : F.pm <;> first | rfl | (obtain ⟨u', hu'⟩ := hpm hq; exact (hz u' hu').elim)
    have hph : ∀ l, phI F pa l = if l.seen then .fin else .idle := fun l => by unfold phI; rw [ho, hq, if_neg (by simp)]
    rw [hph] at hr
    obtain ⟨q, x', pa', e1, e2, e3⟩ := f_taken hr h3
    have hs : l.seen = false := by
      cases hs : l.seen
      · rfl
      · rw [hs, if_pos rfl] at e3
        rcases e3 with ⟨-, -, _, _, _, -, h, -⟩ | ⟨-, -, -, -, -, h⟩ | ⟨-, -, -, -, -, _, h⟩
        · cases h
        · exact (h rfl).elim
        · cases h
    rw [hs, if_neg (by simp)] at e3
    rcases e3 with ⟨-, -, _, _, _, -, h, -⟩ | ⟨rfl, rfl, h4, rfl, h6, -⟩ | ⟨-, -, -, -, -, _, h⟩
    · cases h
    rotate_left
    · cases h
    rcases hwr with ⟨-, k1, k2, k3⟩ | ⟨h, -⟩
    rotate_left
    · rw [h] at h4; cases h4
    obtain ⟨d, cu, cl, sn⟩ := l
    dsimp only at hs h4 k2 k3 hl hfit e2 hg
    subst hs h4 k2 k3
    refine f_outTake a1 e1 ?_
    dsimp only
    rw [hw, h6]
    obtain ⟨j1, j2⟩ := hS.seen f (fcode true) hoo hl
    refine ⟨j1, ?_⟩
    rw [j2]
    have : one W.V o x' = two W.V o e x' wr := by
      rw [two_comm hne]
      refine hv_ext (fun _ => rfl) rfl (fun j => ?_) (fun _ => rfl) rfl rfl
      simp only [one, two, upd]
      split
      · rfl
      · split
        · subst_vars; exact a2
        · rfl
    rw [this]
    exact back _ (got e) x' wr s ⟨_, none, rfl, (fun _ => hg.elim And.left And.left), hg, fun v h => by simp at h, by rw [hph]; exact e2, .inl ⟨rfl, k1, rfl, rfl⟩⟩ (hMg _ hM)
  all_goals
    obtain ⟨k0, k1, k2, k3⟩ | ⟨hcl, pb, hwr, hpb⟩ := hwr
    · rw [k1] at h2; cases h2
    obtain ⟨d, cu, cl, sn⟩ := l
    dsimp only at hcl hr hfit
    subst hcl
  · obtain ⟨rfl, rfl⟩ := hwr.st_idle h3
    have hcu : cu = none ∧ d = none := by
      cases cu with
      | some v => obtain ⟨-, ⟨_, h⟩, -⟩ := hpb; cases h
      | none => exact ⟨rfl, hpb.1.symm⟩
    obtain ⟨rfl, rfl⟩ := hcu
    have hge : got e = [] := by rcases hg with ⟨-, h⟩ | ⟨-, h⟩ <;> exact h
    rcases h4 with ⟨-, vs, hv, hf, rfl, rfl⟩ | ⟨h, -⟩
    rotate_left
    · obtain ⟨_, _, _, _, _, rfl⟩ := hwr.fe; cases h
    obtain ⟨_, _, _, _, _, hx⟩ := hwr.fe
    have hv : vs.length = 1 := by rw [hx] at hv; exact hv
    obtain ⟨v, rfl⟩ : ∃ v, vs = [v] := by
      match vs, hv with
      | [v], _ => exact ⟨v, rfl⟩
    have hfv : FitO t v := by
      have hx : wr.t = t := by rw [hx]; rfl
      rw [hx] at hf
      cases t with
      | none => exact hf v (by simp)
      | some t' =>
        obtain ⟨hs, -, hv⟩ := hf
        exact fits_rep (given_fits hv (ht t' rfl)) v (by simp)
    unfold OutRun
    rw [hw, hS.write _ _ _ hl]
    refine ⟨hn _, ?_⟩
    rw [← eV']
    refine (f_copy (K := K) (r := false) (F := hR) (D := F) (v := v) (M := fun z s => M (upd got e z.toList) s) (Ne.symm hne) hwr hr (by show M (upd got e []) s; rw [upd_self hge]; exact hM) (fun _ h => by cases h) ?_).mono ?_
    · intro bb c hb
      rw [if_neg (by decide)]
      refine hD bb c ?_ got v hfv
      unfold phI at hb
      split at hb
      · exact hb
      · split at hb <;> cases hb
    · rintro _ _ s' ⟨z, hz, ⟨y', x', g1, g2, rfl⟩, hM'⟩
      first | rw [← two_comm hne] | rw [eV', ← two_comm hne]
      have hr' : rcv = none ∨ z = none := by
        rcases hg with ⟨h, -⟩ | ⟨h, -⟩
        · exact .inl h
        · exact .inl h
      refine back ⟨none, some v, false, sn⟩ z.toList x' y' s' ⟨_, z, rfl, ?_, .inl ⟨hr'.elim id fun h => by rcases hg with ⟨h, -⟩ | ⟨h, -⟩ <;> exact h, rfl⟩, ?_, g2, .inr ⟨rfl, _, g1, rfl, ⟨_, rfl⟩, hz.imp id And.left⟩⟩ hM'
      · intro hp
        have hp : phI F pa ⟨none, none, false, sn⟩ = .fin := hp
        rcases hz with rfl | ⟨-, bb, c, hb⟩
        · exact hfz hp
        · rw [hp] at hb; cases hb
      rintro v' (h | h)
      · cases h; exact hfv
      · rcases hz with rfl | ⟨rfl, -⟩
        · cases h
        · cases h; exact hfv
  · obtain ⟨b, rfl⟩ := hwr.st_cp h3
    cases cu with
    | none => obtain ⟨-, h | ⟨h, -⟩⟩ := hpb <;> cases h
    | some v =>
      obtain ⟨hd, ⟨c, hc⟩, hzv⟩ := hpb
      dsimp only at hd
      subst hd
      unfold OutRun
      rw [hw, hS.cancel _ _ _ hl]
      refine ⟨hn _, ?_⟩
      rw [← eV']
      refine (f_cancel (K := K) (r := false) (Ne.symm hne) hwr).mono ?_
      rintro _ _ s' ⟨rfl, y', g1, rfl⟩
      first | rw [← two_comm hne] | rw [eV', ← two_comm hne]
      have := back _ (got e) rd y' _ ⟨_, z, rfl, hfz, hg, hfit, hr, .inr ⟨rfl, _, g1, rfl, ⟨true, by cases hc; rfl⟩, hzv⟩⟩ (hMg _ hM)
      rw [upd_self hl] at this; exact this
  · have hph := hwr.st_no h3 h4
    cases cu with
    | some v => obtain ⟨-, ⟨_, h⟩, -⟩ := hpb; rw [h] at hph; rcases hph with h | h <;> cases h
    | none =>
      obtain ⟨hzd, -⟩ := hpb
      unfold OutRun
      rw [hw, hS.drop _ _ _ hl]
      refine ⟨hn _, ?_⟩
      rw [← eV']
      show UWP K _ _ _ _ (Prog.bind (endDrop e) _) _ s
      refine UWP.bind ((f_drop (K := K) (r := false) (pb := phI F pa ⟨d, none, false, sn⟩) (D := F) (Ne.symm hne) rfl hwr fun _ => hr).mono ?_)
      rintro _ _ s' ⟨rfl, y', x', g1, g2, g3, rfl⟩
      rw [if_neg (by decide)] at g3
      refine u_tail (t_modO (Ne.symm hne) (.ret ?_))
      first | rw [← two_comm hne] | rw [eV', ← two_comm hne]
      exact back ⟨d, none, true, sn⟩ (got e) x' _ _ ⟨_, z, rfl, hfz, hg, hfit, g3, .inl ⟨rfl, by simp [End.outside], rfl, hzd⟩⟩ (hMg _ hM)
  · obtain ⟨q, y', pa', e1, e2, e3⟩ := f_taken hwr h3
    have fin : ∀ l' : FLed, l'.closed = false → l'.seen = sn → (∀ v, l'.cur = some v ∨ z = some v → FitO t v) → PbL pa' l' z → wr.got = [] → E.C.ok (sts f) (.copied e (fcode false) q []) ∧ E.C.next (sts f) (.copied e (fcode false) q []) = sts (upd f e (some (mk l'))) →
        UWP K defaultCanon (E.C.ok W.w .trap) (fun _ => False) (fun r V' s' => let ev := .copied e r.1 r.2.1 r.2.2; E.C.ok W.w ev ∧ φ { W with w := E.C.next W.w ev, V := V' } s') (outTake e) W.V s := by
      rintro ⟨d', cu', cl', sn'⟩ h1 h2' h3' h4 h5 ⟨j1, j2⟩
      dsimp only at h1 h2'
      subst h1 h2'
      refine f_outTake a2 e1 ?_
      dsimp only
      rw [hw, h5]
      refine ⟨j1, ?_⟩
      rw [j2, ← two_one (y := y') hne a1]
      exact back _ (got e) rd y' s ⟨_, z, rfl, hfz, hg, h3', hr, .inr ⟨rfl, _, e2, h4⟩⟩ (hMg _ hM)
    rcases e3 with ⟨rfl, rfl, v, bb, c, rfl, rfl, hgt⟩ | ⟨-, -, h, -⟩ | ⟨rfl, rfl, -, rfl, hgt, bb, rfl⟩
    · cases cu with
      | none => obtain ⟨-, h | ⟨h, -⟩⟩ := hpb <;> cases h
      | some v' =>
        obtain ⟨hd, -, h | h⟩ := hpb
        · cases h
        cases h
        dsimp only at hd
        subst hd
        exact fin ⟨some v, none, false, sn⟩ rfl rfl (fun v' h => hfit v' (.inr (h.elim (fun h => by cases h) id))) ⟨rfl, .inl rfl⟩ hgt (hS.sent _ _ _ _ hl)
    · cases h
    · cases cu with
      | none => obtain ⟨-, h | ⟨h, -⟩⟩ := hpb <;> cases h
      | some v' =>
        obtain ⟨hd, -, -⟩ := hpb
        dsimp only at hd
        subst hd
        exact fin ⟨none, none, false, sn⟩ rfl rfl (fun v' h => by simp at h) ⟨rfl, .inr ⟨rfl, rfl⟩⟩ hgt (hS.unsent _ _ _ _ hl)
end
end Jeongbon.Assemble.React
