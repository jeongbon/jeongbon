import Jeongbon.Assemble.ReactN

/-!
# 채널 종류: 스트림 (무신뢰, design.md 8.12.1의 2)

- `sIn`: 바깥이 쓰고 성분이 읽는 스트림. `SiL`: 명세가 그 일을 적는 방식. `sInD`: 성분이 읽는 끝을 버린 뒤.
- `sOut`: 성분이 쓰고 바깥이 읽는 스트림. `SoL`: 명세가 그 일을 적는 방식. `sOutD`: 성분이 쓰는 끝을 버린 뒤.

장부 `Λ`는 컴포넌트가 정하고, `mk`가 그 안에 스트림의 장부를 넣는다.
-/

set_option linter.unusedSectionVars false

namespace Jeongbon.Assemble.React
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Logic.Conc Jeongbon.Wasm.ScDrf Jeongbon.Rules Jeongbon.Abi Jeongbon.Decode Jeongbon.Assemble Jeongbon.Valid Jeongbon.Lib

/-- 명세가 스트림 (`o`, `e`)에 바깥이 쓰는 일을 적는 방식 -/
structure SiL (C : RSpec) {Λ : Type} (sts : (Nat → Option Λ) → C.W) (mk : Led → Λ) (o e : Nat) : Prop where
  write : ∀ f d b vs, f e = some (mk ⟨d, none, false, b⟩) → C.next (sts f) (.write e vs) = sts (upd f e (some (mk ⟨d, some vs, false, b⟩)))
  copied : ∀ f d vs b c p, f e = some (mk ⟨d, some vs, false, b⟩) → p / 16 ≤ vs.length → C.ok (sts f) (.copied e c p []) ∧ C.next (sts f) (.copied e c p []) = sts (upd f e (some (mk ⟨d ++ vs.take (p / 16), none, false, b⟩)))
  cancel : ∀ f d vs b, f e = some (mk ⟨d, some vs, false, b⟩) → C.next (sts f) (.cancelCopy e) = sts f
  drop : ∀ f d b, f e = some (mk ⟨d, none, false, b⟩) → C.next (sts f) (.dropEnd e) = sts (upd f e (some (mk ⟨d, none, true, b⟩)))
  /-- 바깥이 제가 쥔 읽는 끝에서 닫힘을 본다 -/
  seen : ∀ f d c p, f o = none → f e = some (mk ⟨d, none, true, false⟩) → C.ok (sts f) (.copied o c p []) ∧ C.next (sts f) (.copied o c p []) = sts (upd f e (some (mk ⟨d, none, true, true⟩)))
  /-- 읽는 끝은 건네기만 한다 -/
  noRead : ∀ f l n, f o = none → f e = some (mk l) → ¬ C.req (sts f) (.read o n)
  noDrop : ∀ f l, f o = none → f e = some (mk l) → ¬ C.req (sts f) (.dropEnd o)

/-- 성분이 읽는 끝을 먼저 버릴 수 있으면: 쉬던 바깥이 그 소식을 받는다 -/
def SiG (C : RSpec) {Λ : Type} (sts : (Nat → Option Λ) → C.W) (mk : Led → Λ) (e : Nat) : Prop :=
  ∀ f d b c, f e = some (mk ⟨d, none, false, b⟩) → C.ok (sts f) (.copied e c 1 []) ∧ C.next (sts f) (.copied e c 1 []) = sts f

/-- 명세가 바깥의 읽기를 적는 방식. `J f`: 다른 채널의 장부에 대해 기대는 것 -/
structure SoL (C : RSpec) {Λ P : Type} (al fi : P → List Val → Prop) (sts : (Nat → Option Λ) → C.W) (mk : Hst P → Λ) (J : (Nat → Option Λ) → Prop := fun _ => True) : Prop where
  read : ∀ f h p d n, f h = some (mk ⟨p, d, none, false⟩) → C.next (sts f) (.read h n) = sts (upd f h (some (mk ⟨p, d, some n, false⟩)))
  copied : ∀ f h p d n c q vs, J f → f h = some (mk ⟨p, d, n, false⟩) → q / 16 = vs.length → vs.length ≤ n.getD 0 → al p (d ++ vs) → (q % 16 = 1 → fi p (d ++ vs)) →
    C.ok (sts f) (.copied h c q vs) ∧ C.next (sts f) (.copied h c q vs) = sts (upd f h (some (mk ⟨p, d ++ vs, none, decide (q % 16 = 1)⟩)))
  cancel : ∀ f h p d n, f h = some (mk ⟨p, d, some n, false⟩) → C.next (sts f) (.cancelCopy h) = sts f
  drop : ∀ f h p d b, f h = some (mk ⟨p, d, none, b⟩) → C.next (sts f) (.dropEnd h) = sts (upd f h none)

section
variable {Λ P : Type}

/-! ## 받는 스트림 -/

/-- 받은 값은 바깥이 쓴 값의 앞부분이다 -/
def Rc (rcv : List Val) (l : Led) : Prop := rcv <+: l.done ++ l.cur.getD []
theorem WrS.rc {t : ValType} {o : Nat} {y : End} {l : Led} {d : List Val} (h : WrS t o y l d) : Rc d l := by
  unfold Rc
  cases h with
  | idle => simp
  | wait => simp
  | told => exact (List.prefix_append_right_inj _).mpr (List.take_prefix ..)
  | shut => simp

/-- 성분이 `rcv`까지 받은 스트림의 장부. `cl`: 닫힌 것도 보았다 -/
def Rk (rcv : List Val) (cl : Prop) (l : Led) : Prop := Rc rcv l ∧ (cl → l.closed = true ∧ l.done = rcv ∧ l.cur = none)
theorem RdS.cl {t : ValType} {R : Rd} {e : Nat} {bf : Option Buf} {x : End} {l : Led} {got : List Val} (h : RdS t R e bf x l got) (hc : R.own = true ∧ R.fin = true) : l.closed = true ∧ got = [] := by
  have hs : R.sn l = true := by simp [Rd.sn, hc.1, hc.2]
  cases h <;> first | (exact ⟨‹_›, rfl⟩) | simp_all
theorem WrS.cl {t : ValType} {o : Nat} {y : End} {l : Led} {d : List Val} (h : WrS t o y l d) (hc : l.closed = true) : l.done = d ∧ l.cur = none := by
  cases h <;> first | exact ⟨rfl, rfl⟩ | cases hc

/-- 바깥이 쓰고 성분이 읽는다. `bf`: 지금 하는 읽기의 버퍼. `rcv`: 지난 읽기들로 받은 값 -/
def sIn (mk : Led → Λ) (t : ValType) (R : Rd) (bf : Option Buf) (rcv : List Val) (o e : Nat) : Chan Λ :=
  { a := o, b := e, S := fun l got x y => ∃ l0, l = some (mk l0) ∧ WrS t o y l0 (rcv ++ got) ∧ RdS t R e bf x l0 got
    kn := fun l => ∃ l0, l = some (mk l0) ∧ Rk rcv (R.own = true ∧ R.fin = true) l0
    ks := by
      rintro l g x y ⟨l0, h1, h2, h3⟩
      refine ⟨l0, h1, (List.prefix_append ..).trans h2.rc, fun hc => ?_⟩
      obtain ⟨c1, rfl⟩ := h3.cl hc
      obtain ⟨c2, c3⟩ := h2.cl c1
      exact ⟨c1, by simpa using c2, c3⟩ }

/-- 성분이 `rcv`까지 받고 읽는 끝을 버린 뒤의 쓰는 끝 -/
inductive WrD (t : ValType) (rcv : List Val) : End → Led → Prop
  | shut {d b} : rcv <+: d → WrD t rcv (wrE t none .IDLE none (some (.stream 0)) false) ⟨d, none, false, b⟩
  | told {d vs b st bf p} : Cp st → p ≤ vs.length → rcv <+: d ++ vs.take p → WrD t rcv (wrE t none st bf (some (.stream p)) false) ⟨d, some vs, false, b⟩
  | seen {d b} : rcv <+: d → WrD t rcv (wrE t none .DONE none none false) ⟨d, none, false, b⟩
  | gone {st pd l} : Rc rcv l → WrD t rcv (wrE t none st none pd true) l

theorem WrD.rc {t : ValType} {rcv : List Val} {y : End} {l : Led} (h : WrD t rcv y l) : Rc rcv l := by
  cases h with
  | shut h => simpa [Rc] using h
  | told _ _ h => exact h.trans ((List.prefix_append_right_inj _).mpr (List.take_prefix ..))
  | seen h => simpa [Rc] using h
  | gone h => exact h

/-- 성분이 `rcv`까지 받고 읽는 끝을 버린 스트림 -/
def sInD (mk : Led → Λ) (t : ValType) (o e : Nat) (rcv : List Val := []) : Chan Λ :=
  { a := o, b := e, S := fun l got x y => got = [] ∧ x.outside = false ∧ ∃ l0, l = some (mk l0) ∧ WrD t rcv y l0
    kn := fun l => ∃ l0, l = some (mk l0) ∧ Rc rcv l0
    ks := by rintro l g x y ⟨-, -, l0, h1, h2⟩; exact ⟨l0, h1, h2.rc⟩ }

/-- 두 끝이 다 닫힌 채널. 명세의 장부가 어떻게 끝났는지를 안다 -/
def cGone (o e : Nat) (φ : Option Λ → Prop) : Chan Λ :=
  { a := o, b := e, S := fun l got x y => got = [] ∧ x.outside = false ∧ y.outside = false ∧ φ l, kn := φ, ks := fun _ _ _ _ h => h.2.2.2 }

/-! ## 내보내는 스트림 -/

/-- 읽는 끝을 아직 성분이 쥐고 있으면 (`mi`) 명세의 장부는 비어 있다 -/
def lgO {Λ : Type} : Option Nat → Option Λ → Option Λ
  | none, l => l
  | some _, _ => none

/-- 성분이 쓰고 바깥이 읽는다. `mi`: 읽는 끝을 아직 성분이 쥐고 있으면 그 핸들. `cur`: 지금 하는 쓰기. `sent`: 지난 쓰기들로 건너간 값 -/
def sOut (mk : Hst P → Λ) (al : P → List Val → Prop) (t : ValType) (R : Rd) (p : P) (mi : Option Nat) (cur : Option (Buf × List Val)) (sent : List Val) (g h : Nat) (nd : List (Nat × (Option Λ → Prop)) := []) : Chan Λ :=
  { a := g, b := h, nd := nd, S := fun l got x y => got = [] ∧ ∃ gone arr l0, l = lgO mi (l0.map mk) ∧ GwS t R h sent cur x gone arr ∧ HrS t g p mi y l0 gone arr ∧ (gone = false → al p arr) }

/-- 성분이 쓰는 끝을 버린 스트림 -/
def sOutD (mk : Hst P → Λ) (al fi : P → List Val → Prop) (g h : Nat) (nd : List (Nat × (Option Λ → Prop)) := []) : Chan Λ :=
  { a := g, b := h, nd := nd, S := fun l got x y => got = [] ∧ x.outside = false ∧ (y.outside = false ∨ ∃ l0, l = some (mk l0) ∧ OrS al fi y l0) }
end

section
variable {E : Env0} {K : Contracts} {G : Type} [Sy G] {Λ P : Type} {sts : (Nat → Option Λ) → E.C.W} {pr : Nat → List Nat} {M : (Nat → List Val) → store → Prop} {t : ValType} {R : Rd} {o e g h : Nat}

theorem cGone_ok {φ : Option Λ → Prop} : (cGone o e φ : Chan Λ).Ok E K G sts pr M := by
  refine .of ?_
  rintro - _ W s f got x y - - - - - - - ⟨-, h1, h2, -⟩ - -
  exact ⟨fun h => (by rw [h1] at h; cases h), fun h => (by rw [h2] at h; cases h)⟩

theorem not_req {φ : CW E.C G → store → Prop} {W : CW E.C G} {s : store} {u : Nat} {x : End} (h : x.outside = false) : x.outside = true → (∀ v, u ∉ pr v) → Lq E K φ W s u x := fun h' => by rw [h] at h'; cases h'

/-- 받는 스트림의 바깥 차례 -/
theorem sIn_ok {mk : Led → Λ} {bf : Option Buf} {rcv : List Val} (hS : SiL E.C sts mk o e) (ht : ∀ n, PlainTs (List.replicate n t) = true) (hpm : R.pm = true → ∃ u, o ∈ pr u) (hD : ∀ f, bf = some f → ∀ got, Dst K t f fun xs s => M (upd got e xs) s) :
    (sIn mk t R bf rcv o e).Ok E K G sts pr M := by
  refine .of ?_
  rintro hne φ W s f got rd wr hw hp hn hoo hnd a1 a2 ⟨l, hl, hwr, hr⟩ hM hφ
  dsimp only [sIn] at hne a1 a2 hl hwr hr hφ ⊢
  have eV := two_eq (V := W.V) a1 a2
  have hD' : ∀ b, bf = some b → Dst K t b fun xs s => M (upd got e xs) s := fun b h => hD b h got
  have hM' : M (upd got e (got e)) s := by rw [upd_self rfl]; exact hM
  generalize got e = ge at hwr hr hM'
  have back : ∀ l' V' s', PipeV t R W.V o e bf rcv (fun xs s => M (upd got e xs) s) l' V' s' → φ { W with w := sts (upd f e (some (mk l'))), V := V' } s' := by
    rintro l' _ s' ⟨rd', wr', g', b1, b2, rfl, b4⟩
    exact hφ _ g' rd' wr' s' ⟨l', rfl, b1, b2⟩ b4
  refine ⟨fun h2 hz => ⟨fun b ev h3 h4 h5 => ?_, fun h3 h5 => ?_, fun h3 h4 h5 => ?_, fun h3 => ?_⟩, fun h2 hz => ⟨fun b ev h3 h4 h5 => ?_, fun h3 h5 => ?_, fun h3 h4 h5 => ?_, fun h3 => ?_⟩⟩
  · obtain ⟨_, _, _, _, rfl⟩ := hr.rd
    rcases h4 with ⟨h, -⟩ | ⟨-, k, -, -, rfl⟩
    · cases h
    · rw [hw] at h5; exact (hS.noRead _ _ _ hoo hl h5).elim
  · cases hr with
    | idle => cases h3
    | shut => cases h3
    | done => cases h3
    | wait _ h _ => rw [rdE_out, h] at h2; cases h2
    | told h => rw [rdE_out, h] at h2; cases h2
  · rw [hw] at h5; exact (hS.noDrop _ _ hoo hl h5).elim
  · obtain ⟨_, _, _, _, he⟩ := hr.rd
    have ho : R.own = false := by rw [he, rdE_out] at h2; simpa using h2
    obtain ⟨d, rfl, h⟩ := take_rd (K := K) (cn := defaultCanon) (T := E.C.ok W.w .trap) (tk := fun _ => False) (V := W.V) (Mm := fun xs s => M (upd got e xs) s) hne hwr h3 hr ho (by cases hq : R.pm <;> first | rfl | (obtain ⟨u', hu'⟩ := hpm hq; exact (hz u' hu').elim)) hM'
    rw [eV] at h
    refine h.mono ?_
    rintro ⟨c, p, g⟩ V' s' ⟨rfl, h⟩
    dsimp only
    rw [hw]
    refine ⟨(hS.seen _ _ _ _ hoo hl).1, ?_⟩
    rw [(hS.seen _ _ _ _ hoo hl).2]; exact back _ _ _ h
  · rcases h4 with ⟨-, vs, -, hv, rfl, rfl⟩ | ⟨h, -⟩
    · have hfit : ∀ v ∈ vs, Fits AnyH t v := by
        obtain ⟨_, _, _, _, rfl⟩ := hwr.wr
        obtain ⟨hs, -, hv⟩ := hv
        exact fits_rep (given_fits hv (ht _))
      generalize hd : rcv ++ ge = d at hwr
      cases hwr with
      | @idle d b =>
        unfold OutRun
        rw [hw, hS.write _ _ _ _ hl]
        refine ⟨hn _, ?_⟩
        have := copy_wr (K := K) (cn := defaultCanon) (T := E.C.ok (sts (upd f e (some (mk ⟨d, some vs, false, b⟩)))) .trap) (tk := fun _ => False) (V := W.V) (Mm := fun xs s => M (upd got e xs) s) hne hD' hr rfl hM' hd.symm hfit
        rw [eV] at this
        exact this.mono fun _ V' s' h => back _ _ _ h
      | shut => cases h2
      | wait h => cases h3; rcases h with h | h <;> cases h
      | told h => cases h3; rcases h with h | h <;> cases h
    · obtain ⟨_, _, _, _, rfl⟩ := hwr.wr; cases h
  · obtain ⟨⟨d, vs, b, rfl⟩, h⟩ := cancel_wr (K := K) (cn := defaultCanon) (T := E.C.ok (E.C.next (sts f) (.cancelCopy e)) .trap) (tk := fun _ => False) (V := W.V) (Mm := fun xs s => M (upd got e xs) s) hne hwr h3 hr hM'
    unfold OutRun
    rw [eV] at h
    rw [hw]
    rw [hS.cancel _ _ _ _ hl] at h ⊢
    refine ⟨hn _, h.mono fun _ V' s' h => ?_⟩
    have := back _ _ _ h
    rw [upd_self hl] at this; exact this
  · generalize hd : rcv ++ ge = d at hwr
    cases hwr with
    | @idle d b =>
      unfold OutRun
      rw [hw, hS.drop _ _ _ hl]
      refine ⟨hn _, ?_⟩
      have := drop_wr (K := K) (cn := defaultCanon) (T := E.C.ok (sts (upd f e (some (mk ⟨d, none, true, b⟩)))) .trap) (tk := fun _ => False) (V := W.V) (Mm := fun xs s => M (upd got e xs) s) hne hr hd.symm hM'
      rw [eV] at this
      exact this.mono fun _ V' s' h => back _ _ _ h
    | shut => cases h2
    | wait h => exact h.elim (fun h => (h3 h).elim) fun h => (h4 h).elim
    | told h => exact h.elim (fun h => (h3 h).elim) fun h => (h4 h).elim
  · obtain ⟨d, vs, b, rfl, h⟩ := take_wr (K := K) (cn := defaultCanon) (T := E.C.ok W.w .trap) (tk := fun _ => False) (V := W.V) (Mm := fun xs s => M (upd got e xs) s) hwr h3 hr hM'
    rw [eV] at h
    refine h.mono ?_
    rintro ⟨c, p, g⟩ V' s' ⟨rfl, hl', h⟩
    dsimp only
    rw [hw]
    refine ⟨(hS.copied _ _ _ _ _ _ hl hl').1, ?_⟩
    rw [(hS.copied _ _ _ _ _ _ hl hl').2]; exact back _ _ _ h

/-- 내보내는 스트림의 바깥 차례 -/
theorem sOut_ok {mk : Hst P → Λ} {nd : List (Nat × (Option Λ → Prop))} {J : (Nat → Option Λ) → Prop} (hJ : ∀ f, (∀ p ∈ nd, p.2 (f p.1)) → J f) {al fi : P → List Val → Prop} {p : P} {mi : Option Nat} {cur : Option (Buf × List Val)} {sent : List Val} (hS : SoL E.C al fi sts mk J) (hp : Till al p sent cur) (hL : ∀ b xs, cur = some (b, xs) → ∀ got, Lds K t b xs (M got)) :
    (sOut mk al t R p mi cur sent g h nd).Ok E K G sts pr M := by
  refine .of ?_
  rintro hne φ W s f got gw hr hw hpr hn hoo hnd a1 a2 ⟨hg, gone, arr, l, hl, g1, g2, g3⟩ hM hφ
  dsimp only [sOut] at hne a1 a2 hl g1 g2 hg hφ ⊢
  have eV := two_eq (V := W.V) a1 a2
  refine ⟨not_req (by cases g1 <;> rfl), fun h5 _ => ?_⟩
  have hm : mi = none := by cases g2 <;> first | rfl | cases h5
  subst hm
  have hl : f h = l.map mk := hl
  have back : ∀ l' V' s', s' = s → OutV t R p al W.V g h none cur sent l' V' → φ { W with w := sts (upd f h (l'.map mk)), V := V' } s' := by
    rintro l' _ s' rfl ⟨gw', hr', gone', arr', b1, b2, b3, rfl⟩
    exact hφ _ [] gw' hr' _ ⟨rfl, gone', arr', l', rfl, b1, b2, b3⟩ (by rw [upd_self hg]; exact hM)
  have hL' : ∀ b xs, cur = some (b, xs) → Lds K t b xs (M got) := fun b xs h => hL b xs h got
  refine ⟨fun b ev a1 a2 _ => ?_, fun a1 _ => ?_, fun a1 a2 _ => ?_, fun a1 => ?_⟩
  · cases g2 with
    | wait h => cases a1; rcases h with h | h <;> cases h
    | told h => cases a1; rcases h with h | h <;> cases h
    | gone => cases h5
    | idle =>
      rcases a2 with ⟨h, -⟩ | ⟨-, k, -, rfl, rfl⟩
      · cases h
      unfold OutRun
      rw [hw, hS.read f h p arr k hl]
      refine ⟨hn _, ?_⟩
      have := copy_h (K := K) (cn := defaultCanon) (T := E.C.ok (sts (upd f h (some (mk ⟨p, arr, some k, false⟩)))) .trap) (tk := fun _ => False) (V := W.V) hne hL' hp hM (n := k) g1 (g3 rfl)
      rw [eV] at this
      exact this.mono fun _ V' s' h => back _ V' s' h.1 h.2
  · obtain ⟨h6, d, n, rfl⟩ := cancel_h (K := K) (cn := defaultCanon) (T := E.C.ok (E.C.next (sts f) (.cancelCopy h)) .trap) (tk := fun _ => False) (V := W.V) (s := s) g1 g2 hne a1 g3
    unfold OutRun
    rw [eV] at h6
    rw [hw]
    rw [hS.cancel f h p d n hl] at h6 ⊢
    refine ⟨hn _, h6.mono fun _ V' s' h => ?_⟩
    have := back _ V' s' h.1 h.2
    rw [upd_self hl] at this; exact this
  · cases g2 with
    | wait h => exact h.elim (fun h => (a1 h).elim) fun h => (a2 h).elim
    | told h => exact h.elim (fun h => (a1 h).elim) fun h => (a2 h).elim
    | gone => cases h5
    | idle =>
      unfold OutRun
      rw [hw, hS.drop f h p arr false hl]
      refine ⟨hn _, ?_⟩
      have := drop_h (K := K) (cn := defaultCanon) (T := E.C.ok (sts (upd f h none)) .trap) (tk := fun _ => False) (V := W.V) (s := s) (p := p) (al := al) hne g1
      rw [eV] at this
      exact this.mono fun _ V' s' h => back none V' s' h.1 h.2
  · obtain ⟨d, n, rfl, h6⟩ := take_h (K := K) (cn := defaultCanon) (T := E.C.ok W.w .trap) (tk := fun _ => False) (V := W.V) (s := s) g1 g2 a1 g3
    rw [eV] at h6
    refine h6.mono ?_
    rintro ⟨c, q, vs⟩ V' s' ⟨b1, b2, b3, b4, b5, b6⟩
    dsimp only
    rw [hw]
    obtain ⟨c1, c2⟩ := hS.copied f h p d (some n) c q vs (hJ f hnd) hl b2 b4 b5 fun h => (b3 h).elim
    refine ⟨c1, ?_⟩
    rw [c2, show decide (q % 16 = 1) = false by simpa using b3]
    exact back (some _) V' s' b1 b6

section
variable {φ : CW E.C G → store → Prop} {W : CW E.C G} {s : store} {f : Nat → Option Λ} {x y : End}

/-- 상대가 없는 끝을 바깥이 버린다 -/
theorem lone_drop (h1 : W.V.ob h = some (.send y)) (ho : y.other = none) (hws : y.w.wset = none) (hd : y.owned = false) {w' : E.C.W} (hn : W.nt < TMAX ∨ E.C.ok w' .trap)
    (hφ : ∀ y', y'.outside = false → y' = { y with dropped := true } → φ { W with w := w', V := one W.V h y' } s) :
    OutRun E K φ w' (do endDrop h; modEnd h fun x => { x with dropped := true }) W s := by
  refine ⟨hn, ?_⟩
  rw [← one_self h1]
  show UWP K _ _ _ _ (Prog.bind (endDrop h) _) _ s
  unfold endDrop
  show UWP K _ _ _ _ (Prog.bind (Prog.bind (getEnd h) _) _) _ s
  rw [prog_assoc]
  refine o_end' ?_
  rw [ho]
  show UWP K _ _ _ _ ((waitableJoin h none).bind _) _ s
  refine u_unjoin one_u hws (u_tail (o_mod' (.ret (hφ _ ?_ rfl))))
  simp [End.outside]

/-- 닫힌 채널의 끝은 `one`으로 바뀐다 -/
theorem two_one {V : HV} (hne : g ≠ h) (h1 : V.ob g = some (.send x)) : two V g h x y = one V h y := by
  refine hv_ext (fun _ => rfl) rfl (fun j => ?_) (fun _ => rfl) rfl rfl
  simp only [one, two, upd]
  split
  · rfl
  · split
    · subst_vars; exact h1.symm
    · rfl
end

/-- 성분이 버린 받는 스트림: 바깥이 쥔 쓰는 끝만 남았다 -/
theorem sInD_ok {mk : Led → Λ} {rcv : List Val} (hS : SiL E.C sts mk o e) (hG : SiG E.C sts mk e) (N : store → Prop) :
    (sInD mk t o e rcv).Ok E K G sts pr fun _ => N := by
  refine .of ?_
  rintro hne φ W s f got x y hw hpr hn hoo hnd a1 a2 ⟨hg, hx, l, hl, hy⟩ hM hφ
  dsimp only [sInD] at hne a1 a2 hl hφ ⊢
  refine ⟨not_req hx, fun h5 _ => ?_⟩
  have back : ∀ l' y', WrD t rcv y' l' → φ { W with w := sts (upd f e (some (mk l'))), V := one W.V e y' } s := by
    intro l' y' h
    rw [← two_one (y := y') hne a1]
    exact hφ _ [] x y' s ⟨rfl, hx, l', rfl, h⟩ hM
  refine ⟨fun b ev c1 c2 _ => ?_, fun c1 _ => ?_, fun c1 c2 _ => ?_, fun c1 => ?_⟩
  · cases hy with
    | told h => cases c1; rcases h with h | h <;> cases h
    | seen => cases c1
    | gone => cases h5
    | shut hrc =>
      -- 소식을 받기 전에 또 쓴다
      rcases c2 with ⟨-, vs, -, -, rfl, rfl⟩ | ⟨h, -⟩
      rotate_left
      · cases h
      unfold OutRun
      rw [hw, hS.write _ _ _ _ hl]
      refine ⟨hn _, ?_⟩
      rw [← one_self a2]
      unfold endCopy
      exact o_end' (o_mod' (.ret (back _ _ (.told (bf := none) (.inl rfl) (Nat.zero_le _) (by simpa using hrc)))))
  · cases hy with
    | shut => cases c1
    | seen => cases c1
    | gone => cases h5
    | @told d vs b st bf p h1 h2 hrc =>
      unfold OutRun
      rw [hw, hS.cancel _ _ _ _ hl]
      refine ⟨hn _, ?_⟩
      rw [← one_self a2]
      unfold endCancel
      refine o_mod' (u_state fun hs0 hr0 => ?_)
      rw [hs_pend hr0 one_u]
      have := back _ _ (.told (t := t) (d := d) (b := b) (bf := bf) (.inr rfl) h2 hrc)
      rw [upd_self hl] at this
      exact .ret this
  · have go : ∀ st pd d b, rcv <+: d → y = wrE t none st none pd false → l = ⟨d, none, false, b⟩ → OutRun E K φ (E.C.next W.w (.dropEnd e)) (do endDrop e; modEnd e fun x => { x with dropped := true }) W s := by
      rintro st pd d b hrc rfl rfl
      rw [hw, hS.drop _ _ _ hl]
      refine lone_drop a2 rfl rfl rfl (hn _) ?_
      rintro _ - rfl
      exact back _ _ (.gone (by simpa [Rc] using hrc))
    cases hy with
    | shut h => exact go _ _ _ _ h rfl rfl
    | seen h => exact go _ _ _ _ h rfl rfl
    | told h => exact h.elim (fun h => (c1 h).elim) fun h => (c2 h).elim
    | gone => cases h5
  · cases hy with
    | seen => cases c1
    | gone => cases h5
    | @shut d b hrc =>
      rw [← one_self a2]
      unfold outTake
      refine o_end' (o_mod' (u_takeEnd one_u (by unfold End.taken; rfl) ?_))
      rw [one_set]
      refine .ret ?_
      dsimp only
      rw [hw]
      obtain ⟨e1, e2⟩ : E.C.ok (sts f) (.copied e EventCode.STREAM_WRITE (1 ||| 0 <<< 4) []) ∧ E.C.next (sts f) (.copied e EventCode.STREAM_WRITE (1 ||| 0 <<< 4) []) = sts f := hG _ _ _ EventCode.STREAM_WRITE hl
      refine ⟨e1, ?_⟩
      have := back _ _ (.seen (t := t) (d := d) (b := b) hrc)
      rw [upd_self hl] at this
      show φ { W with w := E.C.next (sts f) (.copied e EventCode.STREAM_WRITE (1 ||| 0 <<< 4) []), V := _ } s
      rw [e2]; exact this
    | @told d vs b st bf p h1 h2 hrc =>
      rw [← one_self a2]
      unfold outTake
      refine o_end' (o_mod' (u_takeEnd one_u (by unfold End.taken; rfl) ?_))
      rw [one_set]
      refine .ret ?_
      dsimp only
      rw [hw]
      have hq : (1 ||| p <<< 4) / 16 = p := pay_n (by decide)
      obtain ⟨e1, e2⟩ := hS.copied _ _ _ _ EventCode.STREAM_WRITE (1 ||| p <<< 4) hl (by rw [hq]; exact h2)
      refine ⟨e1, ?_⟩
      show φ { W with w := E.C.next (sts f) (.copied e EventCode.STREAM_WRITE (1 ||| p <<< 4) []), V := _ } s
      rw [e2, hq]; exact back _ _ (.seen hrc)

/-- 성분이 닫은 내보내는 스트림: 바깥이 쥔 읽는 끝만 남았다 -/
theorem sOutD_ok {mk : Hst P → Λ} {nd : List (Nat × (Option Λ → Prop))} {J : (Nat → Option Λ) → Prop} (hJ : ∀ f, (∀ p ∈ nd, p.2 (f p.1)) → J f) {al fi : P → List Val → Prop} (hS : SoL E.C al fi sts mk J) (N : store → Prop) : (sOutD mk al fi g h nd).Ok E K G sts pr fun _ => N := by
  refine .of ?_
  rintro hne φ W s f got x y hw hpr hn hoo hnd a1 a2 ⟨hg, hx, hy⟩ hM hφ
  dsimp only [sOutD] at hne a1 a2 hy hφ ⊢
  refine ⟨not_req hx, fun h5 _ => ?_⟩
  obtain ⟨l, hl, hy⟩ := hy.elim (fun h => by rw [h] at h5; cases h5) id
  have back : ∀ l' y', (y'.outside = false ∨ ∃ l0, l' = some (mk l0) ∧ OrS al fi y' l0) → φ { W with w := sts (upd f h l'), V := one W.V h y' } s := by
    intro l' y' h'
    rw [← two_one (y := y') hne a1]
    exact hφ _ [] x y' s ⟨rfl, hx, h'⟩ hM
  refine ⟨fun b ev c1 c2 _ => ?_, fun c1 _ => ?_, fun c1 c2 _ => ?_, fun c1 => ?_⟩
  · cases hy with
    | seen => cases c1
    | told h => cases c1; rcases h with h | h <;> cases h
    | @shut t p d ha hfi =>
      rcases c2 with ⟨h, -⟩ | ⟨-, k, -, rfl, rfl⟩
      · cases h
      unfold OutRun
      rw [hw, hS.read f h p d k hl]
      refine ⟨hn _, ?_⟩
      rw [← one_self a2]
      unfold endCopy
      refine o_end' (o_mod' (.ret (back _ _ (.inr ⟨_, rfl, ?_⟩))))
      exact OrS.told (t := t) (n := k) (st := .COPYING) (b := none) (got := []) (.inl rfl) (Nat.zero_le _) (by rw [List.append_nil]; exact ha) (by rw [List.append_nil]; exact hfi)
  · cases hy with
    | shut => cases c1
    | seen => cases c1
    | @told t p d n st b got b1 b2 b3 b4 =>
      unfold OutRun
      rw [hw, hS.cancel f h p d n hl]
      refine ⟨hn _, ?_⟩
      rw [← one_self a2]
      unfold endCancel
      refine o_mod' (u_state fun hs0 hr0 => ?_)
      rw [hs_pend hr0 one_u]
      have := back (some (mk ⟨p, d, some n, false⟩)) (hdE t false none none .CANCELLING_COPY b (some (.stream got.length)) got false) (.inr ⟨_, rfl, .told (.inr rfl) b2 b3 b4⟩)
      rw [upd_self hl] at this
      exact .ret this
  · have go : ∀ (t : ValType) (st : EndState) (pd : Option Pending) (p : P) (d : List Val) (b : Bool), y = hdE t false none none st none pd [] false → l = ⟨p, d, none, b⟩ →
        OutRun E K φ (E.C.next W.w (.dropEnd h)) (do endDrop h; modEnd h fun x => { x with dropped := true }) W s := by
      rintro t st pd p d b rfl rfl
      rw [hw, hS.drop f h p d b hl]
      exact lone_drop a2 rfl rfl rfl (hn _) fun y' h1 _ => back _ _ (.inl h1)
    cases hy with
    | shut => exact go _ _ _ _ _ _ rfl rfl
    | seen => exact go _ _ _ _ _ _ rfl rfl
    | told h => exact h.elim (fun h => (c1 h).elim) fun h => (c2 h).elim
  · have go : ∀ (t : ValType) (st : EndState) (b : Option Buffer) (p : P) (d gt : List Val) (n : Option Nat), y = hdE t false none none st b (some (.stream gt.length)) gt false → l = ⟨p, d, n, false⟩ → gt.length ≤ n.getD 0 → al p (d ++ gt) → fi p (d ++ gt) →
        UWP K defaultCanon (E.C.ok W.w .trap) (fun _ => False) (fun r V' s' => let ev := .copied h r.1 r.2.1 r.2.2; E.C.ok W.w ev ∧ φ { W with w := E.C.next W.w ev, V := V' } s') (outTake h) W.V s := by
      rintro t st b p d gt n rfl rfl b1 b2 b3
      rw [← one_self a2]
      unfold outTake
      refine o_end' (o_mod' (u_takeEnd one_u (by unfold End.taken; rfl) ?_))
      rw [one_set]
      refine .ret ?_
      have hm : (1 ||| gt.length <<< 4) % 16 = 1 := pay_m (by decide)
      obtain ⟨e1, e2⟩ := hS.copied f h p d n EventCode.STREAM_READ (1 ||| gt.length <<< 4) gt (hJ f hnd) hl (pay_n (by decide)) b1 b2 fun _ => b3
      dsimp only
      rw [hw]
      refine ⟨e1, ?_⟩
      show φ { W with w := E.C.next (sts f) (.copied h EventCode.STREAM_READ (1 ||| gt.length <<< 4) gt), V := _ } s
      rw [e2, hm]
      exact back _ (hdE t false none none .DONE none none [] false) (.inr ⟨_, rfl, .seen⟩)
    cases hy with
    | shut a b => exact go _ _ _ _ _ [] none rfl rfl (Nat.le_refl _) (by rw [List.append_nil]; exact a) (by rw [List.append_nil]; exact b)
    | told a b c d => exact go _ _ _ _ _ _ (some _) rfl rfl b c d
    | seen => cases c1
end

/-! ## 성분이 하는 일: 받는 스트림 -/

section
variable {K : Contracts} {cn : Canon} {T : Prop} {tk : Nat → Prop} {V : HV} {s : store} {t : ValType} {o e : Nat} {R : Rd} {l : Led} {rd wr : End} {got rcv : List Val} {Mm : List Val → store → Prop} {f : Buf}

/-- 성분이 읽기를 취소한다 -/
theorem cancel_rd (hne : o ≠ e) (hw : WrS t o wr l (rcv ++ got)) (hr : RdS t R e (some f) rd l got) (hM : Mm got s) :
    UWP K cn T tk (fun _ V' s' => PipeV t { R with cc := true } V o e (some f) rcv Mm l V' s') (endCancel o) (two V o e rd wr) s := by
  cases hr with
  | told a1 a2 a3 a4 =>
    unfold endCancel
    refine t_modO hne (u_state fun hs0 hr0 => ?_)
    rw [hs_pend hr0 (two_o hne)]
    exact .ret ⟨_, wr, got, hw, .told (R := { R with cc := true }) a1 a2 a3 a4, rfl, hM⟩
  | wait a1 a2 a3 =>
    unfold endCancel
    refine t_modO hne (u_state fun hs0 hr0 => ?_)
    rw [hs_pend hr0 (two_o hne)]
    refine t_endO hne ?_
    show UWP K cn T tk _ (Prog.bind (getEnd e) _) _ s
    refine t_endE ?_
    have fin : ∀ b : Bool, UWP K cn T tk (fun _ V' s' => PipeV t { R with cc := true } V o e (some f) rcv Mm l V' s') (if b = true then notify o 0 else pure ()) (two V o e (rdE t R (some e) .CANCELLING_COPY (some (f.at t 0)) none) wr) s := by
      intro b
      split
      · refine u_tail (t_notO hne (.ret ⟨_, wr, [], hw, ?_, rfl, hM⟩))
        have := RdS.told (t := t) (R := { R with cc := true }) (e := e) (l := l) (got := []) (f := f) (b := some (f.at t 0)) a2 a3 (Nat.zero_le _) (.inr ⟨rfl, .inl rfl⟩)
        rw [a1] at this; exact this
      · exact .ret ⟨_, wr, [], hw, .wait (R := { R with cc := true }) a1 a2 a3, rfl, hM⟩
    show UWP K cn T tk _ (if (wr.owned || hs0.deterministic) = true then _ else _) _ s
    split
    · exact fin true
    · exact .pick fun n _ => fin (decide (n = 1))

/-- 성분이 읽는 끝을 버린다. 바깥이 아직 닫지 않았어도 된다. -/
theorem drop_rd (hne : o ≠ e) (hw : WrS t o wr l rcv) (hr : RdS t R e none rd l []) (ho : R.own = true) (hws : R.ws = none) :
    UWP K cn T tk (fun _ V' s' => s' = s ∧ ∃ rd' wr', V' = two V o e rd' wr' ∧ rd'.outside = false ∧ WrD t rcv wr' l) (endDrop o) (two V o e rd wr) s := by
  have lone : ∀ st pd, l.closed = true → rd = rdE t R none st none pd → UWP K cn T tk (fun _ V' s' => s' = s ∧ ∃ rd' wr', V' = two V o e rd' wr' ∧ rd'.outside = false ∧ WrD t rcv wr' l) (endDrop o) (two V o e rd wr) s := by
    rintro st pd hc rfl
    unfold endDrop
    refine t_endO hne (u_tail (u_unjoin (two_o hne) hws (.ret ⟨rfl, _, _, rfl, by rw [rdE_out, ho]; rfl, ?_⟩)))
    cases hw with
    | shut => exact .gone (WrS.shut (t := t) (o := o) (b := false)).rc
    | idle => cases hc
    | wait => cases hc
    | told => cases hc
  cases hr with
  | shut a => exact lone _ _ a rfl
  | done a => exact lone _ _ a rfl
  | idle a1 a2 =>
    have fin : ∀ wr', WrD t rcv wr' l → UWP K cn T tk (fun _ V' s' => s' = s ∧ ∃ rd' wr', V' = two V o e rd' wr' ∧ rd'.outside = false ∧ WrD t rcv wr' l)
        ((modEnd o fun x => { x with other := none }).bind fun _ => waitableJoin o none) (two V o e (rdE t R (some e) .IDLE none none) wr') s := fun wr' h =>
      t_modO hne (u_tail (u_unjoin (two_o hne) hws (.ret ⟨rfl, _, _, rfl, by simp [End.outside, rdE, ho], h⟩)))
    unfold endDrop
    refine t_endO hne (t_modE (t_endE (u_state fun hs0 hr0 => ?_)))
    rw [hs_pend hr0 two_e]
    cases hw with
    | shut => cases a1
    | idle => exact t_notE (fin _ (.shut (List.prefix_refl _)))
    | @wait d b vs st a b' =>
      show UWP K cn T tk _ (if (decide (st ≠ EndState.DONE) && !false) = true then _ else _) _ s
      rw [if_pos (by rcases a with rfl | rfl <;> rfl)]
      exact t_notE (fin _ (.told (p := 0) a (Nat.zero_le _) (by simp)))
    | told a b c d =>
      show UWP K cn T tk _ (if (_ && false) = true then _ else _) _ s
      rw [Bool.and_false, if_neg (by decide)]
      exact fin _ (.told a c (List.prefix_refl _))
end

section
variable {K : Contracts} {cn : Canon} {Λ P : Type} {M M' : (Nat → List Val) → store → Prop} {t : ValType} {R : Rd} {o e g h : Nat} {rcv : List Val} {s : store} {hd : Nat → Option Nat}

/-- 읽기의 답: `cl`은 닫힘을 보았는가 -/
def sInX (mk : Led → Λ) (t : ValType) (R : Rd) (n : Nat) (rcv : List Val) (o e : Nat) : Option Λ → List Val → Nat × Nat × Nat → Chan Λ → Prop := fun _ got ev c' =>
  got.length ≤ n ∧ ∃ cl : Bool, ev = (EventCode.STREAM_READ, R.ix.getD 0, (if cl then 1 else if R.cc then 2 else 0) ||| got.length <<< 4) ∧ c' = sIn mk t { R with fin := cl, cc := false } none (rcv ++ got) o e

theorem sIn_tk {mk : Led → Λ} {f : Buf} (ho : R.own = true) : (sIn mk t R (some f) rcv o e).Tk (sInX mk t R f.n rcv o e) := by
  refine ⟨rfl, ?_⟩
  rintro s0 V T tk l got x y Q hne ⟨l0, rfl, hw, hr⟩ hp hk
  dsimp only [sIn] at *
  cases hr with
  | wait => cases hp
  | told a b c d =>
    refine take_told (s := s0) (Mm := fun _ _ => True) hne hw a c trivial ?_
    rintro _ ⟨rd', wr', g', b1, b2, b3, -⟩ b4
    have hg : g' = [] := by cases b2 <;> rfl
    subst hg
    rw [b3]
    exact hk _ _ rd' wr' ⟨c, l0.closed, rfl, rfl⟩ rfl ⟨rfl, fun _ h => h, fun _ ⟨l1, h1, h2⟩ => ⟨l1, h1, (List.prefix_append ..).trans h2.1, fun hc => by simp [Rd.sn, hc.1, hc.2] at b⟩, rfl⟩ ⟨l0, rfl, b1, b2⟩

theorem sIn_slp {mk : Led → Λ} {f : Option Buf} (hsw : R.sw = false) : (sIn mk t R f rcv o e).Slp (sIn mk t { R with sw := true } f rcv o e) := by
  have hR : ({ ({ R with sw := true } : Rd) with sw := false } : Rd) = R := by cases R; dsimp only at hsw; subst hsw; rfl
  refine ⟨rfl, ⟨.id, .id⟩, fun l g x y => ⟨?_, ?_⟩⟩
  · rintro ⟨l0, h1, h2, h3⟩ _
    refine ⟨l0, h1, h2, ?_⟩
    cases h3 with
    | idle a b => exact .idle (R := { R with sw := true }) a b
    | shut a b => exact .shut (R := { R with sw := true }) a b
    | done a b => exact .done (R := { R with sw := true }) a b
    | wait a b c => exact .wait (R := { R with sw := true }) a b c
    | told a b c d => exact .told (R := { R with sw := true }) a b c d
  · rintro ⟨l0, h1, h2, h3⟩
    refine ⟨l0, h1, h2, ?_⟩
    rw [← hR]
    cases h3 with
    | idle a b => exact .idle (R := { ({ R with sw := true } : Rd) with sw := false }) a b
    | shut a b => exact .shut (R := { ({ R with sw := true } : Rd) with sw := false }) a b
    | done a b => exact .done (R := { ({ R with sw := true } : Rd) with sw := false }) a b
    | wait a b c => exact .wait (R := { ({ R with sw := true } : Rd) with sw := false }) a b c
    | told a b c d => exact .told (R := { ({ R with sw := true } : Rd) with sw := false }) a b c d

/-- **`stream.read`** -/
theorem sIn_read {E : Env0} {mk : Led → Λ} (h0 : E.mi.MEMS[0]? = some 0) (hbq : ValType.beqOpt (some t) (some t) = true) (ho : R.own = true) (hfin : R.fin = false) (hcc : R.cc = false) {c : Canon} (hws : R.ws = none ∨ c.cx.async_ = true) {i ptr n : Nat} {a b d : CoreValType}
    (hh : hd i = some o) (hz : c.cx.mem = 0) (h1 : n ≤ TABLE_MAX_LENGTH) (h2 : ptr = alignTo ptr (alignment { c.cx with direction := .lower } t)) (h3 : ptr + n * elemSize { c.cx with direction := .lower } t ≤ mlen s E.mi)
    (hM : ∀ got, M got s → M' (upd got e []) s) (hD : ∀ got, Dst K t ⟨c, { c.cx with direction := .lower }, ptr, n⟩ fun xs s => M' (upd got e xs) s) :
    (sIn mk t R none rcv o e).Go K cn (sIn mk t R (some ⟨c, { c.cx with direction := .lower }, ptr, n⟩) rcv o e) M M' hd s (· = o) hd id (copyP true true (some t) c [(a, i), (b, ptr), (d, n)]) := by
  refine ⟨rfl, .id, rfl, ?_⟩
  rintro V T tk l got x y hne rfl ⟨l0, rfl, hw, hr⟩ hm
  dsimp only [sIn] at *
  refine (read_prog (E := E) (V0 := V) (Mm := fun xs s => M' (upd got e xs) s) (M0 := fun _ _ => True) h0 hne hbq ho hfin hcc hws hh hz h1 h2 h3 ⟨x, y, _, hw, hr, rfl, trivial⟩ (hM _ hm) (hD got)).mono ?_
  rintro _ _ s' ⟨rfl, x', y', g', b1, b2, rfl, b3⟩
  exact ⟨rfl, x', y', g', rfl, ⟨l0, rfl, b1, b2⟩, b3⟩

/-- **`stream.cancel-read`** -/
theorem sIn_cancel {mk : Led → Λ} (hbq : ValType.beqOpt (some t) (some t) = true) (hcc : R.cc = false) (hsw : R.sw = false) {as : Bool} (hws : R.ws = none ∨ as = true) {i : Nat} {a : CoreValType} (hh : hd i = some o) {f : Buf} :
    (sIn mk t R (some f) rcv o e).Go K cn (sIn mk t { R with cc := true } (some f) rcv o e) M M hd s (· = o) hd id (cancelP true true (some t) as [(a, i)]) := by
  refine ⟨rfl, .id, rfl, ?_⟩
  rintro V T tk l got x y hne rfl ⟨l0, rfl, hw, hr⟩ hm
  dsimp only [sIn] at *
  have hst : R.st = .COPYING := by unfold Rd.st; rw [hcc]; rfl
  have hm : M (upd got e (got e)) s := by rw [upd_self rfl]; exact hm
  generalize got e = ge at hw hr hm
  have hc : x.t = some t ∧ x.stream = true ∧ x.readable = true ∧ x.state = .COPYING ∧ x.w.wset = R.ws ∧ x.w.hasSyncWaiter = false := by
    cases hr <;> exact ⟨rfl, rfl, rfl, hst, rfl, hsw⟩
  obtain ⟨i1, i2, i3, i5, i6, i7⟩ := hc
  unfold cancelP
  refine u_arg (t := a) (v := i) rfl (u_hget (V := two V o e x y) (o := o) hh (t_endO hne ?_))
  unfold checkEnd
  refine u_trapIf (by simp [i1, i2, i3, hbq]) (u_trapIf (by simp [i5]) (u_trapIf (by simp [i7]) (u_trapIf ?_ ?_)))
  · rcases hws with h | h <;> simp [i6, h]
  refine UWP.bind (UWP.mono ?_ (cancel_rd (Mm := fun xs s => M (upd got e xs) s) hne hw hr hm))
  rintro _ _ s' ⟨x', y', g', b1, b2, rfl, b3⟩
  exact .ret ⟨rfl, x', y', g', rfl, ⟨l0, rfl, b1, b2⟩, b3⟩

/-- **`stream.drop-readable`**: 닫힘을 보았든 아니든 -/
theorem sIn_drop {mk : Led → Λ} (hbq : ValType.beqOpt (some t) (some t) = true) (ho : R.own = true) (hfin : R.fin = false) (hws : R.ws = none) {i : Nat} {a : CoreValType} (hh : hd i = some o) (hM : ∀ got, M got s → M (upd got e []) s) :
    (sIn mk t R none rcv o e).Go K cn (sInD mk t o e rcv) M M hd s (fun _ => True) (upd hd i none) (· - 1) (dropEndP true true (some t) [(a, i)]) := by
  refine ⟨rfl, ⟨rfl, fun _ h => h, fun _ ⟨l1, h1, h2⟩ => ⟨l1, h1, h2, fun hc => by rw [hfin] at hc; cases hc.2⟩, rfl⟩, rfl, ?_⟩
  rintro V T tk l got x y hne rfl ⟨l0, rfl, hw, hr⟩ hm
  dsimp only [sIn] at *
  have hg : got e = [] := by generalize got e = g at hr; cases hr <;> rfl
  rw [hg, List.append_nil] at hw
  rw [hg] at hr
  have hc : x.t = some t ∧ x.stream = true ∧ x.readable = true ∧ x.state ≠ .COPYING ∧ x.state ≠ .CANCELLING_COPY := by
    cases hr <;> exact ⟨rfl, rfl, rfl, by simp [rdE], by simp [rdE]⟩
  obtain ⟨i1, i2, i3, i5, i6⟩ := hc
  unfold dropEndP
  refine u_arg (t := a) (v := i) rfl (u_hrem (V := two V o e x y) (o := o) hh ?_)
  show UWP K cn _ _ _ _ (two { V with hd := upd V.hd i none, n := V.n - 1 } o e x y) _
  refine t_endO hne ?_
  unfold checkEnd
  refine u_trapIf (by simp [i1, i2, i3, hbq]) (u_trapIf (by simp [i5, i6]) (u_trapIf (by simp) ?_))
  refine UWP.mono ?_ (drop_rd hne hw hr ho hws)
  rintro _ _ _ ⟨rfl, x', y', rfl, b1, b2⟩
  exact ⟨trivial, x', y', [], rfl, ⟨rfl, b1, l0, rfl, b2⟩, hM _ hm⟩

/-- 닫힌 것을 본 스트림을 버린다: 받은 값이 건너온 전부다 -/
theorem sIn_close {mk : Led → Λ} (hbq : ValType.beqOpt (some t) (some t) = true) (ho : R.own = true) (hfin : R.fin = true) (hws : R.ws = none) {i : Nat} {a : CoreValType} (hh : hd i = some o) (hM : ∀ got, M got s → M (upd got e []) s) :
    (sIn mk t R none rcv o e).Go K cn (cGone o e fun l => ∃ b, l = some (mk ⟨rcv, none, true, b⟩)) M M hd s (fun _ => True) (upd hd i none) (· - 1) (dropEndP true true (some t) [(a, i)]) := by
  refine ⟨rfl, ⟨rfl, fun _ h => h, fun _ ⟨b, h⟩ => ⟨_, h, by simp [Rc], fun _ => ⟨rfl, rfl, rfl⟩⟩, rfl⟩, rfl, ?_⟩
  rintro V T tk l got x y hne rfl ⟨l0, rfl, hw, hr⟩ hm
  dsimp only [sIn] at *
  have hg : got e = [] := by generalize got e = g at hr; cases hr <;> rfl
  rw [hg, List.append_nil] at hw
  rw [hg] at hr
  have hc : x.t = some t ∧ x.stream = true ∧ x.readable = true ∧ x.state ≠ .COPYING ∧ x.state ≠ .CANCELLING_COPY := by
    cases hr <;> exact ⟨rfl, rfl, rfl, by simp [rdE], by simp [rdE]⟩
  obtain ⟨i1, i2, i3, i5, i6⟩ := hc
  unfold dropEndP
  refine u_arg (t := a) (v := i) rfl (u_hrem (V := two V o e x y) (o := o) hh ?_)
  show UWP K cn _ _ _ _ (two { V with hd := upd V.hd i none, n := V.n - 1 } o e x y) _
  refine t_endO hne ?_
  unfold checkEnd
  refine u_trapIf (by simp [i1, i2, i3, hbq]) (u_trapIf (by simp [i5, i6]) (u_trapIf (by simp) ?_))
  refine UWP.mono ?_ (drop_rd hne hw hr ho hws)
  rintro _ _ _ ⟨rfl, x', y', rfl, b1, b2⟩
  have hcl : l0.closed = true := by
    have hsn : R.sn l0 = true := by unfold Rd.sn; rw [ho]; exact hfin
    cases hr with
    | idle _ h => rw [hsn] at h; cases h
    | shut _ h => rw [hsn] at h; cases h
    | done h _ => exact h
  have hl0 : ∃ b, l0 = ⟨rcv, none, true, b⟩ := by
    cases hw with
    | shut => exact ⟨_, rfl⟩
    | idle => cases hcl
    | wait => cases hcl
    | told => cases hcl
  obtain ⟨b, rfl⟩ := hl0
  have hy : y'.outside = false := by cases b2; rfl
  exact ⟨trivial, x', y', [], rfl, ⟨rfl, b1, hy, b, rfl⟩, hM _ hm⟩

/-! ## 성분이 하는 일: 내보내는 스트림 -/

variable {mi : Option Nat} {sent xs : List Val} {al fi : P → List Val → Prop} {p : P} {f : Buf} {mk : Hst P → Λ} {nd : List (Nat × (Option Λ → Prop))}

/-- 쓰기의 답: `gone`은 바깥이 버렸는가, `k`는 건너간 개수 -/
def sOutX (mk : Hst P → Λ) (al : P → List Val → Prop) (t : ValType) (R : Rd) (p : P) (mi : Option Nat) (sent xs : List Val) (g h : Nat) (nd : List (Nat × (Option Λ → Prop))) : Option Λ → List Val → Nat × Nat × Nat → Chan Λ → Prop := fun _ got ev c' =>
  got = [] ∧ ∃ (gone : Bool) (k : Nat), k ≤ xs.length ∧ ev = (EventCode.STREAM_WRITE, R.ix.getD 0, R.cd gone ||| k <<< 4) ∧ c' = sOut mk al t (R.nx gone) p mi none (sent ++ xs.take k) g h nd

theorem sOut_tk : (sOut mk al t R p mi (some (f, xs)) sent g h nd).Tk (sOutX mk al t R p mi sent xs g h nd) := by
  refine ⟨rfl, ?_⟩
  rintro s0 V T tk l got x y Q hne ⟨rfl, gone, arr, l0, hl, h1, h2, h3⟩ hp hk
  dsimp only [sOut] at *
  refine take_g hne h1 hp h2 h3 ?_
  rintro k _ hk' ⟨x', y', gone', arr', b1, b2, b3, rfl⟩
  exact hk _ _ x' y' ⟨rfl, gone, k, hk', rfl, rfl⟩ rfl .id ⟨rfl, gone', arr', l0, hl, b1, b2, b3⟩

theorem sOut_slp {cur : Option (Buf × List Val)} (hsw : R.sw = false) : (sOut mk al t R p mi cur sent g h nd).Slp (sOut mk al t { R with sw := true } p mi cur sent g h nd) := by
  have hR : ({ ({ R with sw := true } : Rd) with sw := false } : Rd) = R := by cases R; dsimp only at hsw; subst hsw; rfl
  refine ⟨rfl, ⟨.id, .id⟩, fun l g x y => ⟨?_, ?_⟩⟩
  · rintro ⟨h0, gone, arr, l0, hl, h1, h2, h3⟩ _
    refine ⟨h0, gone, arr, l0, hl, ?_, h2, h3⟩
    cases h1 with
    | idle a => exact .idle (R := { R with sw := true }) a
    | shut a => exact .shut (R := { R with sw := true }) a
    | done a => exact .done (R := { R with sw := true }) a
    | wait a => exact .wait (R := { R with sw := true }) a
    | told a b c d => exact .told (R := { R with sw := true }) a b c d
  · rintro ⟨h0, gone, arr, l0, hl, h1, h2, h3⟩
    refine ⟨h0, gone, arr, l0, hl, ?_, h2, h3⟩
    rw [← hR]
    cases h1 with
    | idle a => exact .idle (R := { ({ R with sw := true } : Rd) with sw := false }) a
    | shut a => exact .shut (R := { ({ R with sw := true } : Rd) with sw := false }) a
    | done a => exact .done (R := { ({ R with sw := true } : Rd) with sw := false }) a
    | wait a => exact .wait (R := { ({ R with sw := true } : Rd) with sw := false }) a
    | told a b c d => exact .told (R := { ({ R with sw := true } : Rd) with sw := false }) a b c d

/-- **`stream.write`** -/
theorem sOut_write {E : Env0} (h0 : E.mi.MEMS[0]? = some 0) (hbq : ValType.beqOpt (some t) (some t) = true) (hfin : R.fin = false) (hcc : R.cc = false) {c : Canon} (hws : R.ws = none ∨ c.cx.async_ = true) {i ptr n : Nat} {a b d : CoreValType}
    (hh : hd i = some g) (hz : c.cx.mem = 0) (h1 : n ≤ TABLE_MAX_LENGTH) (h2 : ptr = alignTo ptr (alignment { c.cx with direction := .lift } t)) (h3 : ptr + n * elemSize { c.cx with direction := .lift } t ≤ mlen s E.mi)
    (hM : ∀ got, M got s → M' got s) (hL : ∀ got, Lds K t ⟨c, { c.cx with direction := .lift }, ptr, n⟩ xs (M' got)) (hp : ∀ k ≤ xs.length, al p (sent ++ xs.take k)) :
    (sOut mk al t R p mi none sent g h nd).Go K cn (sOut mk al t R p mi (some (⟨c, { c.cx with direction := .lift }, ptr, n⟩, xs)) sent g h nd) M M' hd s (· = g) hd id (copyP true false (some t) c [(a, i), (b, ptr), (d, n)]) := by
  refine ⟨rfl, .id, rfl, ?_⟩
  rintro V T tk l got gw hr hne rfl ⟨hg, gone, arr, l0, hl, g3, g4, g5⟩ hm
  dsimp only [sOut] at *
  have hp' : Till al p sent (some ((⟨c, { c.cx with direction := .lift }, ptr, n⟩ : Buf), xs)) := by rintro _ _ ⟨⟩; exact hp
  have hidle : gw.t = some t ∧ gw.stream = true ∧ gw.readable = false ∧ gw.state = .IDLE ∧ gw.w.wset = R.ws := by
    cases g3 with
    | done h => rw [hfin] at h; cases h
    | _ => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨i1, i2, i3, i5, i6⟩ := hidle
  unfold copyP
  refine u_arg (t := a) (v := i) rfl (u_hget (V := two V g h gw hr) (o := g) hh (t_endO hne ?_))
  unfold checkEnd
  refine u_trapIf (by simp [i1, i2, i3, hbq]) (u_trapIf (by simp [i5]) (u_trapIf ?_ ?_))
  · rcases hws with h | h <;> simp [i6, h]
  refine u_arg (t := b) (v := ptr) rfl ?_
  refine UWP.bind (?_ : UWP K cn _ _ _ (arg [(a, i), (b, ptr), (d, n)] 2) _ s)
  unfold arg
  refine .ret ?_
  rw [i1]
  show UWP K cn _ _ _ (Prog.bind (guestBuffer (some t) c { c.cx with direction := .lift } ptr n) fun b => (endCopy g b).bind fun _ => .ret g) _ s
  refine u_guest (cx := { c.cx with direction := .lift }) (hz := (show ({ c.cx with direction := .lift } : Opts).mem = 0 from hz)) h0 h1 h2 h3 ?_
  refine UWP.bind (UWP.mono ?_ (copy_g (Mm := M' got) hne (hL got) hp' hcc hfin (hM _ hm) g3 g4))
  rintro _ _ _ ⟨rfl, x', y', gone', arr', b1, b2, b3, rfl⟩
  exact .ret ⟨rfl, x', y', got h, rfl, ⟨hg, gone', arr', l0, hl, b1, b2, b3⟩, by rw [upd_self rfl]; exact hM _ hm⟩

/-- **`stream.cancel-write`** -/
theorem sOut_cancel (hbq : ValType.beqOpt (some t) (some t) = true) (hcc : R.cc = false) (hsw : R.sw = false) {as : Bool} (hws : R.ws = none ∨ as = true) {i : Nat} {a : CoreValType} (hh : hd i = some g) :
    (sOut mk al t R p mi (some (f, xs)) sent g h nd).Go K cn (sOut mk al t { R with cc := true } p mi (some (f, xs)) sent g h nd) M M hd s (· = g) hd id (cancelP true false (some t) as [(a, i)]) := by
  refine ⟨rfl, .id, rfl, ?_⟩
  rintro V T tk l got gw hr hne rfl ⟨hg, gone, arr, l0, hl, g3, g4, g5⟩ hm
  dsimp only [sOut] at *
  have hst : R.st = .COPYING := by unfold Rd.st; rw [hcc]; rfl
  have hc : gw.t = some t ∧ gw.stream = true ∧ gw.readable = false ∧ gw.state = .COPYING ∧ gw.w.wset = R.ws ∧ gw.w.hasSyncWaiter = false := by
    cases g3 <;> exact ⟨rfl, rfl, rfl, hst, rfl, hsw⟩
  obtain ⟨i1, i2, i3, i5, i6, i7⟩ := hc
  unfold cancelP
  refine u_arg (t := a) (v := i) rfl (u_hget (V := two V g h gw hr) (o := g) hh (t_endO hne ?_))
  unfold checkEnd
  refine u_trapIf (by simp [i1, i2, i3, hbq]) (u_trapIf (by simp [i5]) (u_trapIf (by simp [i7]) (u_trapIf ?_ ?_)))
  · rcases hws with h | h <;> simp [i6, h]
  refine UWP.bind (UWP.mono ?_ (cancel_g hne g3 g4 g5))
  rintro _ _ _ ⟨rfl, x', y', gone', arr', b1, b2, b3, rfl⟩
  exact .ret ⟨rfl, x', y', got h, rfl, ⟨hg, gone', arr', l0, hl, b1, b2, b3⟩, by rw [upd_self rfl]; exact hm⟩

/-- **`stream.drop-writable`**: 보내려던 것을 다 보냈거나(`fi`) 바깥이 이미 버렸을 때 -/
theorem sOut_drop (hbq : ValType.beqOpt (some t) (some t) = true) (hws : R.ws = none) {i : Nat} {a : CoreValType} (hh : hd i = some g) (hf : R.fin = false → fi p sent) :
    (sOut mk al t R p none none sent g h nd).Go K cn (sOutD mk al fi g h nd) M M hd s (fun _ => True) (upd hd i none) (· - 1) (dropEndP true false (some t) [(a, i)]) := by
  refine ⟨rfl, .id, rfl, ?_⟩
  rintro V T tk l got gw hr hne rfl ⟨hg, gone, arr, l0, hl, g3, g4, g5⟩ hm
  dsimp only [sOut] at *
  have hc : gw.t = some t ∧ gw.stream = true ∧ gw.readable = false ∧ gw.state ≠ .COPYING ∧ gw.state ≠ .CANCELLING_COPY := by
    cases g3 <;> exact ⟨rfl, rfl, rfl, by simp [gwE], by simp [gwE]⟩
  obtain ⟨i1, i2, i3, i5, i6⟩ := hc
  have hf' : gone = false → fi p sent := fun h => by
    subst h
    generalize hgn : false = gn at g3
    cases g3 with
    | idle h => exact hf h
    | shut => cases hgn
    | done => cases hgn
  unfold dropEndP
  refine u_arg (t := a) (v := i) rfl (u_hrem (V := two V g h gw hr) (o := g) hh ?_)
  show UWP K cn _ _ _ _ (two { V with hd := upd V.hd i none, n := V.n - 1 } g h gw hr) _
  refine t_endO hne ?_
  unfold checkEnd
  refine u_trapIf (by simp [i1, i2, i3, hbq]) (u_trapIf (by simp [i5, i6]) (u_trapIf (by simp) ?_))
  refine UWP.mono ?_ (drop_g (fi := fi) hne g3 g4 g5 hf' hws)
  rintro _ _ _ ⟨rfl, x', y', rfl, o1, o2⟩
  refine ⟨trivial, x', y', got h, rfl, ⟨hg, o1, ?_⟩, by rw [upd_self rfl]; exact hm⟩
  rcases o2 with ⟨-, o2⟩ | ⟨l', rfl, o3⟩
  · exact .inl o2
  · exact .inr ⟨l', hl, o3⟩
end
end Jeongbon.Assemble.React
