import Jeongbon.Assemble.ReactU

/-!
# 성분이 내보내는 스트림 (무신뢰, design.md 8.12.1의 2)

성분이 쓰는 끝(`g`)을 쥐고 바깥이 읽는 끝(`h`)을 받아 읽는다. `ReactT`의 거울이다. 바깥의 읽기는 저장소를 바꾸지 않는다.

- `Hst`: 명세가 스트림 하나를 두고 아는 것 (건네받은 값, 진행 중인 읽기, 끝을 보았는가). 스트림은 여럿일 수 있으므로 명세의 상태는 `Hs`(끝 번호 ↦ `Hst`)를 넣은 것이다.
- `Snk`: 명세가 바깥의 읽기를 적는 방식. `al p vs`: 지금까지 `vs`가 건너가도 된다. `fi p vs`: `vs`를 끝으로 닫아도 된다.
- `GwS`, `HrS`: 쓰는 끝과 읽는 끝의 모습. `OutV`: 둘을 함께.
- `OrS`: 성분이 이미 닫은 스트림의 읽는 끝. 바깥이 언제까지든 쥐고 있을 수 있다.
-/

set_option linter.unusedSectionVars false

namespace Jeongbon.Assemble.React
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Logic.Conc Jeongbon.Wasm.ScDrf Jeongbon.Rules Jeongbon.Abi Jeongbon.Decode Jeongbon.Assemble Jeongbon.Valid Jeongbon.Lib

/-- 스트림 하나를 두고 명세가 아는 것. `p`는 성분이 정한 그 스트림의 뜻이다 -/
structure Hst (P : Type) where
  p : P
  /-- 바깥이 받은 값 -/
  took : List Val := []
  /-- 바깥의 진행 중인 읽기: 원한 개수 -/
  want : Option Nat := none
  /-- 바깥이 닫힘을 보았다 -/
  seen : Bool := false

/-- 바깥이 쥔 읽는 끝들. 바깥이 버리면 빠진다. -/
abbrev Hs (P : Type) := Nat → Option (Hst P)

/-- 명세가 바깥의 읽기를 적는 방식 -/
structure Snk (C : RSpec) {P : Type} (al fi : P → List Val → Prop) (sts : Hs P → C.W) : Prop where
  read : ∀ f h p d n, f h = some ⟨p, d, none, false⟩ → C.next (sts f) (.read h n) = sts (upd f h (some ⟨p, d, some n, false⟩))
  copied : ∀ f h p d n c q vs, f h = some ⟨p, d, n, false⟩ → q / 16 = vs.length → vs.length ≤ n.getD 0 → al p (d ++ vs) → (q % 16 = 1 → fi p (d ++ vs)) →
    C.ok (sts f) (.copied h c q vs) ∧ C.next (sts f) (.copied h c q vs) = sts (upd f h (some ⟨p, d ++ vs, none, decide (q % 16 = 1)⟩))
  cancel : ∀ f h p d n, f h = some ⟨p, d, some n, false⟩ → C.next (sts f) (.cancelCopy h) = sts f
  drop : ∀ f h p d b, f h = some ⟨p, d, none, b⟩ → C.next (sts f) (.dropEnd h) = sts (upd f h none)
  noNew : ∀ f a b c d, ¬ C.req (sts f) (.newEnds a b c d)
  noErr : ∀ f v u, ¬ C.req (sts f) (.newErrorContext v u)

/-- 읽는 끝 -/
def hdE (t : ValType) (own : Bool) (ix oth : Option Nat) (st : EndState) (b : Option Buffer) (pd : Option Pending) (got : List Val) (dr : Bool) : End :=
  { t := some t, stream := true, readable := true, state := st, other := oth, buffer := b, owned := own, index := ix, got := got, dropped := dr, w := { pending := pd } }
/-- 쓰는 끝. 바뀌지 않는 부분은 읽는 끝과 같은 `Rd`로 적는다 (`fin`: 바깥이 버린 것을 성분이 보았는가). -/
def gwE (t : ValType) (R : Rd) (oth : Option Nat) (st : EndState) (b : Option Buffer) (pd : Option Pending) : End :=
  { t := some t, stream := true, readable := false, state := st, other := oth, buffer := b, owned := true, index := R.ix, w := { pending := pd, wset := R.ws, hasSyncWaiter := R.sw } }

/-- 읽는 끝의 모습. `gone`: 바깥이 버렸는가. `arr`: 이 끝까지 건너온 값 전부 -/
inductive HrS {P : Type} (t : ValType) (g : Nat) (p : P) : Option Nat → End → Option (Hst P) → Bool → List Val → Prop
  /-- 아직 성분이 핸들 `i`로 쥐고 있다 -/
  | mine {i l} : HrS t g p (some i) (hdE t true (some i) (some g) .IDLE none none [] false) l false []
  | idle {d} : HrS t g p none (hdE t false none (some g) .IDLE none none [] false) (some ⟨p, d, none, false⟩) false d
  | wait {d n st} : Cp st → HrS t g p none (hdE t false none (some g) st (some (.host [] 0 n)) none [] false) (some ⟨p, d, some n, false⟩) false d
  | told {d n st b got} : Cp st → got.length ≤ n → (b = none ∨ (b = some (.host got got.length n) ∧ (got = [] ∨ got.length < n))) →
      HrS t g p none (hdE t false none (some g) st b (some (.stream got.length)) got false) (some ⟨p, d, some n, false⟩) false (d ++ got)
  | gone {arr} : HrS t g p none (hdE t false none none .IDLE none none [] true) none true arr

/-- 쓰는 끝의 모습. `cur`: 지금 하는 쓰기 (버퍼와 거기 든 값). `sent`: 지난 쓰기들로 건너간 값 -/
inductive GwS (t : ValType) (R : Rd) (h : Nat) (sent : List Val) : Option (Buf × List Val) → End → Bool → List Val → Prop
  | idle : R.fin = false → GwS t R h sent none (gwE t R (some h) .IDLE none none) false sent
  /-- 쉬는 동안 바깥이 버렸다 -/
  | shut {arr} : R.fin = false → GwS t R h sent none (gwE t R none .IDLE none (some (.stream 0))) true arr
  | done {arr} : R.fin = true → GwS t R h sent none (gwE t R none .DONE none none) true arr
  | wait {f xs} : R.fin = false → GwS t R h sent (some (f, xs)) (gwE t R (some h) R.st (some (f.at t 0)) none) false sent
  | told {f xs k b gone arr} : R.fin = false → k ≤ xs.length → (b = none ∨ (b = some (f.at t k) ∧ (k = 0 ∨ k < xs.length))) → (gone = false → arr = sent ++ xs.take k) →
      GwS t R h sent (some (f, xs)) (gwE t R (if gone then none else some h) R.st b (some (.stream k))) gone arr

/-- 버퍼 `f`에 값 `xs`가 놓여 있다: `Mm`이 서는 저장소에서 읽으면 그 값이 나온다 -/
def Lds (K : Contracts) (t : ValType) (f : Buf) (xs : List Val) (Mm : store → Prop) : Prop :=
  f.n = xs.length ∧ ∀ (cn : Canon) (T : Prop) s, Mm s → ∀ i (hi : i < xs.length), VWP K cn T (Abi.load f.cx (f.ptr + i * elemSize f.cx t) t) (fun v s' => v = xs[i] ∧ s' = s) s

section
variable {P : Type} {K : Contracts} {cn : Canon} {T : Prop} {tk : Nat → Prop} {V : HV} {s : store} {t : ValType} {g h : Nat} {R : Rd} {p : P} {al : P → List Val → Prop}
variable {mi : Option Nat} {cur : Option (Buf × List Val)} {sent : List Val} {gw hr : End} {arr : List Val} {Mm : store → Prop}

/-- 버퍼에서 값들을 읽는다 -/
theorem t_rd {f : Buf} {xs : List Val} (hS : Lds K t f xs Mm) (hM : Mm s) {j m : Nat} (hj : j + m ≤ xs.length) :
    UWP K cn T tk (fun r V' s' => r = ((xs.drop j).take m, f.at t (j + m)) ∧ V' = V ∧ s' = s) (bufferRead (f.at t j) m) V s := by
  have go : ∀ (n a : Nat) (acc : List Val), j + a + n ≤ xs.length →
      UWP K cn T tk (fun r V' s' => r = acc.reverse ++ (xs.drop (j + a)).take n ∧ V' = V ∧ s' = s) (List.mapM.loop (fun i => Abi.load f.cx (f.ptr + j * elemSize f.cx t + i * elemSize f.cx t) t) (List.range' a n) acc) V s := by
    intro n
    induction n with
    | zero => intro a acc _; exact .ret ⟨by simp, rfl, rfl⟩
    | succ n ih =>
      intro a acc h
      rw [List.range'_succ]
      unfold List.mapM.loop
      rw [bind_eq', show f.ptr + j * elemSize f.cx t + a * elemSize f.cx t = f.ptr + (j + a) * elemSize f.cx t by rw [Nat.add_mul]; omega]
      refine UWP.bind (.mono ?_ (.of (hS.2 cn T s hM (j + a) (by omega))))
      rintro _ _ _ ⟨rfl, rfl, rfl⟩
      refine (ih (a + 1) _ (by omega)).mono ?_
      rintro _ _ _ ⟨rfl, h1, h2⟩
      refine ⟨?_, h1, h2⟩
      rw [List.reverse_cons, List.append_assoc, List.drop_eq_getElem_cons (show j + a < xs.length by omega), List.take_succ_cons]
      rfl
  unfold bufferRead Buf.at
  dsimp only
  rw [bind_eq', List.range_eq_range']
  refine UWP.bind ((go m 0 [] (by omega)).mono ?_)
  rintro _ _ _ ⟨rfl, rfl, rfl⟩
  refine .ret ⟨?_, rfl, rfl⟩
  rw [Nat.add_mul, Nat.add_assoc]; rfl

/-- 두 끝의 모습 -/
def OutV (t : ValType) (R : Rd) (p : P) (al : P → List Val → Prop) (V : HV) (g h : Nat) (mi : Option Nat) (cur : Option (Buf × List Val)) (sent : List Val) (l : Option (Hst P)) (V' : HV) : Prop :=
  ∃ gw hr gone arr, GwS t R h sent cur gw gone arr ∧ HrS t g p mi hr l gone arr ∧ (gone = false → al p arr) ∧ V' = two V g h gw hr

/-- 지금 하는 쓰기의 값은 어디까지 건너가도 된다 -/
def Till (al : P → List Val → Prop) (p : P) (sent : List Val) (cur : Option (Buf × List Val)) : Prop := ∀ f xs, cur = some (f, xs) → ∀ k ≤ xs.length, al p (sent ++ xs.take k)

/-! ## 바깥이 하는 일 -/

/-- 바깥이 읽기를 시작한다 -/
theorem copy_h (hne : g ≠ h) (hS : ∀ f xs, cur = some (f, xs) → Lds K t f xs Mm) (hp : Till al p sent cur) (hM : Mm s) {d : List Val} {n : Nat} (hg : GwS t R h sent cur gw false d) (ha : al p d) :
    UWP K cn T tk (fun _ V' s' => s' = s ∧ OutV t R p al V g h none cur sent (some ⟨p, d, some n, false⟩) V') (endCopy h (.host [] 0 n)) (two V g h gw (hdE t false none (some g) .IDLE none none [] false)) s := by
  have nob : gw.buffer = none → UWP K cn T tk (fun _ V' s' => s' = s ∧ OutV t R p al V g h none cur sent (some ⟨p, d, some n, false⟩) V') (endCopy h (.host [] 0 n)) (two V g h gw (hdE t false none (some g) .IDLE none none [] false)) s := by
    intro hb
    unfold endCopy
    refine t_endE (t_modE (t_endO hne ?_))
    rw [hb]
    exact u_tail (t_modE (.ret ⟨rfl, gw, _, false, d, hg, .wait (.inl rfl), fun _ => ha, rfl⟩))
  have go : ∀ (f : Buf) (xs : List Val) (j : Nat) (pd : Option Pending), cur = some (f, xs) → gw = gwE t R (some h) R.st (some (f.at t j)) pd → R.fin = false → d = sent ++ xs.take j → (j = 0 ∨ j < xs.length) → j ≤ xs.length →
      UWP K cn T tk (fun _ V' s' => s' = s ∧ OutV t R p al V g h none cur sent (some ⟨p, d, some n, false⟩) V') (endCopy h (.host [] 0 n)) (two V g h gw (hdE t false none (some g) .IDLE none none [] false)) s := by
    intro f xs j pd hc hgw hfin hd hj hj'
    subst hc hgw
    obtain ⟨hn, -⟩ := hS f xs rfl
    unfold endCopy
    refine t_endE (t_modE (t_endO hne ?_))
    show UWP K cn T tk _ (Prog.bind (trapIf _) _) _ s
    refine u_trapIf (by simp [hdE]) ?_
    show UWP K cn T tk _ (if (decide (n - 0 > 0) && decide (f.n - j > 0)) = true then _ else _) _ s
    split
    · rename_i h1
      have h1 : n > 0 ∧ f.n - j > 0 := by simpa using h1
      show UWP K cn T tk _ (Prog.bind (bufferRead (f.at t j) (min (n - 0) (f.n - j))) _) _ s
      generalize hq : min (n - 0) (f.n - j) = m
      have hm : ((xs.drop j).take m).length = m := by rw [List.length_take, List.length_drop]; omega
      refine UWP.bind (UWP.mono ?_ (t_rd (hS f xs rfl) hM (j := j) (m := m) (by omega)))
      rintro _ _ s1 ⟨rfl, rfl, h9⟩
      subst h9
      have gs : ∀ b, (b = none ∨ (b = some (f.at t (j + m)) ∧ (j + m = 0 ∨ j + m < xs.length))) → GwS t R h sent (some (f, xs)) (gwE t R (some h) R.st b (some (.stream (j + m)))) false (d ++ (xs.drop j).take m) := fun b hb =>
        .told (gone := false) hfin (by omega) hb fun _ => by rw [hd, List.append_assoc, ← List.take_add]
      have hs : HrS t g p none (hdE t false none (some g) .COPYING none (some (.stream m)) ((xs.drop j).take m) false) (some ⟨p, d, some n, false⟩) false (d ++ (xs.drop j).take m) := by
        have := HrS.told (P := P) (t := t) (g := g) (p := p) (d := d) (n := n) (st := .COPYING) (b := none) (got := (xs.drop j).take m) (.inl rfl) (by omega) (.inl rfl)
        rw [hm] at this; exact this
      have ha' : al p (d ++ (xs.drop j).take m) := by rw [hd, List.append_assoc, ← List.take_add]; exact hp f xs rfl _ (by omega)
      refine t_modO hne (t_modE (t_notE (t_notO hne ?_)))
      show UWP K cn T tk _ (if f.n - (j + m) = 0 then _ else _) _ s1
      have e1 : (0 + ((xs.drop j).take m).length) = m := by omega
      split
      · refine u_tail (t_modO hne (.ret ⟨rfl, _, _, false, _, gs none (.inl rfl), hs, fun _ => ha', ?_⟩))
        simp only [buf_prog, e1, Buffer.progress, List.nil_append]; rfl
      · refine .ret ⟨rfl, _, _, false, _, gs (some (f.at t (j + m))) (.inr ⟨rfl, .inr (by omega)⟩), hs, fun _ => ha', ?_⟩
        simp only [buf_prog, e1, Buffer.progress, List.nil_append]; rfl
    · rename_i h1
      show UWP K cn T tk _ (if (decide (n - 0 > 0) || (true && decide (f.n - j = 0))) = true then _ else _) _ s
      split
      · rename_i h2
        have h3 : f.n - j = 0 := by simp at h1 h2; omega
        obtain rfl : j = 0 := by omega
        refine t_notO hne (t_modO hne (u_tail (t_modE (.ret ⟨rfl, _, _, false, d, ?_, .wait (.inl rfl), fun _ => ha, rfl⟩))))
        exact .told (gone := false) (b := none) hfin (Nat.zero_le _) (.inl rfl) fun _ => hd
      · refine u_tail (t_notE (.ret ⟨rfl, _, _, false, d, hg, ?_, fun _ => ha, rfl⟩))
        have := HrS.told (P := P) (t := t) (g := g) (p := p) (d := d) (n := n) (st := .COPYING) (b := none) (got := []) (.inl rfl) (Nat.zero_le _) (.inl rfl)
        rw [List.append_nil] at this; exact this
  generalize hgn : false = gn at hg
  cases hg with
  | idle => exact nob rfl
  | shut => cases hgn
  | done => cases hgn
  | wait a => exact go _ _ 0 _ rfl rfl a (by simp) (.inl rfl) (Nat.zero_le _)
  | told a b c e =>
    subst hgn
    rcases c with rfl | ⟨rfl, c⟩
    · exact nob rfl
    · exact go _ _ _ _ rfl rfl a (e rfl) c b

/-- 바깥이 읽기를 취소한다 -/
theorem cancel_h {l : Option (Hst P)} {gone : Bool} (hg : GwS t R h sent cur gw gone arr) (hh : HrS t g p mi hr l gone arr) (hne : g ≠ h) (hs : hr.state = .COPYING) (ha : gone = false → al p arr) :
    UWP K cn T tk (fun _ V' s' => s' = s ∧ OutV t R p al V g h none cur sent l V') (endCancel h) (two V g h gw hr) s ∧ ∃ d n, l = some ⟨p, d, some n, false⟩ := by
  have ow : gw.owned = true := by cases hg <;> rfl
  cases hh with
  | mine => cases hs
  | idle => cases hs
  | gone => cases hs
  | @wait d n st h1 =>
    refine ⟨?_, _, _, rfl⟩
    unfold endCancel
    refine t_modE (u_state fun hs0 hr0 => ?_)
    rw [hs_pend hr0 two_e]
    refine t_endE ?_
    show UWP K cn T tk _ (Prog.bind (getEnd g) _) _ s
    refine t_endO hne ?_
    show UWP K cn T tk _ (if (gw.owned || hs0.deterministic) = true then _ else _) _ s
    rw [ow, if_pos (by rfl)]
    refine u_tail (t_notE (.ret ⟨rfl, _, _, false, arr, hg, ?_, ha, rfl⟩))
    have := HrS.told (P := P) (t := t) (g := g) (p := p) (d := arr) (n := n) (st := .CANCELLING_COPY) (b := some (.host [] 0 n)) (got := []) (.inr rfl) (Nat.zero_le _) (.inr ⟨rfl, .inl rfl⟩)
    rw [List.append_nil] at this; exact this
  | told h1 h2 h3 =>
    refine ⟨?_, _, _, rfl⟩
    unfold endCancel
    refine t_modE (u_state fun hs0 hr0 => ?_)
    rw [hs_pend hr0 two_e]
    exact .ret ⟨rfl, _, _, false, _, hg, .told (.inr rfl) h2 h3, ha, rfl⟩

/-- 바깥이 읽는 끝을 버린다 -/
theorem drop_h (hne : g ≠ h) {d : List Val} (hg : GwS t R h sent cur gw false d) :
    UWP K cn T tk (fun _ V' s' => s' = s ∧ OutV t R p al V g h none cur sent none V') (do endDrop h; modEnd h fun x => { x with dropped := true }) (two V g h gw (hdE t false none (some g) .IDLE none none [] false)) s := by
  show UWP K cn T tk _ (Prog.bind (endDrop h) _) _ s
  have fin : ∀ gw' arr, GwS t R h sent cur gw' true arr → UWP K cn T tk (fun _ V' s' => s' = s ∧ OutV t R p al V g h none cur sent none V')
      ((modEnd h fun x => { x with other := none }).bind fun _ => (waitableJoin h none).bind fun _ => modEnd h fun x => { x with dropped := true }) (two V g h gw' (hdE t false none (some g) .IDLE none none [] false)) s := by
    intro gw' arr h1
    exact t_modE (u_unjoin two_e rfl (u_tail (t_modE (.ret ⟨rfl, gw', _, true, arr, h1, .gone, fun h => (by cases h), rfl⟩))))
  unfold endDrop
  show UWP K cn T tk _ (Prog.bind (Prog.bind (getEnd h) _) _) _ s
  rw [prog_assoc]
  refine t_endE ?_
  show UWP K cn T tk _ (Prog.bind (Prog.bind (modEnd g _) _) _) _ s
  rw [prog_assoc]
  refine t_modO hne ?_
  show UWP K cn T tk _ (Prog.bind (Prog.bind (getEnd g) _) _) _ s
  rw [prog_assoc]
  refine t_endO hne ?_
  show UWP K cn T tk _ (Prog.bind (Prog.bind getState _) _) _ s
  rw [prog_assoc]
  refine u_state fun hs0 hr0 => ?_
  rw [hs_pend hr0 (two_o hne)]
  have tell : ∀ g1 arr, GwS t R h sent cur (End.told g1 0) true arr → UWP K cn T tk (fun _ V' s' => s' = s ∧ OutV t R p al V g h none cur sent none V')
      (((notify g 0).bind fun _ => (modEnd h fun x => { x with other := none }).bind fun _ => waitableJoin h none).bind fun _ => modEnd h fun x => { x with dropped := true }) (two V g h g1 (hdE t false none (some g) .IDLE none none [] false)) s := by
    intro g1 arr h
    rw [prog_assoc]; refine t_notO hne ?_
    rw [prog_assoc]; exact fin _ arr h
  generalize hgn : false = gn at hg
  cases hg with
  | shut => cases hgn
  | done => cases hgn
  | idle a => exact tell _ [] (.shut a)
  | @wait f xs a =>
    show UWP K cn T tk _ (Prog.bind (if (decide (R.st ≠ .DONE) && !false) = true then _ else _) _) _ s
    rw [if_pos (by unfold Rd.st; split <;> rfl)]
    exact tell (gwE t R none R.st (some (f.at t 0)) none) [] (.told (gone := true) a (Nat.zero_le _) (.inr ⟨rfl, .inl rfl⟩) fun h => (by cases h))
  | told a b c e =>
    subst hgn
    show UWP K cn T tk _ (Prog.bind (if (_ && false) = true then _ else _) _) _ s
    rw [Bool.and_false, if_neg (by decide)]
    show UWP K cn T tk _ (Prog.bind (Prog.bind (modEnd h _) _) _) _ s
    rw [prog_assoc]
    exact fin _ [] (.told (gone := true) a b c fun h => (by cases h))

theorem pay_m {a i : Nat} (h : a < 16) : (a ||| i <<< 4) % 16 = a := by
  rw [Nat.or_comm, Nat.shiftLeft_eq, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt (i := 4) h]; omega

/-- 바깥이 읽기의 사건을 받는다 -/
theorem take_h {l : Option (Hst P)} {gone : Bool} (hg : GwS t R h sent cur gw gone arr) (hh : HrS t g p mi hr l gone arr) (hp : hr.w.pending.isSome = true) (ha : gone = false → al p arr) :
    ∃ d n, l = some ⟨p, d, some n, false⟩ ∧ UWP K cn T tk (fun r V' s' => s' = s ∧ r.2.1 / 16 = r.2.2.length ∧ r.2.1 % 16 ≠ 1 ∧ r.2.2.length ≤ n ∧ al p (d ++ r.2.2) ∧ OutV t R p al V g h none cur sent (some ⟨p, d ++ r.2.2, none, false⟩) V') (outTake h) (two V g h gw hr) s := by
  cases hh with
  | mine => cases hp
  | idle => cases hp
  | gone => cases hp
  | wait => cases hp
  | @told d n st b got h1 h2 h3 =>
    refine ⟨_, _, rfl, ?_⟩
    unfold outTake
    refine t_endE (t_modE ?_)
    refine u_takeEnd two_e (by unfold End.taken; rfl) ?_
    rw [two_se]
    have hv : OutV t R p al V g h none cur sent (some ⟨p, d ++ got, none, false⟩) (two V g h gw (hdE t false none (some g) .IDLE none none [] false)) := ⟨gw, _, false, _, hg, .idle, ha, rfl⟩
    rcases h1 with rfl | rfl
    · exact .ret ⟨rfl, pay_n (a := 0) (by decide), by show (0 ||| got.length <<< 4) % 16 ≠ 1; rw [pay_m (by decide)]; decide, h2, ha rfl, hv⟩
    · exact .ret ⟨rfl, pay_n (a := 2) (by decide), by show (2 ||| got.length <<< 4) % 16 ≠ 1; rw [pay_m (by decide)]; decide, h2, ha rfl, hv⟩

end

/-! ## 성분이 이미 닫은 스트림: 바깥만 남은 값을 받고 버린다 -/

inductive OrS {P : Type} (al fi : P → List Val → Prop) : End → Hst P → Prop
  | shut {t p d} : al p d → fi p d → OrS al fi (hdE t false none none .IDLE none (some (.stream 0)) [] false) ⟨p, d, none, false⟩
  | told {t p d n st b got} : Cp st → got.length ≤ n → al p (d ++ got) → fi p (d ++ got) → OrS al fi (hdE t false none none st b (some (.stream got.length)) got false) ⟨p, d, some n, false⟩
  | seen {t p d} : OrS al fi (hdE t false none none .DONE none none [] false) ⟨p, d, none, true⟩

/-- 끝 하나를 바꾼 그림 -/
def one (V : HV) (u : Nat) (x : End) : HV := { V with ob := upd V.ob u (some (.send x)) }

section
variable {V : HV} {u : Nat} {x y : End}
theorem one_u : (one V u x).ob u = some (.send x) := by simp [one, upd]
theorem one_ne {j : Nat} (h : j ≠ u) : (one V u x).ob j = V.ob j := by simp [one, upd, h]
theorem one_set : ({ one V u x with ob := upd (one V u x).ob u (some (.send y)) } : HV) = one V u y := by
  refine hv_ext (fun _ => rfl) rfl (fun j => ?_) (fun _ => rfl) rfl rfl
  simp only [one, upd]; split <;> rfl
theorem one_self (h : V.ob u = some (.send x)) : one V u x = V := by
  refine hv_ext (fun _ => rfl) rfl (fun j => ?_) (fun _ => rfl) rfl rfl
  simp only [one, upd]; split
  · subst_vars; exact h.symm
  · rfl
end

section
variable {K : Contracts} {cn : Canon} {T : Prop} {tk : Nat → Prop} {β : Type} {Q : β → HV → store → Prop} {V : HV} {u : Nat} {x : End} {s : store}
theorem o_end' {k : End → Prog β} (h1 : UWP K cn T tk Q (k x) (one V u x) s) : UWP K cn T tk Q ((getEnd u).bind k) (one V u x) s := u_end one_u h1
theorem o_mod' {f : End → End} {k : Unit → Prog β} (h1 : UWP K cn T tk Q (k ()) (one V u (f x)) s) : UWP K cn T tk Q ((modEnd u f).bind k) (one V u x) s :=
  u_modEnd one_u (by rw [one_set]; exact h1)
end

section
variable {E : Env0} {K : Contracts} {G : Type} [Sy G] {P : Type} {al fi : P → List Val → Prop} {sts : Hs P → E.C.W} {φ : CW E.C G → store → Prop} {W : CW E.C G} {s : store} {u : Nat} {x : End} {l : Hst P} {f : Hs P}

/-- 닫힌 스트림의 끝에서 바깥이 한 걸음 가도 되는 세상 -/
def OrNext (al fi : P → List Val → Prop) (sts : Hs P → E.C.W) (φ : CW E.C G → store → Prop) (W : CW E.C G) (s : store) (u : Nat) (f : Hs P) : Prop :=
  ∀ x' l', (x'.outside = false ∨ ∃ l'', l' = some l'' ∧ OrS al fi x' l'') → φ { W with w := sts (upd f u l'), V := one W.V u x' } s

theorem upd_self {α : Type} {f : Nat → α} {u : Nat} {a : α} (h : f u = a) : upd f u a = f := by
  funext j; simp only [upd]; split
  · subst_vars; rfl
  · rfl

theorem or_copy (hS : Snk E.C al fi sts) (h1 : W.V.ob u = some (.send x)) (ho : OrS al fi x l) (hf : f u = some l) (hn : ∀ f, W.nt < TMAX ∨ E.C.ok (sts f) .trap) (hφ : OrNext al fi sts φ W s u f) (hs : x.state = .IDLE) {b : Buffer} {ev : CEvent}
    (hc : OutCopy W.V u x b ev) : OutRun E K φ (E.C.next (sts f) ev) (endCopy u b) W s := by
  cases ho with
  | seen => cases hs
  | told h => cases hs; rcases h with h | h <;> cases h
  | @shut t p d ha hfi =>
    rcases hc with ⟨h, -⟩ | ⟨-, k, -, rfl, rfl⟩
    · cases h
    unfold OutRun
    rw [hS.read f u p d k hf]
    refine ⟨hn _, ?_⟩
    rw [← one_self h1]
    unfold endCopy
    refine o_end' (o_mod' (.ret ?_))
    refine hφ _ _ (.inr ⟨_, rfl, ?_⟩)
    exact OrS.told (t := t) (n := k) (st := .COPYING) (b := none) (got := []) (.inl rfl) (Nat.zero_le _) (by rw [List.append_nil]; exact ha) (by rw [List.append_nil]; exact hfi)

theorem or_cancel (hS : Snk E.C al fi sts) (h1 : W.V.ob u = some (.send x)) (ho : OrS al fi x l) (hf : f u = some l) (hn : ∀ f, W.nt < TMAX ∨ E.C.ok (sts f) .trap) (hφ : OrNext al fi sts φ W s u f) (hs : x.state = .COPYING) :
    OutRun E K φ (E.C.next (sts f) (.cancelCopy u)) (endCancel u) W s := by
  cases ho with
  | shut => cases hs
  | seen => cases hs
  | @told t p d n st b got a1 a2 a3 a4 =>
    unfold OutRun
    rw [hS.cancel f u p d n hf]
    refine ⟨hn _, ?_⟩
    rw [← one_self h1]
    unfold endCancel
    refine o_mod' (u_state fun hs0 hr0 => ?_)
    rw [hs_pend hr0 one_u]
    refine .ret ?_
    have := hφ (hdE t false none none .CANCELLING_COPY b (some (.stream got.length)) got false) (some ⟨p, d, some n, false⟩) (.inr ⟨_, rfl, .told (.inr rfl) a2 a3 a4⟩)
    rw [upd_self hf] at this; exact this

theorem or_drop (hS : Snk E.C al fi sts) (h1 : W.V.ob u = some (.send x)) (ho : OrS al fi x l) (hf : f u = some l) (hn : ∀ f, W.nt < TMAX ∨ E.C.ok (sts f) .trap) (hφ : OrNext al fi sts φ W s u f) (h3 : x.state ≠ .COPYING) (h4 : x.state ≠ .CANCELLING_COPY) :
    OutRun E K φ (E.C.next (sts f) (.dropEnd u)) (do endDrop u; modEnd u fun x => { x with dropped := true }) W s := by
  have go : ∀ (t : ValType) (st : EndState) (pd : Option Pending) (p : P) (d : List Val) (b : Bool), x = hdE t false none none st none pd [] false → l = ⟨p, d, none, b⟩ →
      OutRun E K φ (E.C.next (sts f) (.dropEnd u)) (do endDrop u; modEnd u fun x => { x with dropped := true }) W s := by
    rintro t st pd p d b rfl rfl
    unfold OutRun
    rw [hS.drop f u p d b hf]
    refine ⟨hn _, ?_⟩
    rw [← one_self h1]
    show UWP K _ _ _ _ (Prog.bind (endDrop u) _) _ s
    unfold endDrop
    show UWP K _ _ _ _ (Prog.bind (Prog.bind (getEnd u) _) _) _ s
    rw [prog_assoc]
    refine o_end' ?_
    show UWP K _ _ _ _ ((waitableJoin u none).bind _) _ s
    exact u_unjoin one_u rfl (u_tail (o_mod' (.ret (hφ _ _ (.inl rfl)))))
  cases ho with
  | shut => exact go _ _ _ _ _ _ rfl rfl
  | seen => exact go _ _ _ _ _ _ rfl rfl
  | told h => exact h.elim (fun h => (h3 h).elim) fun h => (h4 h).elim

theorem or_take (hS : Snk E.C al fi sts) (h1 : W.V.ob u = some (.send x)) (ho : OrS al fi x l) (hf : f u = some l) (hw : W.w = sts f) (hφ : OrNext al fi sts φ W s u f) (hp : x.w.pending.isSome = true) :
    UWP K defaultCanon (E.C.ok W.w .trap) (fun _ => False) (fun r V' s' => let ev := .copied u r.1 r.2.1 r.2.2; E.C.ok W.w ev ∧ φ { W with w := E.C.next W.w ev, V := V' } s') (outTake u) W.V s := by
  have go : ∀ (t : ValType) (st : EndState) (b : Option Buffer) (p : P) (d got : List Val) (n : Option Nat), x = hdE t false none none st b (some (.stream got.length)) got false → l = ⟨p, d, n, false⟩ → got.length ≤ n.getD 0 → al p (d ++ got) → fi p (d ++ got) →
      UWP K defaultCanon (E.C.ok W.w .trap) (fun _ => False) (fun r V' s' => let ev := .copied u r.1 r.2.1 r.2.2; E.C.ok W.w ev ∧ φ { W with w := E.C.next W.w ev, V := V' } s') (outTake u) W.V s := by
    rintro t st b p d got n rfl rfl a1 a2 a3
    rw [← one_self h1]
    unfold outTake
    refine o_end' (o_mod' ?_)
    refine u_takeEnd one_u (by unfold End.taken; rfl) ?_
    rw [one_set]
    refine .ret ?_
    have hm : (1 ||| got.length <<< 4) % 16 = 1 := pay_m (by decide)
    obtain ⟨b1, b2⟩ := hS.copied f u p d n EventCode.STREAM_READ (1 ||| got.length <<< 4) got hf (pay_n (by decide)) a1 a2 fun _ => a3
    dsimp only
    rw [hw]
    refine ⟨b1, ?_⟩
    show φ { W with w := E.C.next (sts f) (.copied u EventCode.STREAM_READ (1 ||| got.length <<< 4) got), V := _ } s
    rw [b2, hm]
    exact hφ (hdE t false none none .DONE none none [] false) _ (.inr ⟨_, rfl, .seen⟩)
  cases ho with
  | shut a b => exact go _ _ _ _ _ [] none rfl rfl (Nat.le_refl _) (by rw [List.append_nil]; exact a) (by rw [List.append_nil]; exact b)
  | told a b c d => exact go _ _ _ _ _ _ (some _) rfl rfl b c d
  | seen => cases hp

end
end Jeongbon.Assemble.React
