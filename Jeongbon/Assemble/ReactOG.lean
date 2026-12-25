import Jeongbon.Assemble.ReactO

/-!
# 성분이 스트림을 만들고 건네고 쓴다 (무신뢰, design.md 8.12.1의 2)

- `OutW`: 성분이 쓰는 스트림 하나와, 이미 닫은 스트림이 몇이든 있는 세상. `RestW`: 이미 닫은 스트림만 있는 세상.
- `out_moves`, `rest_moves'`: 바깥 차례 동안 지켜진다.
- `out_new`: `stream.new`. `out_ret`: 읽는 끝을 `task.return`으로 건넨다. `out_write`: `stream.write`. `out_cancel`: `stream.cancel-write`. `out_drop`: `stream.drop-writable`.
-/

set_option linter.unusedSectionVars false

namespace Jeongbon.Assemble.React
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Logic.Conc Jeongbon.Wasm.ScDrf Jeongbon.Rules Jeongbon.Abi Jeongbon.Decode Jeongbon.Assemble Jeongbon.Valid Jeongbon.Lib

/-- 쓰기 하나가 끝난 뒤의 쓰는 끝: 바깥이 버렸으면 성분도 안다 -/
def Rd.nx (R : Rd) (gone : Bool) : Rd := { R with fin := gone, cc := false }
/-- 쓰기의 답에 붙는 까닭: 0은 마침, 1은 버려짐, 2는 취소 -/
def Rd.cd (R : Rd) (gone : Bool) : Nat := if gone then 1 else if R.cc then 2 else 0

section
variable {P : Type} {K : Contracts} {cn : Canon} {T : Prop} {tk : Nat → Prop} {V : HV} {s : store} {t : ValType} {g h : Nat} {R : Rd} {p : P} {al fi : P → List Val → Prop}
variable {mi : Option Nat} {sent : List Val} {gw hr : End} {arr : List Val} {Mm : store → Prop} {l : Option (Hst P)} {gone : Bool} {f : Buf} {xs : List Val}

/-- 성분이 쓰기를 시작한다 -/
theorem copy_g (hne : g ≠ h) (hS : Lds K t f xs Mm) (hp : Till al p sent (some (f, xs))) (hcc : R.cc = false) (hfin : R.fin = false) (hM : Mm s) (hg : GwS t R h sent none gw gone arr) (hh : HrS t g p mi hr l gone arr) :
    UWP K cn T tk (fun _ V' s' => s' = s ∧ OutV t R p al V g h mi (some (f, xs)) sent l V') (endCopy g (f.at t 0)) (two V g h gw hr) s := by
  have hst : R.st = .COPYING := by unfold Rd.st; rw [hcc]; rfl
  obtain ⟨hn, -⟩ := id hS
  cases hg with
  | done h => rw [hfin] at h; cases h
  | shut =>
    unfold endCopy
    refine t_endO hne (t_modO hne (.ret ⟨rfl, _, hr, true, arr, ?_, hh, fun h => (by cases h), rfl⟩))
    have := GwS.told (t := t) (R := R) (h := h) (sent := sent) (f := f) (xs := xs) (k := 0) (b := none) (gone := true) (arr := arr) hfin (Nat.zero_le _) (.inl rfl) fun h => (by cases h)
    rw [hst] at this; exact this
  | idle =>
    have al0 : al p sent := by have := hp f xs rfl 0 (Nat.zero_le _); rwa [List.take_zero, List.append_nil] at this
    have nob : hr.buffer = none → UWP K cn T tk (fun _ V' s' => s' = s ∧ OutV t R p al V g h mi (some (f, xs)) sent l V') (endCopy g (f.at t 0)) (two V g h (gwE t R (some h) .IDLE none none) hr) s := by
      intro hb
      unfold endCopy
      refine t_endO hne (t_modO hne (t_endE ?_))
      rw [hb]
      refine u_tail (t_modO hne (.ret ⟨rfl, _, hr, false, sent, ?_, hh, fun _ => al0, rfl⟩))
      have := GwS.wait (t := t) (R := R) (h := h) (sent := sent) (f := f) (xs := xs) hfin
      rw [hst] at this; exact this
    have go : ∀ (d got : List Val) (n : Nat) (st : EndState) (pd : Option Pending), mi = none → l = some ⟨p, d, some n, false⟩ → hr = hdE t false none (some g) st (some (.host got got.length n)) pd got false → Cp st → sent = d ++ got → got.length ≤ n → (got = [] ∨ got.length < n) →
        UWP K cn T tk (fun _ V' s' => s' = s ∧ OutV t R p al V g h mi (some (f, xs)) sent l V') (endCopy g (f.at t 0)) (two V g h (gwE t R (some h) .IDLE none none) hr) s := by
      intro d got n st pd hm0 hl hhr hs hd h1 h2
      subst hm0 hl hhr
      unfold endCopy
      refine t_endO hne (t_modO hne (t_endE ?_))
      show UWP K cn T tk _ (Prog.bind (trapIf _) _) _ s
      refine u_trapIf (by simp [hdE]) ?_
      show UWP K cn T tk _ (if (decide (f.n - 0 > 0) && decide (n - got.length > 0)) = true then _ else _) _ s
      split
      · rename_i h3
        have h3 : f.n > 0 ∧ n - got.length > 0 := by simpa using h3
        show UWP K cn T tk _ (Prog.bind (bufferRead (f.at t 0) (min (f.n - 0) (n - got.length))) _) _ s
        generalize hq : min (f.n - 0) (n - got.length) = m
        have hm : (xs.take m).length = m := by rw [List.length_take]; omega
        refine UWP.bind (UWP.mono ?_ (t_rd hS hM (j := 0) (m := m) (by omega)))
        rintro _ _ s1 ⟨rfl, rfl, h9⟩
        subst h9
        rw [List.drop_zero, Nat.zero_add]
        have gs : GwS t R h sent (some (f, xs)) (gwE t R (some h) .COPYING none (some (.stream m))) false (sent ++ xs.take m) := by
          have := GwS.told (t := t) (R := R) (h := h) (sent := sent) (f := f) (xs := xs) (k := m) (b := none) (gone := false) (arr := sent ++ xs.take m) hfin (by omega) (.inl rfl) fun _ => rfl
          rw [hst] at this; exact this
        have hl2 : (got ++ xs.take m).length = got.length + m := by rw [List.length_append, hm]
        have hs2 : ∀ b, (b = none ∨ (b = some (.host (got ++ xs.take m) (got.length + m) n) ∧ (got ++ xs.take m = [] ∨ got.length + m < n))) →
            HrS t g p none (hdE t false none (some g) st b (some (.stream (got.length + m))) (got ++ xs.take m) false) (some ⟨p, d, some n, false⟩) false (sent ++ xs.take m) := by
          intro b hb
          have := HrS.told (P := P) (t := t) (g := g) (p := p) (d := d) (n := n) (st := st) (b := b) (got := got ++ xs.take m) hs (by omega) (by rw [hl2]; exact hb)
          rw [hl2, ← List.append_assoc, ← hd] at this; exact this
        have ha2 : al p (sent ++ xs.take m) := hp f xs rfl _ (by omega)
        refine t_modE (t_modE (t_notO hne (t_notE ?_)))
        show UWP K cn T tk _ (if n - (got.length + (xs.take m).length) = 0 then _ else _) _ s1
        rw [hm]
        split
        · refine u_tail (t_modE (.ret ⟨rfl, _, _, false, _, gs, hs2 none (.inl rfl), fun _ => ha2, ?_⟩))
          simp only [Buffer.progress, hm]; rfl
        · refine .ret ⟨rfl, _, _, false, _, gs, hs2 _ (.inr ⟨rfl, .inr (by omega)⟩), fun _ => ha2, ?_⟩
          simp only [Buffer.progress, hm]; rfl
      · rename_i h3
        show UWP K cn T tk _ (if (decide (f.n - 0 > 0) || (false && _)) = true then _ else _) _ s
        split
        · rename_i h4
          have h4 : 0 < f.n := by simpa using h4
          have h3 : ¬ (f.n > 0 ∧ n - got.length > 0) := by simpa using h3
          obtain rfl : got = [] := by
            rcases h2 with h | h
            · exact h
            · exact (h3 ⟨h4, by omega⟩).elim
          refine t_notE (t_modE (u_tail (t_modO hne (.ret ⟨rfl, _, _, false, sent, ?_, ?_, fun _ => al0, rfl⟩))))
          · have := GwS.wait (t := t) (R := R) (h := h) (sent := sent) (f := f) (xs := xs) hfin
            rw [hst] at this; exact this
          · rw [hd]
            exact HrS.told (got := []) (b := none) hs (Nat.zero_le _) (.inl rfl)
        · rename_i h4
          have h4 : xs.length = 0 := by simp at h4; omega
          refine u_tail (t_notO hne (.ret ⟨rfl, _, _, false, sent, ?_, hh, fun _ => al0, rfl⟩))
          have := GwS.told (t := t) (R := R) (h := h) (sent := sent) (f := f) (xs := xs) (k := 0) (b := none) (gone := false) (arr := sent) hfin (Nat.zero_le _) (.inl rfl) fun _ => by rw [List.take_zero, List.append_nil]
          rw [hst] at this; exact this
    generalize hgn : false = gn at hh
    cases hh with
    | mine => exact nob rfl
    | idle => exact nob rfl
    | gone => cases hgn
    | wait a => exact go _ [] _ _ _ rfl rfl rfl a (by simp) (Nat.zero_le _) (.inl rfl)
    | told a b c =>
      rcases c with rfl | ⟨rfl, c⟩
      · exact nob rfl
      · exact go _ _ _ _ _ rfl rfl rfl a rfl b c

/-- 성분이 쓰기를 취소한다 -/
theorem cancel_g (hne : g ≠ h) (hg : GwS t R h sent (some (f, xs)) gw gone arr) (hh : HrS t g p mi hr l gone arr) (ha : gone = false → al p arr) :
    UWP K cn T tk (fun _ V' s' => s' = s ∧ OutV t { R with cc := true } p al V g h mi (some (f, xs)) sent l V') (endCancel g) (two V g h gw hr) s := by
  cases hg with
  | @told _ _ k b _ _ a1 a2 a3 a4 =>
    unfold endCancel
    refine t_modO hne (u_state fun hs0 hr0 => ?_)
    rw [hs_pend hr0 (two_o hne)]
    exact .ret ⟨rfl, _, hr, gone, arr, .told (R := { R with cc := true }) a1 a2 a3 a4, hh, ha, rfl⟩
  | wait a1 =>
    unfold endCancel
    refine t_modO hne (u_state fun hs0 hr0 => ?_)
    rw [hs_pend hr0 (two_o hne)]
    refine t_endO hne ?_
    show UWP K cn T tk _ (Prog.bind (getEnd h) _) _ s
    refine t_endE ?_
    have fin : ∀ b : Bool, UWP K cn T tk (fun _ V' s' => s' = s ∧ OutV t { R with cc := true } p al V g h mi (some (f, xs)) sent l V') (if b = true then notify g 0 else pure ()) (two V g h (gwE t R (some h) .CANCELLING_COPY (some (f.at t 0)) none) hr) s := by
      intro b
      split
      · exact u_tail (t_notO hne (.ret ⟨rfl, _, hr, false, sent, .told (R := { R with cc := true }) (gone := false) (k := 0) a1 (Nat.zero_le _) (.inr ⟨rfl, .inl rfl⟩) fun _ => by rw [List.take_zero, List.append_nil], hh, ha, rfl⟩))
      · exact .ret ⟨rfl, _, hr, false, sent, .wait (R := { R with cc := true }) a1, hh, ha, rfl⟩
    show UWP K cn T tk _ (if (hr.owned || hs0.deterministic) = true then _ else _) _ s
    split
    · exact fin true
    · exact .pick fun n _ => fin (decide (n = 1))

/-- 쓰는 끝의 사건을 성분이 받는다 -/
theorem take_g (hne : g ≠ h) {T : Prop} {tk : Nat → Prop} (hg : GwS t R h sent (some (f, xs)) gw gone arr) (hp : gw.w.pending.isSome = true) (hh : HrS t g p mi hr l gone arr) (ha : gone = false → al p arr) {Q : Nat × Nat × Nat → HV → Prop}
    (hk : ∀ k V', k ≤ xs.length → OutV t (R.nx gone) p al V g h mi none (sent ++ xs.take k) l V' → Q (EventCode.STREAM_WRITE, R.ix.getD 0, R.cd gone ||| k <<< 4) V') :
    TakeEv (two V g h gw hr) T tk g Q := by
  cases hg with
  | wait => cases hp
  | @told _ _ k b _ _ a1 a2 a3 a4 =>
    cases gone with
    | true =>
      have := hk k _ a2 ⟨_, hr, true, arr, .done (R := R.nx true) rfl, hh, ha, rfl⟩
      refine take_end (two_o hne) rfl (by unfold End.taken; rfl) ?_
      rw [two_so hne]; exact this
    | false =>
      have := hk k _ a2 ⟨_, hr, false, arr, by rw [a4 rfl]; exact .idle (R := R.nx false) rfl, hh, ha, rfl⟩
      unfold Rd.cd at this
      rw [if_neg (by decide)] at this
      unfold Rd.st
      cases hcc : R.cc with
      | true =>
        rw [hcc, if_pos rfl] at this
        refine take_end (two_o hne) rfl (by unfold End.taken; rfl) ?_
        rw [two_so hne]; exact this
      | false =>
        rw [hcc, if_neg (by decide)] at this
        refine take_end (two_o hne) rfl (by unfold End.taken; rfl) ?_
        rw [two_so hne]; exact this

/-- 성분이 쓰는 끝을 버린다. 읽는 끝은 닫힌 스트림의 끝(`OrS`)이 되거나, 바깥이 이미 버렸다. -/
theorem drop_g (hne : g ≠ h) (hg : GwS t R h sent none gw gone arr) (hh : HrS t g p none hr l gone arr) (ha : gone = false → al p arr) (hf : gone = false → fi p sent) (hw : R.ws = none) :
    UWP K cn T tk (fun _ V' s' => s' = s ∧ ∃ gw' hr', V' = two V g h gw' hr' ∧ gw'.outside = false ∧ ((l = none ∧ hr'.outside = false) ∨ ∃ l', l = some l' ∧ OrS al fi hr' l')) (endDrop g) (two V g h gw hr) s := by
  have old : ∀ st pd, UWP K cn T tk (fun _ V' s' => s' = s ∧ ∃ gw' hr', V' = two V g h gw' hr' ∧ gw'.outside = false ∧ ((l = none ∧ hr'.outside = false) ∨ ∃ l', l = some l' ∧ OrS al fi hr' l'))
      (endDrop g) (two V g h (gwE t R none st none pd) hr) s ∨ gone = false := by
    intro st pd
    cases hh with
    | gone =>
      refine .inl ?_
      unfold endDrop
      exact t_endO hne (u_tail (u_unjoin (two_o hne) hw (.ret ⟨rfl, _, _, rfl, rfl, .inl ⟨rfl, rfl⟩⟩)))
    | _ => exact .inr rfl
  cases hg with
  | shut => exact (old _ _).elim id fun h => (by cases h)
  | done => exact (old _ _).elim id fun h => (by cases h)
  | idle =>
    have fin : ∀ hr', (∃ l', l = some l' ∧ OrS al fi hr' l') → UWP K cn T tk (fun _ V' s' => s' = s ∧ ∃ gw' hr', V' = two V g h gw' hr' ∧ gw'.outside = false ∧ ((l = none ∧ hr'.outside = false) ∨ ∃ l', l = some l' ∧ OrS al fi hr' l'))
        ((modEnd g fun x => { x with other := none }).bind fun _ => waitableJoin g none) (two V g h (gwE t R (some h) .IDLE none none) hr') s := fun hr' h1 =>
      t_modO hne (u_tail (u_unjoin (two_o hne) hw (.ret ⟨rfl, _, _, rfl, rfl, .inr h1⟩)))
    unfold endDrop
    refine t_endO hne (t_modE (t_endE (u_state fun hs0 hr0 => ?_)))
    rw [hs_pend hr0 two_e]
    generalize hgn : false = gn at hh
    cases hh with
    | gone => cases hgn
    | idle => exact t_notE (fin _ ⟨_, rfl, .shut (ha hgn.symm) (hf hgn.symm)⟩)
    | @wait _ n st a =>
      show UWP K cn T tk _ (if (decide (st ≠ EndState.DONE) && !false) = true then _ else _) _ s
      rw [if_pos (by rcases a with rfl | rfl <;> rfl)]
      refine t_notE (fin _ ⟨_, rfl, ?_⟩)
      exact OrS.told (got := []) a (Nat.zero_le _) (by rw [List.append_nil]; exact ha hgn.symm) (by rw [List.append_nil]; exact hf hgn.symm)
    | told a b c =>
      show UWP K cn T tk _ (if (_ && false) = true then _ else _) _ s
      rw [Bool.and_false, if_neg (by decide)]
      exact fin _ ⟨_, rfl, .told a b (ha hgn.symm) (hf hgn.symm)⟩
end

/-! ## 세상 -/

/-- 바깥 차례에 그림이 바뀔 수 있는 만큼: 바깥이 쥔 끝만 -/
def Fr (a b : Nat → Option Obj) : Prop := ∀ u, b u = a u ∨ ∃ x y, a u = some (.send x) ∧ x.outside = true ∧ b u = some (.send y)

theorem Fr.refl {a : Nat → Option Obj} : Fr a a := fun _ => .inl rfl

/-- `ex` 말고 바깥이 쥔 끝은 모두 닫힌 스트림의 것이다 -/
def Orphs {P : Type} (al fi : P → List Val → Prop) (f : Hs P) (ob : Nat → Option Obj) (ex : Nat → Prop) : Prop := ∀ u x, ¬ ex u → ob u = some (.send x) → x.outside = true → ∃ l, f u = some l ∧ OrS al fi x l

/-- 성분이 쓰는 스트림 (`g`, `h`) 하나와 닫힌 스트림들 -/
def OutW {C : RSpec} {G : Type} [Sy G] {P : Type} (sts : Hs P → C.W) (al fi : P → List Val → Prop) (t : ValType) (R : Rd) (p : P) (Wb : CW C G) (g h : Nat) (mi : Option Nat) (cur : Option (Buf × List Val)) (sent : List Val) (Mm : store → Prop)
    (W : CW C G) (s : store) : Prop :=
  ∃ f ob V', Fr Wb.V.ob ob ∧ Orphs al fi f ob (fun u => u = g ∨ u = h) ∧ OutV t R p al { Wb.V with ob := ob } g h mi cur sent (f h) V' ∧ Mm s ∧ W = { Wb with w := sts f, V := V' }

/-- 닫힌 스트림들만 있는 세상 -/
def RestW {C : RSpec} {G : Type} [Sy G] {P : Type} (sts : Hs P → C.W) (al fi : P → List Val → Prop) (Wb : CW C G) (Mm : store → Prop) (W : CW C G) (s : store) : Prop :=
  ∃ f ob, Fr Wb.V.ob ob ∧ Orphs al fi f ob (fun _ => False) ∧ Mm s ∧ W = { Wb with w := sts f, V := { Wb.V with ob := ob } }

section
variable {E : Env0} {K : Contracts} {G : Type} [Sy G] {P : Type} {al fi : P → List Val → Prop} {sts : Hs P → E.C.W} {φ : CW E.C G → store → Prop} {W Wb : CW E.C G} {s : store} {f : Hs P} {Mm : store → Prop}
variable {t : ValType} {R : Rd} {p : P} {g h : Nat} {mi : Option Nat} {cur : Option (Buf × List Val)} {sent : List Val}

theorem Fr.set {a b : Nat → Option Obj} (hF : Fr a b) {u : Nat} {x y : End} (h : b u = some (.send x)) (ho : x.outside = true) : Fr a (upd b u (some (.send y))) := by
  intro j
  by_cases hj : j = u
  · subst hj
    refine .inr ?_
    rcases hF j with h1 | ⟨x0, _, h1, h2, -⟩
    · exact ⟨x, y, h1.symm.trans h, ho, by simp [upd]⟩
    · exact ⟨x0, y, h1, h2, by simp [upd]⟩
  · rcases hF j with h1 | ⟨x0, y0, h1, h2, h3⟩
    · exact .inl (by simp [upd, hj, h1])
    · exact .inr ⟨x0, y0, h1, h2, by simp [upd, hj, h3]⟩

theorem Fr.sub {a b : Nat → Option Obj} (hF : Fr a b) {u : Nat} {x : SubtaskObj} (h : b u = some (.subtask x)) : a u = some (.subtask x) := by
  rcases hF u with h1 | ⟨_, _, -, -, h1⟩
  · rw [← h1, h]
  · rw [h] at h1; cases h1

theorem Orphs.set {ob : Nat → Option Obj} {ex : Nat → Prop} (hO : Orphs al fi f ob ex) {u : Nat} {x' : End} {l' : Option (Hst P)} (h : x'.outside = false ∨ ∃ l'', l' = some l'' ∧ OrS al fi x' l'') : Orphs al fi (upd f u l') (upd ob u (some (.send x'))) ex := by
  intro j x h1 h2 h3
  by_cases hj : j = u
  · subst hj
    simp only [upd, if_pos] at h2 ⊢
    cases h2
    rcases h with h | ⟨l'', h4, h5⟩
    · rw [h] at h3; cases h3
    · exact ⟨l'', h4, h5⟩
  · simp only [upd, if_neg hj] at h2 ⊢
    exact hO j x h1 h2 h3

/-- 끝 `u`로 바깥이 하는 모든 일이 `φ`를 지킨다 -/
structure Lv (E : Env0) (K : Contracts) {G : Type} [Sy G] (φ : CW E.C G → store → Prop) (W : CW E.C G) (s : store) (u : Nat) (x : End) : Prop where
  copy : ∀ b ev, x.state = .IDLE → OutCopy W.V u x b ev → OutRun E K φ (E.C.next W.w ev) (endCopy u b) W s
  cancel : x.state = .COPYING → OutRun E K φ (E.C.next W.w (.cancelCopy u)) (endCancel u) W s
  drop : x.state ≠ .COPYING → x.state ≠ .CANCELLING_COPY → OutRun E K φ (E.C.next W.w (.dropEnd u)) (do endDrop u; modEnd u fun x => { x with dropped := true }) W s
  take : x.w.pending.isSome = true → UWP K defaultCanon (E.C.ok W.w .trap) (fun _ => False) (fun r V' s' => let ev := .copied u r.1 r.2.1 r.2.2; E.C.ok W.w ev ∧ φ { W with w := E.C.next W.w ev, V := V' } s') (outTake u) W.V s

theorem lv_or {u : Nat} {x : End} {l : Hst P} (hS : Snk E.C al fi sts) (h1 : W.V.ob u = some (.send x)) (ho : OrS al fi x l) (hf : f u = some l) (hw : W.w = sts f) (hn : ∀ f, W.nt < TMAX ∨ E.C.ok (sts f) .trap) (hφ : OrNext al fi sts φ W s u f) : Lv E K φ W s u x where
  copy b ev h2 h3 := by rw [hw]; exact or_copy hS h1 ho hf hn hφ h2 h3
  cancel h2 := by rw [hw]; exact or_cancel hS h1 ho hf hn hφ h2
  drop h2 h3 := by rw [hw]; exact or_drop hS h1 ho hf hn hφ h2 h3
  take h2 := or_take hS h1 ho hf hw hφ h2

/-- 바깥이 쥔 끝마다 `φ`가 지켜지면, 진행 중인 import가 없는 세상에서 바깥 차례 전체가 `φ`를 지킨다 -/
theorem moves_lv (hS : Snk E.C al fi sts) (h : ∀ W s, φ W s → (∃ f, W.w = sts f) ∧ (W.nt < TMAX ∨ E.C.ok W.w .trap) ∧ (∀ u x, W.V.ob u = some (.subtask x) → x.state.resolved = true) ∧
    ∀ u x, W.V.ob u = some (.send x) → x.outside = true → Lv E K φ W s u x) : Moves E K φ := by
  refine ⟨fun W s u x h1 h2 h3 => ?_, fun W s u x rs h1 h2 h3 => ?_, fun W s v u h1 h2 => ?_, fun W s u x h1 h2 h3 h4 => ?_, ?_⟩
  · have := (h W s h1).2.2.1 u x h2; rw [h3] at this; cases this
  · have := (h W s h1).2.2.1 u x h2; rw [h3] at this; cases this
  · obtain ⟨⟨f, hf⟩, -⟩ := h W s h1; rw [hf] at h2; exact (hS.noErr _ _ _ h2).elim
  · rw [(h W s h1).2.2.1 u x h2] at h4; cases h4
  · exact {
      new := fun W s a b c h1 h2 => by obtain ⟨⟨f, hf⟩, -⟩ := h W s h1; rw [hf] at h2; exact (hS.noNew _ _ _ _ _ h2).elim
      copy := fun W s e x b ev h1 h2 h3 _ h4 h5 _ => ((h W s h1).2.2.2 e x h2 h3).copy b ev h4 h5
      cancel := fun W s e x h1 h2 h3 _ h4 _ => ((h W s h1).2.2.2 e x h2 h3).cancel h4
      drop := fun W s e x h1 h2 h3 _ h4 h5 _ => ((h W s h1).2.2.2 e x h2 h3).drop h4 h5
      take := fun W s e x h1 h2 h3 _ h4 => ⟨(h W s h1).2.1, ((h W s h1).2.2.2 e x h2 h3).take h4⟩ }

/-- 닫힌 스트림들만 있는 세상에서 바깥 차례 -/
theorem rest_moves' (hS : Snk E.C al fi sts) (hn : ∀ f, Wb.nt < TMAX ∨ E.C.ok (sts f) .trap) (hq : ∀ u x, Wb.V.ob u = some (.subtask x) → x.state.resolved = true) : Moves E K (RestW sts al fi Wb Mm) := by
  refine moves_lv hS ?_
  rintro W s ⟨f, ob, h1, h2, h3, rfl⟩
  refine ⟨⟨f, rfl⟩, hn f, fun u x h => hq u x (h1.sub h), fun u x h4 h5 => ?_⟩
  obtain ⟨l, h6, h7⟩ := h2 u x id h4 h5
  exact lv_or hS h4 h7 h6 rfl hn fun x' l' h => ⟨_, _, h1.set h4 h5, h2.set h, h3, rfl⟩

theorem one_two {V : HV} {gw hr : End} {ob : Nat → Option Obj} {u : Nat} {x : End} (h1 : u ≠ g) (h2 : u ≠ h) : one (two { V with ob := ob } g h gw hr) u x = two { V with ob := upd ob u (some (.send x)) } g h gw hr := by
  refine hv_ext (fun _ => rfl) rfl (fun j => ?_) (fun _ => rfl) rfl rfl
  simp only [one, two, upd]
  by_cases h3 : j = u
  · subst h3; simp [h1, h2]
  · simp [h3]

/-- 쓰는 스트림이 있는 세상에서 바깥 차례 -/
theorem out_moves (hS : Snk E.C al fi sts) (hne : g ≠ h) (hL : ∀ b xs, cur = some (b, xs) → Lds K t b xs Mm) (hp : Till al p sent cur) (hn : ∀ f, Wb.nt < TMAX ∨ E.C.ok (sts f) .trap) (hq : ∀ u x, Wb.V.ob u = some (.subtask x) → x.state.resolved = true) :
    Moves E K (OutW sts al fi t R p Wb g h mi cur sent Mm) := by
  refine moves_lv hS ?_
  rintro W s ⟨f, ob, V', h1, h2, ⟨gw, hr, gone, arr, g1, g2, g3, rfl⟩, h3, rfl⟩
  refine ⟨⟨f, rfl⟩, hn f, fun u x hx => ?_, fun u x h4 h5 => ?_⟩
  · by_cases hu : u = g
    · subst hu; rw [show (two { Wb.V with ob := ob } u h gw hr).ob u = _ from two_o hne] at hx; cases hx
    by_cases hu' : u = h
    · subst hu'; rw [show (two { Wb.V with ob := ob } g u gw hr).ob u = _ from two_e] at hx; cases hx
    · exact hq u x (h1.sub ((two_ne (V := { Wb.V with ob := ob }) hu hu').symm.trans hx))
  by_cases hu : u = g
  · subst hu
    rw [show (two { Wb.V with ob := ob } u h gw hr).ob u = _ from two_o hne] at h4; cases h4
    cases g1 <;> cases h5
  by_cases hu' : u = h
  · subst hu'
    rw [show (two { Wb.V with ob := ob } g u gw hr).ob u = _ from two_e] at h4; cases h4
    -- 살아 있는 스트림의 읽는 끝
    have back : ∀ l' V' s', s' = s → OutV t R p al { Wb.V with ob := ob } g u none cur sent l' V' → mi = none → OutW sts al fi t R p Wb g u mi cur sent Mm { Wb with w := sts (upd f u l'), V := V' } s' := by
      rintro l' V' s' rfl hv hm
      subst hm
      refine ⟨upd f u l', ob, V', h1, fun j x h6 h7 h8 => ?_, by rw [show upd f u l' u = l' by simp [upd]]; exact hv, h3, rfl⟩
      rw [show upd f u l' j = f j by simp only [upd]; rw [if_neg fun hj => h6 (.inr hj)]]
      exact h2 j x h6 h7 h8
    generalize hfl : f u = l at g2
    have hm : mi = none := by cases g2 <;> first | rfl | cases h5
    subst hm
    refine ⟨fun b ev a1 a2 => ?_, fun a1 => ?_, fun a1 a2 => ?_, fun a1 => ?_⟩
    · cases g2 with
      | wait h => cases a1; rcases h with h | h <;> cases h
      | told h => cases a1; rcases h with h | h <;> cases h
      | gone => cases h5
      | idle =>
        rcases a2 with ⟨h, -⟩ | ⟨-, k, -, rfl, rfl⟩
        · cases h
        unfold OutRun
        dsimp only
        rw [hS.read f u p arr k hfl]
        exact ⟨hn _, (copy_h hne hL hp h3 g1 (g3 rfl)).mono fun _ V' s' h => back _ V' s' h.1 h.2 rfl⟩
    · obtain ⟨h6, d, n, rfl⟩ := cancel_h (K := K) (cn := defaultCanon) (T := E.C.ok (E.C.next (sts f) (.cancelCopy u)) .trap) (tk := fun _ => False) (V := { Wb.V with ob := ob }) (s := s) g1 g2 hne a1 g3
      unfold OutRun
      dsimp only
      rw [hS.cancel f u p d n hfl] at h6 ⊢
      refine ⟨hn _, h6.mono fun _ V' s' h => ?_⟩
      have := back _ V' s' h.1 h.2 rfl
      rw [upd_self hfl] at this; exact this
    · cases g2 with
      | wait h => exact h.elim (fun h => (a1 h).elim) fun h => (a2 h).elim
      | told h => exact h.elim (fun h => (a1 h).elim) fun h => (a2 h).elim
      | gone => cases h5
      | idle =>
        unfold OutRun
        dsimp only
        rw [hS.drop f u p arr false hfl]
        exact ⟨hn _, (drop_h hne g1).mono fun _ V' s' h => back _ V' s' h.1 h.2 rfl⟩
    · obtain ⟨d, n, rfl, h6⟩ := take_h (K := K) (cn := defaultCanon) (T := E.C.ok (sts f) .trap) (tk := fun _ => False) (V := { Wb.V with ob := ob }) (s := s) g1 g2 a1 g3
      refine h6.mono ?_
      rintro ⟨c, q, vs⟩ V' s' ⟨b1, b2, b3, b4, b5, b6⟩
      obtain ⟨c1, c2⟩ := hS.copied f u p d (some n) c q vs hfl b2 b4 b5 fun h => (b3 h).elim
      refine ⟨c1, ?_⟩
      show OutW sts al fi t R p Wb g u none cur sent Mm { Wb with w := E.C.next (sts f) (.copied u c q vs), V := V' } s'
      rw [c2, show decide (q % 16 = 1) = false by simpa using b3]
      exact back _ V' s' b1 b6 rfl
  · -- 닫힌 스트림의 끝
    have h4' : ob u = some (.send x) := (two_ne (V := { Wb.V with ob := ob }) hu hu').symm.trans h4
    obtain ⟨l, h6, h7⟩ := h2 u x (fun h => h.elim hu hu') h4' h5
    refine lv_or hS h4 h7 h6 rfl hn fun x' l' hx => ?_
    refine ⟨_, _, _, h1.set h4' h5, h2.set hx, ⟨gw, hr, gone, arr, g1, by rw [show upd f u l' h = f h by simp [upd, Ne.symm hu']]; exact g2, g3, rfl⟩, h3, ?_⟩
    dsimp only
    rw [one_two hu hu']
end

/-! ## 내장 함수 -/

section
variable {E : Env0} {K : Contracts} {G : Type} {I : CW E.C (WT G) → store → Prop} {P : Type} {al fi : P → List Val → Prop} {sts : Hs P → E.C.W} {Wb : CW E.C (WT G)} {Mm : store → Prop}
variable {t : ValType} {R : Rd} {p : P} {g h : Nat} {mi : Option Nat} {sent : List Val} {xs : List Val}
variable {r : CS} {W : CW E.C (WT G)} {s : store} {Q : AnsP E.C G} {cn : Canon}

/-- **`stream.new`**: 읽는 끝은 핸들 `i`, 쓰는 끝은 핸들 `j`로 온다 -/
theorem out_new (hW : RestW sts al fi Wb Mm W s) (hr : Room E W) (hn : CanTrap E W ∨ Wb.V.n + 1 < TMAX) (ha : al p [])
    (hk : ∀ g h i j W', g ≠ h → 0 < i → i < 2 ^ 28 → 0 < j → j < 2 ^ 28 → i ≠ j → Wb.V.hd i = none → Wb.V.hd j = none →
      OutW sts al fi t { ix := some j } p { Wb with V := { Wb.V with hd := upd (upd Wb.V.hd i (some h)) j (some g), n := Wb.V.n + 2 } } g h (some i) none [] Mm W' s → Q [(.i64, i ||| (j <<< 32))] r W' s) :
    EndsNewOk E K cn true (some t) r W s Q := by
  obtain ⟨f, ob, h1, h2, h3, rfl⟩ := hW
  refine ⟨hr, ?_⟩
  unfold endsNewP
  refine u_new ntt_send fun h a1 => u_new ntt_send fun g a2 => ?_
  have hne : g ≠ h := by rintro rfl; simp [upd] at a2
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
  refine t_modO hne (.ret ?_)
  refine hk g h i j _ hne b1 b2 c1 c2 hij b3 c3 ⟨f, ob, _, h1, fun u x h4 => h2 u x id, ⟨_, _, false, [], .idle rfl, .mine, fun _ => ha, rfl⟩, h3, rfl⟩

/-- **읽는 끝을 `task.return`으로 건넨다**. 돌려준 뒤 명세는 `sts'`로 적고, 새 스트림의 뜻은 `p`이다. -/
theorem out_ret {c : Canon} {i : Nat} {a : CoreValType} {sts' : Hs P → E.C.W} (hS : Snk E.C al fi sts') (hne : g ≠ h) (hrt : ValType.beqList [.stream (some t)] r.ex.ft.result = true) (hft : r.ex.ft.result = [.stream (some t)]) (hbq : ValType.beqOpt (some t) (some t) = true)
    (h1 : r.ex.canon.cx.async_ = true ∧ c.cx.stringEncoding = r.ex.canon.cx.stringEncoding ∧ c.cx.mem = r.ex.canon.cx.mem) (ha : a = .i32) (hi : i < 2 ^ 32)
    (hn : ∀ f, Wb.nt < TMAX ∨ E.C.ok (sts f) .trap) (hn' : ∀ f, Wb.nt < TMAX ∨ E.C.ok (sts' f) .trap) (hq : ∀ u x, Wb.V.ob u = some (.subtask x) → x.state.resolved = true) (hh : Wb.V.hd i = some h)
    (hW : OutW sts al fi t R p Wb g h (some i) none [] Mm W s) (hrf : r.ret = false) (hnb : Wb.V.nb r.task = 0) (hso : r.solo = true)
    (hok : ∀ f, E.C.ok (sts f) (.ret (r.task + 1) [.stream h]) ∧ E.C.next (sts f) (.ret (r.task + 1) [.stream h]) = sts' (upd f h (some ⟨p, [], none, false⟩)))
    (hk : ∀ W s, OutW sts' al fi t R p { Wb with V := { Wb.V with hd := upd Wb.V.hd i none, n := Wb.V.n - 1 } } g h none none [] Mm W s → Q [] { r with ret := true } W s) :
    TaskRetOk E K cn [.stream (some t)] c [(a, i)] r W s Q := by
  subst ha
  obtain ⟨f, ob, V', g1, g2, ⟨gw, hr, gone, arr, g3, g4, g5, rfl⟩, g6, rfl⟩ := hW
  cases g4 with
  | mine =>
  refine ⟨h1.1, hrt, h1.2.1, h1.2.2, hn f, ?_⟩
  rw [hft]
  unfold liftFlatValues
  dsimp only
  rw [if_neg (by simp [flattenTypes, flattenType, MAX_FLAT_PARAMS])]
  rw [List.mapM_cons, List.mapM_nil]
  unfold liftFlat
  show UWP K cn _ _ _ (Prog.bind (Prog.bind (Prog.bind (handleOp (.liftStream (some t) i)) _) _) _) _ s
  rw [prog_assoc, prog_assoc]
  refine UWP.op (fun o V2 => h = o ∧ V2 = two { Wb.V with ob := ob, hd := upd Wb.V.hd i none, n := Wb.V.n - 1 } g h gw (hdE t false none (some g) .IDLE none none [] false)) ?_ ?_
  · refine ⟨h, _, hh, two_e, by simp [EndOk, hdE, hbq], rfl, ?_⟩
    refine hv_ext (fun _ => rfl) rfl (fun j => ?_) (fun _ => rfl) rfl rfl
    simp only [two, upd]; split <;> rfl
  rintro _ _ ⟨rfl, rfl⟩
  refine .ret ?_
  refine ⟨by rw [CS.rt_solo hso]; exact hrf, hnb, (hok f).1, ?_⟩
  refine ⟨OutW sts' al fi t R p { Wb with V := { Wb.V with hd := upd Wb.V.hd i none, n := Wb.V.n - 1 } } g h none none [] Mm, ?_, ?_, fun W3 s3 h3 => ?_⟩
  · exact out_moves hS hne (by rintro _ _ ⟨⟩) (by rintro _ _ ⟨⟩) hn' hq
  · refine ⟨upd f h (some ⟨p, [], none, false⟩), ob, two { Wb.V with ob := ob, hd := upd Wb.V.hd i none, n := Wb.V.n - 1 } g h gw (hdE t false none (some g) .IDLE none none [] false), g1, fun u x h4 h5 h6 => ?_, ⟨gw, _, false, [], g3, ?_, g5, rfl⟩, g6, ?_⟩
    · rw [show upd f h (some ⟨p, [], none, false⟩) u = f u by simp only [upd]; rw [if_neg fun hj => h4 (.inr hj)]]
      exact g2 u x h4 h5 h6
    · rw [show upd f h (some ⟨p, [], none, false⟩) h = some ⟨p, [], none, false⟩ by simp [upd]]; exact HrS.idle (d := [])
    · dsimp only; rw [(hok f).2]
  · dsimp only; rw [CW.rtS_solo hso]; exact hk _ _ h3

/-- 쓰기를 마치고 이어 갈 것 -/
def ContO (Q : AnsP E.C G) (sts : Hs P → E.C.W) (al fi : P → List Val → Prop) (t : ValType) (R : Rd) (p : P) (Wb : CW E.C (WT G)) (g h : Nat) (mi : Option Nat) (sent xs : List Val) (Mm : store → Prop) (r : CS) : Prop :=
  ∀ gone k W s, k ≤ xs.length → OutW sts al fi t (R.nx gone) p Wb g h mi none (sent ++ xs.take k) Mm W s → Q [(.i32, R.cd gone ||| k <<< 4)] r W s

/-- 쓰기를 시작하거나 취소한 뒤 -/
theorem out_fin (hne : g ≠ h) (hsw : R.sw = false) {as : Bool} {f : Buf} (hW : OutW sts al fi t R p Wb g h mi (some (f, xs)) sent Mm W s) (hk : ContO Q sts al fi t R p Wb g h mi sent xs Mm r)
    (hw : if as = true then ∀ W s, OutW sts al fi t R p Wb g h mi (some (f, xs)) sent Mm W s → Q [(.i32, BLOCKED)] r W s
      else (r.ex.ft.async_ = true ∨ K.syn) ∧ ∃ gh, (∀ W s, OutW sts al fi t { R with sw := true } p { Wb with L := upd Wb.L r.a (some ⟨gh, r, .on (.waitable g)⟩) } g h mi (some (f, xs)) sent Mm W s → I W s) ∧
        ∀ W s, I W s → W.L r.a = some ⟨gh, r, .on (.waitable g)⟩ → ∃ (sts' : Hs P → E.C.W) (Wb' : _), OutW sts' al fi t { R with sw := true } p Wb' g h mi (some (f, xs)) sent Mm W s ∧ ContO Q sts' al fi t R p { Wb' with L := upd Wb'.L r.a none } g h mi sent xs Mm r) :
    EndFin E K I as g r W s Q := by
  have h0 := hW
  obtain ⟨F, ob, V', g1, g2, ⟨gw, hr, gone, arr, g3, g4, g5, rfl⟩, g6, rfl⟩ := hW
  refine ⟨gw, two_o hne, ?_⟩
  by_cases hp : gw.w.pending.isSome = true
  · rw [if_pos hp]
    exact take_g hne g3 hp g4 g5 fun k V' a1 a2 => hk gone k _ _ a1 ⟨F, ob, V', g1, g2, a2, g6, rfl⟩
  rw [if_neg hp]
  cases as with
  | true => exact hw _ _ h0
  | false =>
    obtain ⟨a1, gh, a2, a3⟩ := hw
    rw [if_neg (by decide)]
    refine ⟨a1, gh, a2 _ _ ⟨F, ob, _, g1, g2, ⟨{ gw with w := { gw.w with hasSyncWaiter := true } }, hr, gone, arr, ?_, g4, g5, ?_⟩, g6, rfl⟩, fun W' s' b1 b2 => ?_⟩
    · cases g3 with
      | wait a => exact .wait (R := { R with sw := true }) a
      | told => exact (hp rfl).elim
    · dsimp only [HV.setO]; rw [two_so hne]
    · obtain ⟨sts', Wb', ⟨F', ob', V', c1, c2, ⟨gw', hr', gone', arr', c3, c4, c5, rfl⟩, c6, rfl⟩, b4⟩ := a3 _ _ b1 b2
      refine ⟨gw', two_o hne, fun hp' => ?_⟩
      unfold EndTake
      dsimp only [HV.setO]
      rw [two_so hne]
      have c3' : GwS t R h sent (some (f, xs)) { gw' with w := { gw'.w with hasSyncWaiter := false } } gone' arr' := by
        have hR : ({ ({ R with sw := true } : Rd) with sw := false } : Rd) = R := by cases R; dsimp only at hsw; subst hsw; rfl
        cases c3 with
        | wait a => exact (by have := GwS.wait (t := t) (R := { ({ R with sw := true } : Rd) with sw := false }) (h := h) (sent := sent) (f := f) (xs := xs) a; rw [hR] at this; rw [← hR] ; exact .wait (R := { ({ R with sw := true } : Rd) with sw := false }) a)
        | told a b c d => rw [← hR]; exact .told (R := { ({ R with sw := true } : Rd) with sw := false }) a b c d
      exact take_g (V := { Wb'.V with ob := ob' }) hne c3' hp' c4 c5 fun k V' a1 a2 => b4 gone' k _ _ a1 ⟨F', ob', V', c1, c2, a2, c6, rfl⟩

/-- **`stream.write`** -/
theorem out_write (h0 : E.mi.MEMS[0]? = some 0) (hne : g ≠ h) (hS : Snk E.C al fi sts) (hbq : ValType.beqOpt (some t) (some t) = true) (hn : ∀ f, Wb.nt < TMAX ∨ E.C.ok (sts f) .trap) (hq : ∀ u x, Wb.V.ob u = some (.subtask x) → x.state.resolved = true)
    (hfin : R.fin = false) (hcc : R.cc = false) (hsw : R.sw = false) {c : Canon} (hws : R.ws = none ∨ c.cx.async_ = true) {i ptr n : Nat} {a b d : CoreValType} (hh : Wb.V.hd i = some g)
    (hz : c.cx.mem = 0) (h1 : n ≤ TABLE_MAX_LENGTH) (h2 : ptr = alignTo ptr (alignment { c.cx with direction := .lift } t)) (h3 : ptr + n * elemSize { c.cx with direction := .lift } t ≤ mlen s E.mi)
    {M0 : store → Prop} (hW : OutW sts al fi t R p Wb g h mi none sent M0 W s) (hM : Mm s) (hL : Lds K t ⟨c, { c.cx with direction := .lift }, ptr, n⟩ xs Mm) (hp : ∀ k ≤ xs.length, al p (sent ++ xs.take k))
    (hk : ContO Q sts al fi t R p Wb g h mi sent xs Mm r)
    (hw : let f : Buf := ⟨c, { c.cx with direction := .lift }, ptr, n⟩
      if c.cx.async_ = true then ∀ W s, OutW sts al fi t R p Wb g h mi (some (f, xs)) sent Mm W s → Q [(.i32, BLOCKED)] r W s
      else (r.ex.ft.async_ = true ∨ K.syn) ∧ ∃ gh, (∀ W s, OutW sts al fi t { R with sw := true } p { Wb with L := upd Wb.L r.a (some ⟨gh, r, .on (.waitable g)⟩) } g h mi (some (f, xs)) sent Mm W s → I W s) ∧
        ∀ W s, I W s → W.L r.a = some ⟨gh, r, .on (.waitable g)⟩ → ∃ (sts' : Hs P → E.C.W) (Wb' : _), OutW sts' al fi t { R with sw := true } p Wb' g h mi (some (f, xs)) sent Mm W s ∧ ContO Q sts' al fi t R p { Wb' with L := upd Wb'.L r.a none } g h mi sent xs Mm r) :
    CopyOk E K I cn true false (some t) c [(a, i), (b, ptr), (d, n)] r W s Q := by
  obtain ⟨F, ob, V', g1, g2, ⟨gw, hr, gone, arr, g3, g4, g5, rfl⟩, -, rfl⟩ := hW
  have hp' : Till al p sent (some ((⟨c, { c.cx with direction := .lift }, ptr, n⟩ : Buf), xs)) := by rintro _ _ ⟨⟩; exact hp
  have hidle : gw.t = some t ∧ gw.stream = true ∧ gw.readable = false ∧ gw.owned = true ∧ gw.state = .IDLE ∧ gw.w.wset = R.ws := by
    cases g3 with
    | done h => rw [hfin] at h; cases h
    | _ => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨i1, i2, i3, i4, i5, i6⟩ := hidle
  refine ⟨hn F, UWP.mono (Q := fun u V' s' => u = g ∧ s' = s ∧ OutV t R p al { Wb.V with ob := ob } g h mi (some (⟨c, { c.cx with direction := .lift }, ptr, n⟩, xs)) sent (F h) V') ?_ ?_⟩
  · rintro _ V' _ ⟨rfl, rfl, h⟩
    exact ⟨_, out_moves hS hne (by rintro _ _ ⟨⟩; exact hL) hp' hn hq, ⟨F, ob, V', g1, g2, h, hM, rfl⟩, fun W2 s2 h => out_fin hne hsw h hk hw⟩
  unfold copyP
  refine u_arg (t := a) (v := i) rfl (u_hget (V := two { Wb.V with ob := ob } g h gw hr) (o := g) hh (t_endO hne ?_))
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
  refine UWP.bind (UWP.mono ?_ (copy_g hne hL hp' hcc hfin hM g3 g4))
  exact fun _ V' s' h => .ret ⟨rfl, h⟩

/-- **동기로 부른 `stream.write`** -/
theorem out_write_wait (h0 : E.mi.MEMS[0]? = some 0) (hne : g ≠ h) (hS : Snk E.C al fi sts) (hbq : ValType.beqOpt (some t) (some t) = true) (hn : ∀ f, Wb.nt < TMAX ∨ E.C.ok (sts f) .trap) (hq : ∀ u x, Wb.V.ob u = some (.subtask x) → x.state.resolved = true)
    (hfin : R.fin = false) (hcc : R.cc = false) (hsw : R.sw = false) {c : Canon} (has : c.cx.async_ = false) (hws : R.ws = none) {i ptr n : Nat} {a b d : CoreValType} (hh : Wb.V.hd i = some g)
    (hz : c.cx.mem = 0) (h1 : n ≤ TABLE_MAX_LENGTH) (h2 : ptr = alignTo ptr (alignment { c.cx with direction := .lift } t)) (h3 : ptr + n * elemSize { c.cx with direction := .lift } t ≤ mlen s E.mi)
    {M0 : store → Prop} (hW : OutW sts al fi t R p Wb g h mi none sent M0 W s) (hM : Mm s) (hL : Lds K t ⟨c, { c.cx with direction := .lift }, ptr, n⟩ xs Mm) (hp : ∀ k ≤ xs.length, al p (sent ++ xs.take k))
    (hk : ContO Q sts al fi t R p Wb g h mi sent xs Mm r) (hea : r.ex.ft.async_ = true ∨ K.syn) (gh : G)
    (hin : ∀ W s, OutW sts al fi t { R with sw := true } p { Wb with L := upd Wb.L r.a (some ⟨gh, r, .on (.waitable g)⟩) } g h mi (some (⟨c, { c.cx with direction := .lift }, ptr, n⟩, xs)) sent Mm W s → I W s)
    (hout : ∀ W s, I W s → W.L r.a = some ⟨gh, r, .on (.waitable g)⟩ →
      ∃ (sts' : Hs P → E.C.W) (Wb' : _), OutW sts' al fi t { R with sw := true } p Wb' g h mi (some (⟨c, { c.cx with direction := .lift }, ptr, n⟩, xs)) sent Mm W s ∧ ContO Q sts' al fi t R p { Wb' with L := upd Wb'.L r.a none } g h mi sent xs Mm r) :
    CopyOk E K I cn true false (some t) c [(a, i), (b, ptr), (d, n)] r W s Q := by
  refine out_write h0 hne hS hbq hn hq hfin hcc hsw (.inl hws) hh hz h1 h2 h3 hW hM hL hp hk ?_
  dsimp only
  rw [if_neg (by rw [has]; decide)]
  exact ⟨hea, gh, hin, hout⟩

/-- **`stream.cancel-write`**: 막혔다고 답한 쓰기를 취소한다 -/
theorem out_cancel (hne : g ≠ h) (hS : Snk E.C al fi sts) (hbq : ValType.beqOpt (some t) (some t) = true) (hn : ∀ f, Wb.nt < TMAX ∨ E.C.ok (sts f) .trap) (hq : ∀ u x, Wb.V.ob u = some (.subtask x) → x.state.resolved = true)
    (hcc : R.cc = false) (hsw : R.sw = false) {as : Bool} (hws : R.ws = none ∨ as = true) {i : Nat} {a : CoreValType} (hh : Wb.V.hd i = some g) {f : Buf}
    (hW : OutW sts al fi t R p Wb g h mi (some (f, xs)) sent Mm W s) (hL : Lds K t f xs Mm) (hp : ∀ k ≤ xs.length, al p (sent ++ xs.take k))
    (hk : ContO Q sts al fi t { R with cc := true } p Wb g h mi sent xs Mm r)
    (hw : if as = true then ∀ W s, OutW sts al fi t { R with cc := true } p Wb g h mi (some (f, xs)) sent Mm W s → Q [(.i32, BLOCKED)] r W s
      else (r.ex.ft.async_ = true ∨ K.syn) ∧ ∃ gh, (∀ W s, OutW sts al fi t { R with cc := true, sw := true } p { Wb with L := upd Wb.L r.a (some ⟨gh, r, .on (.waitable g)⟩) } g h mi (some (f, xs)) sent Mm W s → I W s) ∧
        ∀ W s, I W s → W.L r.a = some ⟨gh, r, .on (.waitable g)⟩ → ∃ (sts' : Hs P → E.C.W) (Wb' : _), OutW sts' al fi t { R with cc := true, sw := true } p Wb' g h mi (some (f, xs)) sent Mm W s ∧ ContO Q sts' al fi t { R with cc := true } p { Wb' with L := upd Wb'.L r.a none } g h mi sent xs Mm r) :
    CancelOk E K I cn true false (some t) as [(a, i)] r W s Q := by
  obtain ⟨F, ob, V', g1, g2, ⟨gw, hr, gone, arr, g3, g4, g5, rfl⟩, g6, rfl⟩ := hW
  have hp' : Till al p sent (some (f, xs)) := by rintro _ _ ⟨⟩; exact hp
  have hst : R.st = .COPYING := by unfold Rd.st; rw [hcc]; rfl
  have hc : gw.t = some t ∧ gw.stream = true ∧ gw.readable = false ∧ gw.owned = true ∧ gw.state = .COPYING ∧ gw.w.wset = R.ws ∧ gw.w.hasSyncWaiter = false := by
    cases g3 <;> exact ⟨rfl, rfl, rfl, rfl, hst, rfl, hsw⟩
  obtain ⟨i1, i2, i3, i4, i5, i6, i7⟩ := hc
  refine ⟨hn F, UWP.mono (Q := fun u V' s' => u = g ∧ s' = s ∧ OutV t { R with cc := true } p al { Wb.V with ob := ob } g h mi (some (f, xs)) sent (F h) V') ?_ ?_⟩
  · rintro _ V' _ ⟨rfl, rfl, h⟩
    exact ⟨_, out_moves hS hne (by rintro _ _ ⟨⟩; exact hL) hp' hn hq, ⟨F, ob, V', g1, g2, h, g6, rfl⟩, fun W2 s2 h => out_fin (R := { R with cc := true }) hne hsw h hk hw⟩
  unfold cancelP
  refine u_arg (t := a) (v := i) rfl (u_hget (V := two { Wb.V with ob := ob } g h gw hr) (o := g) hh (t_endO hne ?_))
  unfold checkEnd
  refine u_trapIf (by simp [i1, i2, i3, hbq]) (u_trapIf (by simp [i5]) (u_trapIf (by simp [i7]) (u_trapIf ?_ ?_)))
  · rcases hws with h | h <;> simp [i6, h]
  refine UWP.bind (UWP.mono ?_ (cancel_g hne g3 g4 g5))
  exact fun _ V' s' h => .ret ⟨rfl, h⟩

/-- **`stream.drop-writable`**: 보내려던 것을 다 보냈거나(`fi`) 바깥이 이미 버렸을 때. 그 뒤로는 닫힌 스트림이다. -/
theorem out_drop (hne : g ≠ h) (hS : Snk E.C al fi sts) (hbq : ValType.beqOpt (some t) (some t) = true) (hn : ∀ f, Wb.nt < TMAX ∨ E.C.ok (sts f) .trap) (hq : ∀ u x, Wb.V.ob u = some (.subtask x) → x.state.resolved = true)
    (hws : R.ws = none) {i : Nat} {a : CoreValType} (hh : Wb.V.hd i = some g) (hW : OutW sts al fi t R p Wb g h none none sent Mm W s) (hf : R.fin = false → fi p sent)
    (hk : ∀ ob, (∀ u, (∀ x, Wb.V.ob u = some (.send x) → x.outside = false) → u ≠ g → u ≠ h → ob u = Wb.V.ob u) → (∀ u x, ob u = some (.subtask x) → x.state.resolved = true) → (∃ x, ob g = some (.send x) ∧ x.outside = false) →
      ∀ W s, RestW sts al fi { Wb with V := { Wb.V with hd := upd Wb.V.hd i none, n := Wb.V.n - 1, ob := ob } } Mm W s → Q [] r W s) :
    DropEndOk E K cn true false (some t) [(a, i)] r W s Q := by
  obtain ⟨F, ob, V', g1, g2, ⟨gw, hr, gone, arr, g3, g4, g5, rfl⟩, g6, rfl⟩ := hW
  have hc : gw.t = some t ∧ gw.stream = true ∧ gw.readable = false ∧ gw.owned = true ∧ gw.state ≠ .COPYING ∧ gw.state ≠ .CANCELLING_COPY := by
    cases g3 <;> exact ⟨rfl, rfl, rfl, rfl, by simp [gwE], by simp [gwE]⟩
  obtain ⟨i1, i2, i3, i4, i5, i6⟩ := hc
  have hf' : gone = false → fi p sent := fun h => by
    subst h
    generalize hgn : false = gn at g3
    cases g3 with
    | idle h => exact hf h
    | shut => cases hgn
    | done => cases hgn
  refine ⟨hn F, ?_⟩
  unfold dropEndP
  refine u_arg (t := a) (v := i) rfl (u_hrem (V := two { Wb.V with ob := ob } g h gw hr) (o := g) hh ?_)
  show UWP K cn _ _ _ _ (two { Wb.V with ob := ob, hd := upd Wb.V.hd i none, n := Wb.V.n - 1 } g h gw hr) _
  refine t_endO hne ?_
  unfold checkEnd
  refine u_trapIf (by simp [i1, i2, i3, hbq]) (u_trapIf (by simp [i5, i6]) (u_trapIf (by simp) ?_))
  refine UWP.mono ?_ (drop_g (fi := fi) hne g3 g4 g5 hf' hws)
  rintro _ _ _ ⟨rfl, gw', hr', rfl, o1, o2⟩
  -- 이제 두 끝 모두 바탕 세상의 것이다
  have hsub : ∀ u x, (two { Wb.V with ob := ob, hd := upd Wb.V.hd i none, n := Wb.V.n - 1 } g h gw' hr').ob u = some (.subtask x) → x.state.resolved = true := by
    intro u x hx
    by_cases hu : u = g
    · subst hu; rw [two_o hne] at hx; cases hx
    by_cases hu' : u = h
    · subst hu'; rw [two_e] at hx; cases hx
    · rw [two_ne hu hu'] at hx; exact hq u x (g1.sub hx)
  refine ⟨_, rest_moves' (Wb := { Wb with V := two { Wb.V with ob := ob, hd := upd Wb.V.hd i none, n := Wb.V.n - 1 } g h gw' hr' }) (Mm := Mm) hS hn hsub, ⟨F, _, .refl, ?_, g6, rfl⟩, ?_⟩
  · intro u x _ hx ho
    by_cases hu : u = g
    · subst hu; rw [two_o hne] at hx; cases hx; rw [o1] at ho; cases ho
    by_cases hu' : u = h
    · subst hu'; rw [two_e] at hx; cases hx
      rcases o2 with ⟨-, o2⟩ | ⟨l', o2, o3⟩
      · rw [o2] at ho; cases ho
      · exact ⟨l', o2, o3⟩
    · rw [two_ne hu hu'] at hx; exact g2 u x (fun h => h.elim hu hu') hx ho
  · refine hk _ (fun u hu1 hu2 hu3 => ?_) hsub ⟨gw', two_o hne, o1⟩
    refine (two_ne (V := { Wb.V with ob := ob, hd := upd Wb.V.hd i none, n := Wb.V.n - 1 }) hu2 hu3).trans ?_
    rcases g1 u with h | ⟨x, _, h, h', -⟩
    · exact h
    · rw [hu1 x h] at h'; cases h'

/-- 바탕 세상의 줄과 명세 상태를 함께 바꾼다 (쓰는 동안 새 호출이 와서 줄을 선다) -/
theorem OutW.re {sts' : Hs P → E.C.W} {cur : Option (Buf × List Val)} (hW : OutW sts al fi t R p Wb g h mi cur sent Mm W s) (nx : E.C.W → E.C.W) (hx : ∀ f, nx (sts f) = sts' f) (L : Nat → Option (WT G)) (nw : Nat) :
    OutW sts' al fi t R p { Wb with L := L, V := { Wb.V with nw := nw } } g h mi cur sent Mm { W with w := nx W.w, L := L, V := { W.V with nw := nw } } s := by
  obtain ⟨F, ob, V', g1, g2, ⟨gw, hr, gone, arr, g3, g4, g5, rfl⟩, g6, rfl⟩ := hW
  exact ⟨F, ob, _, g1, g2, ⟨gw, hr, gone, arr, g3, g4, g5, rfl⟩, g6, by dsimp only; rw [hx]; rfl⟩

theorem RestW.re {sts' : Hs P → E.C.W} (hW : RestW sts al fi Wb Mm W s) (nx : E.C.W → E.C.W) (hx : ∀ f, nx (sts f) = sts' f) (L : Nat → Option (WT G)) (nw : Nat) :
    RestW sts' al fi { Wb with L := L, V := { Wb.V with nw := nw } } Mm { W with w := nx W.w, L := L, V := { W.V with nw := nw } } s := by
  obtain ⟨F, ob, g1, g2, g6, rfl⟩ := hW
  exact ⟨F, ob, g1, g2, g6, by dsimp only; rw [hx]⟩

end

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]

/-- `u32` 배열은 스트림에 쓸 값의 자리이다 -/
theorem lds_words {K : Contracts} {m : moduleinst} (h0 : m.MEMS[0]? = some 0) {f : Buf} {xs : List Val} (hz : f.cx.mem = 0) (hn : f.n = xs.length) {Mm : store → Prop} (hM : ∀ s, Mm s → Words m f.ptr xs s) : Lds K .u32 f xs Mm := by
  refine ⟨hn, fun cn T s h i hi => ?_⟩
  have e1 : elemSize f.cx .u32 = 4 := (size_one (cx := f.cx) (t := .u32) rfl).1
  rw [e1]
  have hw := hM s h
  unfold Words at hw
  have e2 : xs[i] = Val.int (sld32 s m x0 (f.ptr + i * 4) : Nat) := by
    have h1 : xs[i]? = ((wds s m f.ptr xs.length).map fun x : Nat => Val.int x)[i]? := congrArg (·[i]?) hw
    rw [List.getElem?_map, wds_get hi, List.getElem?_eq_getElem hi, Nat.mul_comm] at h1
    exact Option.some.inj h1
  show VWP K cn T ((loadInt f.cx.mem (f.ptr + i * 4) 4).bind fun x => .ret (Val.int x)) _ s
  rw [hz]
  exact vwp_bind (vwp_loadInt h0 fun _ => ⟨e2.symm, rfl⟩)

variable {E : Env0} {K : Contracts} {G : Type} {I : CW E.C (WT G) → store → Prop} {r : CS} {W : CW E.C (WT G)} {s : store}

/-! ## 줄을 서는 콜백 export: 다른 호출이 배타 자리를 쥐고 자는 동안에도 부를 수 있다 -/

/-- 들어온 호출 (바로 들어왔든 줄을 섰다가 들어왔든) -/
theorem enter_cb (h0 : E.mi.MEMS[0]? = some 0) {e : Export} {cb : String} (h1 : e.ft.async_ = true) (h2 : e.canon.cx.async_ = true ∧ e.canon.cx.mem = 0) (h3 : e.canon.callback = some cb) (h4 : e.ft.params.all isOne ∧ e.ft.params.length ≤ 16)
    {args : List Val} (hfit : FitsL AnyH e.ft.params args) (hr : r.ex = e) (hr1 : Room E W) {P : CW E.C (WT G) → store → Prop} (hP : Moves E K P) (hp : P { W with nt := W.nt + 1, ex := some (r.task + 2) } s)
    (hk : ∀ W' s', P W' s' → Room E W' ∧ CoreC E K I e.core (List.zipWith Lib.one e.ft.params args) r W' s' (Back1 E K I)) : EnterOk E K I r args W s := by
  subst hr
  have he : Exc r.ex = true := by unfold Exc; rw [h1, h3]; simp
  refine ⟨hr1, ?_⟩
  unfold BodyOk
  dsimp only
  rw [he, if_pos rfl]
  refine ⟨P, hP, hp, fun W1 s1 hp1 => ?_⟩
  obtain ⟨a6, a7⟩ := hk W1 s1 hp1
  refine ⟨a6, ?_⟩
  have e1 : (flattenFunctype { r.ex.canon.cx with direction := .lift, scope := r.task } r.ex.ft).params = flattenTypes { r.ex.canon.cx with direction := .lower, scope := r.task } r.ex.ft.params := by
    unfold flattenFunctype
    dsimp only
    rw [if_neg (by rw [h2.1]; simp)]
    exact if_neg (by rw [show Opts.reverseDirection { r.ex.canon.cx with direction := .lift, scope := r.task } = { r.ex.canon.cx with direction := .lower, scope := r.task } from rfl, ones_len h4.1]; exact Nat.not_lt.mpr h4.2)
  rw [e1]
  have hl : (flattenTypes { r.ex.canon.cx with direction := .lower, scope := r.task } r.ex.ft.params).length ≤ MAX_FLAT_PARAMS := by rw [ones_len h4.1]; exact h4.2
  rw [fits_ends hfit]
  refine (UWP.of (lower_scalars (cx := { r.ex.canon.cx with direction := .lower, scope := r.task }) (m := E.mi) h0 h2.2 ⟨h2.2, rfl⟩ (ones_plain h4.1) (ones_scalar h4.1) hl hfit none)).mono ?_
  rintro flat V2 s2 ⟨rfl, rfl, -, h5⟩ vs hv
  rw [args_one h4.1 h5 hfit hv]
  refine a7.mono fun _ _ _ _ _ _ _ h rs hrs => ?_
  rw [if_neg (by rw [h2.1]; simp), h3]
  exact h.rs rs hrs

/-- 콜백 export: 자리가 비었으면 들어오고, 아니면 줄을 선다 -/
theorem exp_q {nm : String} {e : Export} (h1 : e.ft.async_ = true) (h4 : e.ft.params.all isOne)
    (hb : ∀ W s task args, I W s → W.L (task + 2) = none → W.V.nb task = 0 → E.C.req W.w (.call (task + 1) nm args) → FitsL AnyH e.ft.params args →
      let W0 : CW E.C (WT G) := { W with w := E.C.next W.w (.call (task + 1) nm args) }
      (¬ Blk E e W0 → EnterOk E K I { task := task, ex := e } args W0 s) ∧
      (Blk E e W0 → ∃ gh, I { W0 with V := { W0.V with nw := W0.V.nw + 1 }, L := upd W0.L (task + 2) (some ⟨gh, { task := task, ex := e }, .enter nm args⟩) } s)) :
    ExpOk E K I nm e := by
  refine ⟨fun h => (by rw [h1] at h; cases h), fun W s task args hI hL hnb hreq hg => ?_⟩
  obtain ⟨hs, -, hg⟩ := hg
  have hfit := given_fits hg (ones_plain h4)
  dsimp only
  rw [fits_ends hfit]
  obtain ⟨a, b⟩ := hb W s task args hI hL hnb hreq hfit
  exact ⟨fun h => a (h h1), fun _ => b⟩
end
end Jeongbon.Assemble.React
