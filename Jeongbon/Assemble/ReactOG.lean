import Jeongbon.Assemble.ReactO

/-!
# 성분이 내보내는 스트림에 하는 일 (무신뢰, design.md 8.12.1의 2)

- `copy_g`: 쓰기. `cancel_g`: 쓰기의 취소. `take_g`: 쓰기의 사건을 받는다. `drop_g`: 쓰는 끝을 버린다.
- `lds_words`: 32비트 단어들은 쓰기의 버퍼가 된다.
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

section
variable {E : Env0} {K : Contracts} {G : Type} [Sy G] {P : Type} {al fi : P → List Val → Prop} {sts : Hs P → E.C.W} {φ : CW E.C G → store → Prop} {W Wb : CW E.C G} {s : store} {f : Hs P} {Mm : store → Prop}
variable {t : ValType} {R : Rd} {p : P} {g h : Nat} {mi : Option Nat} {cur : Option (Buf × List Val)} {sent : List Val}

end

/-! ## 내장 함수 -/

section
variable {E : Env0} {K : Contracts} {G : Type} {I : CW E.C (WT G) → store → Prop} {P : Type} {al fi : P → List Val → Prop} {sts : Hs P → E.C.W} {Wb : CW E.C (WT G)} {Mm : store → Prop}
variable {t : ValType} {R : Rd} {p : P} {g h : Nat} {mi : Option Nat} {sent : List Val} {xs : List Val}
variable {r : CS} {W : CW E.C (WT G)} {s : store} {Q : AnsP E.C G} {cn : Canon}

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

end
end Jeongbon.Assemble.React
