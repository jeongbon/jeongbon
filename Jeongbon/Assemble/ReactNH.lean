import Jeongbon.Assemble.ReactNG

/-!
# 퓨처: 나머지 바깥 차례와 성분이 하는 일 (무신뢰, design.md 8.12.1의 2)
-/

set_option linter.unusedSectionVars false

namespace Jeongbon.Assemble.React
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Logic.Conc Jeongbon.Wasm.ScDrf Jeongbon.Rules Jeongbon.Abi Jeongbon.Decode Jeongbon.Assemble Jeongbon.Valid Jeongbon.Lib

section
variable {E : Env0} {K : Contracts} {G : Type} [Sy G] {Λ P : Type} {sts : (Nat → Option Λ) → E.C.W} {pr : Nat → List Nat} {M : (Nat → List Val) → store → Prop} {t : Option ValType} {F : Rd} {o e g h : Nat}

/-- 성분이 읽는 끝을 버린 퓨처: 바깥이 쥔 쓰는 끝만 남았다 -/
theorem fInD_ok {mk : FLed → Λ} {rcv : Option Val} {cl : Prop} (hS : FiL E.C sts mk o e) (hG : FiG E.C sts mk e) (N : store → Prop) : (fInD mk t o e rcv cl).Ok E K G sts pr fun _ => N := by
  refine .of ?_
  rintro hne φ W s f got rd wr hw hp hn hoo hnd a1 a2 ⟨hg, hx, l, z, hl, ⟨hz0, hzc⟩, hwr⟩ hM hφ
  dsimp only [fInD] at hne a1 a2 hl hφ ⊢
  refine ⟨not_req hx, fun h2 _ => ?_⟩
  have back : ¬ cl → ∀ l' y', (∃ z, (∀ v, rcv = some v → z = some v) ∧ ((l'.closed = true ∧ y'.outside = false ∧ l'.cur = none ∧ z = l'.done) ∨ (l'.closed = false ∧ ∃ pb, FS t false hR o pb true z y' ∧ PbL pb l' z))) → φ { W with w := sts (upd f e (some (mk l'))), V := two W.V o e rd y' } s := by
    rintro hnc l' y' ⟨z, h, h'⟩
    exact hφ _ [] rd y' s ⟨rfl, hx, l', z, rfl, ⟨h, fun hc => (hnc hc).elim⟩, h'⟩ hM
  obtain ⟨-, k1⟩ | ⟨hcl, pb, hwr, hpb⟩ := hwr
  · rw [k1.1] at h2; cases h2
  replace back := back fun hc => by rw [(hzc hc).1] at hcl; cases hcl
  obtain ⟨d, cu, cl, sn⟩ := l
  dsimp only at hcl
  subst hcl
  have eV := two_eq (V := W.V) a1 a2
  have eV' : two W.V e o wr rd = W.V := (two_comm hne).symm.trans eV
  refine ⟨fun b ev h3 h4 h5 => ?_, fun h3 h5 => ?_, fun h3 h4 h5 => ?_, fun h3 => ?_⟩
  · obtain ⟨rfl, rfl⟩ := hwr.st_idle h3
    have hcu : cu = none ∧ d = none := by
      cases cu with
      | some v => obtain ⟨-, ⟨_, h⟩, -⟩ := hpb; cases h
      | none => exact ⟨rfl, hpb.1.symm⟩
    obtain ⟨rfl, rfl⟩ := hcu
    rcases h4 with ⟨-, vs, hv, hf, rfl, rfl⟩ | ⟨h, -⟩
    rotate_left
    · obtain ⟨_, _, _, _, _, rfl⟩ := hwr.fe; cases h
    obtain ⟨_, _, _, _, _, hx'⟩ := hwr.fe
    have hv : vs.length = 1 := by rw [hx'] at hv; exact hv
    obtain ⟨v, rfl⟩ : ∃ v, vs = [v] := by
      match vs, hv with
      | [v], _ => exact ⟨v, rfl⟩
    unfold OutRun
    rw [hw, hS.write _ _ _ hl]
    refine ⟨hn _, ?_⟩
    rw [← eV']
    refine (f_copy_shut (K := K) (r := false) (Ne.symm hne) hwr).mono ?_
    rintro _ _ _ ⟨rfl, y', g1, rfl⟩
    first | rw [← two_comm hne] | rw [eV', ← two_comm hne]
    exact back _ y' ⟨none, hz0, .inr ⟨rfl, _, g1, rfl, ⟨_, rfl⟩, .inl rfl⟩⟩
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
      have := back ⟨none, some v, false, sn⟩ y' ⟨z, hz0, .inr ⟨rfl, _, g1, rfl, ⟨true, by cases hc; rfl⟩, hzv⟩⟩
      rw [upd_self hl] at this; exact this
  · have hph := hwr.st_no h3 h4
    cases cu with
    | some v => obtain ⟨-, ⟨_, h⟩, -⟩ := hpb; rw [h] at hph; rcases hph with h | h <;> cases h
    | none =>
      unfold OutRun
      rw [hw, hS.drop _ _ _ hl]
      refine ⟨hn _, ?_⟩
      rw [← eV']
      show UWP K _ _ _ _ (Prog.bind (endDrop e) _) _ s
      refine UWP.bind ((f_drop (K := K) (r := false) (pb := .idle) (D := hR) (Ne.symm hne) rfl hwr fun h => by cases h).mono ?_)
      rintro _ _ s' ⟨rfl, y', x', g1, g2, g3, rfl⟩
      rw [if_pos rfl] at g3
      subst g3
      refine u_tail (t_modO (Ne.symm hne) (.ret ?_))
      first | rw [← two_comm hne] | rw [eV', ← two_comm hne]
      exact back ⟨d, none, true, sn⟩ _ ⟨z, hz0, .inl ⟨rfl, by simp [End.outside], rfl, hpb.1⟩⟩
  · obtain ⟨q, y', pa', e1, e2, e3⟩ := f_taken hwr h3
    have fin : ∀ l' : FLed, l'.closed = false → PbL pa' l' z → wr.got = [] → E.C.ok (sts f) (.copied e (fcode false) q []) ∧ E.C.next (sts f) (.copied e (fcode false) q []) = sts (upd f e (some (mk l'))) →
        UWP K defaultCanon (E.C.ok W.w .trap) (fun _ => False) (fun r V' s' => let ev := .copied e r.1 r.2.1 r.2.2; E.C.ok W.w ev ∧ φ { W with w := E.C.next W.w ev, V := V' } s') (outTake e) W.V s := by
      rintro l' h1 h4 h5 ⟨j1, j2⟩
      refine f_outTake a2 e1 ?_
      dsimp only
      rw [hw, h5]
      refine ⟨j1, ?_⟩
      rw [j2, ← two_one (y := y') hne a1]
      exact back l' y' ⟨z, hz0, .inr ⟨h1, _, e2, h4⟩⟩
    rcases e3 with ⟨rfl, rfl, v, bb, c, rfl, rfl, hgt⟩ | ⟨rfl, rfl, -, rfl, hgt, hpf⟩ | ⟨-, -, h, -⟩
    · cases cu with
      | none => obtain ⟨-, h | ⟨h, -⟩⟩ := hpb <;> cases h
      | some v' =>
        obtain ⟨hd, -, h | h⟩ := hpb
        · cases h
        cases h
        dsimp only at hd
        subst hd
        exact fin ⟨some v, none, false, sn⟩ rfl ⟨rfl, .inl rfl⟩ hgt (hS.sent _ _ _ _ hl)
    · have hd : d = none := by
        cases cu with
        | some v => exact hpb.1
        | none => exact hpb.1.symm
      subst hd
      exact fin ⟨none, none, false, sn⟩ rfl ⟨rfl, .inl rfl⟩ hgt (hG _ _ _ _ hl)
    · cases h

/-- 내보내는 퓨처의 바깥 차례 -/
theorem fOut_ok {mk : HF P → Λ} {nd : List (Nat × (Option Λ → Prop))} {J : (Nat → Option Λ) → Prop} (hJ : ∀ f, (∀ p ∈ nd, p.2 (f p.1)) → J f) {al : P → Val → Prop} {p : P} {mi : Option Nat} {pa : Ph} {snt : Option Val} (hS : FoL E.C al sts mk J) (ho : F.own = true) (hal : ∀ v, snt = some v → al p v)
    (hL : ∀ bb c, pa = .busy bb c → ∃ v, snt = some v ∧ ∀ got, Xf K bb (.host [] 0 1) v (M got) (M got)) : (fOut mk t F p mi pa snt g h nd).Ok E K G sts pr M := by
  refine .of ?_
  rintro hne φ W s f got gw hr hw hp hn hoo hnd a1 a2 ⟨hg, l, z, gone, hl, h1, h2, h3⟩ hM hφ
  dsimp only [fOut] at hne a1 a2 hl hg h1 h2 h3 hφ ⊢
  have eV := two_eq (V := W.V) a1 a2
  have eV' : two W.V h g hr gw = W.V := (two_comm hne).symm.trans eV
  have hxo : gw.outside = false := by rw [h1.out, ho]; rfl
  refine ⟨not_req hxo, fun h5 _ => ?_⟩
  cases h3 with
  | gone h3 => rw [h3] at h5; cases h5
  | mine h3 => rw [h3.out] at h5; cases h5
  | @own _ pb d w z h3 h4 =>
  have hl : f h = Option.map mk (some ⟨p, d, w⟩) := hl
  have back : ∀ x' y' l' z' gone', FS t false F h pa gone' z' x' → (z' = snt ∨ (pa.isBusy ∧ z' = none)) → RfS t g p none y' l' gone' z' → φ { W with w := sts (upd f h (l'.map mk)), V := two W.V g h x' y' } s := by
    intro x' y' l' z' gone' b1 b2 b3
    exact hφ _ [] x' y' s ⟨rfl, l', z', gone', rfl, b1, b2, b3⟩ (by rw [upd_self hg]; exact hM)
  refine ⟨fun b ev k1 k2 k3 => ?_, fun k1 k2 => ?_, fun k1 k2 k3 => ?_, fun k1 => ?_⟩
  · obtain ⟨rfl, rfl⟩ := h3.st_idle k1
    unfold PrL at h4
    cases w with
    | true => obtain ⟨-, _, h⟩ := h4; cases h
    | false =>
    rw [if_neg (by simp)] at h4
    obtain ⟨hd, -⟩ := h4
    dsimp only at hd
    subst hd
    obtain ⟨_, _, _, _, _, hx'⟩ := h3.fe
    rcases k2 with ⟨h, -⟩ | ⟨-, k, hk, rfl, rfl⟩
    · rw [hx'] at h; cases h
    have hk : k = 1 := by rw [hx'] at hk; exact hk
    subst hk
    unfold OutRun
    rw [hw, hS.read _ _ _ hl]
    refine ⟨hn _, ?_⟩
    rw [← eV']
    have hsv : ∀ bb c, pa = .busy bb c → snt = some (snt.getD unitVal) := fun bb c h => by obtain ⟨v, rfl, -⟩ := hL bb c h; rfl
    refine (f_copy (K := K) (r := true) (F := hR) (D := F) (v := snt.getD unitVal) (M := fun _ s => M got s) (Ne.symm hne) h3 h1 hM (fun _ h => by cases h) ?_).mono ?_
    · intro bb c hb
      rw [if_pos rfl]
      obtain ⟨v, rfl, h⟩ := hL bb c hb
      exact h got
    · rintro _ _ s' ⟨z, hz, ⟨y', x', g1, g2, rfl⟩, hM'⟩
      first | rw [← two_comm hne] | rw [eV', ← two_comm hne]
      refine hφ _ [] x' y' s' ⟨rfl, some ⟨p, none, true⟩, z, false, rfl, g2, ?_, .own g1 ⟨rfl, _, rfl⟩⟩ (by rw [upd_self hg]; exact hM')
      rcases hz with rfl | ⟨rfl, bb, c, hb⟩
      · exact h2
      · exact .inl (hsv bb c hb).symm
  · obtain ⟨b, rfl⟩ := h3.st_cp k1
    unfold PrL at h4
    cases w with
    | false => rw [if_neg (by simp)] at h4; obtain ⟨-, h | ⟨h, -⟩⟩ := h4 <;> cases h
    | true =>
      rw [if_pos rfl] at h4
      obtain ⟨hd, c, hc⟩ := h4
      dsimp only at hd
      subst hd
      unfold OutRun
      rw [hw, hS.cancel _ _ _ hl]
      refine ⟨hn _, ?_⟩
      rw [← eV']
      refine (f_cancel (K := K) (r := true) (Ne.symm hne) h3).mono ?_
      rintro _ _ s' ⟨rfl, y', g1, rfl⟩
      first | rw [← two_comm hne] | rw [eV', ← two_comm hne]
      have := back _ y' (some ⟨p, none, true⟩) z false h1 h2 (.own g1 ⟨rfl, true, by cases hc; rfl⟩)
      rw [upd_self hl] at this; exact this
  · have hph := h3.st_no k1 k2
    unfold PrL at h4
    cases w with
    | true => obtain ⟨-, _, h⟩ := h4; rw [h] at hph; rcases hph with h | h <;> cases h
    | false =>
      unfold OutRun
      rw [hw, hS.drop _ _ _ _ hl]
      refine ⟨hn _, ?_⟩
      rw [← eV']
      show UWP K _ _ _ _ (Prog.bind (endDrop h) _) _ s
      refine UWP.bind ((f_drop (K := K) (r := true) (pb := pa) (D := F) (Ne.symm hne) rfl h3 fun _ => h1).mono ?_)
      rintro _ _ s' ⟨rfl, y', x', g1, g2, g3, rfl⟩
      rw [if_neg (by decide)] at g3
      refine u_tail (t_modO (Ne.symm hne) (.ret ?_))
      first | rw [← two_comm hne] | rw [eV', ← two_comm hne]
      exact back _ _ none z true g3 h2 (.gone (by simp [End.outside]))
  · obtain ⟨q, y', pa', e1, e2, e3⟩ := f_taken h3 k1
    have hwt : w = true ∧ d = none ∧ ∃ c, pb = .busy (.host [] 0 1) c := by
      unfold PrL at h4
      cases w with
      | true => rw [if_pos rfl] at h4; exact ⟨rfl, h4.1, h4.2⟩
      | false =>
        rw [if_neg (by simp)] at h4
        have hp : pb = .fin ∨ pb = .idle := h4.2.imp id And.left
        rcases e3 with ⟨-, -, _, _, _, -, h, -⟩ | ⟨-, -, h, -⟩ | ⟨-, -, -, -, -, _, h⟩
        · rw [h] at hp; rcases hp with h | h <;> cases h
        · cases h
        · rw [h] at hp; rcases hp with h | h <;> cases h
    obtain ⟨rfl, rfl, c, rfl⟩ := hwt
    have fin : ∀ l' : HF P, l'.p = p → PrL pa' l' z → E.C.ok (sts f) (.copied h (fcode true) q hr.got) ∧ E.C.next (sts f) (.copied h (fcode true) q hr.got) = sts (upd f h (some (mk l'))) →
        UWP K defaultCanon (E.C.ok W.w .trap) (fun _ => False) (fun r V' s' => let ev := .copied h r.1 r.2.1 r.2.2; E.C.ok W.w ev ∧ φ { W with w := E.C.next W.w ev, V := V' } s') (outTake h) W.V s := by
      rintro ⟨p', d', w'⟩ hpp h4' ⟨j1, j2⟩
      dsimp only at hpp
      subst hpp
      refine f_outTake a2 e1 ?_
      dsimp only
      rw [hw]
      refine ⟨j1, ?_⟩
      rw [j2, ← two_one (y := y') hne a1]
      exact back gw y' (some ⟨p', d', w'⟩) z false h1 h2 (.own e2 h4')
    rcases e3 with ⟨rfl, rfl, v, bb, c, rfl, hb, hgt⟩ | ⟨-, -, h, -⟩ | ⟨rfl, rfl, -, rfl, hgt, bb, hb⟩
    · cases hb
      have hv : snt = some v := by 
        rcases h2 with h | ⟨-, h⟩
        · exact h.symm
        · cases h
      have hgt : hr.got = [v] := hgt
      exact fin ⟨p, some v, false⟩ rfl ⟨rfl, .inl rfl⟩ (by rw [hgt]; exact hS.took _ _ _ _ _ (hJ f hnd) hl (hal v hv))
    · cases h
    · exact fin ⟨p, none, false⟩ rfl ⟨rfl, .inr ⟨rfl, rfl⟩⟩ (by rw [hgt]; exact hS.unread _ _ _ _ hl)

/-- 성분이 쓰는 끝을 버린 퓨처: 바깥이 쥔 읽는 끝만 남았다. 버리기 전에 값이 건너갔다. -/
theorem fOutD_ok {mk : HF P → Λ} {nd : List (Nat × (Option Λ → Prop))} {J : (Nat → Option Λ) → Prop} (hJ : ∀ f, (∀ p ∈ nd, p.2 (f p.1)) → J f) {al : P → Val → Prop} (hS : FoL E.C al sts mk J) (N : store → Prop) : (fOutD mk al t g h nd).Ok E K G sts pr fun _ => N := by
  refine .of ?_
  rintro hne φ W s f got gw hr hw hp hn hoo hnd a1 a2 ⟨hg, hx, hy⟩ hM hφ
  dsimp only [fOutD] at hne a1 a2 hg hy hφ ⊢
  refine ⟨not_req hx, fun h5 _ => ?_⟩
  obtain ⟨l, v, pb, hl, h3, h4, hv⟩ := hy.elim (fun h => by rw [h] at h5; cases h5) id
  have back : ∀ l' y', (y'.outside = false ∨ ∃ l0 v pb, l' = some (mk l0) ∧ FS t true hR g pb true (some v) y' ∧ PrL pb l0 (some v) ∧ al l0.p v) → φ { W with w := sts (upd f h l'), V := two W.V g h gw y' } s :=
    fun l' y' h' => hφ _ [] gw y' s ⟨rfl, hx, h'⟩ hM
  have eV := two_eq (V := W.V) a1 a2
  have eV' : two W.V h g hr gw = W.V := (two_comm hne).symm.trans eV
  obtain ⟨p, d, w⟩ := l
  refine ⟨fun b ev k1 k2 k3 => ?_, fun k1 k2 => ?_, fun k1 k2 k3 => ?_, fun k1 => ?_⟩
  · cases (h3.st_idle k1).2
  · obtain ⟨b, rfl⟩ := h3.st_cp k1
    unfold PrL at h4
    cases w with
    | false => rw [if_neg (by simp)] at h4; obtain ⟨-, h | ⟨h, -⟩⟩ := h4 <;> cases h
    | true =>
      rw [if_pos rfl] at h4
      obtain ⟨hd, c, hc⟩ := h4
      dsimp only at hd
      subst hd
      unfold OutRun
      rw [hw, hS.cancel _ _ _ hl]
      refine ⟨hn _, ?_⟩
      rw [← eV']
      refine (f_cancel (K := K) (r := true) (Ne.symm hne) h3).mono ?_
      rintro _ _ s' ⟨rfl, y', g1, rfl⟩
      first | rw [← two_comm hne] | rw [eV', ← two_comm hne]
      have := back (some (mk ⟨p, none, true⟩)) y' (.inr ⟨_, v, _, rfl, g1, ⟨rfl, true, by cases hc; rfl⟩, hv⟩)
      rw [upd_self hl] at this; exact this
  · have hph := h3.st_no k1 k2
    unfold PrL at h4
    cases w with
    | true => obtain ⟨-, _, h⟩ := h4; rw [h] at hph; rcases hph with h | h <;> cases h
    | false =>
      unfold OutRun
      rw [hw, hS.drop _ _ _ _ hl]
      refine ⟨hn _, ?_⟩
      rw [← eV']
      show UWP K _ _ _ _ (Prog.bind (endDrop h) _) _ s
      refine UWP.bind ((f_drop (K := K) (r := true) (pb := .idle) (D := hR) (Ne.symm hne) rfl h3 fun h => by cases h).mono ?_)
      rintro _ _ s' ⟨rfl, y', x', g1, g2, g3, rfl⟩
      rw [if_pos rfl] at g3
      subst g3
      refine u_tail (t_modO (Ne.symm hne) (.ret ?_))
      first | rw [← two_comm hne] | rw [eV', ← two_comm hne]
      exact back _ _ (.inl (by simp [End.outside]))
  · obtain ⟨q, y', pa', e1, e2, e3⟩ := f_taken h3 k1
    rcases e3 with ⟨rfl, rfl, v', bb, c, hz, rfl, hgt⟩ | ⟨-, -, -, h, -⟩ | ⟨-, -, h, -⟩
    · cases hz
      unfold PrL at h4
      cases w with
      | false => rw [if_neg (by simp)] at h4; obtain ⟨-, h | ⟨h, -⟩⟩ := h4 <;> cases h
      | true =>
        rw [if_pos rfl] at h4
        obtain ⟨hd, c', hc⟩ := h4
        dsimp only at hd
        subst hd
        cases hc
        have hgt : hr.got = [v] := hgt
        refine f_outTake a2 e1 ?_
        dsimp only
        rw [hw, hgt]
        obtain ⟨j1, j2⟩ := hS.took _ _ _ v (fcode true) (hJ f hnd) hl hv
        refine ⟨j1, ?_⟩
        rw [j2, ← two_one (y := y') hne a1]
        exact back _ y' (.inr ⟨⟨p, some v, false⟩, v, .fin, rfl, e2, ⟨rfl, .inl rfl⟩, hv⟩)
    · cases h
    · cases h
end

/-! ## 성분이 하는 일 -/

section
variable {K : Contracts} {cn : Canon} {T : Prop} {tk : Nat → Prop} {V : HV} {s : store} {β : Type} {Q : β → HV → store → Prop}

/-- 버퍼가 메모리 안에 있다 -/
def GbOk (m : moduleinst) (t : Option ValType) (cx : Opts) (ptr : Nat) (s : store) : Prop := match t with
  | some t => cx.mem = 0 ∧ ptr = alignTo ptr (alignment cx t) ∧ ptr + elemSize cx t ≤ mlen s m
  | none => True

theorem u_guestO {m : moduleinst} (hm : m.MEMS[0]? = some 0) {t : Option ValType} {c : Canon} {cx : Opts} {ptr : Nat} (h1 : GbOk m t cx ptr s) {k : Buffer → Prog β} (h : UWP K cn T tk Q (k (.guest t c cx ptr 0 1)) V s) :
    UWP K cn T tk Q ((guestBuffer t c cx ptr 1).bind k) V s := by
  cases t with
  | some t => exact u_guest hm h1.1 (by decide) h1.2.1 (by rw [Nat.one_mul]; exact h1.2.2) (by rw [at_zero]; exact h)
  | none =>
    unfold guestBuffer
    show UWP K cn T tk Q (Prog.bind (Prog.bind (trapIf _) _) k) V s
    rw [prog_assoc]
    exact u_trapIf (by decide) h

variable {t : Option ValType} {r : Bool} {F : Rd} {oth : Nat} {ph : Ph} {gone : Bool} {z : Option Val} {x : End}

theorem FS.idle_e (h : FS t r F oth .idle gone z x) : x.t = t ∧ x.stream = false ∧ x.readable = r ∧ x.state = .IDLE ∧ x.w.wset = F.ws ∧ z = none := by
  cases h <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem FS.busy_e {b : Buffer} (h : FS t r F oth (.busy b false) gone z x) : x.t = t ∧ x.stream = false ∧ x.readable = r ∧ x.state = .COPYING ∧ x.w.wset = F.ws ∧ x.w.hasSyncWaiter = F.sw := by
  cases h <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem FS.rest_e (h : FS t r F oth ph gone z x) (hb : ph = .idle ∨ ph = .fin) : x.t = t ∧ x.stream = false ∧ x.readable = r ∧ x.state ≠ .COPYING ∧ x.state ≠ .CANCELLING_COPY ∧ (ph = .fin → x.state = .DONE) := by
  cases h with
  | idle => exact ⟨rfl, rfl, rfl, by simp [fE], by simp [fE], fun h => by cases h⟩
  | shut => exact ⟨rfl, rfl, rfl, by simp [fE], by simp [fE], fun h => by cases h⟩
  | fin => exact ⟨rfl, rfl, rfl, by simp [fE], by simp [fE], fun _ => rfl⟩
  | over => exact ⟨rfl, rfl, rfl, by simp [fE], by simp [fE], fun _ => rfl⟩
  | wait => rcases hb with h | h <;> cases h
  | stop => rcases hb with h | h <;> cases h
  | sent => rcases hb with h | h <;> cases h

theorem FS.sw_on (h : FS t r F oth ph gone z x) : FS t r { F with sw := true } oth ph gone z { x with w := { x.w with hasSyncWaiter := true } } := by
  cases h with
  | idle => exact .idle
  | shut => exact .shut
  | wait => exact .wait
  | stop a b => exact .stop a b
  | sent => exact .sent
  | fin => exact .fin
  | over => exact .over
theorem FS.sw_off (hsw : F.sw = false) (h : FS t r { F with sw := true } oth ph gone z x) : FS t r F oth ph gone z { x with w := { x.w with hasSyncWaiter := false } } := by
  obtain ⟨a, b, c, d, e, f, i⟩ := F
  dsimp only at hsw
  subst hsw
  cases h with
  | idle => exact .idle
  | shut => exact .shut
  | wait => exact .wait
  | stop a b => exact .stop a b
  | sent => exact .sent
  | fin => exact .fin
  | over => exact .over
end

section
variable {K : Contracts} {cn : Canon} {Λ P : Type} {M M' : (Nat → List Val) → store → Prop} {t : Option ValType} {F : Rd} {o e g h : Nat} {rcv : Option Val} {s : store} {hd : Nat → Option Nat}

/-- `future.read`의 답: 값이 왔거나(0), 바깥이 버렸거나(1), 취소되었다(2) -/
def fInX (mk : FLed → Λ) (t : Option ValType) (F : Rd) (c : Bool) (o e : Nat) : Option Λ → List Val → Nat × Nat × Nat → Chan Λ → Prop := fun _ got ev c' =>
  (∃ v, FitO t v ∧ got = [v] ∧ ev = (EventCode.FUTURE_READ, F.ix.getD 0, 0) ∧ c' = fIn mk t F .fin (some v) o e) ∨
  (got = [] ∧ ev = (EventCode.FUTURE_READ, F.ix.getD 0, 1) ∧ c' = fIn mk t F .fin none o e) ∨
  (c = true ∧ got = [] ∧ ev = (EventCode.FUTURE_READ, F.ix.getD 0, 2) ∧ c' = fIn mk t F .idle none o e)

theorem fIn_cb {mk : FLed → Λ} {F' : Rd} {pa pa' : Ph} {rcv' : Option Val} (h1 : pa ≠ .fin) (h2 : ∀ v, rcv = some v → rcv' = some v) : Cb (fIn mk t F pa rcv o e) (fIn mk t F' pa' rcv' o e) :=
  ⟨rfl, fun _ h => h, fun _ ⟨l0, h, h', _⟩ => ⟨l0, h, fun v hv => h' v (h2 v hv), fun hc => (h1 hc.2.1).elim⟩, rfl⟩

theorem fIn_tk {mk : FLed → Λ} {ptr : Nat} {c : Canon} {cx : Opts} {cc : Bool} (ho : F.own = true) : (fIn mk t F (.busy (.guest t c cx ptr 0 1) cc) none o e).Tk (fInX mk t F cc o e) := by
  refine ⟨rfl, ?_⟩
  rintro s0 V T tk l got x y Q hne ⟨l0, z, rfl, -, hg, hf, hr, hw⟩ hp hk
  dsimp only [fIn] at *
  have hph : ∀ pa, phI F pa l0 = pa := fun pa => by unfold phI; rw [ho]; rfl
  rw [hph] at hr
  have hg : got = z.toList := by
    rcases hg with ⟨-, h⟩ | ⟨h, h'⟩
    · exact h
    · rw [← h]; exact h'
  obtain ⟨q, x', pa', e1, e2, e3⟩ := f_taken hr hp
  have hx : x.got = [] := by 
    rcases e3 with ⟨-, -, v, bb, c, -, hb, h⟩ | ⟨-, -, -, -, h, -⟩ | ⟨-, -, -, -, h, -⟩
    · cases hb; exact h
    · exact h
    · exact h
  have hx' : ({ x with got := [] } : End) = x := by rw [← hx]
  rw [hx'] at e1
  refine take_end (two_o hne) hp e1 ?_
  rw [two_so hne]
  rcases e3 with ⟨rfl, rfl, v, _, _, rfl, -, -⟩ | ⟨rfl, rfl, -, rfl, -, -⟩ | ⟨rfl, rfl, -, rfl, -, _, hb⟩
  · exact hk _ _ x' y (.inl ⟨v, hf v (.inr rfl), hg, rfl, rfl⟩) rfl (fIn_cb (by simp) (by simp)) ⟨l0, some v, rfl, fun _ => rfl, .inr ⟨rfl, rfl⟩, hf, by rw [hph]; exact e2, hw⟩
  · exact hk _ _ x' y (.inr (.inl ⟨hg, rfl, rfl⟩)) rfl (fIn_cb (by simp) (by simp)) ⟨l0, none, rfl, fun _ => rfl, .inl ⟨rfl, rfl⟩, hf, by rw [hph]; exact e2, hw⟩
  · cases hb
    exact hk _ _ x' y (.inr (.inr ⟨rfl, hg, rfl, rfl⟩)) rfl (fIn_cb (by simp) (by simp)) ⟨l0, none, rfl, fun _ => rfl, .inl ⟨rfl, rfl⟩, hf, by rw [hph]; exact e2, hw⟩

theorem fIn_slp {mk : FLed → Λ} {pa : Ph} (hsw : F.sw = false) : (fIn mk t F pa rcv o e).Slp (fIn mk t { F with sw := true } pa rcv o e) := by
  refine ⟨rfl, ⟨.id, .id⟩, fun l g x y => ⟨?_, ?_⟩⟩
  · rintro ⟨l0, z, h1, h0, h2, h3, h4, h5⟩ _
    exact ⟨l0, z, h1, h0, h2, h3, h4.sw_on, h5⟩
  · rintro ⟨l0, z, h1, h0, h2, h3, h4, h5⟩
    exact ⟨l0, z, h1, h0, h2, h3, FS.sw_off hsw h4, h5⟩

/-- **`future.read`** -/
theorem fIn_read {E : Env0} {mk : FLed → Λ} (h0 : E.mi.MEMS[0]? = some 0) (hbq : ValType.beqOpt t t = true) (ho : F.own = true) {c : Canon} (hws : F.ws = none ∨ c.cx.async_ = true) {i ptr : Nat} {a b : CoreValType}
    (hh : hd i = some o) (hb : GbOk E.mi t { c.cx with direction := .lower } ptr s)
    (hM : ∀ got, M got s → M' (upd got e []) s) (hD : ∀ got v, FitO t v → Xf K (.host [v] 0 1) (.guest t c { c.cx with direction := .lower } ptr 0 1) v (fun s => M' (upd got e []) s) (fun s => M' (upd got e [v]) s)) :
    (fIn mk t F .idle none o e).Go K cn (fIn mk t F (.busy (.guest t c { c.cx with direction := .lower } ptr 0 1) false) none o e) M M' hd s (· = o) hd id (copyP false true t c [(a, i), (b, ptr)]) := by
  refine ⟨rfl, fIn_cb (by simp) (by simp), rfl, ?_⟩
  rintro V T tk l got x y hne rfl ⟨l0, z, rfl, -, hg, hf, hr, hw⟩ hm
  dsimp only [fIn] at *
  have hph : ∀ pa, phI F pa l0 = pa := fun pa => by unfold phI; rw [ho]; rfl
  rw [hph] at hr
  have hc : x.t = t ∧ x.stream = false ∧ x.readable = true ∧ x.state = .IDLE ∧ x.w.wset = F.ws ∧ z = none := by
    exact hr.idle_e
  obtain ⟨i1, i2, i3, i5, i6, rfl⟩ := hc
  unfold copyP
  refine u_arg (t := a) (v := i) rfl (u_hget (V := two V o e x y) (o := o) hh (t_endO hne ?_))
  unfold checkEnd
  refine u_trapIf (by simp [i1, i2, i3, hbq]) (u_trapIf (by simp [i5]) (u_trapIf ?_ ?_))
  · rcases hws with h | h <;> simp [i6, h]
  refine u_arg (t := b) (v := ptr) rfl ?_
  rw [i1]
  show UWP K cn _ _ _ (Prog.bind (guestBuffer t c { c.cx with direction := .lower } ptr 1) fun b => (endCopy o b).bind fun _ => .ret o) _ s
  refine u_guestO h0 hb ?_
  cases hcl : l0.closed with
  | true =>
    rw [hcl] at hr
    refine UWP.bind ((f_copy_shut (K := K) hne hr).mono ?_)
    rintro _ _ _ ⟨rfl, x', g1, rfl⟩
    exact .ret ⟨rfl, x', y, [], rfl, ⟨l0, none, rfl, (fun h => by simp [hph] at h), .inl ⟨rfl, rfl⟩, hf, by rw [hph, hcl]; exact g1, hw⟩, hM _ hm⟩
  | false =>
    rw [hcl] at hr
    obtain ⟨h, -⟩ | ⟨-, pb, hw, hpb⟩ := hw
    · rw [hcl] at h; cases h
    refine UWP.bind ((f_copy (K := K) (r := true) (D := hR) (v := l0.cur.getD unitVal) (M := fun z s => M' (upd got e z.toList) s) hne hr hw (hM _ hm) (fun _ _ h => by cases h) ?_).mono ?_)
    · rintro bb c' rfl
      rw [if_pos rfl]
      unfold PbL at hpb
      cases hcu : l0.cur with
      | none => rw [hcu] at hpb; obtain ⟨-, h | ⟨h, -⟩⟩ := hpb <;> cases h
      | some v =>
        rw [hcu] at hpb
        obtain ⟨-, ⟨_, h⟩, -⟩ := hpb
        cases h
        exact hD got v (hf v (.inl hcu))
    · rintro _ _ s' ⟨z, hz, ⟨x', y', g1, g2, rfl⟩, hM'⟩
      have hzc : z = none ∨ (z = l0.cur ∧ l0.cur.isSome = true) := by
        rcases hz with h | ⟨rfl, bb, c', rfl⟩
        · exact .inl h
        · unfold PbL at hpb
          cases hcu : l0.cur with
          | none => rw [hcu] at hpb; obtain ⟨-, h | ⟨h, -⟩⟩ := hpb <;> cases h
          | some v => exact .inr ⟨rfl, rfl⟩
      refine .ret ⟨rfl, x', y', z.toList, rfl, ⟨l0, z, rfl, (fun h => by simp [hph] at h), .inl ⟨rfl, rfl⟩, ?_, by rw [hph, hcl]; exact g1, .inr ⟨hcl, pb, g2, ?_⟩⟩, hM'⟩
      · rintro v (h | h)
        · exact hf v (.inl h)
        · rcases hzc with rfl | ⟨rfl, -⟩
          · cases h
          · exact hf v (.inl h)
      · rcases hzc with rfl | ⟨rfl, hs⟩
        · exact hpb
        · unfold PbL at hpb ⊢
          cases hcu : l0.cur with
          | none => rw [hcu] at hs; cases hs
          | some v => rw [hcu] at hpb; exact ⟨hpb.1, hpb.2.1, .inr rfl⟩

/-- **`future.cancel-read`** -/
theorem fIn_cancel {mk : FLed → Λ} (hbq : ValType.beqOpt t t = true) (ho : F.own = true) (hsw : F.sw = false) {as : Bool} (hws : F.ws = none ∨ as = true) {i : Nat} {a : CoreValType} (hh : hd i = some o) {b : Buffer} :
    (fIn mk t F (.busy b false) rcv o e).Go K cn (fIn mk t F (.busy b true) rcv o e) M M hd s (· = o) hd id (cancelP false true t as [(a, i)]) := by
  refine ⟨rfl, fIn_cb (by simp) fun _ h => h, rfl, ?_⟩
  rintro V T tk l got x y hne rfl ⟨l0, z, rfl, -, hg, hf, hr, hw⟩ hm
  dsimp only [fIn] at *
  have hph : ∀ pa, phI F pa l0 = pa := fun pa => by unfold phI; rw [ho]; rfl
  rw [hph] at hr
  obtain ⟨i1, i2, i3, i5, i6, i7⟩ := hr.busy_e
  unfold cancelP
  refine u_arg (t := a) (v := i) rfl (u_hget (V := two V o e x y) (o := o) hh (t_endO hne ?_))
  unfold checkEnd
  refine u_trapIf (by simp [i1, i2, i3, hbq]) (u_trapIf (by simp [i5]) (u_trapIf (by simp [i7, hsw]) (u_trapIf ?_ ?_)))
  · rcases hws with h | h <;> simp [i6, h]
  refine UWP.bind ((f_cancel hne hr).mono ?_)
  rintro _ _ _ ⟨rfl, x', g1, rfl⟩
  exact .ret ⟨rfl, x', y, got e, rfl, ⟨l0, z, rfl, (fun h => by simp [hph] at h), hg, hf, by rw [hph]; exact g1, hw⟩, by rw [upd_self rfl]; exact hm⟩

/-- **`future.drop-readable`**: 읽었든 아니든 -/
theorem fIn_drop {mk : FLed → Λ} (hbq : ValType.beqOpt t t = true) (ho : F.own = true) (hws : F.ws = none) {pa : Ph} (hpa : pa = .idle ∨ pa = .fin) {i : Nat} {a : CoreValType} (hh : hd i = some o) (hM : ∀ got, M got s → M (upd got e []) s) :
    (fIn mk t F pa rcv o e).Go K cn (fInD mk t o e rcv (pa = .fin ∧ rcv = none)) M M hd s (fun _ => True) (upd hd i none) (· - 1) (dropEndP false true t [(a, i)]) := by
  refine ⟨rfl, ⟨rfl, fun _ h => h, fun _ ⟨l0, h, h1, h2⟩ => ⟨l0, h, h1, fun hc => h2 hc.2⟩, rfl⟩, rfl, ?_⟩
  rintro V T tk l got x y hne rfl ⟨l0, z, rfl, hfz, hg, hf, hr, hw⟩ hm
  dsimp only [fIn] at *
  have hph : ∀ pa, phI F pa l0 = pa := fun pa => by unfold phI; rw [ho]; rfl
  rw [hph] at hr
  obtain ⟨i1, i2, i3, i5, i6, -⟩ := hr.rest_e hpa
  have hxo := hr.out
  have hxd : x.dropped = false := by obtain ⟨_, _, _, _, _, rfl⟩ := hr.fe; rfl
  have hxw : x.owned = true := by obtain ⟨_, _, _, _, _, rfl⟩ := hr.fe; exact ho
  have hz0 : ∀ v, rcv = some v → z = some v := by
    rintro v rfl
    rcases hg with ⟨h, -⟩ | ⟨h, -⟩
    · cases h
    · exact h.symm
  have hzc : pa = .fin ∧ rcv = none → l0.closed = true ∧ z = none := by
    rintro ⟨rfl, rfl⟩
    obtain rfl := hfz (hph _)
    refine ⟨?_, rfl⟩
    generalize l0.closed = c at hr ⊢
    cases hr; rfl
  unfold dropEndP
  refine u_arg (t := a) (v := i) rfl (u_hrem (V := two V o e x y) (o := o) hh ?_)
  show UWP K cn _ _ _ _ (two { V with hd := upd V.hd i none, n := V.n - 1 } o e x y) _
  refine t_endO hne ?_
  unfold checkEnd
  refine u_trapIf (by simp [i1, i2, i3, hbq]) (u_trapIf (by simp [i5, i6]) (u_trapIf (by simp) ?_))
  obtain ⟨hcl, h2⟩ | ⟨hcl, pb, hw, hpb⟩ := hw
  · rw [hcl] at hr
    refine (f_drop (K := K) (r := true) (pb := .idle) (D := hR) hne hws hr fun h => by cases h).mono ?_
    rintro _ _ _ ⟨rfl, x', y', g1, g2, g3, rfl⟩
    rw [if_pos rfl] at g3
    subst g3
    exact ⟨trivial, x', y', [], rfl, ⟨rfl, by simp [End.outside, g1, hxw], l0, z, rfl, ⟨hz0, hzc⟩, .inl ⟨hcl, h2⟩⟩, hM _ hm⟩
  · rw [hcl] at hr
    refine (f_drop (K := K) (r := true) (pb := pb) (D := hR) hne hws hr fun _ => hw).mono ?_
    rintro _ _ _ ⟨rfl, x', y', g1, g2, g3, rfl⟩
    rw [if_neg (by decide)] at g3
    exact ⟨trivial, x', y', [], rfl, ⟨rfl, by simp [End.outside, g1, hxw], l0, z, rfl, ⟨hz0, hzc⟩, .inr ⟨hcl, pb, g3, hpb⟩⟩, hM _ hm⟩

/-! ### 내보내는 퓨처 -/

variable {mk : HF P → Λ} {al : P → Val → Prop} {p : P} {mi : Option Nat} {v : Val} {nd : List (Nat × (Option Λ → Prop))}

/-- `future.write`의 답: 값이 건너갔거나(0), 바깥이 버렸거나(1), 취소되었다(2) -/
def fOutX (mk : HF P → Λ) (t : Option ValType) (F : Rd) (p : P) (mi : Option Nat) (v : Val) (c : Bool) (g h : Nat) (nd : List (Nat × (Option Λ → Prop))) : Option Λ → List Val → Nat × Nat × Nat → Chan Λ → Prop := fun _ got ev c' => got = [] ∧
  ((ev = (EventCode.FUTURE_WRITE, F.ix.getD 0, 0) ∧ c' = fOut mk t F p mi .fin (some v) g h nd) ∨
  (ev = (EventCode.FUTURE_WRITE, F.ix.getD 0, 1) ∧ c' = fOut mk t F p mi .fin none g h nd) ∨
  (c = true ∧ ev = (EventCode.FUTURE_WRITE, F.ix.getD 0, 2) ∧ c' = fOut mk t F p mi .idle none g h nd))

theorem fOut_tk {b : Buffer} {cc : Bool} : (fOut mk t F p mi (.busy b cc) (some v) g h nd).Tk (fOutX mk t F p mi v cc g h nd) := by
  refine ⟨rfl, ?_⟩
  rintro s0 V T tk l got x y Q hne ⟨hg, l0, z, gone, hl, h1, h2, h3⟩ hp hk
  dsimp only [fOut] at *
  obtain ⟨q, x', pa', e1, e2, e3⟩ := f_taken h1 hp
  have hx : x.got = [] := by
    rcases e3 with ⟨-, -, v, bb, c, -, hb, h⟩ | ⟨-, -, -, -, h, -⟩ | ⟨-, -, -, -, h, -⟩
    · exact h
    · exact h
    · exact h
  have hx' : ({ x with got := [] } : End) = x := by rw [← hx]
  rw [hx'] at e1
  refine take_end (two_o hne) hp e1 ?_
  rw [two_so hne]
  rcases e3 with ⟨rfl, rfl, v', _, _, rfl, -, -⟩ | ⟨rfl, rfl, -, rfl, -, -⟩ | ⟨rfl, rfl, -, rfl, -, _, hb⟩
  · have hv : v' = v := by
      rcases h2 with h | ⟨-, h⟩
      · exact Option.some.inj h
      · cases h
    subst hv
    exact hk _ _ x' y ⟨hg, .inl ⟨rfl, rfl⟩⟩ rfl .id ⟨rfl, l0, _, gone, hl, e2, .inl rfl, h3⟩
  · exact hk _ _ x' y ⟨hg, .inr (.inl ⟨rfl, rfl⟩)⟩ rfl .id ⟨rfl, l0, _, gone, hl, e2, .inl rfl, h3⟩
  · cases hb
    exact hk _ _ x' y ⟨hg, .inr (.inr ⟨rfl, rfl, rfl⟩)⟩ rfl .id ⟨rfl, l0, _, gone, hl, e2, .inl rfl, h3⟩

theorem fOut_slp {pa : Ph} {snt : Option Val} (hsw : F.sw = false) : (fOut mk t F p mi pa snt g h nd).Slp (fOut mk t { F with sw := true } p mi pa snt g h nd) := by
  refine ⟨rfl, ⟨.id, .id⟩, fun l g x y => ⟨?_, ?_⟩⟩
  · rintro ⟨h0, l0, z, gone, hl, h1, h2, h3⟩ _
    exact ⟨h0, l0, z, gone, hl, h1.sw_on, h2, h3⟩
  · rintro ⟨h0, l0, z, gone, hl, h1, h2, h3⟩
    exact ⟨h0, l0, z, gone, hl, FS.sw_off hsw h1, h2, h3⟩

/-- **`future.write`** -/
theorem fOut_write {E : Env0} (h0 : E.mi.MEMS[0]? = some 0) (hbq : ValType.beqOpt t t = true) {c : Canon} (hws : F.ws = none ∨ c.cx.async_ = true) {i ptr : Nat} {a b : CoreValType}
    (hh : hd i = some g) (hb : GbOk E.mi t { c.cx with direction := .lift } ptr s)
    (hM : ∀ got, M got s → M' got s) (hL : ∀ got, Xf K (.guest t c { c.cx with direction := .lift } ptr 0 1) (.host [] 0 1) v (M' got) (M' got)) :
    (fOut mk t F p mi .idle none g h nd).Go K cn (fOut mk t F p mi (.busy (.guest t c { c.cx with direction := .lift } ptr 0 1) false) (some v) g h nd) M M' hd s (· = g) hd id (copyP false false t c [(a, i), (b, ptr)]) := by
  refine ⟨rfl, .id, rfl, ?_⟩
  rintro V T tk l got x y hne rfl ⟨hg, l0, z, gone, hl, h1, h2, h3⟩ hm
  dsimp only [fOut] at *
  obtain ⟨i1, i2, i3, i5, i6, rfl⟩ := h1.idle_e
  have hm' : ∀ s', M' got s' → M' (upd got h []) s' := fun s' h => by rw [upd_self hg]; exact h
  unfold copyP
  refine u_arg (t := a) (v := i) rfl (u_hget (V := two V g h x y) (o := g) hh (t_endO hne ?_))
  unfold checkEnd
  refine u_trapIf (by simp [i1, i2, i3, hbq]) (u_trapIf (by simp [i5]) (u_trapIf ?_ ?_))
  · rcases hws with h | h <;> simp [i6, h]
  refine u_arg (t := b) (v := ptr) rfl ?_
  rw [i1]
  show UWP K cn _ _ _ (Prog.bind (guestBuffer t c { c.cx with direction := .lift } ptr 1) fun b => (endCopy g b).bind fun _ => .ret g) _ s
  refine u_guestO h0 hb ?_
  cases h3 with
  | gone h3 =>
    refine UWP.bind ((f_copy_shut (K := K) hne h1).mono ?_)
    rintro _ _ _ ⟨rfl, x', g1, rfl⟩
    exact .ret ⟨rfl, x', y, [], rfl, ⟨rfl, _, none, true, hl, g1, .inr ⟨trivial, rfl⟩, .gone h3⟩, hm' _ (hM _ hm)⟩
  | mine h3 =>
    refine UWP.bind ((f_copy (K := K) (r := false) (v := v) (M := fun _ s => M' got s) hne h1 h3 (hM _ hm) (by rintro ⟨_, _, h⟩; cases h) (by rintro _ _ ⟨⟩)).mono ?_)
    rintro _ _ s' ⟨z, hz, ⟨x', y', g1, g2, rfl⟩, hM'⟩
    obtain rfl : z = none := by
      rcases hz with h | ⟨-, _, _, h⟩
      · exact h
      · cases h
    exact .ret ⟨rfl, x', y', [], rfl, ⟨rfl, _, none, false, hl, g1, .inr ⟨trivial, rfl⟩, .mine g2⟩, hm' _ hM'⟩
  | @own _ pb d w _ h3 h4 =>
    have hpr : ∀ z, (z = none ∨ (z = some v ∧ ∃ bb c, pb = .busy bb c)) → PrL pb ⟨p, d, w⟩ z := by
      rintro z (rfl | ⟨rfl, bb, c, rfl⟩)
      · exact h4
      · unfold PrL at h4 ⊢
        cases w with
        | true => exact h4
        | false => rw [if_neg (by simp)] at h4; obtain ⟨-, h | ⟨h, -⟩⟩ := h4 <;> cases h
    refine UWP.bind ((f_copy (K := K) (r := false) (D := hR) (v := v) (M := fun _ s => M' got s) hne h1 h3 (hM _ hm) (fun _ _ h => by cases h) ?_).mono ?_)
    · rintro bb c' rfl
      rw [if_neg (by decide)]
      unfold PrL at h4
      cases w with
      | false => rw [if_neg (by simp)] at h4; obtain ⟨-, h | ⟨h, -⟩⟩ := h4 <;> cases h
      | true =>
        rw [if_pos rfl] at h4
        obtain ⟨-, _, h⟩ := h4
        cases h
        exact hL got
    · rintro _ _ s' ⟨z, hz, ⟨x', y', g1, g2, rfl⟩, hM'⟩
      refine .ret ⟨rfl, x', y', [], rfl, ⟨rfl, _, z, false, hl, g1, ?_, .own g2 (hpr z hz)⟩, hm' _ hM'⟩
      rcases hz with rfl | ⟨rfl, -⟩
      · exact .inr ⟨trivial, rfl⟩
      · exact .inl rfl

/-- **`future.cancel-write`** -/
theorem fOut_cancel (hbq : ValType.beqOpt t t = true) (hsw : F.sw = false) {as : Bool} (hws : F.ws = none ∨ as = true) {i : Nat} {a : CoreValType} (hh : hd i = some g) {b : Buffer} {snt : Option Val} :
    (fOut mk t F p mi (.busy b false) snt g h nd).Go K cn (fOut mk t F p mi (.busy b true) snt g h nd) M M hd s (· = g) hd id (cancelP false false t as [(a, i)]) := by
  refine ⟨rfl, .id, rfl, ?_⟩
  rintro V T tk l got x y hne rfl ⟨hg, l0, z, gone, hl, h1, h2, h3⟩ hm
  dsimp only [fOut] at *
  obtain ⟨i1, i2, i3, i5, i6, i7⟩ := h1.busy_e
  unfold cancelP
  refine u_arg (t := a) (v := i) rfl (u_hget (V := two V g h x y) (o := g) hh (t_endO hne ?_))
  unfold checkEnd
  refine u_trapIf (by simp [i1, i2, i3, hbq]) (u_trapIf (by simp [i5]) (u_trapIf (by simp [i7, hsw]) (u_trapIf ?_ ?_)))
  · rcases hws with h | h <;> simp [i6, h]
  refine UWP.bind ((f_cancel hne h1).mono ?_)
  rintro _ _ _ ⟨rfl, x', g1, rfl⟩
  exact .ret ⟨rfl, x', y, got h, rfl, ⟨hg, l0, z, gone, hl, g1, h2, h3⟩, by rw [upd_self rfl]; exact hm⟩

/-- **`future.drop-writable`**: 값이 건너갔거나 바깥이 버린 뒤에만 할 수 있다 -/
theorem fOut_drop (hbq : ValType.beqOpt t t = true) (ho : F.own = true) (hws : F.ws = none) {i : Nat} {a : CoreValType} (hh : hd i = some g) {snt : Option Val} (hal : ∀ v, snt = some v → al p v) :
    (fOut mk t F p mi .fin snt g h nd).Go K cn (fOutD mk al t g h nd) M M hd s (fun _ => True) (upd hd i none) (· - 1) (dropEndP false false t [(a, i)]) := by
  refine ⟨rfl, .id, rfl, ?_⟩
  rintro V T tk l got x y hne rfl ⟨hg, l0, z, gone, hl, h1, h2, h3⟩ hm
  dsimp only [fOut] at *
  obtain ⟨i1, i2, i3, i5, i6, i7⟩ := h1.rest_e (.inr rfl)
  have hxw : x.owned = true := by obtain ⟨_, _, _, _, _, rfl⟩ := h1.fe; exact ho
  have hz : z = snt := h2.elim id fun h => h.1.elim
  subst hz
  unfold dropEndP
  refine u_arg (t := a) (v := i) rfl (u_hrem (V := two V g h x y) (o := g) hh ?_)
  show UWP K cn _ _ _ _ (two { V with hd := upd V.hd i none, n := V.n - 1 } g h x y) _
  refine t_endO hne ?_
  unfold checkEnd
  refine u_trapIf (by simp [i1, i2, i3, hbq]) (u_trapIf (by simp [i5, i6]) (u_trapIf (by simp [i7 rfl]) ?_))
  cases h3 with
  | mine h3 => cases h1
  | gone h3 =>
    refine (f_drop (K := K) (r := false) (pb := .idle) (D := hR) hne hws h1 fun h => by cases h).mono ?_
    rintro _ _ _ ⟨rfl, x', y', g1, g2, g3, rfl⟩
    rw [if_pos rfl] at g3
    subst g3
    exact ⟨trivial, x', y', got h, rfl, ⟨hg, by simp [End.outside, g1, hxw], .inl h3⟩, by rw [upd_self rfl]; exact hm⟩
  | @own _ pb d w _ h3 h4 =>
    cases z with
    | none => cases h1
    | some v =>
      refine (f_drop (K := K) (r := false) (pb := pb) (D := hR) hne hws h1 fun _ => h3).mono ?_
      rintro _ _ _ ⟨rfl, x', y', g1, g2, g3, rfl⟩
      rw [if_neg (by decide)] at g3
      exact ⟨trivial, x', y', got h, rfl, ⟨hg, by simp [End.outside, g1, hxw], .inr ⟨⟨p, d, w⟩, v, pb, hl, g3, h4, hal v rfl⟩⟩, by rw [upd_self rfl]; exact hm⟩
end

/-! ## 태어나고 건너간다 -/

section
variable {Λ P : Type} {o e g h i j : Nat} {nd : List (Nat × (Option Λ → Prop))}

theorem fOut_born {mk : HF P → Λ} {t : Option ValType} {p : P} : (fOut mk t { ix := some j } p (some i) .idle none g h nd).S none [] (bornW false t h j) (bornR false t g i) :=
  ⟨rfl, none, none, false, rfl, .idle, .inl rfl, .mine .idle⟩

theorem sOut_born {mk : Hst P → Λ} {al : P → List Val → Prop} {t : ValType} {p : P} (ha : al p []) : (sOut mk al t { ix := some j } p (some i) none [] g h nd).S none [] (bornW true (some t) h j) (bornR true (some t) g i) :=
  ⟨rfl, false, [], none, rfl, .idle rfl, .mine, fun _ => ha⟩

/-- 읽는 끝을 아직 건네지 않았으면 명세의 장부는 비어 있다 -/
theorem fOut_mine {mk : HF P → Λ} {t : Option ValType} {F : Rd} {p : P} {pa : Ph} {snt : Option Val} {l got x y} (h : (fOut mk t F p (some i) pa snt g h nd).S l got x y) : l = none := by obtain ⟨-, _, _, _, h, -⟩ := h; exact h
theorem sOut_mine {mk : Hst P → Λ} {al : P → List Val → Prop} {t : ValType} {R : Rd} {p : P} {cur : Option (Buf × List Val)} {sent : List Val} {l got x y} (h : (sOut mk al t R p (some i) cur sent g h nd).S l got x y) : l = none := by obtain ⟨-, _, _, _, h, -⟩ := h; exact h

/-- 읽는 끝을 건넨다 (`chs_ret`의 `hS`) -/
theorem fOut_give {mk : HF P → Λ} {t : Option ValType} {F : Rd} {p : P} (hbq : ValType.beqOpt t t = true) {pa : Ph} {snt : Option Val} : ∀ l got x y, (fOut mk t F p (some i) pa snt g h nd).S l got x y →
    EndOk y false t ∧ (fOut mk t F p none pa snt g h nd).S (some (mk ⟨p, none, false⟩)) got x { y with owned := false, index := none } := by
  rintro l got x y ⟨hg, l0, z, gone, hl, h1, h2, h3⟩
  cases h3 with
  | mine h3 =>
    cases h3
    exact ⟨by simp [EndOk, fE, hbq], hg, some ⟨p, none, false⟩, none, false, rfl, h1, h2, .own .idle ⟨rfl, .inr ⟨rfl, rfl⟩⟩⟩

theorem sOut_give {mk : Hst P → Λ} {al : P → List Val → Prop} {t : ValType} {R : Rd} {p : P} (hbq : ValType.beqOpt (some t) (some t) = true) {cur : Option (Buf × List Val)} {sent : List Val} : ∀ l got x y, (sOut mk al t R p (some i) cur sent g h nd).S l got x y →
    EndOk y true (some t) ∧ (sOut mk al t R p none cur sent g h nd).S (some (mk ⟨p, [], none, false⟩)) got x { y with owned := false, index := none } := by
  rintro l got x y ⟨hg, gone, arr, l0, hl, h1, h2, h3⟩
  cases h2 with
  | mine => exact ⟨by simp [EndOk, hdE, hbq], hg, false, [], some ⟨p, [], none, false⟩, rfl, h1, .idle, h3⟩

/-- 인자로 오는 퓨처와 스트림 -/
def fInArg (mk : FLed → Λ) (t : Option ValType) (o e : Nat) : InCh Λ := ⟨fIn mk t { own := false, pm := true } .idle none o e, fun i => fIn mk t { ix := some i } .idle none o e⟩
def sInArg (mk : Led → Λ) (t : ValType) (o e : Nat) : InCh Λ := ⟨sIn mk t { own := false, pm := true } none [] o e, fun i => sIn mk t { ix := some i } none [] o e⟩

theorem fInArg_ok {mk : FLed → Λ} {t : Option ValType} : (fInArg mk t o e).Ok := by
  refine ⟨rfl, fun i => ?_⟩
  refine ⟨rfl, fIn_cb (by simp) (by simp), ?_⟩
  rintro l got x y ⟨l0, z, h1, -, h2, h3, h4, h5⟩
  refine ⟨l0, z, h1, (fun h => by simp [phI] at h), h2, h3, ?_, h5⟩
  have h4 : FS t true { own := false, pm := true } e .idle l0.closed z x := h4
  show FS t true { ix := some i } e .idle l0.closed z _
  generalize l0.closed = cl at h4 ⊢
  cases h4 with
  | idle => exact .idle
  | shut => exact .shut

theorem sInArg_ok {mk : Led → Λ} {t : ValType} : (sInArg mk t o e).Ok := by
  refine ⟨rfl, fun i => ?_⟩
  refine ⟨rfl, ⟨rfl, fun _ h => h, fun _ ⟨l1, h1, h2⟩ => ⟨l1, h1, h2.1, fun hc => by cases hc.1⟩, rfl⟩, ?_⟩
  rintro l got x y ⟨l0, h1, h2, h3⟩
  refine ⟨l0, h1, h2, ?_⟩
  cases h3 with
  | idle a b => exact .idle a rfl
  | shut a b => exact .shut a rfl
  | done a b => cases b

/-- 바깥이 쥐고 있던 읽는 끝을 건네기로 한다. 쉬고 있는 끝만 건넬 수 있다. -/
theorem fIn_pm {mk : FLed → Λ} {t : Option ValType} {l : Option Λ} {got : List Val} {x y : End} (hi : x.state = .IDLE) (h : (fIn mk t hR .idle none o e).S l got x y) : (fInArg mk t o e).c.S l got x y := by
  obtain ⟨l0, z, h1, h0, h2, h3, h4, h5⟩ := h
  refine ⟨l0, z, h1, (fun h => by simp [phI] at h), h2, h3, ?_, h5⟩
  have hs : phI hR .idle l0 = .idle := by
    have := (h4.st_idle hi).1
    exact this
  rw [hs] at h4
  show FS t true { own := false, pm := true } e .idle l0.closed z x
  generalize l0.closed = cl at h4 ⊢
  cases h4 with
  | idle => exact .idle
  | shut => exact .shut

theorem sIn_pm {mk : Led → Λ} {t : ValType} {l : Option Λ} {got : List Val} {x y : End} (hi : x.state = .IDLE) (h : (sIn mk t hR none [] o e).S l got x y) : (sInArg mk t o e).c.S l got x y := by
  obtain ⟨l0, h1, h2, h3⟩ := h
  refine ⟨l0, h1, h2, ?_⟩
  cases h3 with
  | idle a b => exact .idle a rfl
  | shut a b => exact .shut a rfl
  | done a b => cases hi
end

section
variable {E : Env0} {G : Type} [Sy G] {Λ : Type} {sts : (Nat → Option Λ) → E.C.W} {Os : Chan Λ → Prop} {cs : List (Chan Λ)} {c c' : Chan Λ} {W Wb : CW E.C G} {s : store} {M : (Nat → List Val) → store → Prop}

/-- 성분 쪽 끝을 보고 맨 앞 채널을 더 잘 아는 채널로 바꾼다 -/
theorem Chs.headI (h : Chs sts Os (c :: cs) Wb M W s) (ha : c'.a = c.a) (hb : Cb c c') (hS : ∀ l g x y, W.V.ob c.a = some (.send x) → c.S l g x y → c'.S l g x y) (hj : c.J = none := by rfl) : Chs sts Os (c' :: cs) Wb M W s := by
  obtain ⟨f, ob, got, os, h1, h2, h3, h4, h5, h6, hnl, h7, rfl⟩ := h
  obtain ⟨x, y, a1, a2, a3⟩ := (h4 c (List.mem_cons_self ..)).e hj
  have := chs_set (sts := sts) (Wb := Wb) (c' := c') (g' := got c.b) h1 h2 h3 (fun d hd => h4 d (List.mem_cons_of_mem _ hd)) h5 h6 hnl a1 a2 ha hb (hS _ _ _ _ a1 a3) h7.1 (by rw [upd_self rfl]; exact h7.2) { Wb.V with ob := ob } (two_eq (V := { Wb.V with ob := ob }) a1 a2).symm
  exact this
end
end Jeongbon.Assemble.React
