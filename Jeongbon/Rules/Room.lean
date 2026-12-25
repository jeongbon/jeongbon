import Jeongbon.Rules.Word

/-!
# 자리를 나누어 주는 단어 (무신뢰, design.md 8.12.2)

스레드마다 섀도 스택과 TLS의 자리를 나누어 주는 번호표 기계다. 원자 단어의 값 `v`가 "다음에 줄 번호"이고, 불변식은 아직 주지 않은
자리들의 칸 `P v`와 고스트 `G v`(지금까지 받은 표)를 갖는다. 원자 명령 하나로 번호를 받은 스레드가 자기 표를 내고 그 자리의 칸을
통째로 갖는다. `Cnt N`: 많아야 `N`장인 표. 표를 낸 스레드가 있다는 것에서 번호가 `N`을 넘지 않음이 나온다.
-/

namespace Jeongbon.Logic.Conc
open Jeongbon.Wasm Jeongbon.Wasm.ScDrf Relaxed RA Obl Jeongbon.Assemble Jeongbon.Rules Jeongbon.Elab
set_option linter.unusedSectionVars false

/-- 많아야 `N`장인 표 -/
structure Cnt (N : Nat) where
  n : Nat

instance cntRA {N : Nat} : RA (Cnt N) where
  op a b := ⟨a.n + b.n⟩
  unit := ⟨0⟩
  valid a := a.n ≤ N
  op_assoc _ _ _ := congrArg _ (Nat.add_assoc ..)
  op_comm _ _ := congrArg _ (Nat.add_comm ..)
  unit_op _ := congrArg _ (Nat.zero_add _)
  valid_op _ _ h := Nat.le_trans (Nat.le_add_right ..) h
  valid_unit := Nat.zero_le _

theorem cnt_all {N : Nat} : ∀ k, (allR (List.replicate k (⟨1⟩ : Cnt N))) = ⟨k⟩
  | 0 => rfl
  | k + 1 => by
    show (⟨1⟩ : Cnt N) ⊙ allR (List.replicate k ⟨1⟩) = _
    rw [cnt_all k]; exact congrArg _ (Nat.add_comm ..)

def roomK {A U : Type} [RA U] (y : ILoc) (Ok : Nat → Prop) (P : Nat → Nat × Nat → Bool) (G : Nat → U) : Meaning (GG A U) := fun f ri gi ki =>
  ki = (fun _ => none) ∧ Ok (yv y f) ∧ gi = (.none, G (yv y f)) ∧
    ∃ S', store.wf S' ∧ (∀ c, P (yv y f) c = true → (bval S' c.1 c.2).isSome) ∧ ri = hp (πD (P (yv y f))) S'

/-- 이름 `ι`가 위치 `y`에서 자리를 나누어 준다. 값이 `v`일 때 남은 칸이 `P v`이고 받은 표가 `G v`이다. -/
structure RoomAt {A U : Type} [RA U] (K : Nat → Meaning (GG A U)) (busy : Bz) (ι : Nat) (y : ILoc) (Ok : Nat → Prop) (P : Nat → Nat × Nat → Bool) (G : Nat → U) : Prop where
  hK : K ι = roomK y Ok P G
  hB : ∀ f, ¬ busy ι f
  off : ∀ v k, inY y k → P v (y.a, k) = false
  mem : ∀ v c, P v c = true → c.1 = y.a

/-- 자리를 받은 뒤의 자원 -/
def TR.room {S : ConcSpec} {U : Type} [RA U] (r : TR S.A U) (P : Nat → Nat × Nat → Bool) (v v' : Nat) (g : U) : TR S.A U :=
  { r with π := fun c => if P v c = true ∧ P v' c = false then some 1 else r.π c, g := g }

section
variable {S : ConcSpec} {U : Type} [RA U] {I : Impl} {K : Nat → Meaning (GG S.A U)} {busy : Bz}
  {ι : Nat} {y : ILoc} {Ok : Nat → Prop} {P : Nat → Nat × Nat → Bool} {G : Nat → U} {F : frame} {S0 : store} {l : List instr}
  {wr : List byte → Bool} {W : List byte → List byte} {L : List byte → List instr} {cb : Nat}

theorem astep_room (hW : RoomAt K busy ι y Ok P G) (h : AtF I F l y true wr W L) {c : Option Cls} {r : TR S.A U} (hp0 : LockPre r S0 y ι cb)
    (hπ : ∀ v c, P v c = true → r.π c = none) (hDin : ∀ v c, P v c = true → c.2 < (bytesOf S0 y.a).length)
    {Q : Option Cls → TR S.A U → state → List instr → Prop}
    (ok : ∀ S' bs, bs.length = y.len → (∀ b ∈ bs, byte.wf b) → Ok (ldv bs) → RA.valid (r.g ⊙ G (ldv bs)) → store.wf S' → Virt S0 S' → SameOut (P (ldv bs)) y S0 S' →
      sdepth (L bs) ≤ S.depth ∧ Ok (ldv (W bs)) ∧ (∀ c, P (ldv (W bs)) c = true → P (ldv bs) c = true) ∧
      ∃ g', Upd (r.g ⊙ G (ldv bs)) (g' ⊙ G (ldv (W bs))) ∧ Q none (r.room P (ldv bs) (ldv (W bs)) g') (.«%;%» S' F) (L bs)) :
    AStep S I K busy Q c r (.«%;%» S0 F) l := by
  refine ⟨ι, y, cb, true, wr, hp0.kn, h.aa, hp0.sh, h.al, h.pos, h.acc, (h.step S0 hp0.wf hp0.len).1, ?_⟩
  intro f0 ri gi ki hK hv1 hv2 S2 bs hV hw2 hsame hlen hrd S' f' l' hst
  have hrd := hrd rfl
  have hb2 : y.off + y.len ≤ (bytesOf S2 y.a).length := by rw [← virt_len hV]; exact hp0.len
  obtain ⟨e1, e2, hw3⟩ := (h.step S2 hw2 hb2).2 _ _ hst
  rw [slice_eq hb2 hlen hrd] at e1 e2 hw3
  injection e1 with e1 e3; subst e1; subst e3; subst e2
  have hsh2 : Shr S2 y.a := (shr_virt hV).2 hp0.sh
  have hbw : ∀ b ∈ bs, byte.wf b := by rw [← slice_eq hb2 hlen hrd]; exact slice_wf hw2
  have hWl := h.wlen bs hlen
  have hV2 : Virt S2 (putB S2 y.a y.off (W bs)) := putB_virt hsh2 (by rw [hWl]; exact hb2)
  have hv0 : yv y f0 = ldv bs := yv_ldv hlen fun i hi => (hrd i hi).2
  have hout : ∀ a k, ¬ (a = y.a ∧ inY y k) → bval (putB S2 y.a y.off (W bs)) a k = bval S0 a k := fun a k hh => by
    rw [putB_out (by rw [hWl]; exact hb2) (by rw [hWl]; exact h.pos) (by rw [hWl]; exact hh)]; exact hsame a k hh
  have hin : ∀ i, i < y.len → bval (putB S2 y.a y.off (W bs)) y.a (y.off + i) = ((W bs)[i]?).map byteVal := fun i hi =>
    putB_in (by rw [hWl]; exact hb2) (by rw [hWl]; exact hi)
  refine ⟨hV2, ?_⟩
  generalize hS1 : putB S2 y.a y.off (W bs) = S1 at hV2 hout hin hw3 ⊢
  let f1 : Nat → Nat := fun k => (bval S1 y.a k).getD 0
  have hf1 : ∀ k, inY y k → bval S1 y.a k = some (f1 k) := fun k hk => by
    obtain ⟨v, hv⟩ := bval_of_lt (S := S1) (a := y.a) (k := k) (by rw [← virt_len hV2]; have := hk.2; omega)
    simp only [f1, hv, Option.getD_some]
  have hvw : yv y f1 = ldv (W bs) := yv_ldv hWl fun i hi => by
    rw [← hin i hi]; exact hf1 _ ⟨by omega, by omega⟩
  have hV1 : Virt S0 S1 := virt_trans hV hV2
  rw [hW.hK] at hK
  obtain ⟨rfl, hok, rfl, S3, hw4, hsm, rfl⟩ := hK
  rw [hv0] at hok hsm hv1 hv2 ⊢
  generalize hD : P (ldv bs) = D at hsm hv1 ok ⊢
  have hDπ : ∀ c, D c = true → r.π c = none := by rw [← hD]; exact hπ _
  have hDl : ∀ c, D c = true → c.2 < (bytesOf S0 y.a).length := by rw [← hD]; exact hDin _
  have hDm : ∀ c, D c = true → c.1 = y.a := by rw [← hD]; exact hW.mem _
  have hshD : ∀ a k q v, hp (πD D) S3 (a, k) = .own q v → Shr S1 a := fun a k q v hh => by
    have h1 := (hp_own hh).1
    unfold πD at h1; split at h1
    · rename_i hd; rw [show a = y.a from hDm _ hd]; exact (shr_virt hV1).2 hp0.sh
    · cases h1
  have hpb := putR_bval' (S := S1) (h := hp (πD D) S3) hshD
  have hw5 : store.wf (putR S1 (hp (πD D) S3)) := putR_wf hw3 fun a k q v hh => bval_256 hw4 (hp_own hh).2
  have hbD : ∀ a k, D (a, k) = true → bval (putR S1 (hp (πD D) S3)) a k = bval S3 a k := fun a k hd => by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (hsm _ hd)
    rw [hpb, hp_some (q := 1) (by simp [πD, hd]) hv]
    have e := hDm _ hd
    simp only at e; subst e
    obtain ⟨w, hw⟩ := bval_of_lt (S := S1) (a := y.a) (k := k) (by rw [← virt_len hV1]; exact hDl _ hd)
    rw [hw, hv]; rfl
  have hbN : ∀ a k, D (a, k) = false → bval (putR S1 (hp (πD D) S3)) a k = bval S1 a k := fun a k hd => by
    rw [hpb]
    have : hp (πD D) S3 (a, k) = .none := by unfold hp; simp [πD, hd]
    rw [this]; cases bval S1 a k <;> rfl
  have hvR : Virt S0 (putR S1 (hp (πD D) S3)) := virt_trans hV1 (putR_virt _ _)
  have hy : ∀ a k, r.π (a, k) ≠ none → ¬ (a = y.a ∧ inY y k) := fun a k h1 h2 => h1 (by rw [h2.1]; exact hp0.πy k h2.2)
  have hnb : ∀ f, ¬ Busy busy ι y f := fun f ⟨f', _, h⟩ => hW.hB f' h
  have hold : ∀ a k q, r.π (a, k) = some q → D (a, k) = false ∧ bval (putR S1 (hp (πD D) S3)) a k = bval S0 a k := fun a k q hq => by
    have hd' : D (a, k) = false := by
      cases hd' : D (a, k) with
      | false => rfl
      | true => rw [hDπ _ hd'] at hq; cases hq
    exact ⟨hd', (hbN a k hd').trans (hout a k (hy a k (by rw [hq]; simp)))⟩
  obtain ⟨hd, hok', hsub, g', hug, hQ⟩ := ok _ bs hlen hbw hok hv2.2 hw5 hvR fun a k h1 h2 => (hbN a k (by rw [← hD]; exact h1)).trans (hout a k h2)
  rw [hD] at hsub
  generalize hD' : P (ldv (W bs)) = D' at hsub hQ
  refine ⟨r.room P (ldv bs) (ldv (W bs)) g', f1, hp (πD D') (putR S1 (hp (πD D) S3)), (.none, G (ldv (W bs))), fun _ => none, ?_, .inr ⟨none, .inl rfl, .inl hd, hQ⟩⟩
  have hroom : ∀ c, (r.room P (ldv bs) (ldv (W bs)) g').π c = if D c = true ∧ D' c = false then some 1 else r.π c := fun c => by
    unfold TR.room; simp only [hD, hD']
  refine { val := hf1, fh := ?_, fi := ?_, kn := fun _ _ h => .inl h, kni := fun _ _ h => (nomatch h), nw := fun h => ?_, nr := fun h => (nomatch h), uh := ?_, ug := ?_, mean := ?_, lin := .inl ⟨rfl, ?_⟩, bsy := fun h => absurd h (hnb _), hld := fun i _ h => h, shr := ?_, dbt := fun h => .inr (h.resolve_left fun ⟨f', _, h1⟩ => hW.hB f' (busy.cb _ _ h1)), dho := fun i _ h => h }
  · intro a k q v hh
    obtain ⟨h1, h2⟩ := hp_own hh
    rw [hroom] at h1
    split at h1
    · rename_i hd'; cases h1
      rw [hbD a k hd'.1] at h2
      exact .inr ⟨rfl, 1, hp_some (by simp [πD, hd'.1]) h2⟩
    · rw [(hold a k q h1).2] at h2
      exact .inl ⟨q, hp_some h1 h2⟩
  · intro a k q v hh
    obtain ⟨h1, h2⟩ := hp_own hh
    unfold πD at h1; split at h1
    · rename_i hd'
      rw [hbD a k (hsub _ hd')] at h2
      exact .inr ⟨rfl, 1, hp_some (by simp [πD, hsub _ hd']) h2⟩
    · cases h1
  · refine ⟨fun a k q v hh => ?_, fun _ _ h => (nomatch h)⟩
    obtain ⟨h1, h2⟩ := hp_own hh
    unfold πD at h1; split at h1
    · rename_i hd'; cases h1
      rw [hbD a k (hsub _ hd')] at h2
      exact ⟨1, hp_some (by simp [πD, hsub _ hd']) h2, Rat.le_refl⟩
    · cases h1
  · have : hp r.π S0 ⊙ hp (πD D) S3 = hp (r.room P (ldv bs) (ldv (W bs)) g').π (putR S1 (hp (πD D) S3)) ⊙ hp (πD D') (putR S1 (hp (πD D) S3)) := by
      funext ⟨a, k⟩
      show CellR.op (hp r.π S0 (a, k)) (hp (πD D) S3 (a, k)) = CellR.op (hp _ _ (a, k)) (hp _ _ (a, k))
      cases hd1 : D (a, k) with
      | true =>
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (hsm _ hd1)
        have e1 : hp r.π S0 (a, k) = .none := by unfold hp; simp [hDπ _ hd1]
        rw [e1, hp_some (q := 1) (π := πD D) (by simp [πD, hd1]) hv]
        cases hd2 : D' (a, k) with
        | true =>
          rw [hp_some (q := 1) (v := v) (π := πD D') (by simp [πD, hd2]) ((hbD a k hd1).trans hv)]
          have e2 : hp (r.room P (ldv bs) (ldv (W bs)) g').π (putR S1 (hp (πD D) S3)) (a, k) = .none := by
            unfold hp; rw [hroom]; simp [hd2, hDπ _ hd1]
          rw [e2]
        | false =>
          rw [hp_some (q := 1) (v := v) (π := (r.room P (ldv bs) (ldv (W bs)) g').π) (by rw [hroom]; simp [hd1, hd2]) ((hbD a k hd1).trans hv)]
          have e2 : hp (πD D') (putR S1 (hp (πD D) S3)) (a, k) = .none := by unfold hp; simp [πD, hd2]
          rw [e2]; rfl
      | false =>
        have hd2 : D' (a, k) = false := by
          cases hd2 : D' (a, k) with
          | false => rfl
          | true => rw [hsub _ hd2] at hd1; cases hd1
        have e1 : hp (πD D) S3 (a, k) = .none := by unfold hp; simp [πD, hd1]
        have e2 : hp (πD D') (putR S1 (hp (πD D) S3)) (a, k) = .none := by unfold hp; simp [πD, hd2]
        rw [e1, e2, CellR.op_none, CellR.op_none]
        have h9 : (r.room P (ldv bs) (ldv (W bs)) g').π (a, k) = r.π (a, k) := by rw [hroom]; simp [hd1]
        cases hπ' : r.π (a, k) with
        | none => unfold hp; simp [h9, hπ']
        | some q => exact hp_eq h9.symm (hold a k q hπ').2.symm
    show Upd (hp r.π S0 ⊙ hp (πD D) S3) _
    rw [this]; exact Upd.refl _
  · rintro ⟨x1, x2⟩ ⟨h1, h2⟩
    exact ⟨h1, hug x2 h2⟩
  · rw [hW.hK]
    refine ⟨rfl, by rw [hvw]; exact hok', by rw [hvw], _, hw5, fun c hc => ?_, by rw [hvw, hD']⟩
    rw [hvw, hD'] at hc
    rw [hbD c.1 c.2 (hsub _ hc)]; exact hsm _ (hsub _ hc)
  · rintro b (hb | hb)
    · exact .inl hb
    · cases hb
  · intro a k q hq
    rw [hroom] at hq; split at hq
    · rename_i hd'; rw [show a = y.a from hDm _ hd'.1]; exact hp0.sh
    · exact hp0.πs a k q hq

variable {kp : Prop} {Φ : TR S.A U → state → List instr → Prop} {c : Option Cls} {r : TR S.A U} {f0 f g : frame} {E : Cx} {n dp : Nat} {b : List instr}
  {b' : Nat → List instr} {x : idx} {k : Nat}

/-- **번호를 하나 받는다**: 읽은 번호 `w`에서 다음 번호 `vw w`로. 두 번호 사이의 칸을 갖게 된다. -/
theorem tw_room {vw : Nat → Nat} (hW : RoomAt K busy ι y Ok P G) (hv : AtV I f0 (plug E [.«FRAME_%{%}%» n f b]) y vw (fun w => plug E [.«FRAME_%{%}%» n f (b' w)]))
    (hE : CxFits E dp S.depth) (hz : state.wf (.«%;%» S0 f)) (hx : maddr g x = some y.a) (hkn : r.kn ι = some (y, cb))
    (hsh : Shr S0 y.a) (hb : y.off + y.len ≤ (smbytes S0 g.MODULE x).length)
    (πy : ∀ i, inY y i → r.π (y.a, i) = none) (πs : ∀ a k q, r.π (a, k) = some q → Shr S0 a) (πP : ∀ v c, P v c = true → r.π c = none)
    (hDin : ∀ v c, P v c = true → c.2 < (smbytes S0 g.MODULE x).length) (hd : ∀ w, sdepth (b' w) + 1 ≤ dp)
    (ok : ∀ S' w, Ok w → RA.valid (r.g ⊙ G w) → w < 2 ^ (8 * y.len) → state.wf (.«%;%» S' f) → Virt S0 S' → SameOut (P w) y S0 S' →
      (smbytes S' g.MODULE x).length = (smbytes S0 g.MODULE x).length → Shr S' y.a →
      Ok (vw w) ∧ (∀ c, P (vw w) c = true → P w c = true) ∧ ∃ g', Upd (r.g ⊙ G w) (g' ⊙ G (vw w)) ∧
        TW S I K busy kp Φ none (r.room P w (vw w) g') (.«%;%» S' f0) (plug E [.«FRAME_%{%}%» n f (b' w)])) :
    TW S I K busy kp Φ c r (.«%;%» S0 f0) (plug E [.«FRAME_%{%}%» n f b]) := by
  have hS : store.wf S0 := by cases hz; assumption
  have hf : frame.wf f := by cases hz; assumption
  rw [smbytes_bytesOf hx] at hb hDin
  obtain ⟨wr, W, L, hat, hWR⟩ := hv
  refine tw_atom (astep_room (cb := cb) hW hat ⟨hkn, hS, hsh, hb, πy, πs⟩ πP hDin ?_)
  intro S' bs h1 h2 h3 h4 h5 h6 h7
  obtain ⟨e1, e2⟩ := hWR bs h1 h2
  have hlt : ldv bs < 2 ^ (8 * y.len) := by have := byteList_ldv h2; rwa [h1] at this
  have hlen : (smbytes S' g.MODULE x).length = (smbytes S0 g.MODULE x).length := by
    rw [smbytes_bytesOf hx, smbytes_bytesOf hx]; exact (virt_len h6 _).symm
  simp only [e1, e2]
  exact ⟨hE.dep _ (by simpa [sdepth] using hd _), ok S' (ldv bs) h3 h4 hlt (.«%;%» h5 hf) h6 h7 hlen ((shr_virt h6).2 hsh)⟩

/-- 시작 함수가 끝날 때 자리를 나누어 주는 단어를 세운다 -/
theorem splits_room {Ys : List (Nat × ILoc)} {π : Perm} {fv : Nat → Nat} {gg : U} {tg : ExR S.A} (hW : RoomAt K busy ι y Ok P G) (hS : store.wf S0)
    (hy : ∀ i, inY y i → π (y.a, i) = some 1 ∧ bval S0 y.a i = some (fv i)) (hok : Ok (yv y fv))
    (hD : ∀ c, P (yv y fv) c = true → π c = some 1 ∧ (bval S0 c.1 c.2).isSome)
    (h : Splits K busy Ys (hp (fun c => open Classical in if P (yv y fv) c = true ∨ (c.1 = y.a ∧ inY y c.2) then none else π c) S0) ((tg, gg) : GG S.A U)) :
    Splits K busy ((ι, y) :: Ys) (hp π S0) ((tg, gg ⊙ G (yv y fv)) : GG S.A U) := by
  have hoff := hW.off (yv y fv)
  generalize hPv : P (yv y fv) = D at hD h hoff
  refine ⟨fv, _, hp (πD D) S0, _, (.none, G (yv y fv)), fun i hi => hp_some (hy i hi).1 (hy i hi).2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h⟩
  · refine .trans (b := (hp (fun c => open Classical in if D c = true ∨ (c.1 = y.a ∧ inY y c.2) then none else π c) S0 ⊙ hp (πD D) S0) ⊙
      hp (fun c => open Classical in if c.1 = y.a ∧ inY y c.2 then π c else none) S0) ?_ ?_
    · refine (?_ : hp π S0 = _) ▸ Upd.refl _
      funext ⟨a, i⟩
      show _ = CellR.op (CellR.op (hp _ S0 (a, i)) (hp _ S0 (a, i))) (hp _ S0 (a, i))
      by_cases h1 : D (a, i) = true
      · have h2 : ¬ (a = y.a ∧ inY y i) := fun ⟨e, h2⟩ => by subst e; rw [hoff i h2] at h1; cases h1
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (hD _ h1).2
        rw [hp_some (hD _ h1).1 hv]
        simp [hp, πD, h1, h2, hv, CellR.op]
      · by_cases h2 : a = y.a ∧ inY y i
        · obtain ⟨rfl, h2⟩ := h2
          obtain ⟨h3, h4⟩ := hy i h2
          simp [hp, πD, h1, h2, h3, h4, CellR.op]
        · simp only [hp, πD, h1, h2]
          cases π (a, i) <;> cases bval S0 a i <;> simp [CellR.op]
    · have := Upd.frame (hp (fun c => open Classical in if D c = true ∨ (c.1 = y.a ∧ inY y c.2) then none else π c) S0 ⊙ hp (πD D) S0)
        (Logic.Conc.upd_unit (hp (fun c => open Classical in if c.1 = y.a ∧ inY y c.2 then π c else none) S0))
      rw [unit_op, op_comm] at this
      exact this
  · refine (?_ : ((tg, gg ⊙ G (yv y fv)) : GG S.A U) = ((tg, gg) : GG S.A U) ⊙ (ExR.none, G (yv y fv))) ▸ Upd.refl _
    show _ = ((tg ⊙ (RA.unit : ExR S.A), gg ⊙ G (yv y fv)) : GG S.A U)
    rw [op_unit]
  · intro a i q v h1
    obtain ⟨h2, h3⟩ := hp_own h1
    split at h2
    · cases h2
    · exact ⟨q, hp_some h2 h3⟩
  · intro a i q v h1
    obtain ⟨h2, h3⟩ := hp_own h1
    unfold πD at h2
    split at h2
    · exact ⟨1, hp_some (hD _ ‹_›).1 h3⟩
    · cases h2
  · intro i hi
    exact ⟨by unfold hp; simp [hi], by unfold hp; simp [πD, hoff i hi]⟩
  · rw [hW.hK]
    exact ⟨rfl, hok, rfl, S0, hS, fun c hc => (hD c (by rw [← hPv]; exact hc)).2, by rw [hPv]⟩
  · rintro ⟨f', _, h⟩; exact hW.hB f' h
  · rintro b' (h1 | h1)
    · exact h1
    · cases h1

end
end Jeongbon.Logic.Conc
