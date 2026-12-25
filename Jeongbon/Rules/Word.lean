import Jeongbon.Rules.LockRun

/-!
# 공유하는 단어 (무신뢰, design.md 8.12)

락 없이 원자 명령 하나로 읽고 고치는 자리다. 불변식 `R g v`는 자리의 값 `v`와 추상 상태의 열쇠 `g`를 잇는다: 세는 수라면
`g = some a`이고 `v = a`, 한 번 세우고 다시는 바뀌지 않는 깃발이라면 `g = none`이고 `v`가 그 값이다. 불변식은 원자 명령의
앞뒤에서만 열리고 닫히며 아무도 빌려 가지 않는다. `tw_shared`: 값 `w`를 읽고 `vw w`를 쓰는 원자 명령 하나이고, 그 순간 호출이
일어난 것으로 할 수 있다(`LinW`).
-/

namespace Jeongbon.Logic.Conc
open Jeongbon.Wasm Jeongbon.Wasm.ScDrf Relaxed RA Obl Jeongbon.Assemble Jeongbon.Rules Jeongbon.Elab
set_option linter.unusedSectionVars false

def wordK {A U : Type} [RA U] (y : ILoc) (R : Option A → Nat → Prop) : Meaning (GG A U) := fun f ri gi ki =>
  ki = (fun _ => none) ∧ ri = RA.unit ∧ ∃ g, R g (yv y f) ∧ gi = (tokG g, RA.unit)

/-- 이름 `ι`가 위치 `y`의 공유 단어다 -/
structure WordAt {A U : Type} [RA U] (K : Nat → Meaning (GG A U)) (busy : Bz) (ι : Nat) (y : ILoc) (R : Option A → Nat → Prop) : Prop where
  hK : K ι = wordK y R
  hB : ∀ f, ¬ busy ι f

/-- 이 순간 호출이 일어난 것으로 하거나 그대로 둔다 -/
def LinW (S : ConcSpec) (g g' : Option S.A) (st st' : CallSt) : Prop :=
  (st' = st ∧ g' = g) ∨ ∃ a nm args vs, g = some a ∧ st = .pend nm args ∧ S.ok a nm args vs ∧ st' = .done vs ∧ g' = some (S.next a nm args vs)

section
variable {S : ConcSpec} {U : Type} [RA U] {I : Impl} {K : Nat → Meaning (GG S.A U)} {busy : Bz}
  {ι : Nat} {y : ILoc} {R : Option S.A → Nat → Prop} {F : frame} {S0 : store} {l : List instr}
  {wr : List byte → Bool} {W : List byte → List byte} {L : List byte → List instr} {cb : Nat}

theorem astep_shared (hW : WordAt K busy ι y R) (h : AtF I F l y true wr W L) {c : Option Cls} {r : TR S.A U} (hp0 : LockPre r S0 y ι cb)
    {Q : Option Cls → TR S.A U → state → List instr → Prop}
    (ok : ∀ S' bs g, bs.length = y.len → (∀ b ∈ bs, byte.wf b) → R g (ldv bs) → store.wf S' → Virt S0 S' → SameOut (fun _ => false) y S0 S' →
      sdepth (L bs) ≤ S.depth ∧ ∃ g' st', LinW S g g' r.st st' ∧ R g' (ldv (W bs)) ∧ Q none { r with st := st' } (.«%;%» S' F) (L bs)) :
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
  obtain ⟨rfl, rfl, g, hg, rfl⟩ := hK
  rw [hv0] at hg
  have hpb := putR_bval' (S := S1) (h := (RA.unit : SHeap)) (fun _ _ _ _ h => by cases h)
  have hbN : ∀ a k, bval (putR S1 RA.unit) a k = bval S1 a k := fun a k => by
    rw [hpb]; cases bval S1 a k <;> rfl
  have hvR : Virt S0 (putR S1 RA.unit) := virt_trans hV1 (putR_virt _ _)
  have hw5 : store.wf (putR S1 RA.unit) := putR_wf hw3 fun _ _ _ _ h => by cases h
  have hy : ∀ a k, r.π (a, k) ≠ none → ¬ (a = y.a ∧ inY y k) := fun a k h1 h2 => h1 (by rw [h2.1]; exact hp0.πy k h2.2)
  have hnb : ∀ f, ¬ Busy busy ι y f := fun f ⟨f', _, h⟩ => hW.hB f' h
  have hπe : hp r.π (putR S1 RA.unit) = hp r.π S0 := by
    funext ⟨a, k⟩
    cases hπ' : r.π (a, k) with
    | none => unfold hp; simp [hπ']
    | some q => exact hp_eq rfl ((hbN a k).trans (hout a k (hy a k (by rw [hπ']; simp))))
  obtain ⟨hd, g', st', hl, hR, hQ⟩ := ok (putR S1 RA.unit) bs g hlen hbw hg hw5 hvR fun a k _ h2 => (hbN a k).trans (hout a k h2)
  have hnt : ∀ {a}, g = some a → r.tok = none := fun {a} e => by
    subst e
    cases ht : r.tok with
    | none => rfl
    | some b => rw [ht] at hv2; exact hv2.1.elim
  refine ⟨{ r with st := st' }, f1, RA.unit, (tokG g', RA.unit), fun _ => none, ?_, .inr ⟨none, .inl rfl, .inl hd, hQ⟩⟩
  refine { val := hf1, fh := ?_, fi := fun _ _ _ _ h => (nomatch h), kn := fun _ _ h => .inl h, kni := fun _ _ h => (nomatch h), nw := fun _ => ⟨fun _ _ _ _ h => (nomatch h), fun _ _ h => (nomatch h)⟩, nr := fun h => (nomatch h), uh := ?_, ug := ?_, mean := ?_, lin := ?_, bsy := fun h => (hnb _ h).elim, hld := fun i _ h => h, shr := hp0.πs, dbt := fun h => .inr (h.resolve_left fun h => hnb _ (cont_busy h)), dho := fun _ _ h => h }
  · show FromL _ _ _ (hp r.π _); rw [hπe]; exact fun _ _ q _ h => .inl ⟨q, h⟩
  · show Upd _ (hp r.π _ ⊙ _); rw [hπe]; exact Upd.refl _
  · rcases hl with ⟨-, rfl⟩ | ⟨a, nm, args, vs, rfl, -, -, -, rfl⟩
    · exact Upd.refl _
    · show Upd (((tokG r.tok, r.g) : GG S.A U) ⊙ (tokG (some a), RA.unit)) (((tokG r.tok, r.g) : GG S.A U) ⊙ (tokG (some _), RA.unit))
      rw [hnt rfl]
      rintro ⟨f1, f2⟩ ⟨h1, h2⟩
      constructor
      · cases f1 with
        | none => trivial
        | _ => exact h1.elim
      · exact h2
  · rw [hW.hK]; exact ⟨rfl, rfl, g', by rw [hvw]; exact hR, rfl⟩
  · rcases hl with ⟨h1, rfl⟩ | ⟨a, nm, args, vs, rfl, h1, h2, h3, rfl⟩
    · exact .inl ⟨h1, fun b h => h⟩
    · refine .inr ⟨a, nm, args, vs, .inr rfl, h1, h2, h3, fun b hb => ?_⟩
      rcases hb with hb | hb
      · rw [show r.tok = none from hnt rfl] at hb; cases hb
      · injection hb with hb; exact hb.symm

variable {kp : Prop} {Φ : TR S.A U → state → List instr → Prop} {c : Option Cls} {r : TR S.A U} {f0 f g : frame} {E : Cx} {n dp : Nat} {b : List instr}
  {b' : Nat → List instr} {x : idx} {vw : Nat → Nat}

/-- **공유 단어에 하는 원자 명령 하나** -/
theorem tw_shared (hW : WordAt K busy ι y R) (hv : AtV I f0 (plug E [.«FRAME_%{%}%» n f b]) y vw (fun w => plug E [.«FRAME_%{%}%» n f (b' w)]))
    (hE : CxFits E dp S.depth) (hz : state.wf (.«%;%» S0 f)) (hx : maddr g x = some y.a) (hkn : r.kn ι = some (y, cb))
    (hsh : Shr S0 y.a) (hb : y.off + y.len ≤ (smbytes S0 g.MODULE x).length)
    (πy : ∀ i, inY y i → r.π (y.a, i) = none) (πs : ∀ a k q, r.π (a, k) = some q → Shr S0 a) (hd : ∀ w, sdepth (b' w) + 1 ≤ dp)
    (ok : ∀ S' w u, R u w → w < 2 ^ (8 * y.len) → state.wf (.«%;%» S' f) → Virt S0 S' → SameOut (fun _ => false) y S0 S' →
      (smbytes S' g.MODULE x).length = (smbytes S0 g.MODULE x).length → Shr S' y.a →
      ∃ u' st', LinW S u u' r.st st' ∧ R u' (vw w) ∧ TW S I K busy kp Φ none { r with st := st' } (.«%;%» S' f0) (plug E [.«FRAME_%{%}%» n f (b' w)])) :
    TW S I K busy kp Φ c r (.«%;%» S0 f0) (plug E [.«FRAME_%{%}%» n f b]) := by
  have hS : store.wf S0 := by cases hz; assumption
  have hf : frame.wf f := by cases hz; assumption
  rw [smbytes_bytesOf hx] at hb
  obtain ⟨wr, W, L, hat, hWR⟩ := hv
  refine tw_atom (astep_shared (cb := cb) hW hat ⟨hkn, hS, hsh, hb, πy, πs⟩ ?_)
  intro S' bs u h1 h2 h3 h4 h5 h6
  obtain ⟨e1, e2⟩ := hWR bs h1 h2
  have hlt : ldv bs < 2 ^ (8 * y.len) := by have := byteList_ldv h2; rwa [h1] at this
  have hlen : (smbytes S' g.MODULE x).length = (smbytes S0 g.MODULE x).length := by
    rw [smbytes_bytesOf hx, smbytes_bytesOf hx]; exact (virt_len h5 _).symm
  simp only [e1, e2]
  exact ⟨hE.dep _ (by simpa [sdepth] using hd _), ok S' (ldv bs) u h3 hlt (.«%;%» h4 hf) h5 h6 hlen ((shr_virt h5).2 hsh)⟩

/-- 시작 함수가 끝날 때 공유 단어 하나를 세운다. 남은 칸은 뒤의 불변식들이 쓴다. -/
theorem splits_word {Ys : List (Nat × ILoc)} {y : ILoc} {π : Perm} {u : Option S.A} {fv : Nat → Nat} {gg : U} {tg tg' : ExR S.A} (hW : WordAt K busy ι y R)
    (hy : ∀ i, inY y i → π (y.a, i) = some 1 ∧ bval S0 y.a i = some (fv i)) (hR : R u (yv y fv)) (ht : (u = none ∧ tg' = tg) ∨ (tg' = .none ∧ tg = tokG u))
    (h : Splits K busy Ys (hp (fun c => open Classical in if c.1 = y.a ∧ inY y c.2 then none else π c) S0) ((tg', gg) : GG S.A U)) :
    Splits K busy ((ι, y) :: Ys) (hp π S0) ((tg, gg) : GG S.A U) := by
  have hg : ((tg, gg) : GG S.A U) = ((tg', gg) : GG S.A U) ⊙ (tokG u, RA.unit) := by
    rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (op_unit (a := ((tg', gg) : GG S.A U))).symm
    · show _ = ((ExR.none ⊙ tokG u, gg ⊙ RA.unit) : GG S.A U)
      rw [op_unit]; cases u <;> rfl
  refine ⟨fv, _, RA.unit, _, (tokG u, RA.unit), fun i hi => hp_some (hy i hi).1 (hy i hi).2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h⟩
  · refine .trans (b := (hp (fun c => open Classical in if c.1 = y.a ∧ inY y c.2 then none else π c) S0 ⊙ (RA.unit : SHeap)) ⊙
      hp (fun c => open Classical in if c.1 = y.a ∧ inY y c.2 then π c else none) S0) ?_ ?_
    · refine (?_ : hp π S0 = _) ▸ Upd.refl _
      rw [op_unit]
      funext ⟨a, i⟩
      show _ = CellR.op (hp _ S0 (a, i)) (hp _ S0 (a, i))
      by_cases h2 : a = y.a ∧ inY y i
      · simp only [hp, h2, and_self, if_true]
        cases π (y.a, i) <;> cases bval S0 y.a i <;> simp [CellR.op]
      · simp only [hp, h2]
        cases π (a, i) <;> cases bval S0 a i <;> simp [CellR.op]
    · have := Upd.frame (hp (fun c => open Classical in if c.1 = y.a ∧ inY y c.2 then none else π c) S0 ⊙ (RA.unit : SHeap))
        (Logic.Conc.upd_unit (hp (fun c => open Classical in if c.1 = y.a ∧ inY y c.2 then π c else none) S0))
      rw [unit_op, op_comm] at this
      exact this
  · rw [hg]; exact Upd.refl _
  · intro a i q v h1
    obtain ⟨h2, h3⟩ := hp_own h1
    split at h2
    · cases h2
    · exact ⟨q, hp_some h2 h3⟩
  · intro a i q v h1; cases h1
  · intro i hi
    exact ⟨by unfold hp; simp [hi], rfl⟩
  · rw [hW.hK]; exact ⟨rfl, rfl, u, hR, rfl⟩
  · rintro ⟨f', _, h⟩; exact hW.hB f' h
  · intro b' h1
    rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases h1 with h1 | h1
      · exact h1
      · cases h1
    · rcases h1 with h1 | h1
      · cases h1
      · exact h1

end
end Jeongbon.Logic.Conc
