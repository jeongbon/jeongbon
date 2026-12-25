import Jeongbon.Logic.SeesStep
import Jeongbon.Logic.ThreadStep
import Jeongbon.Logic.DeepStep

/-!
# 인스턴스마다의 시야 (무신뢰, design.md 8.12 스레드마다의 인스턴스)

스레드마다 인스턴스가 따로 있으면 실제 저장소 `A`에는 여러 인스턴스의 전역과 표가 함께 있고, 남의 것은 언제든 변한다.
스레드의 가상 저장소 `V`는 자기 인스턴스 `mi`의 부분만 실제와 같다(`Vs mi A V`). 다리는 `pm A.MEMS V`다: 메모리는 실제의 것,
나머지는 `V`의 것. 실제 스텝을 거기로 옮기면(`vs_real`) 지금까지의 논증(`Virt`)이 그대로 이어진다.
-/

namespace Jeongbon.Logic.Conc
open Jeongbon.Wasm Jeongbon.Wasm.ScDrf Relaxed
set_option linter.unusedSectionVars false

/-- 메모리의 모양이 같다: 개수, 타입, 길이 -/
def MV (M M' : List meminst) : Prop :=
  M.length = M'.length ∧ ∀ (a : Nat) (m m' : meminst), M[a]? = some m → M'[a]? = some m' → m.TYPE = m'.TYPE ∧ m.BYTES.length = m'.BYTES.length

def AllSh (M : List meminst) : Prop := ∀ m ∈ M, isShared m = true

theorem MV.symm {M M' : List meminst} (h : MV M M') : MV M' M :=
  ⟨h.1.symm, fun a m m' h1 h2 => ⟨((h.2 a m' m h2 h1).1).symm, ((h.2 a m' m h2 h1).2).symm⟩⟩

theorem MV.refl (M : List meminst) : MV M M := ⟨rfl, fun a m m' h1 h2 => by rw [h1] at h2; cases h2; exact ⟨rfl, rfl⟩⟩

theorem MV.trans {M M' M'' : List meminst} (h : MV M M') (h' : MV M' M'') : MV M M'' := by
  refine ⟨h.1.trans h'.1, fun a m m'' h1 h2 => ?_⟩
  have hl : a < M'.length := by rw [← h.1]; exact (List.getElem?_eq_some_iff.mp h1).1
  have e := List.getElem?_eq_getElem hl
  exact ⟨(h.2 a _ _ h1 e).1.trans (h'.2 a _ _ e h2).1, (h.2 a _ _ h1 e).2.trans (h'.2 a _ _ e h2).2⟩

theorem _root_.Jeongbon.Logic.Virt.mv {B S : store} (h : Virt B S) : MV B.MEMS S.MEMS := ⟨h.len, fun a m m' h1 h2 => ⟨(h.ty a m m' h1 h2).1, (h.ty a m m' h1 h2).2.1⟩⟩

theorem AllSh.mv {M M' : List meminst} (hs : AllSh M) (h : MV M M') : AllSh M' := by
  intro m hm
  obtain ⟨a, ha⟩ := List.mem_iff_getElem?.1 hm
  have hl : a < M.length := by rw [h.1]; exact (List.getElem?_eq_some_iff.mp ha).1
  have e := List.getElem?_eq_getElem hl
  rw [← isShared_ty (h.2 a _ _ e ha).1]; exact hs _ (List.getElem_mem hl)

theorem virt_pm {M : List meminst} {V : store} (h : MV M V.MEMS) (hs : AllSh M) : Virt (pm M V) V :=
  ⟨rfl, h.1, fun a mb ms h1 h2 => ⟨(h.2 a mb ms h1 h2).1, (h.2 a mb ms h1 h2).2, fun hn => by rw [hs mb (List.mem_of_getElem? h1)] at hn; cases hn⟩⟩

/-- 스레드의 가상 저장소 `V`는 실제 저장소 `A`의 `mi` 부분과 같다 (메모리는 모양만) -/
structure Vs (mi : moduleinst) (A V : store) : Prop where
  sees : Sees mi A (pm A.MEMS V)
  mv : MV A.MEMS V.MEMS
  sh : AllSh A.MEMS

theorem Vs.virt {mi : moduleinst} {A V : store} (h : Vs mi A V) : Virt (pm A.MEMS V) V := virt_pm h.mv h.sh

theorem Vs.of_virt {mi : moduleinst} {A V : store} (h : Virt A V) (hs : AllSh A.MEMS) : Vs mi A V := by
  refine ⟨?_, h.mv, hs⟩
  have e : pm A.MEMS V = A := (virt_symm h).pm.symm
  rw [e]; exact .refl _ _

/-- 두 인스턴스가 바뀌는 것을 함께 가리키지 않는다 -/
structure Dj (mi mi' : moduleinst) : Prop where
  globals : ∀ a ∈ mi.GLOBALS, a ∉ mi'.GLOBALS
  tables : ∀ a ∈ mi.TABLES, a ∉ mi'.TABLES
  elems : ∀ a ∈ mi.ELEMS, a ∉ mi'.ELEMS
  datas : ∀ a ∈ mi.DATAS, a ∉ mi'.DATAS

theorem Dj.symm {mi mi' : moduleinst} (h : Dj mi mi') : Dj mi' mi :=
  ⟨fun a h1 h2 => h.globals a h2 h1, fun a h1 h2 => h.tables a h2 h1, fun a h1 h2 => h.elems a h2 h1, fun a h1 h2 => h.datas a h2 h1⟩

/-- 남의 스텝은 내 시야를 안 바꾼다 -/
theorem vs_other {mi mi' : moduleinst} {A A' V : store} (h : Vs mi' A V) (hF : Frm mi A A') (hd : Dj mi' mi) (hM : MV A.MEMS A'.MEMS) : Vs mi' A' V := by
  have hS := h.sees
  exact ⟨⟨fun a m => by rw [hF.funcs]; exact hS.funcs a m, fun a m => by rw [hF.globals.2 a (hd.globals a m)]; exact hS.globals a m,
    fun a m => by rw [hF.tables.2 a (hd.tables a m)]; exact hS.tables a m, fun a m => by rw [hF.elems.2 a (hd.elems a m)]; exact hS.elems a m,
    fun a m => by rw [hF.datas.2 a (hd.datas a m)]; exact hS.datas a m, fun a m => by rw [hF.tags]; exact hS.tags a m, rfl,
    hS.structs.trans hF.structs.symm, hS.arrays.trans hF.arrays.symm, hS.exns.trans hF.exns.symm⟩, hM.symm.trans h.mv, h.sh.mv hM⟩

/-! ## 동작은 메모리만 본다 -/

theorem bytesOf_mems {s s2 : store} (h : s2.MEMS = s.MEMS) : bytesOf s2 = bytesOf s := by funext a; unfold bytesOf; rw [h]
theorem sharedAddr_mems {s s2 : store} (h : s2.MEMS = s.MEMS) : sharedAddr s2 = sharedAddr s := by funext g x; unfold sharedAddr; rw [h]

theorem memActs_mems {s s2 s' s2' : store} (h : s2.MEMS = s.MEMS) (h' : s2'.MEMS = s'.MEMS) (g : frame) (vs : List instr) (fl : Prop) (i : instr) :
    memActs s2 s2' g vs fl i = memActs s s' g vs fl i := by
  unfold memActs acc accActs lenActs
  rw [bytesOf_mems h, bytesOf_mems h', sharedAddr_mems h]

theorem commit_mems {s s2 s' s2' : store} (h : s2.MEMS = s.MEMS) (h' : s2'.MEMS = s'.MEMS) (as : List Act) :
    (commit s2 s2' as).MEMS = (commit s s' as).MEMS := by
  unfold commit lenAfter; simp only [bytesOf_mems h, h']

theorem wf_pm {V : store} (h : store.wf V) {M : List meminst} (hM : ∀ m ∈ M, meminst.wf m) : store.wf (pm M V) := by
  cases h; constructor <;> assumption

theorem wf_mems {V : store} (h : store.wf V) : ∀ m ∈ V.MEMS, meminst.wf m := by cases h; assumption

theorem Vs.wf {mi : moduleinst} {A V : store} (hA : store.wf A) (hV : store.wf V) : store.wf (pm A.MEMS V) := wf_pm hV (wf_mems hA)

theorem _root_.Jeongbon.Logic.Virt.own {mi : moduleinst} {B V : store} (h : Virt B V) (ho : OwnS mi V) : OwnS mi B := by
  have e := (virt_symm h).pm
  rw [e]; exact ⟨ho.funcs, ho.globals, ho.tables, ho.elems⟩

/-- **실제 스텝을 시야로 옮긴다** -/
theorem vs_real {I : Impl} {mi : moduleinst} {A V s' : store} {f f' : frame} {l l' : List instr} {as : List Act}
    (hV : Vs mi A V) (hwA : store.wf A) (hwV : store.wf V) (ho : OwnC mi (mkConfig V f l)) (hR : Real I A f l s' f' l' as) :
    ∃ B', Real I (pm A.MEMS V) f l B' f' l' as ∧ Sees mi (commit A s' as) (commit (pm A.MEMS V) B' as) ∧ Frm mi A (commit A s' as) ∧
      (∀ S', Virt (commit (pm A.MEMS V) B' as) S' → store.wf S' → store.wf (commit A s' as)) := by
  obtain ⟨⟨ρ, g, vs, i, k, fl, hst, hfoc, rfl⟩, hwild⟩ := hR
  obtain ⟨hoS, hoF, hoB⟩ := ho
  have hoA : OwnS mi (withSnap A ρ) := by
    have h1 := hV.sees.symm.own (hV.virt.own hoS)
    exact ⟨h1.funcs, h1.globals, h1.tables, h1.elems⟩
  have hS := hV.sees
  have hSρ : Sees mi (withSnap A ρ) (withSnap (pm A.MEMS V) ρ) :=
    ⟨hS.funcs, hS.globals, hS.tables, hS.elems, hS.datas, hS.tags, rfl, hS.structs, hS.arrays, hS.exns⟩
  have hsrc : store.wf (withSnap A ρ) ∧ frame.wf f := by
    useI I, noHost
    have := step_src_wf hst _ _ rfl; cases this; exact ⟨‹_›, ‹_›⟩
  have hw2 : store.wf (withSnap (pm A.MEMS V) ρ) := wf_pm (M := (withSnap A ρ).MEMS) hwV (wf_mems hsrc.1)
  obtain ⟨B', hst', h1, h2, h3⟩ : ∃ B', IStep I noHost (mkConfig (withSnap (pm A.MEMS V) ρ) f l) (mkConfig B' f' l') ∧ Sees mi s' B' ∧
      Frm mi (withSnap (pm A.MEMS V) ρ) B' ∧ Frm mi (withSnap A ρ) s' := by
    useI I, noHost
    exact step_sees noHost_nil hst _ _ _ _ _ _ rfl rfl _ hoA hoF hoB hSρ hsrc.1 hw2 hsrc.2
  have eA := memActs_mems (s := withSnap A ρ) (s2 := withSnap (pm A.MEMS V) ρ) rfl h1.mems g vs fl i
  have hF : Frm mi A (commit A s' (memActs (withSnap A ρ) s' g vs fl i)) := ⟨h3.funcs, h3.tags, h3.globals, h3.tables, h3.elems, h3.datas, h3.structs, h3.arrays, h3.exns⟩
  have hS' : Sees mi (commit A s' (memActs (withSnap A ρ) s' g vs fl i)) (commit (pm A.MEMS V) B' (memActs (withSnap A ρ) s' g vs fl i)) :=
    ⟨h1.funcs, h1.globals, h1.tables, h1.elems, h1.datas, h1.tags, commit_mems rfl h1.mems _, h1.structs, h1.arrays, h1.exns⟩
  refine ⟨B', ⟨⟨ρ, g, vs, i, k, fl, hst', hfoc, eA.symm⟩, hwild⟩, hS', hF, fun S' hv hw => ?_⟩
  refine fol_wf hS'.symm hF ?_ hwA
  have := (virt_symm hv).pm
  rw [this]
  refine wf_pm hw fun mm hm => ?_
  obtain ⟨a, ha⟩ := List.mem_iff_getElem?.1 hm
  have hl : a < S'.MEMS.length := by rw [← hv.len]; exact (List.getElem?_eq_some_iff.mp ha).1
  have e := List.getElem?_eq_getElem hl
  obtain ⟨e1, e2, e3⟩ := hv.ty a _ _ ha e
  have hwm := wf_mems hw _ (List.getElem_mem hl)
  cases hsh : isShared mm with
  | false => rw [e3 hsh]; exact hwm
  | true =>
    have hb : ∀ b ∈ mm.BYTES, byte.wf b := by
      have ha' : (commit (pm A.MEMS V) B' (memActs (withSnap A ρ) s' g vs fl i)).MEMS[a]? = some mm := ha
      simp only [commit, List.getElem?_mapIdx] at ha'
      cases hB : B'.MEMS[a]? with
      | none => rw [hB] at ha'; cases ha'
      | some m0 =>
        rw [hB] at ha'; simp only [Option.map_some, Option.some.injEq] at ha'
        subst ha'
        split at hsh <;> rename_i hs0
        · rw [if_pos hs0]; intro b hb; rw [List.eq_of_mem_replicate hb]; exact .«%» (by simp)
        · exact absurd hsh hs0
    generalize S'.MEMS[a] = ms at *
    cases mm; cases ms; simp only at e1 e2; subst e1
    cases hwm; exact .mk ‹_› hb

/-- 자기 것만 보는 스텝 뒤에도 자기 것만 본다 -/
theorem own_next {I : Impl} {mi : moduleinst} {V V' : store} {f f' : frame} {l l' : List instr} (h : IStep I noHost (mkConfig V f l) (mkConfig V' f' l'))
    (ho : OwnC mi (mkConfig V f l)) : OwnC mi (mkConfig V' f' l') := by
  useI I, noHost
  exact step_own noHost_nil h ho

theorem wrM_mv {M : List meminst} {a ea : Nat} {bs : List byte} (h : ∃ m, M[a]? = some m ∧ ea + bs.length ≤ m.BYTES.length) : MV M (wrM M a ea bs) := by
  obtain ⟨m, hm, hl⟩ := h
  refine ⟨by simp [wrM], fun b m1 m2 h1 h2 => ?_⟩
  simp only [wrM, List.getElem?_modify, h1, Option.map_eq_map, Option.map_some, Option.some.injEq] at h2
  subst h2
  split
  · subst b; rw [hm] at h1; cases h1; exact ⟨rfl, by simp; omega⟩
  · exact ⟨rfl, rfl⟩

/-- 메모리를 키우지 않는 스텝은 메모리의 모양을 지킨다 -/
theorem step_mv {I : Impl} {S S' : store} {f f' : frame} {l l' : List instr} (hst : IStep I noHost (mkConfig S f l) (mkConfig S' f' l'))
    (hwild : Fp.wild ∉ fpF f l) (hw : store.wf S) : MV S.MEMS S'.MEMS := by
  useI I, noHost
  have hwf : frame.wf f := by have := step_src_wf hst _ _ rfl; cases this; assumption
  obtain ⟨M', hU, -⟩ := step_sloc noHost_nil hst _ _ _ _ _ _ rfl rfl S.MEMS
    ⟨rfl, fun a m1 m2 h1 h2 => by rw [h1] at h2; cases h2; rfl⟩ hw hw hwf
    (fun x _ a m1 m2 _ h1 h2 => by rw [h1] at h2; cases h2; rfl) (fun x hx => by
      cases x with
      | wild => exact absurd hx hwild
      | mem a ea n w =>
        cases a <;> cases ea <;> cases w <;> try trivial
        intro m1 m2 h1 h2 _ _; rw [h1] at h2; cases h2; rfl
      | _ => trivial)
  rcases hU with ⟨h, -⟩ | ⟨a, ea, bs, -, hb, -, h, -⟩
  · rw [h]; exact .refl _
  · rw [h]; exact wrM_mv hb

/-! ## 자기 것과 redex -/

theorem focusAt_own {mi : moduleinst} : ∀ (l : List instr) {F g : frame} {acc vs : List instr} {i : instr} {k : List instr → List instr},
    focusAt F acc l = some (g, vs, i, k) → ownB mi acc → ownB mi l → OwnF mi F → ownB mi vs ∧ OwnF mi g ∧ ∀ r, ownB mi r → ownB mi (k r)
  | [], F, g, acc, vs, i, k, h, _, _, _ => by rw [focusAt_allVal fun _ h => by cases h] at h; cases h
  | j :: r, F, g, acc, vs, i, k, h, ha, hl, hF => by
    have hl' := ownB_cons.1 hl
    cases hj : instrVal? j with
    | some v =>
      unfold focusAt at h; rw [hj] at h
      exact focusAt_own r h (by rw [ownB_append]; exact ⟨ha, by simp [hl'.1]⟩) hl'.2 hF
    | none =>
      have dflt : (some (F, acc, j, fun x => x ++ r) : Option (frame × List instr × instr × (List instr → List instr))) = some (g, vs, i, k) →
          ownB mi vs ∧ OwnF mi g ∧ ∀ r, ownB mi r → ownB mi (k r) := by
        intro h; cases h
        exact ⟨ha, hF, fun x hx => by rw [ownB_append]; exact ⟨hx, hl'.2⟩⟩
      unfold focusAt at h; rw [hj] at h
      cases j
      case «LABEL_%{%}%» n c b =>
        dsimp only at h
        cases hb : focusAt F [] b with
        | none => rw [hb] at h; exact dflt h
        | some q =>
          obtain ⟨g1, vs1, i1, k1⟩ := q
          rw [hb] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl⟩ := h
          have h1 : ownB mi c ∧ ownB mi b := by have := hl'.1; simpa [ownI] using this
          obtain ⟨h2, h3, h4⟩ := focusAt_own b hb (by simp) h1.2 hF
          exact ⟨h2, h3, fun x hx => by simp [ha, ownI, h1.1, h4 x hx, hl'.2]⟩
      case «HANDLER_%{%}%» n c b =>
        dsimp only at h
        cases hb : focusAt F [] b with
        | none => rw [hb] at h; exact dflt h
        | some q =>
          obtain ⟨g1, vs1, i1, k1⟩ := q
          rw [hb] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl⟩ := h
          have h1 : ownB mi b := by have := hl'.1; simpa [ownI] using this
          obtain ⟨h2, h3, h4⟩ := focusAt_own b hb (by simp) h1 hF
          exact ⟨h2, h3, fun x hx => by simp [ha, ownI, h4 x hx, hl'.2]⟩
      case «FRAME_%{%}%» n F' b =>
        dsimp only at h
        cases hb : focusAt F' [] b with
        | none => rw [hb] at h; exact dflt h
        | some q =>
          obtain ⟨g1, vs1, i1, k1⟩ := q
          rw [hb] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl⟩ := h
          have h1 : OwnF mi F' ∧ ownB mi b := by have := hl'.1; simpa [ownI] using this
          obtain ⟨h2, h3, h4⟩ := focusAt_own b hb (by simp) h1.2 h1.1
          exact ⟨h2, h3, fun x hx => by simp [ha, ownI, h1.1, h4 x hx, hl'.2]⟩
      all_goals exact dflt h

theorem focus_own {mi : moduleinst} {l : List instr} {F g : frame} {vs vs0 us : List instr} {i : instr} {k : List instr → List instr}
    (h : focus F l = some (g, vs, i, k)) (hl : ownB mi l) (hF : OwnF mi F) (hv : vs = vs0 ++ us) {r : List instr} (hr : ownB mi r) : ownB mi (k (vs0 ++ r)) := by
  obtain ⟨h1, -, h3⟩ := focusAt_own l h (by simp) hl hF
  subst hv
  exact h3 _ (by rw [ownB_append] at h1 ⊢; exact ⟨h1.1, hr⟩)

/-! ## 시야에서 실제로 (나아갈 수 있음) -/

theorem snap_mems {B S : store} (hV : Virt B S) : (withSnap B (bytesOf S)).MEMS = S.MEMS := by
  apply List.ext_getElem?
  intro a
  rw [snap_get]
  rcases virt_get hV a with ⟨h1, h2⟩ | ⟨mb, ms, h1, h2⟩
  · rw [h1, h2]; rfl
  · obtain ⟨e1, e2, e3⟩ := hV.ty a mb ms h1 h2
    rw [h1, h2]; simp only [Option.map_some, Option.some.injEq]
    split
    · have : bytesOf S a = ms.BYTES := bytes_get h2
      cases mb; cases ms; simp_all
    · exact e3 (by simp_all)

theorem Vs.snap {mi : moduleinst} {A V : store} (h : Vs mi A V) : Sees mi V (withSnap A (bytesOf V)) := by
  have hS := h.sees.symm
  exact ⟨hS.funcs, hS.globals, hS.tables, hS.elems, hS.datas, hS.tags, snap_mems (B := pm A.MEMS V) h.virt, hS.structs, hS.arrays, hS.exns⟩

theorem vs_prog {I : Impl} {mi : moduleinst} {A V V' : store} {f f' : frame} {l l' : List instr} (hV : Vs mi A V) (hwA : store.wf A) (hwV : store.wf V)
    (ho : OwnC mi (mkConfig V f l)) (h : IStep I noHost (mkConfig V f l) (mkConfig V' f' l')) :
    ∃ s', IStep I noHost (mkConfig (withSnap A (bytesOf V)) f l) (mkConfig s' f' l') := by
  useI I, noHost
  have hwf : frame.wf f := by have := step_src_wf h _ _ rfl; cases this; assumption
  have hw : store.wf (withSnap A (bytesOf V)) := wf_pm (M := (withSnap A (bytesOf V)).MEMS) hwA (by rw [hV.snap.mems]; exact wf_mems hwV)
  obtain ⟨s', h1, -⟩ := step_sees noHost_nil h _ _ _ _ _ _ rfl rfl _ ho.1 ho.2.1 ho.2.2 hV.snap hwV hw hwf
  exact ⟨s', h1⟩

theorem vs_deep {I : Impl} {mi : moduleinst} {A V s' : store} {f f' : frame} {l l' : List instr} (hV : Vs mi A V) (hwA : store.wf A) (hwV : store.wf V)
    (ho : OwnC mi (mkConfig V f l)) (h : IStep I noHost (mkConfig A f l) (mkConfig s' f' l')) (hd : depth l < depth l') :
    fpF f l = [] ∧ ∃ S', IStep I noHost (mkConfig V f l) (mkConfig S' f' l') := by
  have : ∃ B', IStep I noHost (mkConfig (pm A.MEMS V) f l) (mkConfig B' f' l') := by
    useI I, noHost
    have hwf : frame.wf f := by have := step_src_wf h _ _ rfl; cases this; assumption
    obtain ⟨s', h1, -⟩ := step_sees noHost_nil h _ _ _ _ _ _ rfl rfl _ (hV.sees.symm.own (hV.virt.own ho.1)) ho.2.1 ho.2.2 hV.sees hwA (wf_pm hwV (wf_mems hwA)) hwf
    exact ⟨s', h1⟩
  obtain ⟨B', h1⟩ := this
  exact deep_step hV.virt hwV h1 hd

theorem Vs.shr {mi : moduleinst} {A V : store} (h : Vs mi A V) {a : Nat} : Shr V a ↔ Shr A a := shr_virt h.virt
theorem Vs.len {mi : moduleinst} {A V : store} (h : Vs mi A V) (a : Nat) : (bytesOf A a).length = (bytesOf V a).length := virt_len h.virt a

end Jeongbon.Logic.Conc
