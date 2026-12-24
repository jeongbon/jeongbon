import Jeongbon.Logic.Virt
import Jeongbon.Assemble.Seq

/-!
# 실제 스텝 → 가상 스텝 (무신뢰, design.md 8.6 "가상 저장소")

`Virt B S`: 가상 저장소 `S`는 실제 저장소 `B`와 공유 메모리의 내용만 다르다(길이는 같다).
`tau_core`: 스냅숏 위의 실제 스텝은, 길이 읽기와 데이터 읽기가 `S`의 값이면 `S`의 스텝이다.
결과의 가상 저장소는 다시 `Virt`이고, 쓴 바이트는 실제로 쓴 동작의 값이며, 나머지 바이트는 그대로다.
-/

namespace Jeongbon.Logic
open Jeongbon.Wasm Relaxed Jeongbon.Wasm.ScDrf Conc Jeongbon.Assemble

/-- 가상 저장소 -/
structure Virt (B S : store) : Prop where
  pm : S = pm S.MEMS B
  len : B.MEMS.length = S.MEMS.length
  ty : ∀ (a : Nat) (mb ms : meminst), B.MEMS[a]? = some mb → S.MEMS[a]? = some ms →
    mb.TYPE = ms.TYPE ∧ mb.BYTES.length = ms.BYTES.length ∧ (isShared mb = false → mb = ms)

theorem isShared_ty {m1 m2 : meminst} (h : m1.TYPE = m2.TYPE) : isShared m1 = isShared m2 := by
  unfold isShared; rw [h]

theorem snap_get (B : store) (ρ : Snap) (a : Nat) :
    (withSnap B ρ).MEMS[a]? = (B.MEMS[a]?).map fun mi => if isShared mi then { mi with BYTES := ρ a } else mi := by
  simp [withSnap]

theorem commit_get (old s' : store) (acts : List Act) (a : Nat) :
    (commit old s' acts).MEMS[a]? = (s'.MEMS[a]?).map fun mi =>
      if isShared mi then { mi with BYTES := List.replicate (lenAfter old acts a) (.«%» 0) } else mi := by
  simp [commit]

theorem snap_ty (B : store) (ρ : Snap) (a : Nat) (m : meminst) (h : (withSnap B ρ).MEMS[a]? = some m) :
    ∃ mb, B.MEMS[a]? = some mb ∧ mb.TYPE = m.TYPE ∧ (isShared mb = false → m = mb) := by
  rw [snap_get] at h
  cases hb : B.MEMS[a]? with
  | none => rw [hb] at h; cases h
  | some mb =>
    rw [hb] at h; simp only [Option.map_some, Option.some.injEq] at h
    refine ⟨mb, rfl, ?_, ?_⟩
    · rw [← h]; split <;> rfl
    · intro hs; rw [← h]; simp [hs]

theorem virt_get {B S : store} (hV : Virt B S) (a : Nat) :
    (B.MEMS[a]? = none ∧ S.MEMS[a]? = none) ∨ ∃ mb ms, B.MEMS[a]? = some mb ∧ S.MEMS[a]? = some ms := by
  rcases Nat.lt_or_ge a B.MEMS.length with h | h
  · exact .inr ⟨_, _, List.getElem?_eq_getElem h, List.getElem?_eq_getElem (hV.len ▸ h)⟩
  · exact .inl ⟨List.getElem?_eq_none h, List.getElem?_eq_none (hV.len ▸ h)⟩

theorem virt_refl (S : store) : Virt S S :=
  ⟨rfl, rfl, fun a m1 m2 h1 h2 => by rw [h1] at h2; cases h2; exact ⟨rfl, rfl, fun _ => rfl⟩⟩

theorem virt_symm {B S : store} (h : Virt B S) : Virt S B := by
  refine ⟨?_, h.len.symm, fun a ms mb h1 h2 => ?_⟩
  · rw [h.pm]
  · obtain ⟨e1, e2, e3⟩ := h.ty a mb ms h2 h1
    exact ⟨e1.symm, e2.symm, fun hs => (e3 (by rw [isShared_ty e1]; exact hs)).symm⟩

theorem virt_trans {A B C : store} (h : Virt A B) (h' : Virt B C) : Virt A C := by
  refine ⟨?_, h.len.trans h'.len, fun a ma mc h1 h2 => ?_⟩
  · have e1 := h'.pm
    have e2 := h.pm
    rw [e2] at e1; exact e1
  · rcases virt_get h a with ⟨h3, -⟩ | ⟨_, mb, -, h3⟩
    · rw [h1] at h3; cases h3
    obtain ⟨e1, e2, e3⟩ := h.ty a ma mb h1 h3
    obtain ⟨f1, f2, f3⟩ := h'.ty a mb mc h3 h2
    exact ⟨e1.trans f1, e2.trans f2, fun hs => (e3 hs).trans (f3 (by rw [← isShared_ty e1]; exact hs))⟩

theorem simM_snap {B S : store} (hV : Virt B S) (ρ : Snap) : SimM (withSnap B ρ).MEMS S.MEMS := by
  refine ⟨by simp [withSnap, hV.len], fun a m1 m2 h1 h2 => ?_⟩
  obtain ⟨mb, hb, ht, -⟩ := snap_ty B ρ a m1 h1
  rw [← ht]; exact (hV.ty a mb m2 hb h2).1

theorem shr_snap {B : store} {ρ : Snap} {a : Nat} : Shr (withSnap B ρ) a ↔ Shr B a := by
  unfold Shr; rw [snap_get]
  cases hb : B.MEMS[a]? with
  | none => simp
  | some mb =>
    simp only [Option.map_some, Option.any_some]
    split
    · rename_i h; rw [h]; exact ⟨fun _ => rfl, fun _ => by simpa [isShared] using h⟩
    · rfl

theorem shr_virt {B S : store} (hV : Virt B S) {a : Nat} : Shr S a ↔ Shr B a := by
  unfold Shr
  rcases virt_get hV a with ⟨h1, h2⟩ | ⟨mb, ms, h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2]; simp only [Option.any_some, isShared_ty (hV.ty a mb ms h1 h2).1]

theorem bytes_get {s : store} {a : Nat} {m : meminst} (h : s.MEMS[a]? = some m) : bytesOf s a = m.BYTES := by
  unfold bytesOf; rw [h]; rfl

/-- 길이 읽기의 값들이 `S`의 길이다 -/
def LenRdOk (S : store) (acts : List Act) : Prop :=
  ∀ o a v, Act.RD o (lenLoc a) (.val v) false ∈ acts → v = (bytesOf S a).length

/-- 데이터 읽기의 값들이 `S`의 바이트다 -/
def DatRdOk (S : store) (acts : List Act) : Prop :=
  ∀ x a ea, x ∈ acts → loc? x = some (dataLoc a ea) → ∀ p v, (read x)[p]? = some v →
    ((bytesOf S a)[ea + p]?).map byteVal = some v

theorem byteVal_inj {a b : byte} (h : byteVal a = byteVal b) : a = b := by
  cases a; cases b; exact congrArg _ h

theorem slice_of_map {S : List byte} {R : List byte} {ea n : Nat} (hlen : R.length = n) (hn : ea + n ≤ S.length)
    (h : ∀ p v, (R.map byteVal)[p]? = some v → (S[ea + p]?).map byteVal = some v) : R = (S.drop ea).take n := by
  apply List.ext_getElem?
  intro p
  rcases Nat.lt_or_ge p n with hp | hp
  · have h1 : R[p]? = some (R[p]'(by omega)) := List.getElem?_eq_getElem _
    have := h p (byteVal (R[p]'(by omega))) (by rw [List.getElem?_map, h1]; rfl)
    rw [List.getElem?_take_of_lt hp, List.getElem?_drop, h1]
    cases hs : S[ea + p]? with
    | none => rw [hs] at this; cases this
    | some b => rw [hs] at this; exact congrArg some (byteVal_inj (Option.some.inj this)).symm
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]

theorem wrM_get (M : List meminst) (a ea : Nat) (bs : List byte) (b : Nat) : (wrM M a ea bs)[b]? =
    if a = b then (M[b]?).map fun mi => { mi with BYTES := mi.BYTES.take ea ++ bs ++ mi.BYTES.drop (ea + bs.length) } else M[b]? := by
  unfold wrM; rw [List.getElem?_modify]
  split <;> cases M[b]? <;> rfl

theorem splice_len {l bs : List byte} {ea : Nat} (h : ea + bs.length ≤ l.length) :
    (l.take ea ++ bs ++ l.drop (ea + bs.length)).length = l.length := by
  simp; omega

theorem splice_slice {l bs : List byte} {ea : Nat} (h : ea + bs.length ≤ l.length) :
    ((l.take ea ++ bs ++ l.drop (ea + bs.length)).drop ea).take bs.length = bs := by
  rw [List.append_assoc, List.drop_append_of_le_length (by simp; omega)]
  simp [List.drop_take, List.take_append_of_le_length]

theorem splice_out {l bs : List byte} {ea i : Nat} (h : ea + bs.length ≤ l.length) (hi : i < ea ∨ ea + bs.length ≤ i) :
    (l.take ea ++ bs ++ l.drop (ea + bs.length))[i]? = l[i]? := by
  rcases hi with hi | hi
  · rw [List.append_assoc, List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt hi]
  · rw [List.getElem?_append_right (by simp; omega), List.getElem?_drop]
    congr 1; simp; omega

/-- 바이트가 어떻게 바뀌었는가: 쓴 동작이 덮는 곳은 그 값, 나머지는 그대로 -/
structure Moved (S S' : store) (acts : List Act) : Prop where
  out : ∀ a i, Shr S a → (∀ x ∈ acts, ∀ ea, loc? x = some (dataLoc a ea) → ¬ (ea ≤ i ∧ i < ea + (write x).length)) →
    (bytesOf S' a)[i]? = (bytesOf S a)[i]?
  wr : ∀ x ∈ acts, ∀ a ea, loc? x = some (dataLoc a ea) → ∀ p v, (write x)[p]? = some v →
    ((bytesOf S' a)[ea + p]?).map byteVal = some v
  full : ∀ x ∈ acts, ∀ a ea, loc? x = some (dataLoc a ea) → write x ≠ [] → (read x).length ≤ (write x).length
  mlen : S.MEMS.length = S'.MEMS.length
  same : ∀ (a : Nat) (m0 m2 : meminst), S.MEMS[a]? = some m0 → S'.MEMS[a]? = some m2 →
    m2.BYTES.length = m0.BYTES.length ∧ m2.TYPE = m0.TYPE

theorem lenAfter_same {old : store} {acts : List Act} {a : Nat}
    (h : ∀ z ∈ acts, ∀ b i x y, z ≠ .RMW ⟨⟨b, .LEN⟩, i⟩ x y) :
    lenAfter old acts a = (bytesOf old a).length := by
  unfold lenAfter
  rw [List.findSome?_eq_none_iff.2]
  intro z hz
  split
  · rename_i b i x l; exact absurd rfl (h _ hz b i x (.val l))
  · rfl

theorem acc_noLen {sρ s' : store} {a ea nb : Nat} {kd : Kind} {nt al : Bool} :
    ∀ z ∈ accActs sρ s' a ea nb kd nt al, ∀ b i x y, z ≠ .RMW ⟨⟨b, .LEN⟩, i⟩ x y := by
  intro z hz b i x y
  unfold accActs at hz
  rcases List.mem_cons.1 hz with rfl | hz
  · exact fun h => by cases h
  · split at hz
    · have hz := List.mem_singleton.1 hz
      cases kd <;> subst hz <;> exact fun h => by cases h
    · cases hz

theorem slice_len {l : List byte} {ea n : Nat} (h : ea + n ≤ l.length) : (slice l ea n).length = n := by
  simp [slice]; omega

/-- 접근 하나의 데이터 동작 -/
theorem acc_dat {sρ s' : store} {a ea nb : Nat} {kd : Kind} {nt al : Bool} {x : Act} {a' ea' : Nat}
    (hx : x ∈ accActs sρ s' a ea nb kd nt al) (hl : loc? x = some (dataLoc a' ea')) :
    a' = a ∧ ea' = ea ∧ ea + nb ≤ (bytesOf sρ a).length ∧ al = true ∧
      (∀ o, kd = .rd o → write x = []) ∧
      ((∀ o, kd ≠ .rd o) → write x = (slice (bytesOf s' a) ea nb).map byteVal) := by
  unfold accActs at hx
  rcases List.mem_cons.1 hx with rfl | hx
  · simp [lenRd, loc?, lenLoc, dataLoc] at hl
  · split at hx
    · rename_i hc
      have hx := List.mem_singleton.1 hx
      cases kd <;> subst hx <;> simp only [loc?, dataLoc, Option.some.injEq, Relaxed.Loc.mk.injEq, Relaxed.Reg.mk.injEq, and_true] at hl <;>
        obtain ⟨rfl, rfl⟩ := hl <;> refine ⟨rfl, rfl, hc.1, hc.2, ?_, ?_⟩ <;>
        simp [Relaxed.write, bsv, StoreVal.elems]
    · cases hx

theorem acc_in {sρ s' : store} {a ea nb : Nat} {kd : Kind} {nt : Bool} (hb : ea + nb ≤ (bytesOf sρ a).length) :
    ∃ x ∈ accActs sρ s' a ea nb kd nt true, loc? x = some (dataLoc a ea) ∧
      ((∀ o, kd ≠ .wr o) → read x = (slice (bytesOf sρ a) ea nb).map byteVal) ∧
      ((∀ o, kd ≠ .rd o) → write x = (slice (bytesOf s' a) ea nb).map byteVal) := by
  unfold accActs
  dsimp only
  rw [ite_eq_left ⟨hb, rfl⟩]
  cases kd <;> exact ⟨_, .tail _ (.head _), rfl, by simp [Relaxed.read, bsv, StoreVal.elems], by simp [Relaxed.write, bsv, StoreVal.elems]⟩

theorem mems_wrM {M : List meminst} {a ea : Nat} {bs : List byte} {b : Nat} {m : meminst} (h : (wrM M a ea bs)[b]? = some m) :
    ∃ m0, M[b]? = some m0 ∧ m.TYPE = m0.TYPE ∧
      m = if a = b then { m0 with BYTES := m0.BYTES.take ea ++ bs ++ m0.BYTES.drop (ea + bs.length) } else m0 := by
  rw [wrM_get] at h
  split at h
  · rename_i e
    cases hm : M[b]? with
    | none => rw [hm] at h; cases h
    | some m0 => rw [hm] at h; injection h with h; subst h; exact ⟨m0, rfl, rfl, by simp [e]⟩
  · rename_i e; exact ⟨m, h, rfl, by simp [e]⟩

theorem noHost_nil : ∀ hf s a, @«$hostcall» noHost hf s a = [] := fun _ _ _ => rfl

/-- **실제 스텝 → 가상 스텝** -/
theorem tau_core {I : Impl} {B S s' : store} {ρ : Snap} {f f' g : frame} {l l' vs : List instr} {i : instr} {k}
    {failed : Prop} {acts : List Act} (hV : Virt B S) (hwS : store.wf S)
    (hst : IStep I noHost (mkConfig (withSnap B ρ) f l) (mkConfig s' f' l'))
    (hfoc : focus f l = some (g, vs, i, k)) (hacts : acts = memActs (withSnap B ρ) s' g vs failed i)
    (hwild : Fp.wild ∉ fpF f l) (hal : ∀ ea n, Fp.al (some ea) n ∈ fpF f l → ea % n = 0)
    (hLn : LenRdOk S acts) (hRd : DatRdOk S acts) :
    ∃ S', IStep I noHost (mkConfig S f l) (mkConfig S' f' l') ∧ Virt (commit B s' acts) S' ∧ Moved S S' acts := by
  useI I, noHost
  have hwz : state.wf (.«%;%» (withSnap B ρ) f) := step_src_wf hst _ _ rfl
  obtain ⟨hwρ, hwf⟩ : store.wf (withSnap B ρ) ∧ frame.wf f := by cases hwz; exact ⟨‹_›, ‹_›⟩
  have hSim := simM_snap hV ρ
  have hsh := shape_of (sρ := withSnap B ρ) (s' := s') (failed := failed) hfoc hwild (step_fps hst _ _ _ rfl)
  rw [← hacts] at hsh
  have hlnR : ∀ a, some a ∈ lnF f l → Shr (withSnap B ρ) a → (bytesOf (withSnap B ρ) a).length = (bytesOf S a).length := by
    intro a ha hs
    rcases hsh with ⟨a0, ea, nb, kd, nt, al, h⟩ | h
    · rw [h.ln] at ha; cases List.mem_singleton.1 ha
      exact hLn _ a _ (by rw [h.eq]; exact .head _)
    · obtain ⟨o, ho⟩ := h.ln a ha hs; exact hLn _ _ _ ho
  -- 두 저장소의 메모리: 공유면 바이트만 다르고, 아니면 같다
  have two : ∀ (a : Nat) (m1 m2 : meminst), (withSnap B ρ).MEMS[a]? = some m1 → S.MEMS[a]? = some m2 → ¬ Shr (withSnap B ρ) a → m1 = m2 := by
    intro a m1 m2 h1 h2 hs
    obtain ⟨mb, hb, ht, hu⟩ := snap_ty B ρ a m1 h1
    have : isShared mb = false := by
      rw [isShared_ty ht]; unfold Shr at hs; rw [h1] at hs; simpa using hs
    rw [hu this]; exact (hV.ty a mb m2 hb h2).2.2 this
  have hL : ∀ x ∈ lnF f l, LnEq (withSnap B ρ).MEMS S.MEMS x := by
    intro x hx a m1 m2 e h1 h2; subst e
    by_cases hs : Shr (withSnap B ρ) a
    · have := hlnR a hx hs; rwa [bytes_get h1, bytes_get h2] at this
    · rw [two a m1 m2 h1 h2 hs]
  have hA : ∀ x ∈ fpF f l, Agr (withSnap B ρ).MEMS S.MEMS x := by
    intro x hx
    match x, hx with
    | .wild, hx => exact absurd hx hwild
    | .al _ _, _ => trivial
    | .cx _, _ => trivial
    | .mem none _ _ _, _ => trivial
    | .mem (some _) none _ _, _ => trivial
    | .mem (some _) (some _) _ true, _ => trivial
    | .mem (some a) (some ea) n false, hx =>
      intro m1 m2 h1 h2 hb1 hb2
      by_cases hs : Shr (withSnap B ρ) a
      · rcases hsh with ⟨a0, ea0, nb, kd, nt, al, h⟩ | h
        · rcases h.fp _ hx with e | ⟨_, e⟩ | ⟨w, e, hw⟩
          · cases e
          · cases e
          · cases e
            have hal' : al = true := by
              rcases h.al with h | ⟨h, e⟩
              · exact h
              · rw [e, hal _ _ h]; rfl
            subst hal'
            obtain ⟨x0, hx0, hl0, hr0, -⟩ := acc_in (s' := s') (kd := kd) (nt := nt) (sρ := withSnap B ρ) (a := a) (ea := ea) (nb := n)
              (by rw [bytes_get h1]; exact hb1)
            rw [bytes_get h1] at hr0
            exact slice_of_map (R := (m1.BYTES.drop ea).take n) (by simp; omega) hb2 fun p v hp => by
              have := hRd x0 a ea (by rw [h.eq]; exact hx0) hl0 p v (by rw [hr0 (hw rfl)]; exact hp)
              rwa [bytes_get h2] at this
        · exact absurd hs (h.fp _ _ _ _ hx)
      · rw [two a m1 m2 h1 h2 hs]
  have hpm : S = pm S.MEMS (withSnap B ρ) := hV.pm
  obtain ⟨M', hU, hstep⟩ := step_sloc noHost_nil hst _ _ _ _ _ _ rfl rfl S.MEMS hSim hwρ (hpm ▸ hwS) hwf hL hA
  rw [← hpm] at hstep
  have hlenA : ∀ a, lenAfter B acts a = (bytesOf B a).length := by
    intro a; apply lenAfter_same
    rcases hsh with ⟨a0, ea, nb, kd, nt, al, h⟩ | h
    · rw [h.eq]; exact acc_noLen
    · intro z hz b i x y
      rcases h.acts z hz with rfl | ⟨o, a', rfl⟩ <;> exact fun h => (by cases h)
  -- 스텝 뒤 메모리들의 관계
  have aft : s'.MEMS.length = M'.length ∧ ∀ (a : Nat) (m1 m2 : meminst), s'.MEMS[a]? = some m1 → M'[a]? = some m2 →
      m1.TYPE = m2.TYPE ∧ (∃ m0, S.MEMS[a]? = some m0 ∧ m2.BYTES.length = m0.BYTES.length ∧ m2.TYPE = m0.TYPE) ∧ (isShared m1 = false → m1 = m2) := by
    rcases hU with ⟨e1, e2, -⟩ | ⟨a0, ea, bs, hfp, ⟨m0, hm0, hbd⟩, -, e1, e2, -⟩
    · rw [e1, e2]
      refine ⟨hSim.1, fun a m1 m2 h1 h2 => ⟨hSim.2 a m1 m2 h1 h2, ⟨m2, h2, rfl, rfl⟩, fun hs => two a m1 m2 h1 h2 ?_⟩⟩
      unfold Shr; rw [h1]; simp [hs]
    · rw [e1, e2]
      refine ⟨by simp [wrM, hSim.1], fun a m1 m2 h1 h2 => ?_⟩
      obtain ⟨n1, h1', t1, g1⟩ := mems_wrM h1
      obtain ⟨n2, h2', t2, g2⟩ := mems_wrM h2
      have ht := hSim.2 a n1 n2 h1' h2'
      refine ⟨by rw [t1, t2, ht], ⟨n2, h2', ?_, t2⟩, fun hs => ?_⟩
      · rw [g2]; split
        · rename_i e; subst e
          rw [hm0] at h1'; cases h1'
          have hle : m0.BYTES.length = n2.BYTES.length := by
            rcases hsh with ⟨a1, ea1, nb, kd, nt, al, h⟩ | h
            · rcases h.fp _ hfp with e | ⟨_, e⟩ | ⟨w, e, -⟩
              · cases e
              · cases e
              · cases e
                exact hL _ (by rw [h.ln]; exact .head _) a0 m0 n2 rfl hm0 h2'
            · have := two a0 m0 n2 hm0 h2' (h.fp _ _ _ _ hfp); rw [this]
          exact splice_len (by omega)
        · rfl
      · have : ¬ Shr (withSnap B ρ) a := by
          unfold Shr; rw [h1']; rw [isShared_ty t1] at hs; simp [hs]
        rw [g1, g2, two a n1 n2 h1' h2' this]
  have hV' : Virt (commit B s' acts) (pm M' s') := by
    refine ⟨rfl, by simp [commit, aft.1], fun a mb ms h1 h2 => ?_⟩
    rw [commit_get] at h1
    cases hm : s'.MEMS[a]? with
    | none => rw [hm] at h1; cases h1
    | some m1 =>
      rw [hm] at h1; simp only [Option.map_some, Option.some.injEq] at h1
      obtain ⟨t, ⟨m0, hm0, hl0, t0⟩, u⟩ := aft.2 a m1 ms hm h2
      cases hs : isShared m1 with
      | false =>
        simp only [hs, Bool.false_eq_true, ite_false] at h1
        subst h1; rw [u hs]; exact ⟨rfl, rfl, fun _ => rfl⟩
      | true =>
        simp only [hs, ite_true] at h1
        subst h1
        refine ⟨t, ?_, fun h => ?_⟩
        · rw [hlenA]
          rcases virt_get hV a with ⟨-, h4⟩ | ⟨mb0, ms0, h3, h4⟩
          · rw [h4] at hm0; cases hm0
          · rw [h4] at hm0; cases hm0
            simp only [List.length_replicate]
            rw [bytes_get h3, (hV.ty a mb0 _ h3 h4).2.1, hl0]
        · have : isShared m1 = false := h
          rw [hs] at this; cases this
  refine ⟨pm M' s', hstep, hV', ?_⟩
  have shS : ∀ a, Shr S a ↔ Shr (withSnap B ρ) a := fun a => by rw [shr_virt hV, shr_snap]
  constructor
  · intro a i hs hno
    rcases hU with ⟨e1, e2, -⟩ | ⟨a0, ea, bs, hfp, ⟨m0, hm0, hbd⟩, -, e1, e2, hcx⟩
    · subst e2; rfl
    · by_cases ha : a0 = a
      · subst ha
        rcases hsh with ⟨a1, ea1, nb, kd, nt, al, h⟩ | h
        · rcases h.fp _ hfp with e | ⟨_, e⟩ | ⟨w, e, -⟩
          · cases e
          · cases e
          · cases e
            rcases virt_get hV a0 with ⟨h3, -⟩ | ⟨mb, ms, h3, h4⟩
            · rw [snap_get, h3] at hm0; cases hm0
            have hle : m0.BYTES.length = ms.BYTES.length := hL _ (by rw [h.ln]; exact .head _) a0 m0 ms rfl hm0 h4
            have hget : (pm M' s').MEMS[a0]? = some { ms with BYTES := ms.BYTES.take ea ++ bs ++ ms.BYTES.drop (ea + bs.length) } := by
              show M'[a0]? = _
              rw [e2, wrM_get, ite_eq_left rfl, h4]; rfl
            rw [bytes_get hget, bytes_get h4]
            by_cases hin : ea ≤ i ∧ i < ea + bs.length
            · have hal' : al = true := by
                rcases h.al with h | ⟨h, e⟩
                · exact h
                · rw [e, hal _ _ h]; rfl
              subst hal'
              obtain ⟨x0, hx0, hl0, hr0, hw0⟩ := acc_in (s' := s') (kd := kd) (nt := nt) (sρ := withSnap B ρ) (a := a0) (ea := ea) (nb := bs.length)
                (by rw [bytes_get hm0]; exact hbd)
              have hsame : bs = (ms.BYTES.drop ea).take bs.length := by
                cases kd with
                | rd o =>
                  have hrs : (m0.BYTES.drop ea).take bs.length = (ms.BYTES.drop ea).take bs.length :=
                    slice_of_map (by simp; omega) (by omega) fun p v hp => by
                      have := hRd x0 a0 ea (by rw [h.eq]; exact hx0) hl0 p v (by rw [hr0 (by intro o h; cases h), bytes_get hm0]; exact hp)
                      rwa [bytes_get h4] at this
                  rcases h.nw o rfl with h5 | ⟨exp, h5, h6⟩
                  · exact absurd hfp (h5 _ _ _)
                  · rw [← hrs]; exact hcx exp h5 m0 hm0 (by rw [bytes_get hm0] at h6; exact h6)
                | wr o =>
                  exfalso; refine hno x0 (by rw [h.eq]; exact hx0) ea hl0 ⟨hin.1, ?_⟩
                  rw [hw0 (by intro o h; cases h), List.length_map, slice_len]
                  · exact hin.2
                  · rw [bytes_get (s := s') (a := a0) (m := { m0 with BYTES := _ }) (by rw [e1, wrM_get, ite_eq_left rfl, hm0]; rfl)]
                    rw [splice_len hbd]; exact hbd
                | rmw =>
                  exfalso; refine hno x0 (by rw [h.eq]; exact hx0) ea hl0 ⟨hin.1, ?_⟩
                  rw [hw0 (by intro o h; cases h), List.length_map, slice_len]
                  · exact hin.2
                  · rw [bytes_get (s := s') (a := a0) (m := { m0 with BYTES := _ }) (by rw [e1, wrM_get, ite_eq_left rfl, hm0]; rfl)]
                    rw [splice_len hbd]; exact hbd
              have h7 := splice_slice (l := ms.BYTES) (bs := bs) (ea := ea) (by omega)
              have e3 := congrArg (·[i - ea]?) (h7.trans hsame)
              simp only [List.getElem?_take_of_lt (show i - ea < bs.length by omega), List.getElem?_drop, show ea + (i - ea) = i by omega] at e3
              exact e3
            · exact splice_out (by omega) (by omega)
        · exact absurd ((shS _).1 hs) (h.fp _ _ _ _ hfp)
      · have : (pm M' s').MEMS[a]? = S.MEMS[a]? := by
          show M'[a]? = _; rw [e2, wrM_get, ite_eq_right ha]
        unfold bytesOf; rw [this]
  · intro x hx a ea hl p v hp
    rcases hsh with ⟨a1, ea1, nb, kd, nt, al, h⟩ | h
    · rw [h.eq] at hx
      obtain ⟨rfl, rfl, hb, hal', hk1, hk2⟩ := acc_dat hx hl
      have hnr : ∀ o, kd ≠ .rd o := fun o e => by rw [hk1 o e] at hp; simp at hp
      rw [hk2 hnr] at hp
      rcases virt_get hV a with ⟨h3, h4⟩ | ⟨mb, ms, h3, h4⟩
      · exfalso; have := h.shr; unfold Shr at this; rw [snap_get, h3] at this; cases this
      have hm0' : ∃ m0, (withSnap B ρ).MEMS[a]? = some m0 := by rw [snap_get, h3]; exact ⟨_, rfl⟩
      obtain ⟨m0, hm0⟩ := hm0'
      have hle : m0.BYTES.length = ms.BYTES.length := hL _ (by rw [h.ln]; exact .head _) a m0 ms rfl hm0 h4
      rw [bytes_get hm0] at hb
      rcases hU with ⟨e1, e2, hnw⟩ | ⟨a0, ea0, bs, hfp, ⟨m0', hm0', hbd⟩, -, e1, e2, -⟩
      · have hrd : (∀ o, kd ≠ .wr o) := by
          rcases hnw a ea nb (h.wr hnr) with h5 | h5 | ⟨h5, h6⟩
          · rcases h.fp _ h5 with e | ⟨_, e⟩ | ⟨w, e, h6⟩
            · cases e
            · cases e
            · cases e; exact h6 rfl
          · have := h5 m0 hm0; omega
          · exact absurd (hal _ _ h5) h6
        subst hal'
        obtain ⟨x0, hx0, hl0, hr0, -⟩ := acc_in (s' := s') (kd := kd) (nt := nt) (sρ := withSnap B ρ) (a := a) (ea := ea) (nb := nb)
          (by rw [bytes_get hm0]; exact hb)
        have hbs : bytesOf s' a = m0.BYTES := bytes_get (by rw [e1]; exact hm0)
        have := hRd x0 a ea (by rw [h.eq]; exact hx0) hl0 p v (by rw [hr0 hrd, bytes_get hm0, ← hbs]; exact hp)
        have e3 : bytesOf (pm M' s') a = bytesOf S a := by unfold bytesOf; rw [show (pm M' s').MEMS = S.MEMS from e2]
        rw [e3]; exact this
      · rcases h.fp _ hfp with e | ⟨_, e⟩ | ⟨w, e, -⟩
        · cases e
        · cases e
        · cases e
          rw [hm0] at hm0'; cases hm0'
          rw [bytes_get (s := s') (a := a) (m := { m0 with BYTES := _ }) (by rw [e1, wrM_get, ite_eq_left rfl, hm0]; rfl)] at hp
          rw [bytes_get (s := pm M' s') (a := a) (m := { ms with BYTES := _ }) (by show M'[a]? = _; rw [e2, wrM_get, ite_eq_left rfl, h4]; rfl)]
          have hp' := hp
          simp only [slice] at hp'
          rw [splice_slice hbd] at hp'
          have hlt : p < bs.length := by
            have := (List.getElem?_eq_some_iff.1 hp').1; simpa using this
          have h7 := splice_slice (l := ms.BYTES) (bs := bs) (ea := ea) (by omega)
          have e3 := congrArg (·[p]?) h7
          simp only [List.getElem?_take_of_lt hlt, List.getElem?_drop] at e3
          rw [e3, ← List.getElem?_map]; exact hp'
    · exfalso
      rcases h.acts x hx with rfl | ⟨o, a', rfl⟩
      · cases hl
      · simp [Relaxed.write] at hp
  · intro x hx a ea hl hw
    rcases hsh with ⟨a1, ea1, nb, kd, nt, al, h⟩ | h
    · rw [h.eq] at hx
      obtain ⟨rfl, rfl, hb, hal', hk1, hk2⟩ := acc_dat hx hl
      have hnr : ∀ o, kd ≠ .rd o := fun o e => hw (hk1 o e)
      have hrl : (read x).length ≤ nb := by
        subst hal'
        unfold accActs at hx
        rcases List.mem_cons.1 hx with rfl | hx
        · simp [lenRd, loc?, lenLoc, dataLoc] at hl
        · split at hx
          · have hx := List.mem_singleton.1 hx
            cases kd <;> subst hx <;> simp [Relaxed.read, bsv, StoreVal.elems, slice] <;> omega
          · cases hx
      refine Nat.le_trans hrl ?_
      rw [hk2 hnr, List.length_map, slice_len]
      · exact Nat.le_refl _
      rcases hU with ⟨e1, -, -⟩ | ⟨a0, ea0, bs, hfp, ⟨m0', hm0', hbd⟩, -, e1, -, -⟩
      · unfold bytesOf; rw [e1]; exact hb
      · rcases h.fp _ hfp with e | ⟨_, e⟩ | ⟨w, e, -⟩
        · cases e
        · cases e
        · cases e
          rw [bytes_get (s := s') (a := a) (m := { m0' with BYTES := _ }) (by rw [e1, wrM_get, ite_eq_left rfl, hm0']; rfl)]
          rw [splice_len hbd]; exact hbd
    · exfalso
      rcases h.acts x hx with rfl | ⟨o, a', rfl⟩
      · cases hl
      · exact hw rfl
  · show S.MEMS.length = M'.length
    rcases hU with ⟨-, e2, -⟩ | ⟨_, _, _, _, _, _, _, e2, _⟩ <;> rw [e2]
    simp [wrM]
  · intro a m0 m2 h1 h2
    have hl := hSim.1
    rcases hU with ⟨-, e2, -⟩ | ⟨a0, ea, bs, hfp, ⟨m0', hm0', hbd⟩, -, e1, e2, -⟩
    · rw [show (pm M' s').MEMS = S.MEMS from e2, h1] at h2; cases h2; exact ⟨rfl, rfl⟩
    · have hx : a < s'.MEMS.length := by
        rw [aft.1]; exact (List.getElem?_eq_some_iff.1 h2).1
      obtain ⟨-, ⟨m0'', h3, h4, h5⟩, -⟩ := aft.2 a _ m2 (List.getElem?_eq_getElem hx) h2
      rw [h1] at h3; cases h3; exact ⟨h4, h5⟩

end Jeongbon.Logic
