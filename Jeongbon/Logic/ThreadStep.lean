import Jeongbon.Logic.Tau
import Jeongbon.Logic.WSof
import Jeongbon.Rules.Access

/-!
# 스레드의 IL 스텝을 상태 해석에 올리기 (무신뢰, design.md 8.6 "가상 저장소")

- `LenC`: 길이 영역에 쓰인 값은 모두 실제 저장소의 길이다. 그래서 길이 읽기의 값은 언제나 맞다(`lenRd_ok`).
- `hp π S`: 권한 `π`와 가상 저장소 `S`가 정하는 스레드의 칸들.
- `AccP π S`: 발자국의 접근이 자기 권한 안이다.
- `plain_acc`, `plain_step`: 권한 안의 스텝은 접근 규율을 지키고, 가상 저장소의 스텝으로 옮겨지며, 상태 해석을 다시 세운다.
-/

namespace Jeongbon.Logic.Conc
open Jeongbon.Wasm Jeongbon.Wasm.ScDrf Relaxed Jeongbon.Assemble

def lenReg (a : Nat) : Reg := ⟨a, .LEN⟩

/-- 길이 영역에 쓰인 값은 실제 길이이고, 데이터 접근은 모두 길이 안이다 -/
def LenC (acts : Nat → Option (Actor × WAct)) (n : Nat) (B : store) : Prop :=
  ∀ j e a x, j < n → trace acts j = some e → actAt (lenReg a) e = some x → ∀ v ∈ write x, v = (bytesOf B a).length

theorem trace_new {acts : Nat → Option (Actor × WAct)} {n : Nat} {yy : Actor × WAct} :
    ∃ e, trace (upd acts n (some yy)) n = some e ∧ e.acts = yy.2.mem := by
  simp [trace, upd]

theorem lenC_step {acts : Nat → Option (Actor × WAct)} {n : Nat} {yy : Actor × WAct} {B B' : store} {e : Relaxed.Event}
    (h : LenC acts n B) (he : trace (upd acts n (some yy)) n = some e)
    (hB : ∀ a, (bytesOf B' a).length = (bytesOf B a).length)
    (hno : ∀ a x, actAt (lenReg a) e = some x → write x = []) : LenC (upd acts n (some yy)) (n + 1) B' := by
  intro j ej a x hj hej hx v hv
  rcases Nat.lt_or_ge j n with hjn | hjn
  · rw [trace_upd_lt hjn] at hej; rw [hB]; exact h j ej a x hjn hej hx v hv
  · have : j = n := by omega
    subst this
    rw [he] at hej; cases hej
    rw [hno a x hx] at hv; cases hv

section

variable {acts : Nat → Option (Actor × WAct)} {n : Nat} {yy : Actor × WAct} {e : Relaxed.Event}

theorem read_len {B : store} (h : LenC acts n B) (hsc : ScAt (upd acts n (some yy)) n)
    (he : trace (upd acts n (some yy)) n = some e) {a : Nat} {b : Act} (hb : actAt (lenReg a) e = some b)
    {v : Nat} (hv : read b = [v]) : v = (bytesOf B a).length := by
  obtain ⟨j, eW, hok, hW, aR, aW, haR, haW, j', v', hrv, hwv, -, -⟩ :=
    hsc e (lenReg a) b he hb (by unfold reading; rw [hv]; simp) 0 (by rw [hv]; simp)
  rw [hb] at haR; cases haR
  have hjn : j < n := by
    by_cases hl : LenRd (lenReg a) b
    · exact (hok.1 hl).1
    · exact (hok.2 hl).1
  rw [trace_upd_lt hjn] at hW
  rw [hv] at hrv; cases hrv
  exact h j eW a aW hjn hW haW _ (List.mem_of_getElem? hwv)

end

/-- 스레드 스텝은 초기화 쓰기를 내지 않는다 -/
theorem memActs_noInit (sρ s' : store) (g : frame) (vs : List instr) (failed : Prop) (i : instr) :
    ∀ y ∈ memActs sρ s' g vs failed i, ord? y ≠ some .INIT := by
  have h1 : ∀ (a ea nb : Nat) (k : Kind) (nt al : Bool), kindOrd k ≠ .INIT → ∀ y ∈ accActs sρ s' a ea nb k nt al, ord? y ≠ some .INIT := by
    intro a ea nb k nt al hk y hy
    unfold accActs at hy
    rcases List.mem_cons.1 hy with rfl | hy
    · simp [lenRd, ord?]
    · split at hy
      · have hy := List.mem_singleton.1 hy
        cases k <;> subst hy <;> simpa [ord?, kindOrd] using hk
      · cases hy
  have h2 : ∀ x ao pos N k int seq, kindOrd k ≠ .INIT → ∀ y ∈ acc sρ s' g vs x ao pos N k int seq, ord? y ≠ some .INIT := by
    intro x ao pos N k int seq hk y hy
    unfold acc at hy; split at hy
    · exact h1 _ _ _ _ _ _ hk y hy
    · cases hy
  have h3 : ∀ x o, o ≠ .INIT → ∀ y ∈ lenActs sρ g x o, ord? y ≠ some .INIT := by
    intro x o ho y hy
    unfold lenActs at hy; split at hy
    · have := List.mem_singleton.1 hy; subst this; simpa [ord?] using ho
    · cases hy
  have h4 : ∀ b, kindOrd (cond b Kind.rmw (.rd .SEQCST)) ≠ .INIT := by intro b; cases b <;> simp [kindOrd]
  intro y hy
  unfold memActs at hy
  split at hy <;> first
    | exact h2 _ _ _ _ _ _ _ (h4 _) y hy
    | (refine h2 _ _ _ _ _ _ _ ?_ y hy; simp [kindOrd]; done)
    | exact h3 _ _ (by simp) y hy
    | (simp only [List.mem_singleton] at hy; subst hy; simp [ord?]; done)
    | (cases hy; done)
    | skip
  · split at hy
    · split at hy
      · have := List.mem_singleton.1 hy; subst this; simp [ord?]
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl <;> simp [ord?]
    · cases hy
  · rcases List.mem_append.1 hy with hy | hy
    · exact h3 _ _ (by simp) y hy
    · split at hy
      · cases hy
      · exact h3 _ _ (by simp) y hy

/-! ## 실제 스텝의 동작들 -/

/-- 실제 IL 스텝 하나 (스냅숏 위) -/
structure Real (I : Impl) (B : store) (f : frame) (l : List instr) (s' : store) (f' : frame) (l' : List instr)
    (macts : List Act) : Prop where
  ex : ∃ (ρ : Snap) (g : frame) (vs : List instr) (i : instr) (k : List instr → List instr) (failed : Prop),
    IStep I noHost (mkConfig (withSnap B ρ) f l) (mkConfig s' f' l') ∧ focus f l = some (g, vs, i, k) ∧
    macts = memActs (withSnap B ρ) s' g vs failed i
  wild : Fp.wild ∉ fpF f l

section real

variable {I : Impl} {B S s' : store} {f f' : frame} {l l' : List instr} {macts : List Act}

/-- 동작의 두 꼴 -/
theorem Real.shape (h : Real I B f l s' f' l' macts) : ∃ sρ : store, (∀ a, Shr sρ a ↔ Shr B a) ∧ (
    (∃ a ea nb kd nt al, AccS sρ s' (fpF f l) (lnF f l) macts a ea nb kd nt al) ∨ LenS sρ (fpF f l) (lnF f l) macts) := by
  obtain ⟨ρ, g, vs, i, k, failed, hst, hf, hm⟩ := h.ex
  refine ⟨withSnap B ρ, fun a => shr_snap, ?_⟩
  rw [hm]
  useI I, noHost
  exact shape_of hf h.wild (step_fps hst _ _ _ rfl)

theorem Real.noInit (h : Real I B f l s' f' l' macts) : ∀ y ∈ macts, ord? y ≠ some .INIT := by
  obtain ⟨ρ, g, vs, i, k, failed, hst, hf, hm⟩ := h.ex
  rw [hm]; exact memActs_noInit _ _ _ _ _ _

theorem Real.lenOk (h : Real I B f l s' f' l' macts) : ∀ y ∈ macts, LenOk y := by
  obtain ⟨ρ, g, vs, i, k, failed, hst, hf, hm⟩ := h.ex
  rw [hm]; exact memActs_lenOk _ _ _ _ _ _

/-- 길이 영역의 동작은 모두 같은 값의 읽기다 -/
theorem Real.lens (h : Real I B f l s' f' l' macts) : ∃ L : Nat → Nat, ∀ x ∈ macts, ∀ a, (loc? x).map (·.reg) = some (lenReg a) →
    read x = [L a] ∧ write x = [] ∧ isQueue x = false := by
  obtain ⟨sρ, hshr, ⟨a0, ea, nb, kd, nt, al, h⟩ | h⟩ := h.shape
  · refine ⟨fun a => (bytesOf sρ a).length, fun x hx a hl => ?_⟩
    rw [h.eq] at hx
    unfold accActs at hx
    rcases List.mem_cons.1 hx with rfl | hx
    · simp [lenRd, loc?, lenLoc, lenReg] at hl; subst hl
      exact ⟨rfl, rfl, rfl⟩
    · split at hx
      · have hx := List.mem_singleton.1 hx
        cases kd <;> subst hx <;> simp [loc?, dataLoc, lenReg] at hl
      · cases hx
  · refine ⟨fun a => (bytesOf sρ a).length, fun x hx a hl => ?_⟩
    rcases h.acts x hx with rfl | ⟨o, a', rfl⟩
    · cases hl
    · simp [loc?, lenLoc, lenReg] at hl; subst hl; exact ⟨rfl, rfl, rfl⟩

/-- 데이터 동작은 하나이고 그 영역의 동작이다 -/
theorem Real.dat (h : Real I B f l s' f' l' macts) {e : Relaxed.Event} (he : e.acts = macts) {x : Act} (hx : x ∈ macts)
    {a ea : Nat} (hl : loc? x = some (dataLoc a ea)) : actAt (dataReg a) e = some x ∧ Shr B a ∧
      ∃ nb, (∀ k ∈ range x, ea ≤ k ∧ k < ea + nb) ∧ (∃ w, Fp.mem (some a) (some ea) nb w ∈ fpF f l) ∧
        (writing x → Fp.mem (some a) (some ea) nb true ∈ fpF f l) := by
  obtain ⟨sρ, hshr, ⟨a0, ea0, nb, kd, nt, al, h⟩ | h⟩ := h.shape
  · have hx0 := hx
    rw [h.eq] at hx
    obtain ⟨rfl, rfl, hb, hal, hk1, hk2⟩ := acc_dat hx hl
    have hat : actAt (dataReg a) e = some x := by
      unfold actAt; rw [he, h.eq]
      unfold accActs at hx ⊢
      rw [List.find?_cons_of_neg (by simp [lenRd, loc?, lenLoc, dataReg])]
      rcases List.mem_cons.1 hx with rfl | hx
      · simp [lenRd, loc?, lenLoc, dataLoc] at hl
      · split at hx
        · rename_i hc
          have hx := List.mem_singleton.1 hx
          rw [ite_eq_left hc, ← hx]
          rw [List.find?_cons_of_pos]
          cases kd <;> subst hx <;> simp [isQueue, loc?, dataLoc, dataReg]
        · cases hx
    obtain ⟨-, -, hr, hw, -⟩ := actAt_accActs (he.trans h.eq) hat
    refine ⟨hat, (hshr _).1 h.shr, nb, fun k hk => range_acc hl hr hw hk, h.rd, fun hwr => h.wr fun o e => hwr (hk1 o e)⟩
  · exfalso
    rcases h.acts x hx with rfl | ⟨o, a', rfl⟩
    · cases hl
    · simp [loc?, lenLoc, dataLoc] at hl

theorem Real.at_dat (_h : Real I B f l s' f' l' macts) {e : Relaxed.Event} (he : e.acts = macts) {a : Nat} {x : Act}
    (hx : actAt (dataReg a) e = some x) : x ∈ macts ∧ ∃ ea, loc? x = some (dataLoc a ea) := by
  obtain ⟨h1, -, h3⟩ := actAt_spec hx
  refine ⟨he ▸ h1, ?_⟩
  cases hl : loc? x with
  | none => rw [hl] at h3; cases h3
  | some l0 =>
    rw [hl] at h3; simp only [Option.map_some, Option.some.injEq] at h3
    exact ⟨l0.off, by cases l0; simp_all [dataLoc, dataReg]⟩

/-- 길이 읽기의 값은 실제 길이다 -/
theorem Real.lenRd_ok (h : Real I B f l s' f' l' macts) {acts : Nat → Option (Actor × WAct)} {n : Nat} {yy : Actor × WAct}
    {e : Relaxed.Event} (hy : yy.2.mem = macts) (hV : Virt B S) (hLC : LenC acts n B) (hsc : ScAt (upd acts n (some yy)) n)
    (he : trace (upd acts n (some yy)) n = some e) : LenRdOk S macts := by
  intro o a v hx
  have hea : e.acts = macts := by
    obtain ⟨e', h1, h2⟩ := trace_new (acts := acts) (n := n) (yy := yy)
    rw [he] at h1; cases h1; rw [h2, hy]
  obtain ⟨L, hL⟩ := h.lens
  have h1 := (hL _ hx a rfl).1
  have hBS : (bytesOf B a).length = (bytesOf S a).length := by
    rcases virt_get hV a with ⟨h3, h4⟩ | ⟨mb, ms, h3, h4⟩
    · unfold bytesOf; rw [h3, h4]
    · rw [bytes_get h3, bytes_get h4]; exact (hV.ty a mb ms h3 h4).2.1
  cases hat : actAt (lenReg a) e with
  | none =>
    unfold actAt at hat
    have := List.find?_eq_none.1 hat _ (hea ▸ hx)
    simp [isQueue, loc?, lenLoc, lenReg] at this
  | some x =>
    obtain ⟨h5, -, h6⟩ := actAt_spec hat
    have h7 := (hL _ (hea ▸ h5) a h6).1
    have h8 := read_len hLC hsc he hat h7
    simp [Relaxed.read, StoreVal.elems] at h1
    rw [h1, h8, hBS]

theorem Real.noLenW (h : Real I B f l s' f' l' macts) {e : Relaxed.Event} (he : e.acts = macts) :
    ∀ a x, actAt (lenReg a) e = some x → write x = [] := by
  intro a x hx
  obtain ⟨L, hL⟩ := h.lens
  obtain ⟨h5, -, h6⟩ := actAt_spec hx
  exact (hL _ (he ▸ h5) a h6).2.1

/-- 실제 스텝 → 가상 스텝 -/
theorem Real.virt (h : Real I B f l s' f' l' macts) (hV : Virt B S) (hwS : store.wf S)
    (hal : ∀ ea n, Fp.al (some ea) n ∈ fpF f l → ea % n = 0) (hLn : LenRdOk S macts) (hRd : DatRdOk S macts) :
    ∃ S', IStep I noHost (mkConfig S f l) (mkConfig S' f' l') ∧ Virt (commit B s' macts) S' ∧ Moved S S' macts := by
  obtain ⟨ρ, g, vs, i, k, failed, hst, hf, hm⟩ := h.ex
  exact tau_core hV hwS hst hf hm h.wild hal hLn hRd

end real

/-! ## 권한과 칸 -/

def bval (S : store) (a k : Nat) : Option Nat := ((bytesOf S a)[k]?).map byteVal

abbrev Perm := Nat × Nat → Option Rat

/-- 권한과 저장소가 정하는 칸들 -/
def hp (π : Perm) (S : store) : SHeap := fun c => match π c, bval S c.1 c.2 with
  | some q, some v => .own q v
  | _, _ => .none

theorem hp_own {π : Perm} {S : store} {a k : Nat} {q : Rat} {v : Nat} (h : hp π S (a, k) = .own q v) :
    π (a, k) = some q ∧ bval S a k = some v := by
  unfold hp at h
  split at h
  · cases h; exact ⟨‹_›, ‹_›⟩
  · cases h

theorem hp_some {π : Perm} {S : store} {a k : Nat} {q : Rat} {v : Nat} (h1 : π (a, k) = some q) (h2 : bval S a k = some v) :
    hp π S (a, k) = .own q v := by
  unfold hp; simp only [h1, h2]

theorem hp_def {π : Perm} {S : store} (a k : Nat) : hp π S (a, k) = .none ∨ ∃ q v, π (a, k) = some q ∧ bval S a k = some v ∧
    hp π S (a, k) = .own q v := by
  cases h : hp π S (a, k) with
  | none => exact .inl rfl
  | own q v => exact .inr ⟨q, v, (hp_own h).1, (hp_own h).2, rfl⟩
  | bad => unfold hp at h; split at h <;> cases h

theorem bval_lt {S : store} {a k v : Nat} (h : bval S a k = some v) : k < (bytesOf S a).length := by
  unfold bval at h
  cases hb : (bytesOf S a)[k]? with
  | none => rw [hb] at h; cases h
  | some b => exact (List.getElem?_eq_some_iff.1 hb).1

theorem bval_of_lt {S : store} {a k : Nat} (h : k < (bytesOf S a).length) : ∃ v, bval S a k = some v := by
  unfold bval; rw [List.getElem?_eq_getElem h]; exact ⟨_, rfl⟩

/-- 발자국의 접근이 자기 권한 안이다 (공유되지 않은 메모리는 상관없다) -/
def AccP (π : Perm) (S : store) : Fp → Prop
  | .mem (some a) (some ea) n w => ¬ Shr S a ∨ ∀ k, ea ≤ k → k < ea + n → k < (bytesOf S a).length →
      ∃ q, π (a, k) = some q ∧ (w = true → q = 1)
  | .mem _ _ _ _ => False
  | .al (some ea) n => ea % n = 0
  | .wild => False
  | _ => True

/-- 모든 앞선 데이터 접근은 길이 안이다 -/
def DatC (acts : Nat → Option (Actor × WAct)) (n : Nat) (B : store) : Prop :=
  ∀ j e a x, j < n → trace acts j = some e → actAt (dataReg a) e = some x → ∀ k ∈ range x, k < (bytesOf B a).length

theorem datC_step {acts : Nat → Option (Actor × WAct)} {n : Nat} {yy : Actor × WAct} {B B' : store} {e : Relaxed.Event}
    (h : DatC acts n B) (he : trace (upd acts n (some yy)) n = some e)
    (hB : ∀ a, (bytesOf B' a).length = (bytesOf B a).length)
    (hno : ∀ a x, actAt (dataReg a) e = some x → ∀ k ∈ range x, k < (bytesOf B a).length) :
    DatC (upd acts n (some yy)) (n + 1) B' := by
  intro j ej a x hj hej hx v hv
  rcases Nat.lt_or_ge j n with hjn | hjn
  · rw [trace_upd_lt hjn] at hej; rw [hB]; exact h j ej a x hjn hej hx v hv
  · have : j = n := by omega
    subst this
    rw [he] at hej; cases hej
    rw [hB]; exact hno a x hx v hv

theorem virt_len {B S : store} (hV : Virt B S) (a : Nat) : (bytesOf B a).length = (bytesOf S a).length := by
  rcases virt_get hV a with ⟨h3, h4⟩ | ⟨mb, ms, h3, h4⟩
  · unfold bytesOf; rw [h3, h4]
  · rw [bytes_get h3, bytes_get h4]; exact (hV.ty a mb ms h3 h4).2.1

theorem moved_len {S S' : store} {acts : List Act} (h : Moved S S' acts) (a : Nat) : (bytesOf S' a).length = (bytesOf S a).length := by
  unfold bytesOf
  rcases Nat.lt_or_ge a S.MEMS.length with h1 | h1
  · have h2 : a < S'.MEMS.length := h.mlen ▸ h1
    have e1 := List.getElem?_eq_getElem h1
    have e2 := List.getElem?_eq_getElem h2
    rw [e1, e2]; exact (h.same a _ _ e1 e2).1
  · rw [List.getElem?_eq_none h1, List.getElem?_eq_none (h.mlen ▸ h1)]

theorem moved_shr {S S' : store} {acts : List Act} (h : Moved S S' acts) (a : Nat) : Shr S' a ↔ Shr S a := by
  unfold Shr
  rcases Nat.lt_or_ge a S.MEMS.length with h1 | h1
  · have h2 : a < S'.MEMS.length := h.mlen ▸ h1
    have e1 := List.getElem?_eq_getElem h1
    have e2 := List.getElem?_eq_getElem h2
    rw [e1, e2]; simp only [Option.any_some]; rw [isShared_ty (h.same a _ _ e1 e2).2]
  · rw [List.getElem?_eq_none h1, List.getElem?_eq_none (h.mlen ▸ h1)]

/-! ## 권한 안의 스텝 -/

section plain

variable {I : Impl} {B S s' : store} {f f' : frame} {l l' : List instr} {macts : List Act}
  {G : Type} [RA G] {K : Nat → Meaning G}
  {acts : Nat → Option (Actor × WAct)} {n t : Nat} {rs : Option Nat → OwnR G} {W : World G}
  {yy : Actor × WAct} {e : Relaxed.Event} {π : Perm}

theorem plain_acc (hs : SIw (WSof K) acts n rs W) (hD : DatC acts n B) (hR : Real I B f l s' f' l' macts)
    (hy : yy.2.mem = macts) (ho : owner yy.1 yy.2 = some t) (he : trace (upd acts n (some yy)) n = some e)
    (hV : Virt B S) (hh : (rs (some t)).heap = hp π S) (hacc : ∀ x ∈ fpF f l, AccP π S x) :
    StepA acts n t rs W yy e := by
  have hea : e.acts = macts := by
    obtain ⟨e', h1, h2⟩ := trace_new (acts := acts) (n := n) (yy := yy)
    rw [he] at h1; cases h1; rw [h2, hy]
  refine ⟨ho, he, fun a x0 k hx hk _ => ?_, fun r b hb hi => ?_, fun z hz => hR.lenOk z (hy ▸ hz)⟩
  · obtain ⟨hm, ea, hl⟩ := hR.at_dat hea hx
    obtain ⟨-, hsh, nb, hrg, ⟨w, hw⟩, hwr⟩ := hR.dat hea hm hl
    obtain ⟨h1, h2⟩ := hrg k hk
    rcases Nat.lt_or_ge k (bytesOf S a).length with hlt | hge
    · obtain ⟨v, hv⟩ := bval_of_lt hlt
      have hshr : Shr S a := (shr_virt hV).2 hsh
      by_cases hwx : writing x0
      · rcases hacc _ (hwr hwx) with h | h
        · exact absurd hshr h
        · obtain ⟨q, hq, hq1⟩ := h k h1 h2 hlt
          exact .inl ⟨q, v, by rw [hh]; exact hp_some hq hv, fun _ => hq1 rfl⟩
      · rcases hacc _ hw with h | h
        · exact absurd hshr h
        · obtain ⟨q, hq, -⟩ := h k h1 h2 hlt
          exact .inl ⟨q, v, by rw [hh]; exact hp_some hq hv, fun h => absurd h hwx⟩
    · refine .inr (.inr fun j eJ x hj hJ hx' hkx => ?_)
      have := hD j eJ a x hj hJ hx' k hkx
      rw [virt_len hV] at this; omega
  · exact absurd hi (hR.noInit b (hea ▸ (actAt_spec hb).1))

/-- 권한 안의 스텝은 어느 불변식 위치도 건드리지 않는다 -/
theorem plain_noY (hs : SIw (WSof K) acts n rs W) (hA : StepA acts n t rs W yy e) (hD : DatC acts n B) (hR : Real I B f l s' f' l' macts)
    (hy : yy.2.mem = macts)
    (hV : Virt B S) (hh : (rs (some t)).heap = hp π S) (hacc : ∀ x ∈ fpF f l, AccP π S x) :
    ∀ ι y c, W.reg ι = some (y, c) → ∀ x0 k, actAt (dataReg y.a) e = some x0 → k ∈ range x0 → ¬ inY y k := by
  intro ι y c hreg x0 k hx hk hin
  have hea : e.acts = macts := by
    obtain ⟨e', h1, h2⟩ := trace_new (acts := acts) (n := n) (yy := yy)
    rw [hA.he] at h1; cases h1; rw [h2, hy]
  obtain ⟨hm, ea, hl⟩ := hR.at_dat hea hx
  obtain ⟨-, hsh, nb, hrg, ⟨w, hw⟩, -⟩ := hR.dat hea hm hl
  obtain ⟨h1, h2⟩ := hrg k hk
  obtain ⟨j, hj, eW, heW, xW, hxW, -, hkW⟩ := hs.inited ι y c hreg k hin
  have hlt := hD j eW y.a xW hj heW hxW k hkW
  rw [virt_len hV] at hlt
  obtain ⟨v, hv⟩ := bval_of_lt hlt
  rcases hacc _ hw with h | h
  · exact h ((shr_virt hV).2 hsh)
  · obtain ⟨q, hq, -⟩ := h k h1 h2 hlt
    have := (hs.excl ι y c hreg k hin).1 (some t)
    rw [hh, hp_some hq hv] at this; cases this

/-- 온전한 권한의 칸은 값을 바꿀 수 있다 -/
theorem upd_hp {π : Perm} {S S' : store} (hl : ∀ a, (bytesOf S' a).length = (bytesOf S a).length)
    (hv : ∀ a k q, π (a, k) = some q → q ≠ 1 → bval S' a k = bval S a k) : RA.Upd (hp π S) (hp π S') := by
  intro fr hfr c
  obtain ⟨a, k⟩ := c
  have hc := hfr (a, k)
  change CellR.valid (CellR.op (hp π S (a, k)) (fr (a, k))) at hc
  show CellR.valid (CellR.op (hp π S' (a, k)) (fr (a, k)))
  rcases hp_def (π := π) (S := S') a k with h | ⟨q, v, h1, h2, h3⟩
  · rw [h]
    rw [CellR.op_comm] at hc
    exact CellR.valid_op _ _ hc
  · have hlt := bval_lt h2
    rw [hl] at hlt
    obtain ⟨v0, hv0⟩ := bval_of_lt hlt
    rw [hp_some h1 hv0] at hc
    rw [h3]
    by_cases hq : q = 1
    · subst hq
      cases hf : fr (a, k) with
      | none => rw [hf] at hc; exact hc
      | bad => rw [hf] at hc; exact hc.elim
      | own q' v' =>
        rw [hf] at hc; exfalso
        simp only [CellR.op] at hc
        split at hc
        · rename_i h; simp only [CellR.valid] at hc; grind
        · exact hc
    · rw [hv a k q h1 hq, hv0] at h2; cases h2; exact hc

/-- **권한 안의 스텝** -/
theorem plain_step (hs : SIw (WSof K) acts n rs W) (hLC : LenC acts n B) (hD : DatC acts n B) (hR : Real I B f l s' f' l' macts)
    (hy : yy.2.mem = macts) (ho : owner yy.1 yy.2 = some t) (he : trace (upd acts n (some yy)) n = some e)
    (hV : Virt B S) (hwS : store.wf S) (hh : (rs (some t)).heap = hp π S) (hπ : ∀ a k q, π (a, k) = some q → Shr S a)
    (hacc : ∀ x ∈ fpF f l, AccP π S x) (hsc : ScAt (upd acts n (some yy)) n) :
    ∃ S', IStep I noHost (mkConfig S f l) (mkConfig S' f' l') ∧ Virt (commit B s' macts) S' ∧
      (∀ a, (bytesOf S' a).length = (bytesOf S a).length) ∧ (∀ a, Shr S' a ↔ Shr S a) ∧
      LenC (upd acts n (some yy)) (n + 1) (commit B s' macts) ∧ DatC (upd acts n (some yy)) (n + 1) (commit B s' macts) ∧
      StepW (WSof K) acts n t rs W yy e none { rs (some t) with heap := hp π S' } W := by
  have hA := plain_acc hs hD hR hy ho he hV hh hacc
  have hnY := plain_noY hs hA hD hR hy hV hh hacc
  have hea : e.acts = macts := by
    obtain ⟨e', h1, h2⟩ := trace_new (acts := acts) (n := n) (yy := yy)
    rw [he] at h1; cases h1; rw [h2, hy]
  have hLn := hR.lenRd_ok hy hV hLC hsc he
  -- 접근한 데이터 바이트는 길이 안이고 자기 칸이다
  have inb : ∀ a x, actAt (dataReg a) e = some x → ∀ k ∈ range x, k < (bytesOf S a).length := by
    intro a x hx k hk
    obtain ⟨hm, ea, hl⟩ := hR.at_dat hea hx
    obtain ⟨sρ, hshr, ⟨a0, ea0, nb, kd, nt, al, h⟩ | h⟩ := hR.shape
    · rw [h.eq] at hm
      obtain ⟨rfl, rfl, hb, -, -⟩ := acc_dat hm hl
      obtain ⟨-, -, hr, hw, -⟩ := actAt_accActs (hea.trans h.eq) hx
      have h1 := range_acc hl hr hw hk
      have := hLn .UNORD a (bytesOf sρ a).length (by rw [h.eq]; exact .head _)
      omega
    · rcases h.acts x hm with rfl | ⟨o, a', rfl⟩
      · cases hl
      · simp [loc?, lenLoc, dataLoc] at hl
  have own : ∀ a x, actAt (dataReg a) e = some x → ∀ k ∈ range x, ∃ q v, (rs (some t)).heap (a, k) = .own q v ∧ bval S a k = some v ∧ (writing x → q = 1) := by
    intro a x hx k hk
    obtain ⟨hm, ea, hl⟩ := hR.at_dat hea hx
    obtain ⟨-, hsh, nb, hrg, ⟨w, hw⟩, hwr⟩ := hR.dat hea hm hl
    obtain ⟨h1, h2⟩ := hrg k hk
    have hlt := inb a x hx k hk
    obtain ⟨v, hv⟩ := bval_of_lt hlt
    have hshr : Shr S a := (shr_virt hV).2 hsh
    by_cases hwx : writing x
    · rcases hacc _ (hwr hwx) with h | h
      · exact absurd hshr h
      · obtain ⟨q, hq, hq1⟩ := h k h1 h2 hlt
        exact ⟨q, v, by rw [hh]; exact hp_some hq hv, hv, fun _ => hq1 rfl⟩
    · rcases hacc _ hw with h | h
      · exact absurd hshr h
      · obtain ⟨q, hq, -⟩ := h k h1 h2 hlt
        exact ⟨q, v, by rw [hh]; exact hp_some hq hv, hv, fun h => absurd h hwx⟩
  have hRd : DatRdOk S macts := by
    intro x a ea hx hl p v hp
    obtain ⟨hat, -⟩ := hR.dat hea hx hl
    have hoff : offset x = ea := by unfold offset; rw [hl]; rfl
    have hpl : p < (read x).length := (List.getElem?_eq_some_iff.1 hp).1
    have hk : ea + p ∈ range x := by
      unfold range; rw [hl]; simp only [dataLoc, List.mem_range'_1]; omega
    obtain ⟨q, v', h1, h2, -⟩ := own a x hat _ hk
    have := read_val hsc he hat (by intro h; rw [h] at hpl; simp at hpl) hpl (v := v') (by rw [hoff]; exact hs.agree _ a _ q v' h1)
    rw [hp] at this; cases this
    exact h2
  have hal : ∀ ea n, Fp.al (some ea) n ∈ fpF f l → ea % n = 0 := fun ea n h => hacc _ h
  obtain ⟨S', hst, hV', hM⟩ := hR.virt hV hwS hal hLn hRd
  have hlen := moved_len hM
  have hlB : ∀ a, (bytesOf (commit B s' macts) a).length = (bytesOf B a).length := fun a => by
    rw [virt_len hV', hlen, virt_len hV]
  -- 스텝 뒤 값
  have out : ∀ a k, Shr S a → (∀ x, actAt (dataReg a) e = some x → writing x → k ∉ range x) → bval S' a k = bval S a k := by
    intro a k hsa hno
    unfold bval; rw [hM.out a k hsa]
    intro x hx ea hl hc
    obtain ⟨hat, -⟩ := hR.dat hea hx hl
    refine hno x hat (fun h => by rw [h] at hc; simp at hc; omega) ?_
    unfold range; rw [hl]; simp only [dataLoc, List.mem_range'_1]; omega
  have hU : RA.Upd (hp π S) (hp π S') := by
    refine upd_hp hlen fun a k q hq hq1 => out a k (hπ a k q hq) fun x hx hwx hk => ?_
    obtain ⟨q', v, h1, -, h3⟩ := own a x hx k hk
    rw [hh] at h1
    have := (hp_own h1).1; rw [hq] at this; cases this
    exact hq1 (h3 hwx)
  refine ⟨S', hst, hV', hlen, moved_shr hM, lenC_step hLC he hlB (hR.noLenW hea),
    datC_step hD he hlB (fun a x hx k hk => by rw [virt_len hV]; exact inb a x hx k hk), ?_⟩
  have hnO : ∀ ι, ¬ Opens rs W t e ι := by
    rintro ι ⟨y, c, b, hreg, -, hb, hrb, hex⟩
    by_cases h0 : y.len = 0
    · have : range b = [] := by rw [hex.2, h0]; rfl
      obtain ⟨hm, ea, hl⟩ := hR.at_dat hea hb
      unfold range at this; rw [hl] at this
      have h1 := congrArg List.length this
      rw [List.length_range', List.length_nil] at h1; exact hrb (List.eq_nil_of_length_eq_zero (by omega))
    · have hin : inY y y.off := ⟨Nat.le_refl _, by omega⟩
      exact hnY ι y c hreg b y.off hb (by rw [hex.2]; simp [List.mem_range'_1]; omega) hin
  have hnT : ∀ ι, ¬ Tch (upd acts n (some yy)) n W W ι := by
    rintro ι ⟨y, c, hreg, ⟨e', x', k, he', hx', -, hk, hin⟩ | hn⟩
    · rw [he] at he'; cases he'
      exact hnY ι y c hreg x' k hx' hk hin
    · rw [hreg] at hn; cases hn
  have hsame : ∀ c, fr (hp π S' c) = fr (hp π S c) := by
    rintro ⟨a, k⟩
    rcases hp_def (π := π) (S := S') a k with h | ⟨q, v, h1, h2, h3⟩
    · rcases hp_def (π := π) (S := S) a k with h' | ⟨q, v, h1, h2, h3⟩
      · rw [h, h']
      · have := bval_lt h2; rw [← hlen] at this
        obtain ⟨v', hv'⟩ := bval_of_lt this
        rw [hp_some h1 hv'] at h; cases h
    · have := bval_lt h2; rw [hlen] at this
      obtain ⟨v', hv'⟩ := bval_of_lt this
      rw [h3, hp_some h1 hv']; rfl
  have hnone : ∀ c, hp π S c = .none → hp π S' c = .none := by
    rintro ⟨a, k⟩ h
    rcases hp_def (π := π) (S := S') a k with h' | ⟨q, v, h1, h2, h3⟩
    · exact h'
    · have := bval_lt h2; rw [hlen] at this
      obtain ⟨v', hv'⟩ := bval_of_lt this
      rw [hp_some h1 hv'] at h; cases h
  have hcomp : Compat2 (setR rs (some t) { rs (some t) with heap := hp π S' }) W := by
    have := compat2_move (ι := 0) hs.compat (t := some t) (r' := { rs (some t) with heap := hp π S' }) (ri' := W.ri 0) (gi' := W.gi 0)
      (by rw [hh]; exact hU.frame _) (RA.Upd.refl _)
    intro L M hL hM
    have h := this L M hL hM
    have e1 : upd W.ri 0 (W.ri 0) = W.ri := by funext j; simp only [upd]; split <;> simp_all
    have e2 : upd W.gi 0 (W.gi 0) = W.gi := by funext j; simp only [upd]; split <;> simp_all
    simp only [e1, e2] at h; exact h
  refine StepW.mk hA.ho hA.he hA.acc hA.fresh hA.len
    (fun a k M _ hM => .inr ⟨[], by simp, by simp, ?cons⟩)
    (fun ι p hp => .inl hp) (fun _ _ h => h) (fun _ _ h => .inl h) (fun _ _ h => by cases h) (fun _ _ h => by cases h)
    (fun ι _ => ⟨fun a k q v hq => ⟨q, hq, Rat.le_refl⟩, fun _ _ h => h⟩)
    (fun ι ht => absurd ht (hnT ι))
    (fun ι y c hreg k hin => ⟨?excl, (hs.excl ι y c hreg k hin).2⟩)
    hcomp (fun a k q v hq => ?val) (fun ι ht => absurd ht (hnT ι)) ?ws
  case cons =>
    have : M = [] := by
      cases M with
      | nil => rfl
      | cons ι M =>
        rcases hM ι (by simp) with h | h
        · exact absurd h (hnO ι)
        · exact absurd h (hnT ι)
    subst this
    simp only [fsum_nil, hh, hsame]; exact Rat.le_refl
  case excl =>
    have := (hs.excl ι y c hreg k hin).1 (some t)
    rw [hh] at this; exact hnone _ this
  case val =>
    obtain ⟨h1, h2⟩ := hp_own hq
    by_cases hw : ∃ x, actAt (dataReg a) e = some x ∧ writing x ∧ k ∈ range x
    · obtain ⟨x, hx, hwx, hk⟩ := hw
      obtain ⟨hm, ea, hl⟩ := hR.at_dat hea hx
      have hoff : offset x = ea := by unfold offset; rw [hl]; rfl
      have hfl := hM.full x hm a ea hl hwx
      have hk' : ea ≤ k ∧ k < ea + (write x).length := by
        unfold range at hk; rw [hl] at hk; simp only [dataLoc, List.mem_range'_1] at hk; omega
      have hge : (write x)[k - ea]? = some ((write x)[k - ea]'(by omega)) := List.getElem?_eq_getElem _
      have := hM.wr x hm a ea hl (k - ea) _ hge
      rw [show ea + (k - ea) = k by omega] at this
      unfold bval at h2; rw [this] at h2; cases h2
      exact memIs_written he hx hk (by rw [hoff]; exact hge)
    · rw [out a k (hπ a k q h1) (fun x hx hwx hk => hw ⟨x, hx, hwx, hk⟩)] at h2
      apply memIs_keep (hs.agree (some t) a k q v (by rw [hh]; exact hp_some h1 h2))
      rintro ⟨e', he', x', hx', hwx, hkx⟩
      rw [he] at he'; cases he'
      exact hw ⟨x', hx', hwx, hkx⟩
  case ws =>
    exact wsOf_keep hs.ws he fun ι y c hreg x0 k hx hk _ => hnY ι y c hreg x0 k hx hk

end plain

end Jeongbon.Logic.Conc
