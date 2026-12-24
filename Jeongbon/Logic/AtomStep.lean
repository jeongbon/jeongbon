import Jeongbon.Logic.ThreadStep

/-!
# 불변식 위치의 원자 스텝 (무신뢰, design.md 8.6)

아는 불변식 `ι`의 위치 `y`에 하는 원자 접근 하나를 상태 해석에 올린다(`atom_step`).
읽은 바이트를 가상 저장소에 넣은 `S2`에서 IL 스텝을 밟고, 불변식의 옛 내용과 자기 자원을
새 내용과 새 자원으로 맞바꾼다. 락 획득·해제, 원자 계수기, 신호가 모두 이 규칙의 쓰임이다.
-/

namespace Jeongbon.Logic.Conc
open Jeongbon.Wasm Jeongbon.Wasm.ScDrf Relaxed Jeongbon.Assemble
open Classical

/-! ## 바이트 끼워 넣기 -/

/-- 메모리 `a`의 `o`부터 바이트를 바꾼 저장소 -/
def putB (S : store) (a o : Nat) (bs : List byte) : store := pm (wrM S.MEMS a o bs) S

theorem putB_virt {S : store} {a o : Nat} {bs : List byte} (hs : Shr S a) (hb : o + bs.length ≤ (bytesOf S a).length) :
    Virt S (putB S a o bs) := by
  refine ⟨rfl, by simp [putB, wrM], fun b mb ms h1 h2 => ?_⟩
  obtain ⟨m0, h3, h4, h5⟩ := mems_wrM (show (wrM S.MEMS a o bs)[b]? = some ms from h2)
  rw [h1] at h3; cases h3
  refine ⟨h4.symm, ?_, fun hu => ?_⟩
  · rw [h5]; split
    · rename_i e; subst e
      rw [bytes_get h1] at hb; exact (splice_len hb).symm
    · rfl
  · rw [h5]; split
    · rename_i e; subst e
      unfold Shr at hs; rw [h1] at hs; simp [hu] at hs
    · rfl

theorem putB_wf {S : store} {a o : Nat} {bs : List byte} (hw : store.wf S) (hb : ∀ b ∈ bs, byte.wf b) : store.wf (putB S a o bs) := by
  cases hw with
  | mk h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
    refine .mk h0 h1 (fun m hm => ?_) h3 h4 h5 h6 h7 h8 h9
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hm
    obtain ⟨m0, h3', h4', h5'⟩ := mems_wrM hi
    have hw0 := h2 m0 (List.mem_of_getElem? h3')
    rw [h5']; split
    · cases hw0 with
      | mk e1 e2 =>
        refine .mk e1 fun b hb' => ?_
        rcases List.mem_append.1 hb' with hb' | hb'
        · rcases List.mem_append.1 hb' with hb' | hb'
          · exact e2 b (List.mem_of_mem_take hb')
          · exact hb b hb'
        · exact e2 b (List.mem_of_mem_drop hb')
    · exact hw0

theorem putB_bytes {S : store} {a o : Nat} {bs : List byte} (hb : o + bs.length ≤ (bytesOf S a).length) (hpos : 0 < bs.length) :
    bytesOf (putB S a o bs) a = (bytesOf S a).take o ++ bs ++ (bytesOf S a).drop (o + bs.length) := by
  unfold bytesOf at hb ⊢
  show (((wrM S.MEMS a o bs)[a]?).map (·.BYTES)).getD [] = _
  rw [wrM_get, ite_eq_left rfl]
  cases h : S.MEMS[a]? with
  | none => rw [h] at hb; simp only [Option.map_none, Option.getD_none, List.length_nil] at hb; omega
  | some m => rfl

theorem putB_other {S : store} {a o b : Nat} {bs : List byte} (h : a ≠ b) : bytesOf (putB S a o bs) b = bytesOf S b := by
  unfold bytesOf
  show (((wrM S.MEMS a o bs)[b]?).map (·.BYTES)).getD [] = _
  rw [wrM_get, ite_eq_right h]

theorem putB_out {S : store} {a o b k : Nat} {bs : List byte} (hb : o + bs.length ≤ (bytesOf S a).length) (hpos : 0 < bs.length)
    (h : ¬ (b = a ∧ o ≤ k ∧ k < o + bs.length)) : bval (putB S a o bs) b k = bval S b k := by
  unfold bval
  by_cases e : a = b
  · subst e
    rw [putB_bytes hb hpos, splice_out (i := k) hb (by
      rcases Nat.lt_or_ge k o with h1 | h1
      · exact .inl h1
      · exact .inr (Nat.le_of_not_lt fun h2 => h ⟨rfl, h1, h2⟩))]
  · rw [putB_other e]

theorem putB_in {S : store} {a o k : Nat} {bs : List byte} (hb : o + bs.length ≤ (bytesOf S a).length)
    (h : k < bs.length) : bval (putB S a o bs) a (o + k) = (bs[k]?).map byteVal := by
  unfold bval
  rw [putB_bytes hb (by omega)]
  have h7 := splice_slice (l := bytesOf S a) (bs := bs) (ea := o) hb
  have e3 := congrArg (·[k]?) h7
  simp only [List.getElem?_take_of_lt h, List.getElem?_drop] at e3
  rw [e3]

/-! ## 원자 접근의 꼴 -/

/-- `f`, `l`의 redex가 메모리 위치 `y`에 하는 원자 접근이고, 읽은 바이트 `bs`에 대해
`rd`이면 읽고 `wr bs`이면 쓴다 -/
inductive AtomAt (f : frame) (l : List instr) (y : ILoc) : Bool → (List byte → Bool) → Prop
  | load {g vs t so x ao k} : focus f l = some (g, vs, .«ATOMIC.LOAD» t so x ao, k) → maddr g x = some y.a →
      effAddr vs 0 ao = some y.off → «$atomsize» (Inn.to_numtype t) so / 8 = y.len → AtomAt f l y true (fun _ => false)
  | store {g vs t so x ao k} : focus f l = some (g, vs, .«ATOMIC.STORE» t so x ao, k) → maddr g x = some y.a →
      effAddr vs 1 ao = some y.off → «$atomsize» (Inn.to_numtype t) so / 8 = y.len → AtomAt f l y false (fun _ => true)
  | rmw {g vs t so op x ao k} : focus f l = some (g, vs, .«ATOMIC.RMW» t so op x ao, k) → maddr g x = some y.a →
      effAddr vs 1 ao = some y.off → «$atomsize» (Inn.to_numtype t) so / 8 = y.len → AtomAt f l y true (fun _ => true)
  | cas {g vs t so x ao k c2} : focus f l = some (g, vs, .«ATOMIC.CMPXCHG» t so x ao, k) → maddr g x = some y.a →
      effAddr vs 2 ao = some y.off → «$atomsize» (Inn.to_numtype t) so / 8 = y.len → (vs.reverse[1]?).bind constNat = some c2 →
      AtomAt f l y true (fun bs => bs == «$ibytes_» («$atomsize» (Inn.to_numtype t) so)
        («$wrap__» («$size» (Inn.to_numtype t)) («$atomsize» (Inn.to_numtype t) so) (uN.«%» c2)))

def kindOf (rd wr : Bool) : Kind := if rd then (if wr then .rmw else .rd .SEQCST) else .wr .SEQCST

theorem acc_at {sρ s' : store} {g : frame} {vs : List instr} {x : memidx} {ao : memarg} {pos N : Nat} {kd : Kind} {y : ILoc}
    (h2 : maddr g x = some y.a) (h3 : effAddr vs pos ao = some y.off) (hs : Shr sρ y.a) (h4 : N / 8 = y.len) (hal : y.off % y.len = 0) :
    ∃ nt, acc sρ s' g vs x ao pos N kd true true = accActs sρ s' y.a y.off y.len kd nt true := by
  refine ⟨tearing true N y.off, ?_⟩
  rw [acc_some (sharedAddr_iff.2 ⟨h2, hs⟩) h3, h4, hal]; rfl

theorem atomAt_acts {f : frame} {l : List instr} {y : ILoc} {rd wr} (h : AtomAt f l y rd wr) {sρ s' : store} {g vs i k}
    (hf : focus f l = some (g, vs, i, k)) (hs : Shr sρ y.a) (failed : Prop) (hal : y.off % y.len = 0) :
    ∃ nt, memActs sρ s' g vs failed i = accActs sρ s' y.a y.off y.len (kindOf rd (wr (slice (bytesOf sρ y.a) y.off y.len))) nt true := by
  cases h with
  | load h1 h2 h3 h4 => rw [hf] at h1; cases h1; exact acc_at h2 h3 hs h4 hal
  | store h1 h2 h3 h4 => rw [hf] at h1; cases h1; exact acc_at h2 h3 hs h4 hal
  | rmw h1 h2 h3 h4 => rw [hf] at h1; cases h1; exact acc_at h2 h3 hs h4 hal
  | cas h1 h2 h3 h4 h5 =>
    rw [hf] at h1; cases h1
    simp only [memActs, sharedAddr_iff.2 ⟨h2, hs⟩, h3, h5]
    rw [show ∀ b, cond b Kind.rmw (Kind.rd .SEQCST) = kindOf true b from fun b => by cases b <;> rfl, h4]
    exact acc_at h2 h3 hs h4 hal

/-! ## 원자 스텝 -/

section atom

variable {I : Impl} {B S s' : store} {f f' : frame} {l l' : List instr} {macts : List Act}
  {G : Type} [RA G] {K : Nat → Meaning G}
  {acts : Nat → Option (Actor × WAct)} {n t : Nat} {rs : Option Nat → OwnR G} {W : World G}
  {yy : Actor × WAct} {e : Relaxed.Event}

/-- 발자국의 정렬과 범위가 정해졌다 -/
def AccY : Fp → Prop
  | .al (some ea) n => ea % n = 0
  | .wild => False
  | _ => True

/-- 원자 스텝의 데이터 동작 -/
structure AtA (macts : List Act) (e : Relaxed.Event) (y : ILoc) (rd wr : Bool) (sρ s' : store) (x : Act) : Prop where
  hat : actAt (dataReg y.a) e = some x
  only : ∀ a x', actAt (dataReg a) e = some x' → a = y.a
  loc : loc? x = some (dataLoc y.a y.off)
  ex : ExactSC y x
  rdv : read x = if rd then (slice (bytesOf sρ y.a) y.off y.len).map byteVal else []
  wrv : write x = if wr then (slice (bytesOf s' y.a) y.off y.len).map byteVal else []
  slen : (slice (bytesOf sρ y.a) y.off y.len).length = y.len
  bwf : ∀ b ∈ slice (bytesOf sρ y.a) y.off y.len, byte.wf b
  ne : rd = true ∨ wr = true
  mem : x ∈ macts

/-- 스텝은 메모리 길이를 바꾸지 않는다 (`memory.grow`가 아니면) -/
theorem step_len {I : Impl} {s s' : store} {f f' : frame} {l l' : List instr}
    (hst : IStep I noHost (mkConfig s f l) (mkConfig s' f' l')) (hwild : Fp.wild ∉ fpF f l) (a : Nat) :
    (bytesOf s' a).length = (bytesOf s a).length := by
  useI I, noHost
  have hwz : state.wf (.«%;%» s f) := step_src_wf hst _ _ rfl
  obtain ⟨hw, hwf⟩ : store.wf s ∧ frame.wf f := by cases hwz; exact ⟨‹_›, ‹_›⟩
  obtain ⟨M', hU, -⟩ := step_sloc noHost_nil hst _ _ _ _ _ _ rfl rfl s.MEMS
    ⟨rfl, fun a m1 m2 h1 h2 => by rw [h1] at h2; cases h2; rfl⟩ hw hw hwf
    (fun x _ a m1 m2 _ h1 h2 => by rw [h1] at h2; cases h2; rfl) (fun x hx => by
      cases x with
      | wild => exact absurd hx hwild
      | mem a ea n w => 
        cases a <;> cases ea <;> cases w <;> try trivial
        intro m1 m2 h1 h2 _ _; rw [h1] at h2; cases h2; rfl
      | _ => trivial)
  rcases hU with ⟨e1, -, -⟩ | ⟨a0, ea, bs, -, ⟨m0, hm0, hbd⟩, -, e1, -, -⟩
  · unfold bytesOf; rw [e1]
  · unfold bytesOf; rw [e1, wrM_get]
    by_cases h : a0 = a
    · subst h; rw [ite_eq_left rfl, hm0]; exact splice_len hbd
    · rw [ite_eq_right h]

theorem atom_dat (hR : Real I B f l s' f' l' macts) {y : ILoc} (hea : e.acts = macts)
    {rd wr} (hA : AtomAt f l y rd wr) (hSh : Shr B y.a) (hal : y.off % y.len = 0) (hpos : 0 < y.len) :
    ∃ sρ : store, (∃ nt, macts = accActs sρ s' y.a y.off y.len (kindOf rd (wr (slice (bytesOf sρ y.a) y.off y.len))) nt true) ∧
      store.wf sρ ∧ (∀ a, (bytesOf s' a).length = (bytesOf sρ a).length) ∧ (y.off + y.len ≤ (bytesOf sρ y.a).length →
        ∃ x, AtA macts e y rd (wr (slice (bytesOf sρ y.a) y.off y.len)) sρ s' x) ∧
      ∀ a x', actAt (dataReg a) e = some x' → a = y.a ∧ y.off + y.len ≤ (bytesOf sρ y.a).length ∧
        ord? x' = some .SEQCST ∧ loc? x' = some (dataLoc y.a y.off) ∧ (rd = true → (read x').length = y.len) ∧
          (rd = false → (write x').length = (slice (bytesOf s' y.a) y.off y.len).length) ∧ (write x').length ≤ y.len ∧ (read x').length ≤ y.len := by
  obtain ⟨ρ, g, vs, i, k, failed, hst, hf, hm⟩ := hR.ex
  obtain ⟨nt, hm'⟩ := atomAt_acts hA (sρ := withSnap B ρ) (s' := s') hf (shr_snap.2 hSh) failed hal
  have hwz : state.wf (.«%;%» (withSnap B ρ) f) := by
    useI I, noHost
    exact step_src_wf hst _ _ rfl
  have hwρ : store.wf (withSnap B ρ) := by cases hwz; assumption
  rw [hm'] at hm
  refine ⟨withSnap B ρ, ⟨nt, hm⟩, hwρ, step_len hst hR.wild, fun hb => ?_, fun a x' hx => ?_⟩
  · generalize hw : wr (slice (bytesOf (withSnap B ρ) y.a) y.off y.len) = w at hm
    have hsl := slice_len hb
    have hsl' := slice_len (show y.off + y.len ≤ (bytesOf s' y.a).length by rw [step_len hst hR.wild]; exact hb)
    have hbw : ∀ b ∈ slice (bytesOf (withSnap B ρ) y.a) y.off y.len, byte.wf b := by
      intro b hb0
      have hb1 := List.mem_of_mem_drop (List.mem_of_mem_take hb0)
      unfold bytesOf at hb1
      cases h : (withSnap B ρ).MEMS[y.a]? with
      | none => rw [h] at hb1; cases hb1
      | some m =>
        rw [h] at hb1
        cases hwρ with
        | mk h0 h1 h2 _ _ _ _ _ _ _ =>
          have := h2 m (List.mem_of_getElem? h)
          cases this with
          | mk _ e2 => exact e2 b hb1
    have key : ∀ x, macts = [lenRd y.a (bytesOf (withSnap B ρ) y.a).length, x] → loc? x = some (dataLoc y.a y.off) → isQueue x = false →
        ord? x = some .SEQCST →
        read x = (if rd then (slice (bytesOf (withSnap B ρ) y.a) y.off y.len).map byteVal else []) →
        write x = (if w then (slice (bytesOf s' y.a) y.off y.len).map byteVal else []) → (rd = true ∨ w = true) →
        AtA macts e y rd w (withSnap B ρ) s' x := by
      intro x h1 h2 h3 h4 h5 h6 h7
      refine ⟨?_, ?_, h2, ⟨h4, ?_⟩, h5, h6, hsl, hbw, h7, by rw [h1]; simp⟩
      · unfold actAt; rw [hea, h1]
        rw [List.find?_cons_of_neg (by simp [lenRd, loc?, lenLoc, dataReg]), List.find?_cons_of_pos (by simp [h2, h3, dataLoc, dataReg])]
      · intro a x' hx'
        obtain ⟨g1, -, g2⟩ := actAt_spec hx'
        rw [hea, h1] at g1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at g1
        rcases g1 with rfl | rfl
        · simp [lenRd, loc?, lenLoc, dataReg] at g2
        · rw [h2] at g2; simp [dataLoc, dataReg] at g2; exact g2.symm
      · unfold range; rw [h2, h5, h6]
        simp only [dataLoc]
        congr 1
        rcases h7 with h7 | h7 <;> cases rd <;> cases w <;> simp_all
    cases rd <;> cases w
    · exact absurd hw (by cases hA; simp)
    · exact ⟨_, key _ (by rw [hm]; unfold accActs; dsimp only; rw [ite_eq_left ⟨hb, rfl⟩]) rfl rfl rfl rfl rfl (.inr rfl)⟩
    · exact ⟨_, key _ (by rw [hm]; unfold accActs; dsimp only; rw [ite_eq_left ⟨hb, rfl⟩]) rfl rfl rfl rfl rfl (.inl rfl)⟩
    · exact ⟨_, key _ (by rw [hm]; unfold accActs; dsimp only; rw [ite_eq_left ⟨hb, rfl⟩]) rfl rfl rfl rfl rfl (.inl rfl)⟩
  · obtain ⟨g1, -, g2⟩ := actAt_spec hx
    rw [hea, hm] at g1
    unfold accActs at g1
    dsimp only at g1
    rcases List.mem_cons.1 g1 with rfl | g1
    · simp [lenRd, loc?, lenLoc, dataReg] at g2
    · split at g1
      · rename_i hc
        have g1 := List.mem_singleton.1 g1
        have hsl := slice_len hc.1
        generalize wr (slice (bytesOf (withSnap B ρ) y.a) y.off y.len) = w at g1
        have hsw : (slice (bytesOf s' y.a) y.off y.len).length ≤ y.len := by simp [slice]; omega
        cases rd <;> cases w <;> subst g1 <;> simp [loc?, kindOf, dataLoc, dataReg] at g2 <;> subst g2 <;>
          refine ⟨rfl, hc.1, rfl, rfl, ?_, ?_, ?_, ?_⟩ <;>
          simp [kindOf, Relaxed.read, Relaxed.write, bsv, StoreVal.elems, hsl, hsw]
      · cases g1

theorem atom_acc (hs : SIw (WSof K) acts n rs W) (hR : Real I B f l s' f' l' macts) (hy : yy.2.mem = macts)
    (ho : owner yy.1 yy.2 = some t) (he : trace (upd acts n (some yy)) n = some e)
    {ι c : Nat} {y : ILoc} (hreg : W.reg ι = some (y, c)) (hkn : (rs (some t)).know ι = some (y, c))
    {rd wr} (hA : AtomAt f l y rd wr) (hSh : Shr B y.a) (hal : y.off % y.len = 0) (hpos : 0 < y.len) :
    StepA acts n t rs W yy e := by
  have hea : e.acts = macts := by
    obtain ⟨e', h1, h2⟩ := trace_new (acts := acts) (n := n) (yy := yy)
    rw [he] at h1; cases h1; rw [h2, hy]
  refine ⟨ho, he, fun a x0 k hx hk _ => ?_, fun r b hb hi => ?_, fun z hz => hR.lenOk z (hy ▸ hz)⟩
  · obtain ⟨sρ, -, -, hsl, -, hall⟩ := atom_dat hR hea hA hSh hal hpos
    obtain ⟨rfl, hb, h3, h4, h5, h6, h7, h8⟩ := hall a x0 hx
    refine .inr (.inl ⟨ι, y, c, hreg, hkn, rfl, h3, ?_⟩)
    unfold range; rw [h4]; simp only [dataLoc]
    congr 1
    cases rd with
    | true => rw [h5 rfl]; omega
    | false => 
      have := h6 rfl
      rw [slice_len (by rw [hsl]; exact hb)] at this; omega
  · exact absurd hi (hR.noInit b (hea ▸ (actAt_spec hb).1))

/-- **불변식 위치의 원자 스텝** -/
theorem atom_step (hs : SIw (WSof K) acts n rs W) (hLC : LenC acts n B) (hD : DatC acts n B) (hR : Real I B f l s' f' l' macts)
    (hy : yy.2.mem = macts) (ho : owner yy.1 yy.2 = some t) (he : trace (upd acts n (some yy)) n = some e)
    (hV : Virt B S) (hwS : store.wf S)
    {ι c : Nat} {y : ILoc} (hreg : W.reg ι = some (y, c)) (hkn : (rs (some t)).know ι = some (y, c))
    (huniq : ∀ ι' y' c', W.reg ι' = some (y', c') → y'.a = y.a → (∃ k, inY y k ∧ inY y' k) → ι' = ι)
    {rd wr} (hA : AtomAt f l y rd wr) (hSh : Shr S y.a) (hal : y.off % y.len = 0) (hpos : 0 < y.len)
    (hfp : ∀ x ∈ fpF f l, AccY x) (hsc : ScAt (upd acts n (some yy)) n) :
    ∃ f0 S2 S' bs, ValY acts n y f0 ∧ K ι f0 (W.ri ι) (W.gi ι) (W.ki ι) ∧ Virt S S2 ∧ store.wf S2 ∧
      (∀ a k, ¬ (a = y.a ∧ inY y k) → bval S2 a k = bval S a k) ∧
      bs.length = y.len ∧ (rd = true → ∀ i, i < y.len → bval S2 y.a (y.off + i) = some (f0 (y.off + i)) ∧ (bs[i]?).map byteVal = some (f0 (y.off + i))) ∧
      IStep I noHost (mkConfig S2 f l) (mkConfig S' f' l') ∧ Virt (commit B s' macts) S' ∧
      (∀ a k, ¬ (a = y.a ∧ inY y k) → Shr S a → bval S' a k = bval S2 a k) ∧
      LenC (upd acts n (some yy)) (n + 1) (commit B s' macts) ∧ DatC (upd acts n (some yy)) (n + 1) (commit B s' macts) ∧
      (∀ a k v, MemIs acts n a k v → ¬ (a = y.a ∧ inY y k) → MemIs (upd acts n (some yy)) (n + 1) a k v) ∧
      (wr bs = false → rd = true ∧ ∀ k, inY y k → bval S' y.a k = some (f0 k)) ∧
      (∀ f1 : Nat → Nat, (∀ k, inY y k → bval S' y.a k = some (f1 k)) → ValY (upd acts n (some yy)) (n + 1) y f1) ∧
      ∀ {r' : OwnR G} {ri' : SHeap} {gi' : G} {ki' : Know} {f1 : Nat → Nat},
        (∀ k, inY y k → bval S' y.a k = some (f1 k)) →
        FromTI rs W t ι (rd = true) r'.heap → FromTI rs W t ι (rd = true) ri' →
        (∀ ι' p, r'.know ι' = some p → (rs (some t)).know ι' = some p ∨ (rd = true ∧ W.ki ι ι' = some p)) →
        (∀ ι' p, ki' ι' = some p → (rs (some t)).know ι' = some p ∨ (rd = true ∧ W.ki ι ι' = some p)) →
        (wr bs = false → (∀ a k q v, ri' (a, k) = .own q v → ∃ q0, W.ri ι (a, k) = .own q0 v ∧ q ≤ q0) ∧
          ∀ ι' p, ki' ι' = some p → W.ki ι ι' = some p) →
        (rd = false → ∀ c, W.ri ι c = .none) →
        RA.Upd ((rs (some t)).heap ⊙ W.ri ι) (r'.heap ⊙ ri') → RA.Upd ((rs (some t)).ghost ⊙ W.gi ι) (r'.ghost ⊙ gi') →
        K ι f1 ri' gi' ki' →
        StepW (WSof K) acts n t rs W yy e none r' (W.swap ι ri' gi' ki') := by
  have hShB : Shr B y.a := (shr_virt hV).1 hSh
  have hSA := atom_acc hs hR hy ho he hreg hkn hA hShB hal hpos
  have hea : e.acts = macts := by
    obtain ⟨e', h1, h2⟩ := trace_new (acts := acts) (n := n) (yy := yy)
    rw [he] at h1; cases h1; rw [h2, hy]
  have hLn := hR.lenRd_ok hy hV hLC hsc he
  obtain ⟨f0, hval, hK0⟩ := hs.ws ι y c hreg
  obtain ⟨sρ, ⟨nt, hm⟩, hwρ, hsl, hone, hall⟩ := atom_dat hR hea hA hShB hal hpos
  -- 위치는 길이 안이다
  have hbS : y.off + y.len ≤ (bytesOf S y.a).length := by
    have hin : inY y (y.off + y.len - 1) := ⟨by omega, by omega⟩
    obtain ⟨j, hj, eW, heW, xW, hxW, -, hkW⟩ := hs.inited ι y c hreg _ hin
    have hlt := hD j eW y.a xW hj heW hxW _ hkW
    rw [virt_len hV] at hlt; omega
  have hbρ : y.off + y.len ≤ (bytesOf sρ y.a).length := by
    have := hLn .UNORD y.a (bytesOf sρ y.a).length (by rw [hm]; exact .head _)
    omega
  obtain ⟨x, hx⟩ := hone hbρ
  generalize hbs : slice (bytesOf sρ y.a) y.off y.len = bs at hx hm
  have hlbs : bs.length = y.len := by rw [← hbs]; exact slice_len hbρ
  have hoff : offset x = y.off := by unfold offset; rw [hx.loc]; rfl
  -- 읽은 값은 지금 값이다
  have hrv : rd = true → ∀ i, i < y.len → (bs[i]?).map byteVal = some (f0 (y.off + i)) := by
    intro hrd i hi
    have hrx : read x = bs.map byteVal := by rw [hx.rdv, hbs, ite_eq_left hrd]
    have h1 := read_val hsc he hx.hat (by intro h; rw [hrx] at h; have := congrArg List.length h; rw [List.length_map, List.length_nil] at this; omega) (p := i)
      (by rw [hrx]; simp; omega) (v := f0 (y.off + i)) (by rw [hoff]; exact hval _ ⟨by omega, by omega⟩)
    rw [hrx, List.getElem?_map] at h1; exact h1
  let S2 : store := if rd then putB S y.a y.off bs else S
  have hV2 : Virt S S2 := by
    show Virt S (if rd then putB S y.a y.off bs else S)
    split
    · exact putB_virt hSh (by omega)
    · exact virt_refl S
  have hw2 : store.wf S2 := by
    show store.wf (if rd then putB S y.a y.off bs else S)
    split
    · exact putB_wf hwS (hbs ▸ hx.bwf)
    · exact hwS
  have hout2 : ∀ a k, ¬ (a = y.a ∧ inY y k) → bval S2 a k = bval S a k := by
    intro a k h
    show bval (if rd then putB S y.a y.off bs else S) a k = _
    split
    · exact putB_out (by omega) (by omega) (by unfold inY at h; rw [hlbs]; exact h)
    · rfl
  have hin2 : rd = true → ∀ i, i < y.len → bval S2 y.a (y.off + i) = (bs[i]?).map byteVal := by
    intro hrd i hi
    show bval (if rd then putB S y.a y.off bs else S) _ _ = _
    rw [ite_eq_left hrd]; exact putB_in (by omega) (by omega)
  have hBV2 := virt_trans hV hV2
  have hLn2 : LenRdOk S2 macts := fun o a v h => by rw [← virt_len hV2]; exact hLn o a v h
  have hRd2 : DatRdOk S2 macts := by
    intro x' a ea hx' hl p v hp
    have hat := (hR.dat hea hx' hl).1
    have ha := hx.only a x' hat
    subst ha
    rw [hx.hat] at hat; cases hat
    rw [hx.loc] at hl; cases hl
    cases hrd : rd with
    | false => rw [hx.rdv, hrd] at hp; simp at hp
    | true =>
      rw [hx.rdv, hbs, hrd] at hp
      simp only [ite_true, List.getElem?_map] at hp
      have hpl : p < y.len := by
        rw [← hlbs]; refine Nat.lt_of_not_le fun h => ?_
        rw [List.getElem?_eq_none h] at hp; cases hp
      have := hin2 hrd p hpl
      rw [hp] at this; exact this
  obtain ⟨S', hst, hV', hM⟩ := hR.virt hBV2 hw2 (fun ea n h => hfp _ h) hLn2 hRd2
  have hlB : ∀ a, (bytesOf (commit B s' macts) a).length = (bytesOf B a).length := fun a => by
    rw [virt_len hV', moved_len hM, virt_len hBV2]
  have hout : ∀ a k, ¬ (a = y.a ∧ inY y k) → Shr S a → bval S' a k = bval S2 a k := by
    intro a k h hsa
    unfold bval; rw [hM.out a k ((shr_virt hV2).2 hsa)]
    intro x' hx' ea hl hc
    have hat := (hR.dat hea hx' hl).1
    have ha := hx.only a x' hat
    subst ha
    rw [hx.hat] at hat; cases hat
    rw [hx.loc] at hl; cases hl
    refine h ⟨rfl, hc.1, ?_⟩
    have : (write x).length ≤ y.len := (hall _ x hx.hat).2.2.2.2.2.2.1
    omega
  have hdat : ∀ a x0, actAt (dataReg a) e = some x0 → ∀ k ∈ range x0, k < (bytesOf B a).length := by
    intro a x0 hx0 k hk
    have ha := hx.only a x0 hx0; subst ha
    rw [hx.hat] at hx0; cases hx0
    rw [hx.ex.2, List.mem_range'_1] at hk
    rw [virt_len hV]; omega
  have hwl : wr bs = true → (write x) = (slice (bytesOf s' y.a) y.off y.len).map byteVal := fun hw => by rw [hx.wrv, ite_eq_left hw]
  have hsl' := slice_len (show y.off + y.len ≤ (bytesOf s' y.a).length by rw [hsl]; exact hbρ)
  have hnwr : wr bs = false → rd = true ∧ ∀ k, inY y k → bval S' y.a k = some (f0 k) := by
    intro hw
    have hrd : rd = true := by rcases hx.ne with h | h; exact h; rw [hw] at h; cases h
    refine ⟨hrd, fun k hk => ?_⟩
    have e2 : bval S' y.a k = bval S2 y.a k := by
      unfold bval; rw [hM.out y.a k ((shr_virt hV2).2 hSh)]
      intro x' hx' ea hl hc
      have hat := (hR.dat hea hx' hl).1
      rw [hx.hat] at hat; cases hat
      rw [hx.wrv, hw] at hc; simp at hc; omega
    have e3 := hin2 hrd (k - y.off) (by have := hk.1; have := hk.2; omega)
    rw [hrv hrd _ (by have := hk.1; have := hk.2; omega), show y.off + (k - y.off) = k by have := hk.1; omega] at e3
    rw [e2, e3]
  have hvy : ∀ f1 : Nat → Nat, (∀ k, inY y k → bval S' y.a k = some (f1 k)) → ValY (upd acts n (some yy)) (n + 1) y f1 := by
    intro f1 hf1 k hk
    cases hw : wr bs with
    | false =>
      have e1 := hf1 k hk
      rw [(hnwr hw).2 k hk] at e1; injection e1 with e1
      rw [← e1]
      apply memIs_keep (hval k hk)
      rintro ⟨e', he', x', hx', hwx, -⟩
      rw [he] at he'; cases he'
      rw [hx.hat] at hx'; cases hx'
      exact hwx (by rw [hx.wrv, hw]; rfl)
    | true =>
      have hr : k ∈ range x := by rw [hx.ex.2, List.mem_range'_1]; exact ⟨hk.1, hk.2⟩
      have hlw : k - y.off < (write x).length := by rw [hwl hw, List.length_map, hsl']; have := hk.2; have := hk.1; omega
      have hge : (write x)[k - y.off]? = some ((write x)[k - y.off]) := List.getElem?_eq_getElem hlw
      have h1 := hM.wr x hx.mem y.a y.off hx.loc (k - y.off) _ hge
      have h2 := hf1 k hk
      unfold bval at h2
      rw [show y.off + (k - y.off) = k by have := hk.1; omega, h2] at h1
      injection h1 with h1
      exact memIs_written he hx.hat hr (by rw [hoff, h1]; exact hge)
  refine ⟨f0, S2, S', bs, hval, hK0, hV2, hw2, hout2, hlbs, fun hrd i hi => ⟨by rw [hin2 hrd i hi]; exact hrv hrd i hi, hrv hrd i hi⟩, hst, hV', hout,
    lenC_step hLC he hlB (hR.noLenW hea), datC_step hD he hlB hdat, ?km, hnwr, hvy, ?main⟩
  case km =>
    intro a k v hm hn
    apply memIs_keep hm
    rintro ⟨e', he', x', hx', hw, hk⟩
    rw [he] at he'; cases he'
    have ha := hx.only a x' hx'; subst ha
    rw [hx.hat] at hx'; cases hx'
    rw [hx.ex.2, List.mem_range'_1] at hk
    exact hn ⟨rfl, hk.1, hk.2⟩
  case main =>
    intro r' ri' gi' ki' f1 hf1 hH hI hKn hKI hshr hemp hh hg hKn1
    have hrdg : rd = true → reading x := fun hrd h => by
      rw [hx.rdv, hbs, ite_eq_left hrd] at h; have := congrArg List.length h; rw [List.length_map, List.length_nil] at this; omega
    have hop : rd = true → Opens rs W t e ι := fun hrd => ⟨y, c, x, hreg, hkn, hx.hat, hrdg hrd, hx.ex⟩
    have hwy : wr bs = true → WritesY (upd acts n (some yy)) y n := fun hw => by
      refine ⟨e, x, y.off, he, hx.hat, fun h => ?_, by rw [hx.ex.2, List.mem_range'_1]; omega, Nat.le_refl _, by omega⟩
      rw [hwl hw] at h; have := congrArg List.length h; rw [List.length_map, List.length_nil] at this; omega
    have hwrY : ∀ a x0 k, actAt (dataReg a) e = some x0 → k ∈ range x0 → writing x0 → a = y.a ∧ inY y k := by
      intro a x0 k hx0 hk _
      have ha := hx.only a x0 hx0; subst ha
      rw [hx.hat] at hx0; cases hx0
      rw [hx.ex.2, List.mem_range'_1] at hk
      exact ⟨rfl, hk.1, hk.2⟩
    have mono : ∀ {h : SHeap}, FromTI rs W t ι (rd = true) h → FromTI rs W t ι (Opens rs W t e ι) h := fun h a k q v hq => by
      rcases h a k q v hq with h1 | ⟨h1, h2⟩
      · exact .inl h1
      · exact .inr ⟨hop h1, h2⟩
    refine stepW_exchange hs hSA hreg hkn hwrY huniq (mono hH) (mono hI)
      (fun ι' p hp => (hKn ι' p hp).imp id fun h => ⟨hop h.1, h.2⟩) (fun ι' p hp => (hKI ι' p hp).imp id fun h => ⟨hop h.1, h.2⟩)
      (fun hn => hshr (by cases hw : wr bs with | false => rfl | true => exact absurd (hwy hw) hn))
      (fun hn => hemp (by cases hr : rd with | false => rfl | true => exact absurd (hop hr) hn)) hh hg ?_
    refine wsOf_swap hs.ws he hreg hwrY huniq ⟨f1, hvy f1 hf1, hKn1⟩

end atom

end Jeongbon.Logic.Conc
