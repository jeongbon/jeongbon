import Jeongbon.Rules.ParRun

/-!
# 락의 걸음과 시작 (무신뢰, design.md 8.6)

원자 명령은 값으로 본다(`AtV`): 값 `w`를 읽고 `vw w`를 쓰고 `rv w`로 이어진다. 읽기·비교 교환·맞바꾸기가 모두 이 꼴이다.
- `tw_word`: 락을 쥐지 않은 스레드의 원자 명령. 0을 읽고 0이 아닌 값을 쓰면 락을 얻는다.
- `tw_unlock_store`, `tw_unlock_word`: 0을 쓴다. 불변식을 돌려주고, 이 순간 호출이 일어난 것으로 할 수 있다(`Lin`).
- `tw_spin`: 락을 기다리는 루프에 들어간다. 되돌아올 자리들 `G`를 정하고, 그 자리마다 한 번씩 증명한다. 락이 잡혀 있는 것을 본
  다음에는 `nx_back`으로 `G`의 어느 자리로든 돌아갈 수 있다.
- `tw_wait_word`: `memory.atomic.wait`. 값이 "다툼 있음"(`C v`)일 때만 잠든다.
- `tw_lock_word`: `while cas(락, 0, v) ≠ 0 {}`나 `while swap(락, v) ≠ 0 {}`처럼 원자 명령 하나를 되풀이하는 루프를 통째로 넘는다.
- `splits_lock`: 시작 함수가 끝날 때 가진 것으로 락 하나를 세운다.
-/

namespace Jeongbon.Logic.Conc
open Jeongbon.Wasm Jeongbon.Wasm.ScDrf Relaxed RA Obl Jeongbon.Assemble Jeongbon.Rules Jeongbon.Elab
set_option linter.unusedSectionVars false

/-- 바이트가 모두 0 -/
def Zb (bs : List byte) : Prop := ∀ b ∈ bs, byteVal b = 0

theorem zb_iff : ∀ {bs : List byte}, ldv bs = 0 ↔ Zb bs
  | [] => ⟨fun _ _ h => (by cases h), fun _ => rfl⟩
  | b :: bs => by
    have ih := zb_iff (bs := bs)
    have e : ldv (b :: bs) = byteVal b + 256 * ldv bs := by cases b; simp [ldv, byteVal, Rules.bval]
    rw [e]
    constructor
    · intro h x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · omega
      · exact ih.1 (by omega) x hx
    · intro h
      rw [h b (.head _), ih.2 fun x hx => h x (.tail _ hx)]

theorem leb_ldv (k v : Nat) : ldv (leb k v) = v % 2 ^ (8 * k) := by
  induction k generalizing v with
  | zero => simp [leb, ldv, Nat.mod_one]
  | succ k ih =>
    simp only [leb, ldv, ih, Rules.bval]
    rw [show 2 ^ (8 * (k + 1)) = 256 * 2 ^ (8 * k) by rw [show 8 * (k + 1) = 8 + 8 * k by omega, Nat.pow_add], Nat.mod_mul]

theorem byteList_ldv : ∀ {bs : List byte}, (∀ b ∈ bs, byte.wf b) → ldv bs < 2 ^ (8 * bs.length)
  | [], _ => by simp [ldv]
  | b :: bs, h => by
    have ih := byteList_ldv (bs := bs) fun x hx => h x (.tail _ hx)
    have hb : Rules.bval b < 256 := by
      have := h b (.head _)
      cases this with
      | «%» h4 => simp [Rules.bval] at h4 ⊢; omega
    simp only [ldv, List.length_cons]
    rw [show 2 ^ (8 * (bs.length + 1)) = 256 * 2 ^ (8 * bs.length) by rw [show 8 * (bs.length + 1) = 8 + 8 * bs.length by omega, Nat.pow_add]]
    omega

section
variable {S : ConcSpec} {U : Type} [RA U] {I : Impl} {K : Nat → Meaning (GG S.A U)} {busy : Bz}
  {kp : Prop} {Φ : TR S.A U → state → List instr → Prop} {c : Option Cls} {r : TR S.A U} {f0 f : frame} {n : Nat} {b : List instr} {S0 S1 : store}
  {g : frame} {V0 : List instr} {t : Inn} {so : Option sz} {x : memidx} {ao : memarg} {k m a : Nat} {k' : List instr → List instr}
  {ι cb : Nat} {D : Nat × Nat → Bool} {Inv : S.A → store → Prop} {C : Nat → Prop} {tk : Bool} {y : ILoc} {vw : Nat → Nat} {b' : Nat → List instr} {E : Cx} {dp : Nat}

theorem sameOut_trans {D : Nat × Nat → Bool} {y : ILoc} {S0 S1 S2 : store} (h : SameOut (fun _ => false) y S0 S1) (h' : SameOut D y S1 S2) : SameOut D y S0 S2 :=
  fun a k h1 h2 => (h' a k h1 h2).trans (h a k rfl h2)

theorem lev_zero : ∀ o k, lev (fun _ => 0) o k = 0
  | _, 0 => rfl
  | o, k + 1 => by simp only [lev, lev_zero (o + 1) k]

@[simp] theorem aop_xchg (t : Inn) (p q : Nat) : aop t .XCHG p q = q := rfl

theorem aop_add (t : Inn) (a b : Nat) : aop t .ADD a b = (a + b) % 2 ^ wd t := by
  have h1 : (a + b) % 2 ^ wd t ≤ 2 ^ wd t - 1 := Nat.le_sub_one_of_lt (Nat.mod_lt _ (Nat.two_pow_pos _))
  have h3 : uN.«%».ok? (wd t) ((a + b) % 2 ^ wd t) = some (uN.«%» ((a + b) % 2 ^ wd t)) := by 
    have h5 : intToNat (((2 ^ wd t : Nat) : Int) - ((1 : Nat) : Int)) = some (2 ^ wd t - 1) := by
      have := Nat.two_pow_pos (wd t)
      rw [← Int.ofNat_sub this]; rfl
    unfold uN.«%».ok?; rw [h5]; exact if_pos (by simpa using h1)
  unfold aop «$atomicop_» «$iadd_»
  have h4 : natMod (a + b) (2 ^ wd t) = some ((a + b) % 2 ^ wd t) := by unfold natMod; rw [if_pos (Nat.ne_of_gt (Nat.two_pow_pos _))]
  simp only [h4, h3, Option.bind_some, bind]
  rfl

theorem aop_xchg0 (t : Inn) (p j : Nat) : aop t .XCHG p 0 % j = 0 := by simp

/-- 값으로 본 원자 명령 -/
def AtV (I : Impl) (F : frame) (l : List instr) (y : ILoc) (vw : Nat → Nat) (rv : Nat → List instr) : Prop :=
  ∃ wr W R, AtF I F l y true wr W R ∧ ∀ bs, bs.length = y.len → (∀ b ∈ bs, byte.wf b) → ldv (W bs) = vw (ldv bs) ∧ R bs = rv (ldv bs)

section
variable {F : frame} {l : List instr}

theorem atV_load (hF : frame.wf F) (hl : WfL l) (hx : maddr g x = some a) (hs : AtS t so ao k m)
    (hfo : focus F l = some (g, V0 ++ [.CONST .I32 (uN.«%» m)], .«ATOMIC.LOAD» t so x ao, k')) :
    AtV I F l ⟨a, m + uval ao.OFFSET, k⟩ (fun w => w) (fun w => k' (V0 ++ [.CONST (Inn.to_numtype t) (cn t w)])) :=
  ⟨_, _, _, atF_load hF hl hx hs hfo, fun _ _ _ => ⟨rfl, rfl⟩⟩

theorem atV_rmw {v : Nat} {op : atomicop} (hF : frame.wf F) (hl : WfL l) (hx : maddr g x = some a) (hs : AtS t so ao k m)
    (hfo : focus F l = some (g, V0 ++ [.CONST .I32 (uN.«%» m), .CONST (Inn.to_numtype t) (cn t v)], .«ATOMIC.RMW» t so op x ao, k')) (hv : v < 2 ^ wd t) :
    AtV I F l ⟨a, m + uval ao.OFFSET, k⟩ (fun w => aop t op w v % 2 ^ (8 * k)) (fun w => k' (V0 ++ [.CONST (Inn.to_numtype t) (cn t w)])) :=
  ⟨_, _, _, atF_rmw hF hl hx hs hfo hv, fun _ _ _ => ⟨leb_ldv _ _, rfl⟩⟩

theorem atV_cas {e v : Nat} (hF : frame.wf F) (hl : WfL l) (hx : maddr g x = some a) (hs : AtS t so ao k m)
    (hfo : focus F l = some (g, V0 ++ [.CONST .I32 (uN.«%» m), .CONST (Inn.to_numtype t) (cn t e), .CONST (Inn.to_numtype t) (cn t v)], .«ATOMIC.CMPXCHG» t so x ao, k'))
    (he : e < 2 ^ wd t) (hv : v < 2 ^ wd t) :
    AtV I F l ⟨a, m + uval ao.OFFSET, k⟩ (fun w => if w = e % 2 ^ (8 * k) then v % 2 ^ (8 * k) else w) (fun w => k' (V0 ++ [.CONST (Inn.to_numtype t) (cn t w)])) :=
  ⟨_, _, _, atF_cas hF hl hx hs hfo he hv, fun bs _ _ => ⟨by unfold casw; split <;> rename_i h <;> simp only [h, ite_true, ite_false, leb_ldv], rfl⟩⟩

end

/-! ## 빚 -/

open Classical in
/-- `p`이면 이름 `ι`의 빚을 지운다 -/
noncomputable def TR.pay (r : TR S.A U) (ι : Nat) (p : Prop) : TR S.A U := r.owe (if p then r.debt.filter (· ≠ ι) else r.debt)

open Classical in
/-- `p`이면 이름 `ι`의 빚을 진다 -/
noncomputable def TR.due (r : TR S.A U) (ι : Nat) (p : Prop) : TR S.A U := r.owe (if p then ι :: r.debt.filter (· ≠ ι) else r.debt)

theorem pay_nil {p : Prop} (h : r.debt = []) : r.pay ι p = r := by
  unfold TR.pay; rw [h]; cases r; simp only [TR.owe] at *; subst h; simp

theorem pay_pos {p : Prop} (h : p) : r.pay ι p = r.owe (r.debt.filter (· ≠ ι)) := by unfold TR.pay; rw [if_pos h]
theorem pay_neg {p : Prop} (h : ¬ p) : r.pay ι p = r := by unfold TR.pay; rw [if_neg h]; rfl
theorem due_pos {p : Prop} (h : p) : r.due ι p = r.owe (ι :: r.debt.filter (· ≠ ι)) := by unfold TR.due; rw [if_pos h]
theorem due_neg {p : Prop} (h : ¬ p) : r.due ι p = r := by unfold TR.due; rw [if_neg h]; rfl

/-- 락이 잡혀 있는 것을 본 다음: 기다리는 루프의 자리로 돌아가거나, 그대로 이어 간다 -/
def Nx (S : ConcSpec) {U : Type} [RA U] (I : Impl) (K : Nat → Meaning (GG S.A U)) (busy : Bz) (kp : Prop) (Φ : TR S.A U → state → List instr → Prop)
    (ι : Nat) (c : Option Cls) (r : TR S.A U) (z : state) (l : List instr) : Prop :=
  (∃ k, c = some k ∧ k.ι = ι ∧ k.J r.debt z l) ∨ ∃ c', (c' = none ∨ c' = c) ∧ TW S I K busy kp Φ c' r z l

theorem nx_go {z l} (h : TW S I K busy kp Φ c r z l) : Nx S I K busy kp Φ ι c r z l := .inr ⟨c, .inr rfl, h⟩

open Classical in
/-- **락을 쥐지 않은 스레드의 원자 명령** -/
theorem tw_word (L : LockAt K busy ι y D Inv C tk) (hv : AtV I f0 (plug E [.«FRAME_%{%}%» n f b]) y vw (fun w => plug E [.«FRAME_%{%}%» n f (b' w)]))
    (hE : CxFits E dp S.depth) (hz : state.wf (.«%;%» S0 f)) (hx : maddr g x = some y.a) (hkn : r.kn ι = some (y, cb))
    (hsh : Shr S0 y.a) (hb : y.off + y.len ≤ (smbytes S0 g.MODULE x).length)
    (πy : ∀ i, inY y i → r.π (y.a, i) = none) (πs : ∀ a k q, r.π (a, k) = some q → Shr S0 a)
    (πD : ∀ c, D c = true → r.π c = none) (hho : ∀ i ∈ r.hold, i < ι) (htok : tk = true → r.tok = none)
    (hDin : ∀ c, D c = true → c.2 < (smbytes S0 g.MODULE x).length) (hd : ∀ w, sdepth (b' w) + 1 ≤ dp)
    (got : vw 0 ≠ 0 → ∀ S' s, state.wf (.«%;%» S' f) → Virt S0 S' → SameOut D y S0 S' → (smbytes S' g.MODULE x).length = (smbytes S0 g.MODULE x).length → Shr S' y.a →
      Inv s S' → TW S I K busy kp Φ none ((r.lock D s ι tk).pay ι (C (vw 0))) (.«%;%» S' f0) (plug E [.«FRAME_%{%}%» n f (b' 0)]))
    (zero : vw 0 = 0 → ∀ S', state.wf (.«%;%» S' f) → Virt S0 S' → SameOut D y S0 S' → (smbytes S' g.MODULE x).length = (smbytes S0 g.MODULE x).length → Shr S' y.a →
      TW S I K busy kp Φ c r (.«%;%» S' f0) (plug E [.«FRAME_%{%}%» n f (b' 0)]))
    (held : ∀ S' w, w ≠ 0 → w < 2 ^ (8 * y.len) → state.wf (.«%;%» S' f) → Virt S0 S' → SameOut (fun _ => false) y S0 S' → (smbytes S' g.MODULE x).length = (smbytes S0 g.MODULE x).length → Shr S' y.a →
      vw w ≠ 0 ∧ (C w → C (vw w)) ∧ Nx S I K busy kp Φ ι c (r.pay ι (C (vw w))) (.«%;%» S' f0) (plug E [.«FRAME_%{%}%» n f (b' w)])) :
    TW S I K busy kp Φ c r (.«%;%» S0 f0) (plug E [.«FRAME_%{%}%» n f b]) := by
  have hS : store.wf S0 := by cases hz; assumption
  have hf : frame.wf f := by cases hz; assumption
  rw [smbytes_bytesOf hx] at hb hDin
  obtain ⟨wr, W, R, hat, hWR⟩ := hv
  have hlen : ∀ {S'}, Virt S0 S' → (smbytes S' g.MODULE x).length = (smbytes S0 g.MODULE x).length := fun h => by
    rw [smbytes_bytesOf hx, smbytes_bytesOf hx]; exact (virt_len h _).symm
  have hdb : ∀ p, DebtOk ι r.debt (open Classical in if p then r.debt.filter (· ≠ ι) else r.debt) p := fun p => by
    by_cases hp : p
    · rw [if_pos hp]; exact ⟨fun i h1 h2 => List.mem_filter.2 ⟨h1, by simpa using h2⟩, fun _ => .inl hp⟩
    · rw [if_neg hp]; exact .refl
  have hsd : ∀ w, sdepth (plug E [.«FRAME_%{%}%» n f (b' w)]) ≤ S.depth := fun w => hE.dep _ (by simpa [sdepth] using hd w)
  refine tw_atom (astep_word (cb := cb) L hat ⟨hkn, hS, hsh, hb, πy, πs⟩ (fun h => Nat.lt_irrefl _ (hho ι h)) htok πD hDin ?_ ?_ ?_)
  · intro S' bs s h1 h2 h3 h4 h5 h6 h7 h8
    obtain ⟨e1, e2⟩ := hWR bs h1 h2
    rw [h3] at e1 e2; rw [e1] at h4 ⊢; simp only [e2]
    exact ⟨hsd _, _, hdb _, got h4 S' s (.«%;%» h5 hf) h6 h7 (hlen h6) ((shr_virt h6).2 hsh) h8⟩
  · intro S' bs h1 h2 h3 h4 h5 h6 h7
    obtain ⟨e1, e2⟩ := hWR bs h1 h2
    rw [h3] at e1 e2; rw [e1] at h4; simp only [e2]
    exact ⟨hsd _, zero h4 S' (.«%;%» h5 hf) h6 h7 (hlen h6) ((shr_virt h6).2 hsh)⟩
  · intro S' bs h1 h2 h3 h4 h5 h6
    obtain ⟨e1, e2⟩ := hWR bs h1 h2
    have hlt : ldv bs < 2 ^ (8 * y.len) := by have := byteList_ldv h2; rwa [h1] at this
    obtain ⟨h7, h8, h9⟩ := held S' (ldv bs) h3 hlt (.«%;%» h4 hf) h5 h6 (hlen h5) ((shr_virt h5).2 hsh)
    simp only [e1, e2]
    refine ⟨hsd _, h7, h8, _, hdb _, h9.imp id ?_⟩
    rintro ⟨c', h, h'⟩
    refine ⟨c', h.imp id fun h => ⟨h, fun i hi => ?_⟩, h'⟩
    split at hi
    · exact (List.mem_filter.1 hi).1
    · exact hi

/-! ## 기다리는 루프 -/

/-- 갈래: 자리 `G` 가운데 하나에 순차로 닿는다 -/
def spinC (S : ConcSpec) {U : Type} [RA U] (I : Impl) (kp : Prop) (r : TR S.A U) (ι : Nat) (f0 : frame) (E : Cx) (n : Nat)
    (G : List Nat → store → frame → List instr → Prop) : Cls :=
  ⟨ι, fun d z l => (∀ i ∈ d, i = ι) ∧ sdepth l ≤ S.depth ∧ WPA I (Rt S kp r (some ⟨ι, fun _ _ _ => False⟩) («$sof» z))
    (fun z l => state.wf z ∧ ∃ S' f' b', z = .«%;%» S' f0 ∧ l = plug E [.«FRAME_%{%}%» n f' b'] ∧ state.wf (.«%;%» S' f') ∧ G d S' f' b') z l⟩

/-- **기다리는 루프에 들어간다** -/
theorem tw_spin (G : List Nat → store → frame → List instr → Prop) (ι : Nat) (hE : CxFits E dp S.depth) (hf0 : frame.wf f0) (hz : state.wf (.«%;%» S0 f))
    (hh : ∀ i ∈ r.hold, i < ι) (hdb : ∀ i ∈ r.debt, i = ι) (hd : sdepth b + 1 ≤ dp) (hG : G r.debt S0 f b)
    (step : ∀ d S' f' b', (∀ i ∈ d, i = ι) → state.wf (.«%;%» S' f') → G d S' f' b' →
      TW S I K busy kp Φ (some (spinC S I kp r ι f0 E n G)) (r.owe d) (.«%;%» S' f0) (plug E [.«FRAME_%{%}%» n f' b'])) :
    TW S I K busy kp Φ none r (.«%;%» S0 f0) (plug E [.«FRAME_%{%}%» n f b]) := by
  have hz0 : state.wf (.«%;%» S0 f0) := .«%;%» (by cases hz; assumption) hf0
  refine tw_enter (spinC S I kp r ι f0 E n G) hh ⟨hdb, hE.dep _ (by simpa [sdepth] using hd), ?_⟩ fun d z l ⟨h1, h2, h3⟩ => ⟨h1, ?_⟩
  · unfold WPA
    useI I, noHost
    exact .done ⟨hz0, _, _, _, rfl, rfl, hz, hG⟩
  · refine tw_of_wp (S0 := «$sof» z) ?_ (.refl _ _) (.inl h2)
    have e : Rt S kp (r.owe d) (some (spinC S I kp r ι f0 E n G)) («$sof» z) = Rt S kp r (some ⟨ι, fun _ _ _ => False⟩) («$sof» z) := by
      unfold Rt Mt; simp [TR.owe]
    rw [e]
    unfold WPA at h3
    useI I, noHost
    refine h3.mono ?_
    rintro z l ⟨h4, S', f', b', rfl, rfl, h5, h6⟩
    exact ⟨h4, fun _ _ => step d S' f' b' h1 h5 h6⟩

/-- 락이 잡혀 있는 것을 본 다음 기다리는 루프의 자리로 돌아간다 -/
theorem nx_back {G : List Nat → store → frame → List instr → Prop} {r0 : TR S.A U} {b : List instr} (hE : CxFits E dp S.depth) (hf0 : frame.wf f0) (hf : frame.wf f)
    (hd : sdepth b + 1 ≤ dp) (hdb : ∀ i ∈ r.debt, i = ι)
    (h : WPA I (Rd S kp r0 (some ⟨ι, fun _ _ _ => False⟩) S0 dp).down (fun z b => state.wf z ∧ G r.debt («$sof» z) («$fof» z) b) (.«%;%» S0 f) b) :
    Nx S I K busy kp Φ ι (some (spinC S I kp r0 ι f0 E n G)) r (.«%;%» S0 f0) (plug E [.«FRAME_%{%}%» n f b]) :=
  .inl ⟨_, rfl, rfl, hdb, hE.dep _ (by simpa [sdepth] using hd), wpa_ctx (Ψ := fun z b => G r.debt («$sof» z) («$fof» z) b) hE hf0 hf (by omega) h⟩

/-- **락 얻기**: 락을 얻는 원자 명령 하나를 될 때까지 되풀이하는 루프 -/
theorem tw_lock_word (L : LockAt K busy ι y D Inv C tk) (hv : AtV I f0 (plug E [.«FRAME_%{%}%» n f b]) y vw (fun w => plug E [.«FRAME_%{%}%» n f (b' w)]))
    (hv0 : vw 0 ≠ 0) (hvw : ∀ w, w ≠ 0 → vw w ≠ 0 ∧ (C w → C (vw w)))
    (hE : CxFits E dp S.depth) (hz : state.wf (.«%;%» S0 f)) (hf0 : frame.wf f0) (hx : maddr g x = some y.a) (hkn : r.kn ι = some (y, cb))
    (hsh : Shr S0 y.a) (hb : y.off + y.len ≤ (smbytes S0 g.MODULE x).length)
    (πy : ∀ i, inY y i → r.π (y.a, i) = none) (πs : ∀ a k q, r.π (a, k) = some q → Shr S0 a)
    (πD : ∀ c, D c = true → r.π c = none) (hho : ∀ i ∈ r.hold, i < ι) (htok : tk = true → r.tok = none) (hdb : r.debt = [])
    (hDin : ∀ c, D c = true → c.2 < (smbytes S0 g.MODULE x).length) (hd0 : sdepth b + 1 ≤ dp) (hd : ∀ w, sdepth (b' w) + 1 ≤ dp)
    (ok : ∀ S' s, state.wf (.«%;%» S' f) → Virt S0 S' → SameOut D y S0 S' → (smbytes S' g.MODULE x).length = (smbytes S0 g.MODULE x).length → Shr S' y.a →
      Inv s S' → TW S I K busy kp Φ none (r.lock D s ι tk) (.«%;%» S' f0) (plug E [.«FRAME_%{%}%» n f (b' 0)]))
    (no : ∀ S' w, w ≠ 0 → w < 2 ^ (8 * y.len) → state.wf (.«%;%» S' f) → Virt S0 S' → (smbytes S' g.MODULE x).length = (smbytes S0 g.MODULE x).length →
      WPA I (Rd S kp r (some ⟨ι, fun _ _ _ => False⟩) S' dp).down (fun z b1 => z = .«%;%» S' f ∧ b1 = b) (.«%;%» S' f) (b' w)) :
    TW S I K busy kp Φ none r (.«%;%» S0 f0) (plug E [.«FRAME_%{%}%» n f b]) := by
  have hf : frame.wf f := by cases hz; assumption
  have hlen : ∀ {S'}, Virt S0 S' → (smbytes S' g.MODULE x).length = (smbytes S0 g.MODULE x).length := fun h => by
    rw [smbytes_bytesOf hx, smbytes_bytesOf hx]; exact (virt_len h _).symm
  refine tw_spin (fun d S' f' b1 => d = [] ∧ f' = f ∧ b1 = b ∧ Virt S0 S' ∧ SameOut (fun _ => false) y S0 S') ι hE hf0 hz hho
    (by rw [hdb]; simp) hd0 ⟨hdb, rfl, rfl, virt_refl _, fun _ _ _ _ => rfl⟩ ?_
  rintro d S1 f1 b1 - hz1 ⟨rfl, rfl, rfl, hV1, hO1⟩
  have hr : r.owe [] = r := by rw [← hdb]; rfl
  rw [hr]
  refine tw_word (cb := cb) L hv hE hz1 hx hkn ((shr_virt hV1).2 hsh) (by rw [hlen hV1]; exact hb) πy (fun a k q h => (shr_virt hV1).2 (πs a k q h))
    πD hho htok (fun c hc => by rw [hlen hV1]; exact hDin c hc) hd ?_ (fun h => absurd h hv0) ?_
  · intro _ S' s h1 h2 h3 h4 h5 h6
    rw [pay_nil (show (r.lock D s ι tk).debt = [] from hdb)]
    exact ok S' s h1 (virt_trans hV1 h2) (sameOut_trans hO1 h3) (h4.trans (hlen hV1)) h5 h6
  · intro S' w hw hwl h1 h2 h3 h4 h5
    refine ⟨(hvw w hw).1, (hvw w hw).2, ?_⟩
    rw [pay_nil hdb]
    refine nx_back hE hf0 hf (hd w) (by rw [hdb]; simp) ?_
    have := no S' w hw hwl h1 (virt_trans hV1 h2) (h4.trans (hlen hV1))
    unfold WPA at *
    useI I, noHost
    refine this.mono ?_
    rintro z b2 ⟨rfl, rfl⟩
    exact ⟨h1, hdb, rfl, rfl, virt_trans hV1 h2, sameOut_trans hO1 h3⟩

/-! ## 명령마다: 껍질 안의 값 꼴 -/

theorem atV_load_ctx (hE : CxFits E dp S.depth) (hf0 : frame.wf f0) (hz : state.wf (.«%;%» S0 f)) (hl : WfL b) (hx : maddr g x = some a) (hs : AtS t so ao k m)
    (hfo : focus f b = some (g, V0 ++ [.CONST .I32 (uN.«%» m)], .«ATOMIC.LOAD» t so x ao, k'))
    (hk' : ∀ w, k' (V0 ++ [.CONST (Inn.to_numtype t) (cn t w)]) = b' w) :
    AtV I f0 (plug E [.«FRAME_%{%}%» n f b]) ⟨a, m + uval ao.OFFSET, k⟩ (fun w => w) (fun w => plug E [.«FRAME_%{%}%» n f (b' w)]) := by
  have hf : frame.wf f := by cases hz; assumption
  have := atV_load (I := I) hf0 (plug_wf hE (wfL_one' (.«FRAME_%{%}%» (n' := n) hf hl))) hx hs (focus_plug hE hfo)
  simpa only [hk'] using this

theorem atV_rmw_ctx {v : Nat} {op : atomicop} (hE : CxFits E dp S.depth) (hf0 : frame.wf f0) (hz : state.wf (.«%;%» S0 f)) (hl : WfL b) (hx : maddr g x = some a) (hs : AtS t so ao k m)
    (hfo : focus f b = some (g, V0 ++ [.CONST .I32 (uN.«%» m), .CONST (Inn.to_numtype t) (cn t v)], .«ATOMIC.RMW» t so op x ao, k'))
    (hk' : ∀ w, k' (V0 ++ [.CONST (Inn.to_numtype t) (cn t w)]) = b' w) (hv : v < 2 ^ wd t) :
    AtV I f0 (plug E [.«FRAME_%{%}%» n f b]) ⟨a, m + uval ao.OFFSET, k⟩ (fun w => aop t op w v % 2 ^ (8 * k)) (fun w => plug E [.«FRAME_%{%}%» n f (b' w)]) := by
  have hf : frame.wf f := by cases hz; assumption
  have := atV_rmw (I := I) hf0 (plug_wf hE (wfL_one' (.«FRAME_%{%}%» (n' := n) hf hl))) hx hs (focus_plug hE hfo) hv
  simpa only [hk'] using this

theorem atV_cas_ctx {e v : Nat} (hE : CxFits E dp S.depth) (hf0 : frame.wf f0) (hz : state.wf (.«%;%» S0 f)) (hl : WfL b) (hx : maddr g x = some a) (hs : AtS t so ao k m)
    (hfo : focus f b = some (g, V0 ++ [.CONST .I32 (uN.«%» m), .CONST (Inn.to_numtype t) (cn t e), .CONST (Inn.to_numtype t) (cn t v)], .«ATOMIC.CMPXCHG» t so x ao, k'))
    (hk' : ∀ w, k' (V0 ++ [.CONST (Inn.to_numtype t) (cn t w)]) = b' w) (he : e < 2 ^ wd t) (hv : v < 2 ^ wd t) :
    AtV I f0 (plug E [.«FRAME_%{%}%» n f b]) ⟨a, m + uval ao.OFFSET, k⟩ (fun w => if w = e % 2 ^ (8 * k) then v % 2 ^ (8 * k) else w) (fun w => plug E [.«FRAME_%{%}%» n f (b' w)]) := by
  have hf : frame.wf f := by cases hz; assumption
  have := atV_cas (I := I) hf0 (plug_wf hE (wfL_one' (.«FRAME_%{%}%» (n' := n) hf hl))) hx hs (focus_plug hE hfo) he hv
  simpa only [hk'] using this

/-- 비교 교환: 기대한 값과 새 값이 그 폭 안이면 -/
theorem atV_cas_ctx' {e v : Nat} (hE : CxFits E dp S.depth) (hf0 : frame.wf f0) (hz : state.wf (.«%;%» S0 f)) (hl : WfL b) (hx : maddr g x = some a) (hs : AtS t so ao k m)
    (hfo : focus f b = some (g, V0 ++ [.CONST .I32 (uN.«%» m), .CONST (Inn.to_numtype t) (cn t e), .CONST (Inn.to_numtype t) (cn t v)], .«ATOMIC.CMPXCHG» t so x ao, k'))
    (hk' : ∀ w, k' (V0 ++ [.CONST (Inn.to_numtype t) (cn t w)]) = b' w) (he : e < 2 ^ wd t) (hv : v < 2 ^ wd t) (he' : e < 2 ^ (8 * k)) (hv' : v < 2 ^ (8 * k)) :
    AtV I f0 (plug E [.«FRAME_%{%}%» n f b]) ⟨a, m + uval ao.OFFSET, k⟩ (fun w => if w = e then v else w) (fun w => plug E [.«FRAME_%{%}%» n f (b' w)]) := by
  have := atV_cas_ctx (I := I) (n := n) hE hf0 hz hl hx hs hfo hk' he hv
  simpa only [Nat.mod_eq_of_lt he', Nat.mod_eq_of_lt hv'] using this

/-- 맞바꾸기: 새 값이 그 폭 안이면 -/
theorem atV_xchg_ctx {v : Nat} (hE : CxFits E dp S.depth) (hf0 : frame.wf f0) (hz : state.wf (.«%;%» S0 f)) (hl : WfL b) (hx : maddr g x = some a) (hs : AtS t so ao k m)
    (hfo : focus f b = some (g, V0 ++ [.CONST .I32 (uN.«%» m), .CONST (Inn.to_numtype t) (cn t v)], .«ATOMIC.RMW» t so .XCHG x ao, k'))
    (hk' : ∀ w, k' (V0 ++ [.CONST (Inn.to_numtype t) (cn t w)]) = b' w) (hv : v < 2 ^ wd t) (hv' : v < 2 ^ (8 * k)) :
    AtV I f0 (plug E [.«FRAME_%{%}%» n f b]) ⟨a, m + uval ao.OFFSET, k⟩ (fun _ => v) (fun w => plug E [.«FRAME_%{%}%» n f (b' w)]) := by
  have := atV_rmw_ctx (I := I) (n := n) hE hf0 hz hl hx hs hfo hk' hv
  simpa only [aop_xchg, Nat.mod_eq_of_lt hv'] using this

/-- 진 빚을 바로 갚았다 -/
theorem payR_back (h : r.debt = []) : payR (r.owe (ι :: r.debt.filter (· ≠ ι))) (some ι) = r := by
  cases r; simp only at h; subst h; simp [payR, TR.owe]

/-! ## 놓기 -/

open Classical in
/-- 놓기의 공통 부분 -/
theorem tw_free {s s' : S.A} {st' : CallSt} {rd : Bool} {wr : List byte → Bool} {W : List byte → List byte} (L : LockAt K busy ι y D Inv C tk)
    (hat : AtF I f0 (plug E [.«FRAME_%{%}%» n f b]) y rd wr W (fun bs => plug E [.«FRAME_%{%}%» n f (b' (ldv bs))]))
    (hW : ∀ bs, bs.length = y.len → ldv (W bs) = 0) (hN : ∀ bs, wr bs = true)
    (hE : CxFits E dp S.depth) (hz : state.wf (.«%;%» S0 f)) (hx : maddr g x = some y.a) (hkn : r.kn ι = some (y, cb))
    (hsh : Shr S0 y.a) (hb : y.off + y.len ≤ (smbytes S0 g.MODULE x).length)
    (πy : ∀ i, inY y i → r.π (y.a, i) = none) (πs : ∀ a k q, r.π (a, k) = some q → Shr S0 a)
    (πD : ∀ c, D c = true → r.π c = some 1) (htok : tk = true → r.tok = some s)
    (hDin : ∀ c, D c = true → c.2 < (smbytes S0 g.MODULE x).length) (hd : ∀ w, sdepth (b' w) + 1 ≤ dp)
    (hlin : if tk = true then Lin S s s' r.st st' else st' = r.st) (hInv : Inv s' S0)
    (ok : ∀ S' w, (rd = true → w ≠ 0) → w < 2 ^ (8 * y.len) → state.wf (.«%;%» S' f) → Virt S0 S' → SameOut (fun _ => false) y S0 S' → (smbytes S' g.MODULE x).length = (smbytes S0 g.MODULE x).length → Shr S' y.a →
      TW S I K busy kp Φ none ((r.unlock D st' ι tk).due ι (∃ v, (rd = true → v = w) ∧ C v)) (.«%;%» S' f0) (plug E [.«FRAME_%{%}%» n f (b' w)])) :
    TW S I K busy kp Φ c r (.«%;%» S0 f0) (plug E [.«FRAME_%{%}%» n f b]) := by
  have hS : store.wf S0 := by cases hz; assumption
  have hf : frame.wf f := by cases hz; assumption
  rw [smbytes_bytesOf hx] at hb hDin
  refine tw_atom (astep_release (cb := cb) L hat ⟨hkn, hS, hsh, hb, πy, πs⟩ htok πD hDin hlin hInv hW hN fun S' bs h1 h2 h3 h4 h5 h6 => ?_)
  have hlt : ldv bs < 2 ^ (8 * y.len) := by have := byteList_ldv h2; rwa [h1] at this
  refine ⟨hE.dep _ (by simpa [sdepth] using hd _), _, ?_, ?_, ok S' (ldv bs) h3 hlt (.«%;%» h4 hf) h5 h6
    (by rw [smbytes_bytesOf hx, smbytes_bytesOf hx]; exact (virt_len h5 _).symm) ((shr_virt h5).2 hsh)⟩
  · intro i hi hne
    show i ∈ (if _ then ι :: r.debt.filter (· ≠ ι) else r.debt)
    split
    · exact .tail _ (List.mem_filter.2 ⟨hi, by simpa using hne⟩)
    · exact hi
  · intro h
    show ι ∈ (if _ then ι :: r.debt.filter (· ≠ ι) else r.debt)
    split
    · exact .head _
    · exact h.resolve_right ‹_›

/-- **락 놓기** (원자 쓰기로 0). 다툼을 표시하는 락이면 깨울 빚을 진다. -/
theorem tw_unlock_store {s s' : S.A} {st' : CallSt} {b' : List instr} (L : LockAt K busy ι ⟨a, m + uval ao.OFFSET, k⟩ D Inv C tk)
    (hE : CxFits E dp S.depth) (hz : state.wf (.«%;%» S0 f)) (hf0 : frame.wf f0) (hl : WfL b) (hx : maddr g x = some a) (hs : AtS t so ao k m)
    (hfo : focus f b = some (g, V0 ++ [.CONST .I32 (uN.«%» m), .CONST (Inn.to_numtype t) (cn t 0)], .«ATOMIC.STORE» t so x ao, k'))
    (hk' : k' V0 = b') (hkn : r.kn ι = some (⟨a, m + uval ao.OFFSET, k⟩, cb))
    (hsh : Shr S0 a) (hb : m + uval ao.OFFSET + k ≤ (smbytes S0 g.MODULE x).length)
    (πy : ∀ i, inY ⟨a, m + uval ao.OFFSET, k⟩ i → r.π (a, i) = none) (πs : ∀ a k q, r.π (a, k) = some q → Shr S0 a)
    (πD : ∀ c, D c = true → r.π c = some 1) (htok : tk = true → r.tok = some s)
    (hDin : ∀ c, D c = true → c.2 < (smbytes S0 g.MODULE x).length) (hd : sdepth b' + 1 ≤ dp)
    (hlin : if tk = true then Lin S s s' r.st st' else st' = r.st) (hInv : Inv s' S0)
    (ok : ∀ S', state.wf (.«%;%» S' f) → Virt S0 S' → SameOut (fun _ => false) ⟨a, m + uval ao.OFFSET, k⟩ S0 S' → (smbytes S' g.MODULE x).length = (smbytes S0 g.MODULE x).length → Shr S' a →
      TW S I K busy kp Φ none ((r.unlock D st' ι tk).due ι (∃ v, C v)) (.«%;%» S' f0) (plug E [.«FRAME_%{%}%» n f b'])) :
    TW S I K busy kp Φ c r (.«%;%» S0 f0) (plug E [.«FRAME_%{%}%» n f b]) := by
  have hf : frame.wf f := by cases hz; assumption
  have hW1 : WfL [.«FRAME_%{%}%» n f b] := wfL_one' (.«FRAME_%{%}%» hf hl)
  have hat := atF_store (I := I) hf0 (plug_wf hE hW1) hx hs (focus_plug hE hfo) (Nat.pos_of_ne_zero (by cases t <;> simp [wd]))
  simp only [hk'] at hat
  refine tw_free (b' := fun _ => b') L hat (fun bs _ => by rw [leb_ldv]; simp) (fun _ => rfl) hE hz hx hkn hsh hb πy πs πD htok hDin (fun _ => hd) hlin hInv ?_
  intro S' w _ _ h1 h2 h3 h4 h5
  simpa using ok S' h1 h2 h3 h4 h5

/-- **락 놓기** (맞바꾸기로 0). 읽은 값이 다툼을 뜻하면 깨울 빚을 진다. -/
theorem tw_unlock_xchg {s s' : S.A} {st' : CallSt} (L : LockAt K busy ι ⟨a, m + uval ao.OFFSET, k⟩ D Inv C tk)
    (hE : CxFits E dp S.depth) (hz : state.wf (.«%;%» S0 f)) (hf0 : frame.wf f0) (hl : WfL b) (hx : maddr g x = some a) (hs : AtS t so ao k m)
    (hfo : focus f b = some (g, V0 ++ [.CONST .I32 (uN.«%» m), .CONST (Inn.to_numtype t) (cn t 0)], .«ATOMIC.RMW» t so .XCHG x ao, k'))
    (hk' : ∀ w, k' (V0 ++ [.CONST (Inn.to_numtype t) (cn t w)]) = b' w) (hkn : r.kn ι = some (⟨a, m + uval ao.OFFSET, k⟩, cb))
    (hsh : Shr S0 a) (hb : m + uval ao.OFFSET + k ≤ (smbytes S0 g.MODULE x).length)
    (πy : ∀ i, inY ⟨a, m + uval ao.OFFSET, k⟩ i → r.π (a, i) = none) (πs : ∀ a k q, r.π (a, k) = some q → Shr S0 a)
    (πD : ∀ c, D c = true → r.π c = some 1) (htok : tk = true → r.tok = some s)
    (hDin : ∀ c, D c = true → c.2 < (smbytes S0 g.MODULE x).length) (hd : ∀ w, sdepth (b' w) + 1 ≤ dp)
    (hlin : if tk = true then Lin S s s' r.st st' else st' = r.st) (hInv : Inv s' S0)
    (ok : ∀ S' w, w ≠ 0 → w < 2 ^ (8 * k) → state.wf (.«%;%» S' f) → Virt S0 S' → SameOut (fun _ => false) ⟨a, m + uval ao.OFFSET, k⟩ S0 S' → (smbytes S' g.MODULE x).length = (smbytes S0 g.MODULE x).length → Shr S' a →
      TW S I K busy kp Φ none ((r.unlock D st' ι tk).due ι (C w)) (.«%;%» S' f0) (plug E [.«FRAME_%{%}%» n f (b' w)])) :
    TW S I K busy kp Φ c r (.«%;%» S0 f0) (plug E [.«FRAME_%{%}%» n f b]) := by
  have hf : frame.wf f := by cases hz; assumption
  have hW1 : WfL [.«FRAME_%{%}%» n f b] := wfL_one' (.«FRAME_%{%}%» hf hl)
  have hat := atF_rmw (I := I) hf0 (plug_wf hE hW1) hx hs (focus_plug hE hfo) (Nat.pos_of_ne_zero (by cases t <;> simp [wd]))
  simp only [hk'] at hat
  refine tw_free L hat (fun bs _ => by rw [leb_ldv]; exact aop_xchg0 _ _ _) (fun _ => rfl) hE hz hx hkn hsh hb πy πs πD htok hDin hd hlin hInv ?_
  intro S' w h0 hw h1 h2 h3 h4 h5
  simpa using ok S' w (h0 rfl) hw h1 h2 h3 h4 h5

/-! ## 잠들기 -/

/-- **`memory.atomic.wait32`**: 기대한 값 `v`가 다툼을 뜻할 때만 한다. 값이 달라 바로 돌아오거나(1), 깨어나거나(0, 빚을 진다),
제한 시간이 지난다(2). -/
theorem tw_wait_word {v tmo : Nat} {κ : Cls} (L : LockAt K busy ι ⟨a, m + uval ao.OFFSET, 4⟩ D Inv C tk) (hκ : κ.ι = ι)
    (hE : CxFits E dp S.depth) (hx : maddr g x = some a)
    (hfo : focus f b = some (g, V0 ++ [.CONST .I32 (uN.«%» m), .CONST .I32 (uN.«%» v), .CONST .I64 (uN.«%» tmo)], .«MEMORY.ATOMIC.WAIT» .I32 x ao, k'))
    (hk' : ∀ w, k' (V0 ++ [.CONST .I32 (uN.«%» w)]) = b' w) (hv : v < 2 ^ 32) (hv0 : v ≠ 0) (hC : C v)
    (hkn : r.kn ι = some (⟨a, m + uval ao.OFFSET, 4⟩, cb)) (hdb : r.debt = [])
    (hsh : Shr S0 a) (hb : m + uval ao.OFFSET + 4 ≤ (smbytes S0 g.MODULE x).length) (hal : (m + uval ao.OFFSET) % 4 = 0)
    (hd : ∀ w, sdepth (k' (V0 ++ [.CONST .I32 w])) + 1 ≤ dp)
    (ne : TW S I K busy kp Φ (some κ) r (.«%;%» S0 f0) (plug E [.«FRAME_%{%}%» n f (b' 1)]))
    (woke : TW S I K busy kp Φ (some κ) (r.owe [ι]) (.«%;%» S0 f0) (plug E [.«FRAME_%{%}%» n f (b' 0)]))
    (late : 0 ≤ («$signed_» 64 tmo).getD 0 → TW S I K busy kp Φ (some κ) r (.«%;%» S0 f0) (plug E [.«FRAME_%{%}%» n f (b' 2)])) :
    TW S I K busy kp Φ (some κ) r (.«%;%» S0 f0) (plug E [.«FRAME_%{%}%» n f b]) := by
  subst hκ
  rw [smbytes_bytesOf hx] at hb
  refine tw_wait ⟨g, _, V0, .I32, x, ao, _, .I32, uN.«%» m, uN.«%» v, uN.«%» tmo, ⟨a, m + uval ao.OFFSET, 4⟩, cb, κ, focus_plug hE hfo, rfl, hx, hsh,
    by simp [numNat, uNval, ← uNval_uval], by rfl, hb, hal, rfl, hkn, hdb, ?_, fun w => hE.dep _ (by simpa [sdepth] using hd w), ?_, ?_, ?_⟩
  · intro fv h
    refine (cont_held L fv).2 ?_
    have hy : yv ⟨a, m + uval ao.OFFSET, 4⟩ fv = v := by
      have e : «$ibytes_» («$size» (Inn.to_numtype .I32)) (uN.«%» v) = leb 4 v := ibytes_leb 4 (uN.«%» v)
      have h' : ∀ i, i < 4 → ((leb 4 v)[i]?).map byteVal = some (fv (m + uval ao.OFFSET + i)) := fun i hi => by
        have := h i hi; rw [← e]; exact this
      rw [yv_ldv (bs := leb 4 v) (leb_length _ _) h', leb_ldv]
      exact Nat.mod_eq_of_lt hv
    exact ⟨by unfold LHeld; rw [hy]; exact hv0, by rw [hy]; exact hC⟩
  · rw [← hk' 1] at ne; exact ne
  · rw [← hk' 0] at woke; exact woke
  · intro h; have := late h; rw [← hk' 2] at this; exact this

/-- 시작 함수가 끝날 때 락 하나를 세운다. 남은 칸은 뒤의 불변식들이 쓴다. -/
theorem splits_lock {Ys : List (Nat × ILoc)} {y : ILoc} {π : Perm} {s : S.A} {gg : U} {tg : ExR S.A} (L : LockAt K busy ι y D Inv C tk) (hS : store.wf S0)
    (hy : ∀ i, inY y i → π (y.a, i) = some 1 ∧ bval S0 y.a i = some 0) (hD : ∀ c, D c = true → π c = some 1 ∧ (bval S0 c.1 c.2).isSome) (hInv : Inv s S0)
    (h : Splits K busy Ys (hp (fun c => open Classical in if D c = true ∨ (c.1 = y.a ∧ inY y c.2) then none else π c) S0) ((bif tk then .none else tg, gg) : GG S.A U)) (htg : tk = true → tg = .some s) :
    Splits K busy ((ι, y) :: Ys) (hp π S0) ((tg, gg) : GG S.A U) := by
  have hnh : ¬ LHeld y (fun _ => 0) := fun h => h (lev_zero _ _)
  refine ⟨fun _ => 0, _, hp (πD D) S0, _, tkG tk s, fun i hi => hp_some (hy i hi).1 (hy i hi).2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h⟩
  · -- 칸
    refine .trans (b := (hp (fun c => open Classical in if D c = true ∨ (c.1 = y.a ∧ inY y c.2) then none else π c) S0 ⊙ hp (πD D) S0) ⊙
      hp (fun c => open Classical in if c.1 = y.a ∧ inY y c.2 then π c else none) S0) ?_ ?_
    · refine (?_ : hp π S0 = _) ▸ Upd.refl _
      funext ⟨a, i⟩
      show _ = CellR.op (CellR.op (hp _ S0 (a, i)) (hp _ S0 (a, i))) (hp _ S0 (a, i))
      by_cases h1 : D (a, i) = true
      · have h2 : ¬ (a = y.a ∧ inY y i) := fun ⟨e, h2⟩ => by subst e; rw [L.off i h2] at h1; cases h1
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
  · show Upd ((tg, gg) : GG S.A U) (((bif tk then .none else tg, gg) : GG S.A U) ⊙ tkG tk s)
    cases tk with
    | false =>
      have e : ((tg, gg) : GG S.A U) ⊙ tkG false s = (tg, gg) := op_unit (a := ((tg, gg) : GG S.A U))
      show Upd ((tg, gg) : GG S.A U) (((tg, gg) : GG S.A U) ⊙ tkG false s)
      rw [e]; exact Upd.refl _
    | true =>
      rw [htg rfl]
      refine (?_ : ((.some s, gg) : GG S.A U) = _) ▸ Upd.refl _
      show _ = ((ExR.none ⊙ ExR.some s, gg ⊙ RA.unit) : GG S.A U)
      rw [op_unit]; rfl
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
    refine ⟨?_, ?_⟩
    · unfold hp; simp [hi]
    · unfold hp; simp [πD, L.off i hi]
  · rw [L.hK]
    exact ⟨rfl, .inl ⟨hnh, s, S0, hS, fun c hc => (hD c hc).2, rfl, rfl, hInv⟩⟩
  · rw [busy_held L]; exact hnh
  · intro b' h1
    cases tk with
    | false =>
      rcases h1 with h1 | h1
      · exact h1
      · cases h1
    | true =>
      rcases h1 with h1 | h1
      · cases h1
      · rw [htg rfl]; exact h1

end
end Jeongbon.Logic.Conc
