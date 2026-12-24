import Jeongbon.Logic.LocalBase

/-!
# 스텝이 있으면 유효 주소도 있다 (무신뢰, design.md 8.6)

실제로 스텝하는 redex의 발자국에는 주소가 빠진 항목이 없다. 그래서 `focus`가 바깥 층의 값들까지 모아
계산하는 유효 주소와 `fpF`의 유효 주소가 같다.
-/

namespace Jeongbon.Logic
open Jeongbon.Wasm
set_option linter.unusedSectionVars false

theorem foc_ref (F : frame) (acc r : List instr) (v : ref) :
    foc F acc (v.to_instr :: r) = foc F (acc ++ [v.to_instr]) r :=
  foc_vals (V := [v.to_instr]) (fun i h => by cases h with | head => exact isValI_ref v | tail _ h => cases h) acc r

theorem effAddr_app {V vs : List instr} {k : Nat} {ao : memarg} {n : Nat} (he : effAddr vs k ao = some n) :
    effAddr (V ++ vs) k ao = some n := by
  unfold effAddr at he ⊢
  cases hq : vs.reverse[k]? with
  | none => simp [hq] at he
  | some j =>
    have hk : k < vs.reverse.length := by
      rcases Nat.lt_or_ge k vs.reverse.length with h | h
      · exact h
      · rw [List.getElem?_eq_none h] at hq; cases hq
    rw [List.reverse_append, List.getElem?_append_left hk, hq]; rw [hq] at he; exact he

theorem fps_ctx {F : frame} {V A B : List instr} (hV : AllVal V) (hA : HasNV A) {a : Option Nat} {n : Nat} {w : Bool}
    (h : Fp.mem a none n w ∈ fpF F (V ++ (A ++ B))) : Fp.mem a none n w ∈ fpF F A := by
  obtain ⟨g, vs, i, h1, h2⟩ := foc_ctx (F := F) (B := B) hV hA
  rcases h2 with h2 | h2
  · rw [fpF, h2] at h; rw [fpF, h1]; exact h
  · rw [fpF, h2] at h; rw [fpF, h1]
    have he : ∀ k ao, none = effAddr (V ++ vs) k ao → none = effAddr vs k ao := by
      intro k ao hn
      cases hq : effAddr vs k ao with
      | none => rfl
      | some m => rw [effAddr_app hq] at hn; cases hn
    cases i <;> simp only [fpP, List.mem_singleton, List.mem_cons, List.not_mem_nil, Fp.mem.injEq, reduceCtorEq, or_false] at h ⊢ <;>
      first
        | exact ⟨h.1, he _ _ h.2.1, h.2.2⟩
        | exact h.imp (fun h => ⟨h.1, he _ _ h.2.1, h.2.2⟩) (fun h => ⟨h.1, he _ _ h.2.1, h.2.2⟩)

/-- 발자국에 주소가 다 있다 -/
def FpS (F : frame) (l : List instr) : Prop := ∀ a n w, .mem a none n w ∉ fpF F l

/-- 주소가 다 있으면 문맥의 앞 값들은 발자국을 바꾸지 않는다 -/
theorem fpF_ctx {F : frame} {V A B : List instr} (hV : AllVal V) (hA : HasNV A) (h : FpS F A) :
    fpF F (V ++ (A ++ B)) = fpF F A := by
  obtain ⟨g, vs, i, h1, h2⟩ := foc_ctx (F := F) (B := B) hV hA
  rcases h2 with h2 | h2
  · rw [fpF, h2, fpF, h1]
  · unfold FpS at h
    rw [fpF, h1] at h
    rw [fpF, h2, fpF, h1]
    have he : ∀ k ao, effAddr vs k ao ≠ none → effAddr (V ++ vs) k ao = effAddr vs k ao := by
      intro k ao hn
      cases hq : effAddr vs k ao with
      | none => exact absurd hq hn
      | some m => exact effAddr_app hq
    have hr : ∀ ao, effAddr vs 2 ao ≠ none → (V ++ vs).reverse[1]? = vs.reverse[1]? := by
      intro ao hn
      rw [List.reverse_append, List.getElem?_append_left]
      apply Classical.byContradiction; intro hl
      apply hn; unfold effAddr
      rw [List.getElem?_eq_none (by simp at hl ⊢; omega)]; rfl
    cases i <;> simp only [fpP] at h ⊢ <;> first
      | (rw [he _ _ fun hn => h _ _ _ (by rw [hn]; exact .head _)]; done)
      | rw [he _ _ fun hn => h _ _ _ (by rw [hn]; exact .head _), hr _ fun hn => h _ _ _ (by rw [hn]; exact .head _)]

/-! ## 쓰지 않은 스텝 -/

/-- 저장소가 그대로인 스텝의 redex가 쓰기만 하는 명령이면 trap이다: 경계 밖이거나 정렬이 안 맞는다 -/
def NoW (P : List Fp) (M : List meminst) : Prop :=
  ∀ a ea n, Fp.mem (some a) (some ea) n true ∈ P → Fp.mem (some a) (some ea) n false ∈ P ∨
    (∀ m, M[a]? = some m → m.BYTES.length < ea + n) ∨ (Fp.al (some ea) n ∈ P ∧ ea % n ≠ 0)

/-- 메모리에 바이트를 쓴다 -/
def wrM (M : List meminst) (a ea : Nat) (bs : List byte) : List meminst :=
  M.modify a fun mi => { mi with BYTES := mi.BYTES.take ea ++ bs ++ mi.BYTES.drop (ea + bs.length) }

/-- 스텝 뒤 두 메모리의 관계: 그대로거나 같은 자리에 같은 바이트를 쓴다. 비교-교환이 실패하면 읽은 바이트를 도로 쓴다. -/
def UpdM (fp : List Fp) (M1 M2 M1' M2' : List meminst) : Prop :=
  (M1' = M1 ∧ M2' = M2 ∧ NoW fp M1) ∨
  ∃ a ea bs, .mem (some a) (some ea) bs.length true ∈ fp ∧ (∃ m, M1[a]? = some m ∧ ea + bs.length ≤ m.BYTES.length) ∧ (∀ b ∈ bs, byte.wf b) ∧ M1' = wrM M1 a ea bs ∧ M2' = wrM M2 a ea bs ∧
    ∀ exp, Fp.cx exp ∈ fp → ∀ m, M1[a]? = some m → some ((m.BYTES.drop ea).take bs.length) ≠ exp → bs = (m.BYTES.drop ea).take bs.length

theorem fpF_ctx_mem {F : frame} {V A B : List instr} (hV : AllVal V) (hA : HasNV A) (h : FpS F A) :
    ∀ x ∈ fpF F A, x ∈ fpF F (V ++ (A ++ B)) := by rw [fpF_ctx hV hA h]; exact fun _ h => h

theorem updM_ctx {F : frame} {V A B : List instr} (hV : AllVal V) (hA : HasNV A) (h : FpS F A) {M1 M2 M1' M2' : List meminst}
    (hU : UpdM (fpF F A) M1 M2 M1' M2') : UpdM (fpF F (V ++ (A ++ B))) M1 M2 M1' M2' := by rw [fpF_ctx hV hA h]; exact hU

theorem fp_label (F : frame) (n : n) (c : List instr) (b : List instr) : fpF F [.«LABEL_%{%}%» n c b] = fpF F b :=
  fpF_mid' (V := []) (rest := []) (fun _ h => nomatch h) rfl

theorem fp_handler (F : frame) (n : n) (c : List «catch») (b : List instr) : fpF F [.«HANDLER_%{%}%» n c b] = fpF F b :=
  fpF_mid' (V := []) (rest := []) (fun _ h => nomatch h) rfl

theorem fp_frame (F : frame) (n : n) (c : frame) (b : List instr) : fpF F [.«FRAME_%{%}%» n c b] = fpF c b :=
  fpF_mid' (V := []) (rest := []) (fun _ h => nomatch h) rfl

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]

theorem oobE {X : Option meminst} {N ea : Nat} {m : meminst} (h8 : 8 ∣ N) (hX : X = some m)
    (h : (((ratDiv ((N : Nat) : Rat) (((8 : Nat) : Nat) : Rat)) >>= fun v5 => some (((ea : Nat) : Rat) + v5)) >>= fun v6 =>
      ((((X >>= fun v1 => some v1.BYTES) >>= fun v2 => some (List.length v2)) >>= fun v3 => some (((v3 : Nat) : Rat))) >>=
        fun v4 => some v4) >>= fun v7 => some (decide (v6 > v7))) = some true) : m.BYTES.length < ea + N / 8 := by
  subst hX
  obtain ⟨k, rfl⟩ := h8
  have h2 : ratDiv (((8 * k : Nat) : Nat) : Rat) (((8 : Nat) : Nat) : Rat) = some ((k : Nat) : Rat) := by
    simp only [ratDiv]; rw [if_pos (by decide)]; congr 1
    rw [Rat.natCast_mul]; grind
  rw [h2] at h
  simp only [bind, Option.bind_some, Option.some.injEq, decide_eq_true_eq] at h
  have h3 : ((m.BYTES.length : Nat) : Rat) < ((ea + k : Nat) : Rat) := by rw [Rat.natCast_add]; exact h
  have h4 := Rat.natCast_lt_natCast.1 h3
  rw [Nat.mul_div_cancel_left _ (by omega)]; exact h4

theorem oobA {X : Option meminst} {N ea : Nat} {m : meminst} (h8 : 8 ∣ N) (hX : X = some m)
    (h : (((((ratDiv ((N : Nat) : Rat) (((8 : Nat) : Nat) : Rat)) >>= fun v5 => some (((ea : Nat) : Rat) + v5)) >>= fun v6 =>
      ((((X >>= fun v1 => some v1.BYTES) >>= fun v2 => some (List.length v2)) >>= fun v3 => some (((v3 : Nat) : Rat))) >>=
        fun v4 => some v4) >>= fun v7 => some (decide (v6 > v7)))) >>= fun v12 =>
      ((((ratDiv ((N : Nat) : Rat) (((8 : Nat) : Nat) : Rat)) >>= fun v2 => ratToNat v2) >>= fun v3 => natMod ea v3) >>=
        fun v4 => some (decide (v4 ≠ (0 : Nat)))) >>= fun v13 => some (v12 || v13)) = some true) :
    m.BYTES.length < ea + N / 8 ∨ ea % (N / 8) ≠ 0 := by
  rcases Option.bind_eq_some_iff.1 h with ⟨b, h1, h2⟩
  rcases Option.bind_eq_some_iff.1 h2 with ⟨c, h3, h4⟩
  injection h4 with h4
  cases b with
  | true => exact .inl (oobE h8 hX h1)
  | false =>
    right
    have h4 : c = true := by simpa using h4
    subst h4
    rcases Option.bind_eq_some_iff.1 h3 with ⟨r, h5, h6⟩
    rcases Option.bind_eq_some_iff.1 h5 with ⟨k, h7, h8'⟩
    have := rat_div8_inv h7
    injection h6 with h6
    unfold natMod at h8'
    split at h8'
    · injection h8' with h8'
      rw [show N / 8 = k by omega, h8']; exact of_decide_eq_true h6
    · cases h8'

theorem dvd_wf {j : Nat} (h : sz.wf (.«%» j)) : 8 ∣ j := by
  cases h
  rename_i h1; simp only [Bool.or_eq_true, decide_eq_true_eq] at h1; omega

theorem dvd_atom {t : numtype} {so : Option sz} {N : Nat} (ht : t = .I32 ∨ t = .I64) (h : decide (N = «$atomsize» t so) = true)
    (hw : ∀ v, so = some v → sz.wf v) : 8 ∣ N := by
  have h := of_decide_eq_true h
  cases so with
  | none => rcases ht with rfl | rfl <;> (subst h; decide)
  | some z =>
    cases z
    rename_i j
    subst h
    exact dvd_wf (hw _ rfl)

theorem dvd_sz {n : Nat} {β : Type} {k : sz → Option β} (h : ((sz.«%».ok? n) >>= k).isSome = true) : 8 ∣ n := by
  unfold sz.«%».ok? at h
  split at h
  · rename_i h1; simp only [Bool.or_eq_true, decide_eq_true_eq] at h1; omega
  · cases h

macro "fps" : tactic => `(tactic| (
  intro a n w h
  first
    | (simp [fpF, foc_val, foc_ref, foc, isValI, fpP, effAddr, constNat] at h; done)
    | (simp [fpF, foc_vals (allVal_map _), foc_allVal (allVal_map _), foc, isValI, fpP] at h; done)
    | (simp [fpF, foc_vals (allVal_map _), foc_val, foc, isValI, fpP] at h; done)))

/-- `NoW`: 쓰는 항목이 없거나, 읽기도 하거나, trap의 전제에서 -/
macro "now_tac" : tactic => `(tactic| (
  intro a ea n h
  first
    | (simp [fpF, foc_val, foc_ref, foc, isValI, fpP] at h; done)
    | (simp [fpF, foc_vals (allVal_map _), foc_allVal (allVal_map _), foc, isValI, fpP] at h; done)
    | (simp [fpF, foc_vals (allVal_map _), foc_val, foc, isValI, fpP] at h; done)
    | (left; simp [fpF, foc_val, foc, isValI, fpP] at h ⊢; exact h)))

set_option maxHeartbeats 4000000 in
theorem read_fps {z : state} {l l' : List instr} (h : Step_read (.«%;%» z l) l') : FpS («$fof» z) l := by
  cases h
  all_goals fps

set_option maxHeartbeats 4000000 in
theorem pure_fps {F : frame} {l l' : List instr} (h : Step_pure l l') : FpS F l := by
  cases h
  all_goals fps

set_option maxHeartbeats 4000000 in
/-- 스텝이 있으면 발자국에 주소가 다 있다 -/
theorem step_fps {c c' : config} (h : Step c c') : ∀ s f l, c = .«%;%» (.«%;%» s f) l → FpS f l := by
  induction h
  all_goals (intro s f l hc; injection hc with hz hl; subst hl)
  case pure => exact pure_fps ‹_›
  case read => subst hz; exact read_fps ‹_›
  case «ctxt-instrs» ih =>
    subst hz; intro a n w h
    have h' := fps_ctx (allVal_map _) (hasNV_of_step ‹Step _ _›) h
    exact ih _ _ _ rfl a n w h'
  case «ctxt-label» ih => rw [FpS, fp_label]; exact ih _ _ _ (by rw [hz])
  case «ctxt-handler» ih => rw [FpS, fp_handler]; exact ih _ _ _ (by rw [hz])
  case «ctxt-frame» ih => rw [FpS, fp_frame]; exact ih _ _ _ rfl
  all_goals fps

set_option maxHeartbeats 4000000 in
theorem read_now {z : state} {l l' : List instr} (h : Step_read (.«%;%» z l) l') (M : List meminst) : NoW (fpF («$fof» z) l) M := by
  cases h
  all_goals now_tac

set_option maxHeartbeats 4000000 in
theorem pure_now {F : frame} {l l' : List instr} (h : Step_pure l l') (M : List meminst) : NoW (fpF F l) M := by
  cases h
  all_goals now_tac

end
end Jeongbon.Logic
