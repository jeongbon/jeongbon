import Jeongbon.Rules.GcObj
import Jeongbon.Rules.OneStore

/-!
# 자료 조각의 바이트를 배열의 칸으로 읽기 (무신뢰)

`array.new_data`, `array.init_data`는 명세에서 "바이트로 적으면 그 조각이 되는 리터럴 `c`"로 적혀 있다.
여기서는 그런 `c`가 있고(`lit_ex`), 하나뿐이며 그 값이 `lval zt bs`임을(`lit_inv`) 보인다.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Jeongbon.Rules
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab Jeongbon.Num Jeongbon.Decode
open Jeongbon.Elab

/-- 자료에서 읽을 수 있는 칸의 형 -/
def numz : storagetype → Bool
  | .I32 | .I64 | .F32 | .F64 | .V128 | .I8 | .I16 => true
  | _ => false
/-- 칸 하나의 바이트 수 -/
def zbn : storagetype → Nat
  | .I32 | .F32 => 4
  | .I64 | .F64 => 8
  | .V128 => 16
  | .I8 => 1
  | .I16 => 2
  | _ => 0

theorem zsize_lw {zt : storagetype} (h : numz zt = true) : «$zsize» zt = some (8 * zbn zt) := by cases zt <;> first | rfl | cases h
theorem lw_pos {zt : storagetype} (h : numz zt = true) : 0 < zbn zt := by cases zt <;> first | (simp [zbn]; done) | cases h
theorem numz_iff {zt : storagetype} : numz zt = true ↔ «$cunpack» zt ≠ none := by cases zt <;> simp [numz, «$cunpack»]

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]

/-- 바이트 조각이 스택에 놓이는 값 -/
noncomputable def lval : storagetype → List byte → val
  | .I32, bs => .CONST .I32 (uN.«%» (ldv bs))
  | .I64, bs => .CONST .I64 (uN.«%» (ldv bs))
  | .F32, bs => .CONST .F32 («$reinterpret__» .I32 .F32 (uN.«%» (ldv bs)))
  | .F64, bs => .CONST .F64 («$reinterpret__» .I64 .F64 (uN.«%» (ldv bs)))
  | .V128, bs => .VCONST .V128 (uN.«%» (ldv bs))
  | .I8, bs => .CONST .I32 (uN.«%» (ldv bs))
  | .I16, bs => .CONST .I32 (uN.«%» (ldv bs))
  | _, _ => .«REF.NULL_ADDR»

/-- 명세가 리터럴을 스택에 놓는 식 -/
abbrev litI (zt : storagetype) (c : lit_ zt) : Option instr :=
  («$cunpack» zt) >>= fun _ => ((«$cunpacknum_» zt c) >>= fun v2 => some v2) >>= fun v3 => some («$const» ((«$cunpack» zt).getD .I32) v3)

theorem lval_wf {zt : storagetype} {bs : List byte} (hl : bs.length = zbn zt) (hb : ∀ b ∈ bs, bval b < 256) : val.wf (lval zt bs) := by
  have h := ldv_lt bs hb
  rw [hl] at h
  cases zt with
  | I32 => exact .CONST (u32wf _ h)
  | I64 => exact .CONST (u64wf _ h)
  | F32 => exact .CONST (load_f32.wf _ h)
  | F64 => exact .CONST (load_f64.wf _ h)
  | V128 => exact .VCONST (uNwf (N := 128) h)
  | I8 => exact .CONST (u32wf _ (Nat.lt_of_lt_of_le h (by decide)))
  | I16 => exact .CONST (u32wf _ (Nat.lt_of_lt_of_le h (by decide)))
  | REF a b => exact .«REF.NULL_ADDR»
  | BOT => exact .«REF.NULL_ADDR»

theorem ldv_leb_of {k v : Nat} (h : v < 256 ^ k) : ldv (leb k v) = v := by rw [ldv_leb, Nat.mod_eq_of_lt h]

theorem nb_f32 {bs : List byte} (hl : bs.length = 4) (hb : ∀ b ∈ bs, bval b < 256) :
    «$nbytes_» .F32 («$reinterpret__» .I32 .F32 (uN.«%» (ldv bs))) = bs := by
  have e : «$reinterpret__» .I32 .F32 (uN.«%» (ldv bs)) = ndec .F32 (ldv bs) := by
    have hlt : ldv bs < 256 ^ (4 : Nat) := by rw [← hl]; exact ldv_lt bs hb
    have h1 : nenc .I32 (uN.«%» (ldv bs) : num_ .I32) = ldv bs := nenc_i32 _ (by simpa using hlt)
    rw [reint_eq]
    show creint .I32 .F32 _ = _
    unfold creint
    rw [ite_eq_left (show nsz .I32 = nsz .F32 by decide), h1]
  rw [e]
  show littleEndian (fbitsOf 32 _) = _
  rw [show fbitsOf 32 (ndec .F32 (ldv bs)) = bitsOf 32 (ldv bs) from Jeongbon.Num.fbits_fdec .f32 (ldv bs)]
  have e2 := le_bitsOf (k := 4) (w := ldv bs)
  rw [show (8 * 4 : Nat) = 32 from rfl] at e2
  rw [e2, ← hl]
  exact leb_ldv bs hb

theorem nb_f64 {bs : List byte} (hl : bs.length = 8) (hb : ∀ b ∈ bs, bval b < 256) :
    «$nbytes_» .F64 («$reinterpret__» .I64 .F64 (uN.«%» (ldv bs))) = bs := by
  have e : «$reinterpret__» .I64 .F64 (uN.«%» (ldv bs)) = ndec .F64 (ldv bs) := by
    have hlt : ldv bs < 256 ^ (8 : Nat) := by rw [← hl]; exact ldv_lt bs hb
    have h1 : nenc .I64 (uN.«%» (ldv bs) : num_ .I64) = ldv bs := nenc_i64 _ (by simpa using hlt)
    rw [reint_eq]
    show creint .I64 .F64 _ = _
    unfold creint
    rw [ite_eq_left (show nsz .I64 = nsz .F64 by decide), h1]
  rw [e]
  show littleEndian (fbitsOf 64 _) = _
  rw [show fbitsOf 64 (ndec .F64 (ldv bs)) = bitsOf 64 (ldv bs) from Jeongbon.Num.fbits_fdec .f64 (ldv bs)]
  have e2 := le_bitsOf (k := 8) (w := ldv bs)
  rw [show (8 * 8 : Nat) = 64 from rfl] at e2
  rw [e2, ← hl]
  exact leb_ldv bs hb

theorem lit_ex {zt : storagetype} (hn : numz zt = true) {bs : List byte} (hl : bs.length = zbn zt) (hb : ∀ b ∈ bs, bval b < 256) :
    ∃ c : lit_ zt, lit_.wf zt c ∧ «$zbytes_» zt c = bs := by
  have h := ldv_lt bs hb
  rw [hl] at h
  cases zt with
  | I32 => exact ⟨uN.«%» (ldv bs), iN_wf (k := 4) h, ibytes_ldv (k := 4) hl hb⟩
  | I64 => exact ⟨uN.«%» (ldv bs), iN_wf (k := 8) h, ibytes_ldv (k := 8) hl hb⟩
  | F32 =>
    refine ⟨«$reinterpret__» .I32 .F32 (uN.«%» (ldv bs)), load_f32.wf _ h, ?_⟩
    exact nb_f32 hl hb
  | F64 =>
    refine ⟨«$reinterpret__» .I64 .F64 (uN.«%» (ldv bs)), load_f64.wf _ h, ?_⟩
    exact nb_f64 hl hb
  | V128 => exact ⟨uN.«%» (ldv bs), iN_wf (k := 16) h, ibytes_ldv (k := 16) hl hb⟩
  | I8 => exact ⟨uN.«%» (ldv bs), iN_wf (k := 1) h, ibytes_ldv (k := 1) hl hb⟩
  | I16 => exact ⟨uN.«%» (ldv bs), iN_wf (k := 2) h, ibytes_ldv (k := 2) hl hb⟩
  | REF a b => cases hn
  | BOT => cases hn

theorem ib_len (k : Nat) (c : iN (8 * k)) : («$ibytes_» (8 * k) c).length = k := by rw [ibytes_leb, leb_length]
theorem ib_lt {k : Nat} (c : iN (8 * k)) : ldv («$ibytes_» (8 * k) c) < 256 ^ k := by
  cases c with | «%» j => rw [ibytes_leb, ldv_leb]; exact Nat.mod_lt _ (Nat.pow_pos (by decide))

theorem lit_inv {zt : storagetype} (hn : numz zt = true) {c : lit_ zt} (hc : lit_.wf zt c) :
    litI zt c = some (lval zt («$zbytes_» zt c)).to_instr ∧ («$zbytes_» zt c).length = zbn zt := by
  cases zt with
  | I32 =>
    refine ⟨?_, ib_len 4 c⟩
    have e : c = uN.«%» (ldv («$ibytes_» (8 * 4) c)) := ibytes_inj (k := 4) hc rfl
    exact congrArg (fun x => some (instr.CONST .I32 x)) e
  | I64 =>
    refine ⟨?_, ib_len 8 c⟩
    have e : c = uN.«%» (ldv («$ibytes_» (8 * 8) c)) := ibytes_inj (k := 8) hc rfl
    exact congrArg (fun x => some (instr.CONST .I64 x)) e
  | F32 =>
    have e : «$zbytes_» .F32 c = leb 4 (fenc 32 c) := fbytes_leb32 c hc
    refine ⟨?_, by rw [e, leb_length]; rfl⟩
    rw [e]
    show some (instr.CONST .F32 c) = some (instr.CONST .F32 («$reinterpret__» .I32 .F32 (uN.«%» (ldv (leb 4 (fenc 32 c))))))
    rw [ldv_leb_of (enc32 c hc).1, reint32_roundtrip hc]
  | F64 =>
    have e : «$zbytes_» .F64 c = leb 8 (fenc 64 c) := fbytes_leb64 c hc
    refine ⟨?_, by rw [e, leb_length]; rfl⟩
    rw [e]
    show some (instr.CONST .F64 c) = some (instr.CONST .F64 («$reinterpret__» .I64 .F64 (uN.«%» (ldv (leb 8 (fenc 64 c))))))
    rw [ldv_leb_of (enc64 c hc).1, reint64_roundtrip hc]
  | V128 =>
    refine ⟨?_, ib_len 16 c⟩
    have e : c = uN.«%» (ldv («$ibytes_» (8 * 16) c)) := ibytes_inj (k := 16) hc rfl
    exact congrArg (fun x => some (instr.VCONST .V128 x)) e
  | I8 =>
    refine ⟨?_, ib_len 1 c⟩
    have hj := ibytes_inj (k := 1) hc rfl
    have hlt : ldv («$ibytes_» (8 * 1) c) < 2 ^ 8 := ib_lt (k := 1) c
    show some (instr.CONST .I32 («$extend__» 8 32 .U c)) = some (instr.CONST .I32 (uN.«%» (ldv («$ibytes_» (8 * 1) c))))
    generalize ldv («$ibytes_» (8 * 1) c) = v at hj hlt
    subst hj
    have e : «$extend__» 8 32 .U (uN.«%» v) = uN.«%» (extv 8 32 .U v) := extend_eq .U hlt (by decide) (by decide)
    exact congrArg (fun x => some (instr.CONST .I32 x)) e
  | I16 =>
    refine ⟨?_, ib_len 2 c⟩
    have hj := ibytes_inj (k := 2) hc rfl
    have hlt : ldv («$ibytes_» (8 * 2) c) < 2 ^ 16 := ib_lt (k := 2) c
    show some (instr.CONST .I32 («$extend__» 16 32 .U c)) = some (instr.CONST .I32 (uN.«%» (ldv («$ibytes_» (8 * 2) c))))
    generalize ldv («$ibytes_» (8 * 2) c) = v at hj hlt
    subst hj
    have e : «$extend__» 16 32 .U (uN.«%» v) = uN.«%» (extv 16 32 .U v) := extend_eq .U hlt (by decide) (by decide)
    exact congrArg (fun x => some (instr.CONST .I32 x)) e
  | REF a b => cases hn
  | BOT => cases hn

/-! ## 조각 여러 개 -/

/-- 앞에서부터 `w`바이트씩 `n`개 -/
def bsplit (w : Nat) : Nat → List byte → List (List byte)
  | 0, _ => []
  | n + 1, bs => bs.take w :: bsplit w n (bs.drop w)

theorem bsplit_flatten {w : Nat} : ∀ {ls : List (List byte)}, (∀ l ∈ ls, l.length = w) → bsplit w ls.length ls.flatten = ls
  | [], _ => rfl
  | l :: ls, h => by
    have h1 : l.length = w := h l (by simp)
    simp only [List.length_cons, bsplit, List.flatten_cons]
    subst h1
    rw [List.take_left, List.drop_left, bsplit_flatten (fun l' hl' => h l' (by simp [hl']))]
theorem bsplit_props {w : Nat} : ∀ {n : Nat} {bs : List byte}, bs.length = n * w →
    (bsplit w n bs).length = n ∧ (bsplit w n bs).flatten = bs ∧ ∀ l ∈ bsplit w n bs, l.length = w ∧ ∀ b ∈ l, b ∈ bs
  | 0, bs, h => by simp at h; subst h; simp [bsplit]
  | n + 1, bs, h => by
    rw [Nat.add_mul, Nat.one_mul] at h
    obtain ⟨h1, h2, h3⟩ := bsplit_props (w := w) (n := n) (bs := bs.drop w) (by simp; omega)
    refine ⟨by simp [bsplit, h1], by simp [bsplit, h2], ?_⟩
    intro l hl; simp only [bsplit, List.mem_cons] at hl
    rcases hl with rfl | hl
    · exact ⟨by simp; omega, fun b hb => List.mem_of_mem_take hb⟩
    · obtain ⟨a, b⟩ := h3 l hl; exact ⟨a, fun x hx => List.mem_of_mem_drop (b x hx)⟩

theorem mapM_id {α : Type} {p : α → Bool} : ∀ {l : List α}, (∀ a ∈ l, p a = true) →
    l.mapM (fun a => (if p a = true then some () else none) >>= fun _ => some a) = some l
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.mapM_cons, h a (by simp), ite_true, bind, Option.bind]
    have := mapM_id (p := p) (l := l) (fun b hb => h b (by simp [hb]))
    simp only [bind, Option.bind] at this
    rw [this]; rfl

theorem concatn_ok {w : Nat} : ∀ {ls : List (List byte)}, (∀ l ∈ ls, l.length = w) → «$concatn_» byte ls w = some ls.flatten
  | [], _ => by rw [«$concatn_»]; rfl
  | l :: ls, h => by
    have h1 : l.length = w := h l (by simp)
    have h2 : ∀ l' ∈ ls, l'.length = w := fun l' hl' => h l' (by simp [hl'])
    rw [«$concatn_»]
    have e := mapM_id (p := fun l : List byte => decide (l.length = w)) (l := ls) (by simpa using h2)
    simp only [decide_eq_true_eq, bind, Option.bind] at e
    simp only [h1, if_true, if_pos h2, bind, Option.bind]
    rw [e]
    simp only [concatn_ok h2]
    rfl

end
end Jeongbon.Rules
