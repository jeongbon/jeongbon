import Jeongbon.Rules.Float
import Jeongbon.Rules.Int
import Jeongbon.Decode.FBytes

/-!
# SIMD 레인 (무신뢰, design.md 8.13)

`v128` 값과 레인 목록 사이를 오간다. 모든 SIMD 연산은 "레인으로 풀고, 레인마다 계산하고, 다시 묶는다"이므로
"잘 형성된 레인 목록은 언제나 묶인다"(`inv_lanes_ok`) 하나가 있으면 연산마다 할 일은 레인 하나의 계산이 정의됨뿐이다.
-/
namespace Jeongbon.Rules
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Decode

/-- 레인 바이트 폭 -/
def lw : lanetype → Nat
  | .I8 => 1 | .I16 => 2 | .I32 => 4 | .I64 => 8 | .F32 => 4 | .F64 => 8

theorem lsize_lw (t : lanetype) : «$lsize» t = 8 * lw t := by cases t <;> rfl

theorem fbytes32 {z : fN 32} (h : fN.wf 32 z) : «$fbytes_» 32 z = leb 4 (fenc 32 z) ∧ fenc 32 z < 2 ^ 32 := by
  obtain ⟨h1, h2, h3⟩ := enc32 z h
  refine ⟨?_, h1⟩
  show littleEndian (fbitsOf 32 z) = _
  rw [h2]; exact le_bitsOf 4 _
theorem fbytes64 {z : fN 64} (h : fN.wf 64 z) : «$fbytes_» 64 z = leb 8 (fenc 64 z) ∧ fenc 64 z < 2 ^ 64 := by
  obtain ⟨h1, h2, h3⟩ := enc64 z h
  refine ⟨?_, h1⟩
  show littleEndian (fbitsOf 64 z) = _
  rw [h2]; exact le_bitsOf 8 _

/-- 레인의 바이트는 어떤 수의 `leb`이고, 그 수에서 레인을 되찾을 수 있다 -/
theorem lbytes_leb (t : lanetype) : ∃ g : Nat → lane_ t, ∀ c, lane_.wf t c →
    ∃ n, n < 256 ^ lw t ∧ lbytesOf t c = leb (lw t) n ∧ g n = c := by
  cases t
  case F32 =>
    refine ⟨fdec 32, fun c h => ⟨fenc 32 c, ?_, (fbytes32 h).1, (enc32 c h).2.2⟩⟩
    exact (fbytes32 h).2
  case F64 =>
    refine ⟨fdec 64, fun c h => ⟨fenc 64 c, ?_, (fbytes64 h).1, (enc64 c h).2.2⟩⟩
    exact (fbytes64 h).2
  case I32 => exact ⟨uN.«%», fun c h => ⟨uval c, uval_lt (N := 32) h, ibytes_leb 4 c, by cases c; rfl⟩⟩
  case I64 => exact ⟨uN.«%», fun c h => ⟨uval c, uval_lt (N := 64) h, ibytes_leb 8 c, by cases c; rfl⟩⟩
  case I8 => exact ⟨uN.«%», fun c h => ⟨uval c, uval_lt (N := 8) h, ibytes_leb 1 c, by cases c; rfl⟩⟩
  case I16 => exact ⟨uN.«%», fun c h => ⟨uval c, uval_lt (N := 16) h, ibytes_leb 2 c, by cases c; rfl⟩⟩

theorem lbytes_inj {t : lanetype} {c c' : lane_ t} (h : lane_.wf t c) (h' : lane_.wf t c')
    (e : lbytesOf t c = lbytesOf t c') : c = c' := by
  obtain ⟨g, hg⟩ := lbytes_leb t
  obtain ⟨n, h1, h2, h3⟩ := hg c h
  obtain ⟨n', h1', h2', h3'⟩ := hg c' h'
  have := congrArg ldv (h2.symm.trans (e.trans h2'))
  rw [ldv_leb, ldv_leb, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h1'] at this
  rw [← h3, ← h3', this]

theorem leb_small (k w : Nat) : ∀ b ∈ leb k w, bval b < 256 := by
  induction k generalizing w with
  | zero => intro b hb; simp [leb] at hb
  | succ k ih => intro b hb; simp only [leb, List.mem_cons] at hb; rcases hb with rfl | hb
                 · exact Nat.mod_lt _ (by decide)
                 · exact ih _ b hb

theorem lbytes_len {t : lanetype} {c : lane_ t} (h : lane_.wf t c) : (lbytesOf t c).length = lw t := by
  obtain ⟨g, hg⟩ := lbytes_leb t
  obtain ⟨n, h1, h2, h3⟩ := hg c h; rw [h2, leb_length]
theorem lbytes_small {t : lanetype} {c : lane_ t} (h : lane_.wf t c) : ∀ b ∈ lbytesOf t c, bval b < 256 := by
  obtain ⟨g, hg⟩ := lbytes_leb t
  obtain ⟨n, h1, h2, h3⟩ := hg c h; rw [h2]; exact leb_small _ _

theorem laneOfBytes_of {t : lanetype} {c : lane_ t} (h : lane_.wf t c) : laneOfBytes t (lbytesOf t c) = c := by
  have hh : ∃ c' : lane_ t, lane_.wf t c' ∧ lbytesOf t c' = lbytesOf t c := ⟨c, h, rfl⟩
  unfold laneOfBytes; rw [dite_eq_left hh]
  exact lbytes_inj (Classical.choose_spec hh).1 h (Classical.choose_spec hh).2

theorem laneDefault_wf (t : lanetype) : lane_.wf t (laneDefault t) := by
  cases t
  case F32 => exact fZero_wf fw32
  case F64 => exact fZero_wf fw64
  all_goals exact uNwf (Nat.mod_lt _ (Nat.two_pow_pos _))
theorem laneOfBytes_wf (t : lanetype) (bs : List byte) : lane_.wf t (laneOfBytes t bs) := by
  unfold laneOfBytes; split
  · rename_i h; exact (Classical.choose_spec h).1
  · exact laneDefault_wf t

theorem chunks {α β : Type} (f : α → List β) (g : List β → α) (w : Nat) (cs : List α)
    (h1 : ∀ c ∈ cs, (f c).length = w) (h2 : ∀ c ∈ cs, g (f c) = c) :
    (List.range cs.length).map (fun i => g (((cs.flatMap f).drop (i * w)).take w)) = cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have hl := h1 c (by simp)
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    · simp only [Nat.zero_mul, List.drop_zero, List.flatMap_cons]
      rw [← hl, List.take_left]; exact h2 c (by simp)
    · refine Eq.trans ?_ (ih (fun c hc => h1 c (by simp [hc])) (fun c hc => h2 c (by simp [hc])))
      apply List.map_congr_left; intro i _
      simp only [Function.comp, List.flatMap_cons]
      rw [show (i + 1) * w = (f c).length + i * w by rw [hl, Nat.succ_mul]; omega, ← List.drop_drop, List.drop_left]

theorem flat_len {α β : Type} (f : α → List β) (w : Nat) (cs : List α) (h1 : ∀ c ∈ cs, (f c).length = w) :
    (cs.flatMap f).length = cs.length * w := by
  induction cs with
  | nil => simp
  | cons c cs ih => simp only [List.flatMap_cons, List.length_append, List.length_cons,
      ih (fun c hc => h1 c (by simp [hc])), h1 c (by simp)]; rw [Nat.succ_mul]; omega

/-- 레인 모양이 맞음: 폭 × 개수 = 16바이트 -/
def ShOk (t : lanetype) (M : Nat) : Prop := lw t * M = 16
theorem shOk_of {t : lanetype} {M : dim} (h : shape.wf (.«%X%» t M)) : ShOk t (dimv M) := by
  cases h with | «%X%» h1 h2 => ?_
  rw [decide_eq_true_eq, lsize_lw] at h2
  have : 8 * lw t * dimv M = 128 := h2
  unfold ShOk; rw [Nat.mul_assoc] at this; omega
theorem sh_ok {t : lanetype} {M : dim} (h : ShOk t (dimv M)) : shape.«%X%».ok? t M = some (.«%X%» t M) := by
  unfold shape.«%X%».ok?; rw [ite_eq_left]
  rw [decide_eq_true_eq, lsize_lw]
  show 8 * lw t * dimv M = 128
  unfold ShOk at h; rw [Nat.mul_assoc, h]

/-- 레인 목록이 모양에 맞는다 -/
def LOk (t : lanetype) (M : Nat) (cs : List (lane_ t)) : Prop := cs.length = M ∧ ∀ c ∈ cs, lane_.wf t c

theorem lanes_def (t : lanetype) (M : dim) (v : vec_ .V128) : «$lanes_» (.«%X%» t M) v =
    (List.range (dimv M)).map (fun i => laneOfBytes t (((«$ibytes_» 128 v).drop (i * («$lsize» t / 8))).take («$lsize» t / 8))) := rfl

theorem lanes_ok {t : lanetype} {M : dim} {v : vec_ .V128} : LOk t (dimv M) («$lanes_» (.«%X%» t M) v) := by
  rw [lanes_def]
  refine ⟨by rw [List.length_map, List.length_range], ?_⟩
  intro c hc
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hc
  exact laneOfBytes_wf _ _

theorem inv_lanes_ok {t : lanetype} {M : dim} {cs : List (lane_ t)} (hM : ShOk t (dimv M)) (h : LOk t (dimv M) cs) :
    ∃ v, «$inv_lanes_» (.«%X%» t M) cs = some v ∧ vec_.wf .V128 v ∧ «$lanes_» (.«%X%» t M) v = cs := by
  have hex : ∃ v : vec_ .V128, vec_.wf .V128 v ∧ «$lanes_» (.«%X%» t M) v = cs := by
    have hl := flat_len (lbytesOf t) (lw t) cs (fun c hc => lbytes_len (h.2 c hc))
    have hl16 : (cs.flatMap (lbytesOf t)).length = 16 := by
      rw [hl, h.1, Nat.mul_comm]; exact hM
    have hb : ∀ b ∈ cs.flatMap (lbytesOf t), bval b < 256 := by
      intro b hb; obtain ⟨c, hc, hb⟩ := List.mem_flatMap.mp hb; exact lbytes_small (h.2 c hc) b hb
    refine ⟨uN.«%» (ldv (cs.flatMap (lbytesOf t))), ?_, ?_⟩
    · have := ldv_lt _ hb; rw [hl16] at this; exact uNwf (N := 128) (by simpa using this)
    · have e : «$ibytes_» 128 (uN.«%» (ldv (cs.flatMap (lbytesOf t)))) = cs.flatMap (lbytesOf t) := by
        refine (ibytes_leb 16 _).trans ?_
        have := leb_ldv _ hb; rwa [hl16] at this
      have key : ∀ bs, bs = cs.flatMap (lbytesOf t) → (List.range (dimv M)).map (fun i => laneOfBytes t
          ((bs.drop (i * («$lsize» t / 8))).take («$lsize» t / 8))) = cs := by
        rintro _ rfl
        rw [lsize_lw, ← h.1, Nat.mul_div_cancel_left _ (by decide : 0 < 8)]
        exact chunks (lbytesOf t) (laneOfBytes t) (lw t) cs (fun c hc => lbytes_len (h.2 c hc))
          (fun c hc => laneOfBytes_of (h.2 c hc))
      exact key _ e
  refine ⟨Classical.choose hex, ?_, Classical.choose_spec hex⟩
  unfold «$inv_lanes_»; exact dite_eq_left hex
end Jeongbon.Rules
