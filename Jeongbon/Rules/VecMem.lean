import Jeongbon.Rules.OneStore
import Jeongbon.Rules.VecRun2

/-!
# SIMD 메모리 명령 (무신뢰, design.md 8.8)

- 읽기: 결과 벡터 `c`가 명세의 식을 만족한다는 사실(`P c`)로 이어진다. 읽은 값은 `ldn`(낮은 바이트부터)으로 적는다.
- 쓰기: `memSet z x (n + uval ao.OFFSET) (leb k …)`로 적어 뒤의 읽기 규칙이 통하게 한다.
-/
namespace Jeongbon.Rules
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-- 정수 레인 하나를 수로 적는다 -/
def jl : (J : Jnn) → Nat → lane_ J.to_lanetype
  | .I32, v => (uN.«%» v : uN 32)
  | .I64, v => (uN.«%» v : uN 64)
  | .I8, v => (uN.«%» v : uN 8)
  | .I16, v => (uN.«%» v : uN 16)
/-- 정수 레인의 바이트 수 -/
def jw (J : Jnn) : Nat := lw J.to_lanetype

theorem jlt {v N : Nat} (p : Nat) (h : v < 256 ^ p) (e : 256 ^ p = 2 ^ N := by decide) : v < 2 ^ N := e ▸ h

theorem jl_wf {J : Jnn} {v : Nat} (h : v < 256 ^ jw J) : lane_.wf J.to_lanetype (jl J v) := by
  cases J
  · exact uNwf (N := 32) (jlt 4 h)
  · exact uNwf (N := 64) (jlt 8 h)
  · exact uNwf (N := 8) (jlt 1 h)
  · exact uNwf (N := 16) (jlt 2 h)
theorem jw_sh (J : Jnn) : ShOk J.to_lanetype (dimv (.«%» (16 / jw J))) := by cases J <;> rfl
theorem jw_pos (J : Jnn) : 0 < jw J := by cases J <;> decide

theorem uokb {N i : Nat} (h : i < 2 ^ N) : ((@uN.«%».ok? N i) >>= fun _ => some (@uN.«%» N i)) = some (uN.«%» i) := by
  rw [uok' h]; rfl
theorem dt {P : Prop} {d : Decidable P} (h : P) : @decide P d = true := decide_eq_true h
theorem ok_lt {α : Type} {a : Option α} {a0 : α} {q : Bool} (ha : a = some a0) (hq : q = true) : (a >>= fun _ => some q) = some true := by
  subst ha hq; rfl
theorem dq {P : Prop} {d : Decidable P} (h : @decide P d = true) : P := of_decide_eq_true h
theorem jN_pos (J : Jnn) : 0 < 8 * jw J := by cases J <;> decide
theorem jN_mul (J : Jnn) : 128 = 8 * jw J * (16 / jw J) := by cases J <;> decide

theorem leb_inj {p a b : Nat} (ha : a < 256 ^ p) (hb : b < 256 ^ p) (h : leb p a = leb p b) : a = b := by
  have := congrArg ldv h
  rwa [ldv_leb, ldv_leb, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
theorem iN_ext {p v : Nat} {c : iN (8 * p)} (hc : iN.wf (8 * p) c) (hv : v < 256 ^ p)
    (h : leb p v = «$ibytes_» (8 * p) c) : c = uN.«%» v := by
  rw [ibytes_leb] at h
  have h1 : uval c < 256 ^ p := by have := uval_lt hc; rwa [Nat.pow_mul] at this
  have := leb_inj hv h1 h
  cases c; exact congrArg _ this.symm

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]

/-- 범위 안의 읽기: 메모리가 있고, 그 조각은 `ldn`의 바이트이다 -/
theorem rd {z : state} {x : idx} {ea p : Nat} (hz : state.wf z) (hp : 0 < p) (hb : ea + p ≤ (mbytes z x).length) :
    ∃ mi, «$mem» z x = some mi ∧ mi.BYTES = mbytes z x ∧ listSlice mi.BYTES ea p = some (leb p (ldn p z x ea)) := by
  obtain ⟨mi, hm, hB⟩ := mem_of_mbytes (z := z) (x := x) (by omega)
  refine ⟨mi, hm, hB, ?_⟩
  have hbl := mem_bytes_lt hz hm
  rw [hB] at hbl ⊢
  rw [slice_some hb]
  unfold ldn
  have hl : (((mbytes z x).drop ea).take p).length = p := by rw [List.length_take, List.length_drop]; omega
  have := leb_ldv (((mbytes z x).drop ea).take p) (fun b h => hbl b (List.mem_of_mem_drop (List.mem_of_mem_take h)))
  rw [hl] at this; rw [this]

/-- 읽은 값은 하나로 정해진다 -/
theorem rd_uniq {z : state} {x : idx} {n o p : Nat} {j : iN (8 * p)} {d : ∀ v : List byte, Decidable («$ibytes_» (8 * p) j = v)}
    (hz : state.wf z) (hp : 0 < p) (hb : n + o + p ≤ (mbytes z x).length) (hj : iN.wf (8 * p) j)
    (h : (((((«$mem» z x) >>= fun v2 => some v2.BYTES) >>= fun v3 =>
      (ratDiv (((8 * p : Nat) : Rat)) (((8 : Nat) : Nat) : Rat) >>= fun v1 => ratToNat v1) >>= fun v4 =>
        listSlice v3 (n + o) v4) >>= fun v5 => some v5) >>= fun v6 => some (@decide («$ibytes_» (8 * p) j = v6) (d v6))) = some true) :
    j = uN.«%» (ldn p z x (n + o)) := by
  obtain ⟨mi, hm, hs⟩ := slice_inv h
  obtain ⟨mi', hm', -, hs'⟩ := rd hz hp hb
  rw [hm] at hm'; cases hm'; rw [hs] at hs'
  exact iN_ext hj (ldn_lt _ _ _ _ hz) (Option.some.inj hs').symm

theorem no_oob {z : state} {x : idx} {n o p : Nat} (hp : 0 < p) (hb : n + o + p ≤ (mbytes z x).length)
    (h : ((ratDiv (((8 * p : Nat) : Rat)) (((8 : Nat) : Nat) : Rat) >>= fun v5 => some (((n + o : Nat) : Rat) + v5)) >>=
      fun v6 => (((((«$mem» z x) >>= fun v1 => some v1.BYTES) >>= fun v2 => some (List.length v2)) >>= fun v3 =>
        some ((v3 : Nat) : Rat)) >>= fun v4 => some v4) >>= fun v7 => some (decide (v6 > v7))) = some true) : False := by
  obtain ⟨mi, hm, hlt⟩ := oob_inv h
  obtain ⟨mi', hm', hB⟩ := mem_of_mbytes (z := z) (x := x) (by omega)
  rw [hm] at hm'; cases hm'; rw [hB] at hlt; omega

end

theorem rat128 {k m : Nat} (hk : 0 < k) (h : 128 = k * m) : ratDiv ((128 : Nat) : Rat) ((k : Nat) : Rat) = some ((m : Nat) : Rat) := by
  have hk' : ((k : Nat) : Rat) ≠ 0 := by intro e; have : k = 0 := by exact_mod_cast e
                                         omega
  unfold ratDiv; rw [ite_eq_left hk', h, Rat.natCast_mul, Rat.mul_comm]
  exact congrArg some (Rat.mul_div_cancel hk')
theorem dim_intro {k m : Nat} (hk : 0 < k) (h : 128 = k * m) :
    ((ratDiv ((128 : Nat) : Rat) ((k : Nat) : Rat) >>= fun v7 => some v7) >>= fun v8 => some (decide (((m : Nat) : Rat) = v8))) = some true := by
  rw [rat128 hk h]; simp [bind, Option.bind]
theorem dim_uniq {k m : Nat} {M : dim} (hk : 0 < k) (h : 128 = k * m)
    (hh : ((ratDiv ((128 : Nat) : Rat) ((k : Nat) : Rat) >>= fun v7 => some v7) >>= fun v8 => some (decide (((dimv M : Nat) : Rat) = v8))) = some true) :
    M = .«%» m := by
  rw [rat128 hk h] at hh
  simp only [bind, Option.bind, Option.some.injEq, decide_eq_true_eq] at hh
  have : dimv M = m := by exact_mod_cast hh
  cases M; exact congrArg _ this

/-- 벡터 읽기의 결과: `P`를 만족하는 벡터 하나 -/
def VOut (P : vec_ .V128 → Prop) (r : List instr) : Prop := ∃ c, vec_.wf .V128 c ∧ P c ∧ r = [.VCONST .V128 c]

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]
  {R : Foot} {Φ : state → List instr → Prop} {z : state} {V rest : List instr} {x : idx} {ao : memarg} {n : Nat}

theorem wp_vld {i : instr} {k p : Nat} {ops : List instr} (P : vec_ .V128 → Prop)
    (hops : V.drop (V.length - k) = ops) (hkl : ops.length = k)
    (hz : state.wf z) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest)
    (hi : isValI i = false) (hT : i ≠ .TRAP) (hR : i ≠ .THROW_REF) (hwi : instr.wf i)
    (hstep : ∃ c, vec_.wf .V128 c ∧ P c ∧ Step (.«%;%» z (ops ++ [i])) (.«%;%» z [.VCONST .V128 c]))
    (hinv : ∀ V2 z' l'', BaseOf i (.«%;%» z (V2 ++ [i])) (.«%;%» z' l'') → V2.length = k ∧ (V2 = ops → z' = z ∧ VOut P l''))
    (hk : ∀ c, vec_.wf .V128 c → P c → WPK R Φ z (V.take (V.length - k) ++ [.VCONST .V128 c] ++ rest))
    (hp : plainB i = true) (hf : ∀ x ∈ fpI («$fof» z) V i, R.acc x) :
    WPK R Φ z (V ++ [i] ++ rest) := by
  refine wp_out_e (VOut P) hops hkl hz hVa hV hrest hi hT hR hwi ?_ ?_ hinv ?_ hp hf
  · rintro r ⟨c, hc, -, rfl⟩; exact vconstwf hc
  · obtain ⟨c, h1, h2, h3⟩ := hstep; exact ⟨_, ⟨c, h1, h2, rfl⟩, h3⟩
  · rintro r ⟨c, h1, h2, rfl⟩; exact hk c h1 h2

theorem wf2 {a b : instr} (ha : instr.wf a) (hb : instr.wf b) : ∀ v ∈ [a, b], instr.wf v := by
  intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl <;> assumption
set_option hygiene false in
/-- 한 걸음의 모든 꼴: 피연산자 목록 `W`에 맞춰 연다 -/
macro "vm_inv " B:term:max W:term:max : tactic => `(tactic| (
  intro V2 z' l'' hb
  change $B _ _ at hb
  generalize hc : config.«%;%» z (V2 ++ [_]) = c at hb
  generalize hc' : config.«%;%» z' l'' = c' at hb
  cases hb
  all_goals (injection hc with e1 e2; subst e1
             obtain ⟨rfl, hl⟩ := snoc_inv (show V2 ++ [_] = $W ++ [_] from e2)
             cases hl)
  all_goals refine ⟨rfl, fun he => ?_⟩
  all_goals first | (exfalso; cases he; done) | cases he))

theorem wp_vload_num (hops : V.drop (V.length - 1) = [.CONST .I32 (uN.«%» n)])
    (hwo : instr.wf (.VLOAD .V128 none x ao))
    (hz : state.wf z) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest) (hn : n < 2 ^ 32)
    (hb : n + uval ao.OFFSET + 16 ≤ (mbytes z x).length)
    (hA : R.acc Fp.wild)
    (hk : ∀ c, vec_.wf .V128 c → c = uN.«%» (ldn 16 z x (n + uval ao.OFFSET)) →
      WPK R Φ z (V.take (V.length - 1) ++ [.VCONST .V128 c] ++ rest)) :
    WPK R Φ z (V ++ [.VLOAD .V128 none x ao] ++ rest) := by
  have hx : idx.wf x := by cases hwo; assumption
  have hao : memarg.wf ao := by cases hwo; assumption
  obtain ⟨mi, hm, hB, hs⟩ := rd (p := 16) hz (by decide) hb
  have hlt := ldn_lt 16 z x (n + uval ao.OFFSET) hz
  have hcw : vec_.wf .V128 (uN.«%» (ldn 16 z x (n + uval ao.OFFSET)) : vec_ .V128) := iN_wf (k := 16) hlt
  refine wp_vld (p := 16) (fun c => c = uN.«%» (ldn 16 z x (n + uval ao.OFFSET))) hops rfl hz hVa hV hrest rfl (by simp) (by simp) hwo
    ⟨_, hcw, rfl, ?_⟩ ?_ hk rfl (by intro y hy; simp only [fpI, fpP, List.mem_singleton] at hy; subst hy; exact hA)
  · exact «Base.VLOAD.sound» (.«r_vload-num-val_I32» hz (u32wf _ hn) hx hao hcw
      (slice_intro (k := 16) (o := uval ao.OFFSET) hm (hs.trans (congrArg some (ibytes_leb 16 _).symm))) hz (wf2 (.CONST (u32wf _ hn)) hwo) (vconstwf hcw))
  · vm_inv «Base.VLOAD» [_]
    · exact (no_oob (p := 16) (o := uval ao.OFFSET) (by decide) hb ‹_›).elim
    · injection hc' with e3 e4; subst e3 e4
      exact ⟨rfl, _, ‹_›, rd_uniq (p := 16) (o := uval ao.OFFSET) hz (by decide) hb ‹_› ‹_›, rfl⟩

theorem wp_vload_zero (p : Nat) (hops : V.drop (V.length - 1) = [.CONST .I32 (uN.«%» n)])
    (hwo : instr.wf (.VLOAD .V128 (some (.ZERO (.«%» (8 * p)))) x ao)) (hp : p = 4 ∨ p = 8)
    (hz : state.wf z) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest) (hn : n < 2 ^ 32)
    (hb : n + uval ao.OFFSET + p ≤ (mbytes z x).length)
    (hA : R.acc Fp.wild)
    (hk : ∀ c, vec_.wf .V128 c → c = «$extend__» (8 * p) 128 .U (uN.«%» (ldn p z x (n + uval ao.OFFSET))) →
      WPK R Φ z (V.take (V.length - 1) ++ [.VCONST .V128 c] ++ rest)) :
    WPK R Φ z (V ++ [.VLOAD .V128 (some (.ZERO (.«%» (8 * p)))) x ao] ++ rest) := by
  have hx : idx.wf x := by cases hwo; assumption
  have hao : memarg.wf ao := by cases hwo; assumption
  have hp0 : 0 < p := by omega
  obtain ⟨mi, hm, hB, hs⟩ := rd (p := p) hz hp0 hb
  have hlt := ldn_lt p z x (n + uval ao.OFFSET) hz
  have hcw : vec_.wf .V128 («$extend__» (8 * p) 128 .U (uN.«%» (ldn p z x (n + uval ao.OFFSET))) : vec_ .V128) := extend_wf (N := 128)
  refine wp_vld (p := p) (fun c => c = «$extend__» (8 * p) 128 .U (uN.«%» (ldn p z x (n + uval ao.OFFSET)))) hops rfl hz hVa hV hrest rfl (by simp) (by simp) hwo
    ⟨_, hcw, rfl, ?_⟩ ?_ hk rfl (by intro y hy; simp only [fpI, fpP, List.mem_singleton] at hy; subst hy; exact hA)
  · exact «Base.VLOAD.sound» (.«r_vload-zero-val_I32» (by rcases hp with rfl | rfl <;> rfl) hz (u32wf _ hn) hx hao hcw (iN_wf hlt)
      (slice_intro (k := p) (o := uval ao.OFFSET) hm (hs.trans (congrArg some (ibytes_leb p _).symm)))
      (by simp; rfl) hz (wf2 (.CONST (u32wf _ hn)) hwo) (vconstwf hcw))
  · vm_inv «Base.VLOAD» [_]
    · exact (no_oob (p := p) (o := uval ao.OFFSET) hp0 hb ‹_›).elim
    · injection hc' with e3 e4; subst e3 e4
      have hj := rd_uniq (p := p) (o := uval ao.OFFSET) hz hp0 hb ‹_› ‹_›
      subst hj
      refine ⟨rfl, _, ‹_›, ?_, rfl⟩
      show _ = _
      exact dq ‹_›

theorem spl_intro {α β γ : Type} {a : Option α} {b : Option β} {y : Option γ} {a0 : α} {b0 : β} {c : γ} {d : ∀ v, Decidable (c = v)}
    (ha : a = some a0) (hb : b = some b0) (hy : y = some c) :
    (((a >>= fun _ => b >>= fun _ => y) >>= fun v => some v) >>= fun v => some (@decide (c = v) (d v))) = some true := by
  subst ha hb hy; simp [bind, Option.bind]
theorem spl_inv {α β γ : Type} {a : Option α} {b : Option β} {y : Option γ} {c : γ} {d : ∀ v, Decidable (c = v)}
    (h : (((a >>= fun _ => b >>= fun _ => y) >>= fun v => some v) >>= fun v => some (@decide (c = v) (d v))) = some true) :
    y = some c := by
  cases a <;> cases b <;> cases y <;> simp_all [bind, Option.bind]

/-- 넓힌 레인들이 담긴 벡터 -/
def splatV (J : Jnn) (v : Nat) (c : vec_ .V128) : Prop :=
  «$inv_lanes_» (.«%X%» J.to_lanetype (.«%» (16 / jw J))) (List.replicate (16 / jw J) (jl J v)) = some c

theorem splat_ex (J : Jnn) {v : Nat} (h : v < 256 ^ jw J) : ∃ c, splatV J v c ∧ vec_.wf .V128 c := by
  obtain ⟨c, h1, h2, -⟩ := inv_lanes_ok (t := J.to_lanetype) (M := .«%» (16 / jw J)) (cs := List.replicate (16 / jw J) (jl J v)) (jw_sh J)
    ⟨List.length_replicate, fun a ha => by rw [List.eq_of_mem_replicate ha]; exact jl_wf h⟩
  exact ⟨c, h1, h2⟩

theorem wp_vload_splat (J : Jnn) (hops : V.drop (V.length - 1) = [.CONST .I32 (uN.«%» n)])
    (hwo : instr.wf (.VLOAD .V128 (some (.SPLAT (.«%» (8 * jw J)))) x ao))
    (hz : state.wf z) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest) (hn : n < 2 ^ 32)
    (hb : n + uval ao.OFFSET + jw J ≤ (mbytes z x).length)
    (hA : R.acc Fp.wild)
    (hk : ∀ c, vec_.wf .V128 c → splatV J (ldn (jw J) z x (n + uval ao.OFFSET)) c →
      WPK R Φ z (V.take (V.length - 1) ++ [.VCONST .V128 c] ++ rest)) :
    WPK R Φ z (V ++ [.VLOAD .V128 (some (.SPLAT (.«%» (8 * jw J)))) x ao] ++ rest) := by
  have hx : idx.wf x := by cases hwo; assumption
  have hao : memarg.wf ao := by cases hwo; assumption
  obtain ⟨mi, hm, hB, hs⟩ := rd (p := jw J) hz (jw_pos J) hb
  have hlt := ldn_lt (jw J) z x (n + uval ao.OFFSET) hz
  obtain ⟨c, hc, hcw⟩ := splat_ex J hlt
  refine wp_vld (p := jw J) (splatV J (ldn (jw J) z x (n + uval ao.OFFSET))) hops rfl hz hVa hV hrest rfl (by simp) (by simp) hwo
    ⟨c, hcw, hc, ?_⟩ ?_ hk rfl (by intro y hy; simp only [fpI, fpP, List.mem_singleton] at hy; subst hy; exact hA)
  · have hsl := fun d => slice_intro (k := jw J) (o := uval ao.OFFSET) hm (hs.trans (congrArg some (ibytes_leb (jw J) (uN.«%» _)).symm)) (d := d)
    cases J
    · exact «Base.VLOAD.sound» (.«r_vload-splat-val_I32_I32» (M' := .«%» 4) rfl hz (u32wf _ hn) hx hao hcw (iN_wf hlt) (.«%» rfl)
        (hsl _) rfl (dim_intro (k := 32) (m := 4) (by decide) (by decide)) (spl_intro (sh_ok (jw_sh .I32)) (uok' (N := 32) (jlt 4 hlt)) hc) hz (wf2 (.CONST (u32wf _ hn)) hwo) (vconstwf hcw))
    · exact «Base.VLOAD.sound» (.«r_vload-splat-val_I32_I64» (M' := .«%» 2) rfl hz (u32wf _ hn) hx hao hcw (iN_wf hlt) (.«%» rfl)
        (hsl _) rfl (dim_intro (k := 64) (m := 2) (by decide) (by decide)) (spl_intro (sh_ok (jw_sh .I64)) (uok' (N := 64) (jlt 8 hlt)) hc) hz (wf2 (.CONST (u32wf _ hn)) hwo) (vconstwf hcw))
    · exact «Base.VLOAD.sound» (.«r_vload-splat-val_I32_I8» (M' := .«%» 16) rfl hz (u32wf _ hn) hx hao hcw (iN_wf hlt) (.«%» rfl)
        (hsl _) rfl (dim_intro (k := 8) (m := 16) (by decide) (by decide)) (spl_intro (sh_ok (jw_sh .I8)) (uok' (N := 8) (jlt 1 hlt)) hc) hz (wf2 (.CONST (u32wf _ hn)) hwo) (vconstwf hcw))
    · exact «Base.VLOAD.sound» (.«r_vload-splat-val_I32_I16» (M' := .«%» 8) rfl hz (u32wf _ hn) hx hao hcw (iN_wf hlt) (.«%» rfl)
        (hsl _) rfl (dim_intro (k := 16) (m := 8) (by decide) (by decide)) (spl_intro (sh_ok (jw_sh .I16)) (uok' (N := 16) (jlt 2 hlt)) hc) hz (wf2 (.CONST (u32wf _ hn)) hwo) (vconstwf hcw))
  · vm_inv «Base.VLOAD» [_]
    · exact (no_oob (p := jw J) (o := uval ao.OFFSET) (jw_pos J) hb ‹_›).elim
    all_goals
      injection hc' with e3 e4; subst e3 e4
      have hj := rd_uniq (p := jw J) (o := uval ao.OFFSET) hz (jw_pos J) hb ‹_› ‹_›
      subst hj
      have hJ := of_decide_eq_true ‹decide (_ = «$jsize» _) = true›
      have hM := dim_uniq (k := 8 * jw J) (m := 16 / jw J) (jN_pos J) (jN_mul J) ‹_›
      subst hM
      have hspl := spl_inv ‹_›
      refine ⟨rfl, _, ‹_›, ?_, rfl⟩
      cases J <;> first
        | (exact absurd hJ (by decide))
        | exact hspl

/-! ## 넓혀 읽기 -/

theorem pk_rat {n o k p : Nat} : (ratDiv (((k * (8 * p) : Nat) : Rat)) (((8 : Nat) : Nat) : Rat) >>= fun v3 =>
    some (((n + o : Nat) : Rat) + v3)) = some ((n + o + k * p : Nat) : Rat) := by
  rw [show k * (8 * p) = 8 * (k * p) from Nat.mul_left_comm ..]
  rw [rat_div8]; simp [bind, Option.bind, Rat.natCast_add]
theorem pk_intro {n o k p : Nat} {bs : List byte} {mi : meminst} {d : ∀ v : List byte, Decidable (bs = v)}
    (hm : «$mem» z x = some mi) (hs : listSlice mi.BYTES (n + o + k * p) p = some bs) :
    (((((«$mem» z x) >>= fun v5 => some v5.BYTES) >>= fun v6 =>
      ((ratDiv (((k * (8 * p) : Nat) : Rat)) (((8 : Nat) : Nat) : Rat) >>= fun v3 => some (((n + o : Nat) : Rat) + v3)) >>= fun v4 => ratToNat v4) >>= fun v7 =>
      (ratDiv (((8 * p : Nat) : Rat)) (((8 : Nat) : Nat) : Rat) >>= fun v2 => ratToNat v2) >>= fun v8 =>
        listSlice v6 v7 v8) >>= fun v9 => some v9) >>= fun v10 => some (@decide (bs = v10) (d v10))) = some true := by
  rw [pk_rat, rat_div8]; simp only [hm, bind, Option.bind, rat_toNat, hs]; simp
theorem pk_inv {n o k p : Nat} {bs : List byte} {d : ∀ v : List byte, Decidable (bs = v)}
    (h : (((((«$mem» z x) >>= fun v5 => some v5.BYTES) >>= fun v6 =>
      ((ratDiv (((k * (8 * p) : Nat) : Rat)) (((8 : Nat) : Nat) : Rat) >>= fun v3 => some (((n + o : Nat) : Rat) + v3)) >>= fun v4 => ratToNat v4) >>= fun v7 =>
      (ratDiv (((8 * p : Nat) : Rat)) (((8 : Nat) : Nat) : Rat) >>= fun v2 => ratToNat v2) >>= fun v8 =>
        listSlice v6 v7 v8) >>= fun v9 => some v9) >>= fun v10 => some (@decide (bs = v10) (d v10))) = some true) :
    ∃ mi, «$mem» z x = some mi ∧ listSlice mi.BYTES (n + o + k * p) p = some bs := by
  rw [pk_rat, rat_div8] at h
  cases hm : «$mem» z x with
  | none => simp [hm, bind, Option.bind] at h
  | some mi =>
    refine ⟨mi, rfl, ?_⟩
    simp only [hm, bind, Option.bind, rat_toNat] at h
    cases hs : listSlice mi.BYTES (n + o + k * p) p with
    | none => rw [hs] at h; simp at h
    | some b => rw [hs] at h; simp at h; rw [h]

theorem pck_intro {α β γ : Type} {a : Option α} {b : Option β} {y : Option γ} {a0 : α} {b0 : β} {c : γ} {q : Bool} {d : ∀ v, Decidable (c = v)}
    (ha : a = some a0) (hb : b = some b0) (hy : y = some c) (hq : q = true) :
    ((((a >>= fun _ => b >>= fun _ => y) >>= fun v => some v) >>= fun v => some (@decide (c = v) (d v))) >>= fun v => some (v && q)) = some true := by
  subst ha hb hy hq; simp [bind, Option.bind]
theorem pck_inv {α β γ : Type} {a : Option α} {b : Option β} {y : Option γ} {c : γ} {q : Bool} {d : ∀ v, Decidable (c = v)}
    (h : ((((a >>= fun _ => b >>= fun _ => y) >>= fun v => some v) >>= fun v => some (@decide (c = v) (d v))) >>= fun v => some (v && q)) = some true) :
    y = some c ∧ q = true := by
  cases a <;> cases b <;> cases y <;> simp_all [bind, Option.bind]

theorem pk_ok {K : Nat} {M : dim} {s : sx} (h : instr.wf (.VLOAD .V128 (some (.«SHAPE%X%_%» (.«%» K) M s)) x ao)) (hK : sz.«%».ok? K = some (.«%» K)) :
    ((sz.«%».ok? K >>= fun _ => vloadop_.«SHAPE%X%_%».ok? .V128 (.«%» K) M s)).isSome = true := by
  cases h with
  | VLOAD h1 _ _ =>
    cases h1 _ rfl with
    | «SHAPE%X%_%» _ _ h3 =>
      rw [hK]; show (vloadop_.«SHAPE%X%_%».ok? .V128 (.«%» K) M s).isSome = true
      unfold vloadop_.«SHAPE%X%_%».ok?; rw [ite_eq_left h3]; rfl

/-- 넓혀 읽는 세 꼴: (넓힌 레인, 읽는 폭, 개수) -/
def PkOk (J : Jnn) (p M : Nat) : Prop := (J = .I16 ∧ p = 1 ∧ M = 8) ∨ (J = .I32 ∧ p = 2 ∧ M = 4) ∨ (J = .I64 ∧ p = 4 ∧ M = 2)

/-- `ea`부터 `p`바이트씩 `M`개를 읽는다 -/
def pkJs (p M : Nat) (z : state) (x : idx) (ea : Nat) : List (iN (8 * p)) :=
  (List.range M).map fun k => uN.«%» (ldn p z x (ea + k * p))
/-- 읽은 것을 부호에 따라 넓혀 담은 벡터 -/
def packV (J : Jnn) (p M : Nat) (s : sx) (js : List (iN (8 * p))) (c : vec_ .V128) : Prop :=
  «$inv_lanes_» (.«%X%» J.to_lanetype (.«%» M)) (js.map fun j => jl J (uval («$extend__» (8 * p) («$jsizenn» J) s j))) = some c

theorem uN_eta {N : Nat} (c : uN N) : uN.«%» (uval c) = c := by cases c; rfl

theorem packV_ex {J : Jnn} {p M : Nat} {s : sx} {js : List (iN (8 * p))} (hP : PkOk J p M) (hl : js.length = M) :
    ∃ c, packV J p M s js c ∧ vec_.wf .V128 c := by
  have hsh : ShOk J.to_lanetype (dimv (.«%» M)) := by rcases hP with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> rfl
  obtain ⟨c, h1, h2, -⟩ := inv_lanes_ok (t := J.to_lanetype) (M := .«%» M) (cs := js.map fun j => jl J (uval («$extend__» (8 * p) («$jsizenn» J) s j))) hsh
    ⟨by rw [List.length_map, hl]; rfl, fun a ha => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp ha
      refine jl_wf ?_
      have h := uval_lt (extend_wf (N := «$jsizenn» J) (M := 8 * p) (s := s) (c := j))
      cases J <;> exact h⟩
  exact ⟨c, h1, h2⟩

theorem pkJs_wf (hz : state.wf z) {p M ea : Nat} : ∀ v ∈ pkJs p M z x ea, iN.wf (8 * p) v := by
  intro v hv; obtain ⟨k, -, rfl⟩ := List.mem_map.mp hv; exact iN_wf (ldn_lt _ _ _ _ hz)
theorem pkJs_len {p M ea : Nat} : (pkJs p M z x ea).length = M := by simp [pkJs]
theorem pkJs_get {p M ea k : Nat} {j : iN (8 * p)} (h : (pkJs p M z x ea)[k]? = some j) : k < M ∧ j = uN.«%» (ldn p z x (ea + k * p)) := by
  have hk : k < M := by
    have := (List.getElem?_eq_some_iff.mp h).1; rwa [pkJs_len] at this
  refine ⟨hk, ?_⟩
  simp [pkJs, hk] at h; exact h.symm

theorem wp_vload_pack (J : Jnn) (p M : Nat) (s : sx) (hP : PkOk J p M) (hops : V.drop (V.length - 1) = [.CONST .I32 (uN.«%» n)])
    (hwo : instr.wf (.VLOAD .V128 (some (.«SHAPE%X%_%» (.«%» (8 * p)) (.«%» M) s)) x ao))
    (hz : state.wf z) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest) (hn : n < 2 ^ 32)
    (hb : n + uval ao.OFFSET + 8 ≤ (mbytes z x).length)
    (hA : R.acc Fp.wild)
    (hk : ∀ c, vec_.wf .V128 c → packV J p M s (pkJs p M z x (n + uval ao.OFFSET)) c →
      WPK R Φ z (V.take (V.length - 1) ++ [.VCONST .V128 c] ++ rest)) :
    WPK R Φ z (V ++ [.VLOAD .V128 (some (.«SHAPE%X%_%» (.«%» (8 * p)) (.«%» M) s)) x ao] ++ rest) := by
  have hx : idx.wf x := by cases hwo; assumption
  have hao : memarg.wf ao := by cases hwo; assumption
  have hp0 : 0 < p := by rcases hP with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> decide
  have hbk : ∀ k, k < M → n + uval ao.OFFSET + k * p + p ≤ (mbytes z x).length := by
    intro k hk; rcases hP with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ <;> omega
  obtain ⟨mi, hm, hB⟩ := mem_of_mbytes (z := z) (x := x) (by omega)
  obtain ⟨c, hc, hcw⟩ := packV_ex (s := s) (js := pkJs p M z x (n + uval ao.OFFSET)) hP pkJs_len
  refine wp_vld (p := p) (packV J p M s (pkJs p M z x (n + uval ao.OFFSET))) hops rfl hz hVa hV hrest rfl (by simp) (by simp) hwo
    ⟨c, hcw, hc, ?_⟩ ?_ hk rfl (by intro y hy; simp only [fpI, fpP, List.mem_singleton] at hy; subst hy; exact hA)
  · have hel : ∀ (k : Nat), k < (pkJs p M z x (n + uval ao.OFFSET)).length → ∀ (j : iN (8 * p)), (pkJs p M z x (n + uval ao.OFFSET))[k]? = some j →
        listSlice mi.BYTES (n + uval ao.OFFSET + k * p) p = some («$ibytes_» (8 * p) j) := by
      intro k _ j hj
      obtain ⟨hkM, rfl⟩ := pkJs_get hj
      obtain ⟨mi', hm', -, hs⟩ := rd (p := p) hz hp0 (hbk k hkM)
      rw [hm] at hm'; cases hm'
      rw [hs, ibytes_leb]; rfl
    have hjw := pkJs_wf (x := x) hz (p := p) (M := M) (ea := n + uval ao.OFFSET)
    have hjl := pkJs_len (z := z) (x := x) (p := p) (M := M) (ea := n + uval ao.OFFSET)
    revert hc hel hjw hjl
    generalize pkJs p M z x (n + uval ao.OFFSET) = js
    intro hc hel hjw hjl
    unfold packV at hc
    rcases hP with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · simp only [jl, uN_eta] at hc
      exact «Base.VLOAD.sound» (.«r_vload-pack-val_I32_I16» («j*» := js) (pk_ok hwo rfl) hz (u32wf _ hn) (.«%» rfl) hx hao hcw hjw hjl
        (fun k h1 j h2 => pk_intro (p := 1) (o := uval ao.OFFSET) hm (hel k h1 j h2))
        (pck_intro (sh_ok (M := .«%» 8) rfl) (ite_eq_left (by rw [List.length_map, hjl])) hc (by decide)) hz (wf2 (.CONST (u32wf _ hn)) hwo) (vconstwf hcw))
    · simp only [jl, uN_eta] at hc
      exact «Base.VLOAD.sound» (.«r_vload-pack-val_I32_I32» («j*» := js) (pk_ok hwo rfl) hz (u32wf _ hn) (.«%» rfl) hx hao hcw hjw hjl
        (fun k h1 j h2 => pk_intro (p := 2) (o := uval ao.OFFSET) hm (hel k h1 j h2))
        (pck_intro (sh_ok (M := .«%» 4) rfl) (ite_eq_left (by rw [List.length_map, hjl])) hc (by decide)) hz (wf2 (.CONST (u32wf _ hn)) hwo) (vconstwf hcw))
    · simp only [jl, uN_eta] at hc
      exact «Base.VLOAD.sound» (.«r_vload-pack-val_I32_I64» («j*» := js) (pk_ok hwo rfl) hz (u32wf _ hn) (.«%» rfl) hx hao hcw hjw hjl
        (fun k h1 j h2 => pk_intro (p := 4) (o := uval ao.OFFSET) hm (hel k h1 j h2))
        (pck_intro (sh_ok (M := .«%» 2) rfl) (ite_eq_left (by rw [List.length_map, hjl])) hc (by decide)) hz (wf2 (.CONST (u32wf _ hn)) hwo) (vconstwf hcw))
  · vm_inv «Base.VLOAD» [_]
    · exfalso
      have ho := ‹_ = some true›
      rcases hP with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        exact no_oob (p := 8) (o := uval ao.OFFSET) (by decide) hb ho
    all_goals
      injection hc' with e3 e4; subst e3 e4
      have hlen := ‹List.length _ = _›
      have hjwf := ‹∀ v1 ∈ _, iN.wf (8 * p) v1›
      have hel := ‹∀ (k : Nat), k < List.length _ → _›
      obtain ⟨hpk, hq⟩ := pck_inv ‹_›
      rename List (iN (8 * p)) => js
      have hjs : js = pkJs p M z' x (n + uval ao.OFFSET) := by
        refine List.ext_getElem? fun k => ?_
        by_cases hkM : k < M
        · have hk1 := Nat.lt_of_lt_of_eq hkM hlen.symm
          have h2 := List.getElem?_eq_getElem hk1
          obtain ⟨mi', hm', hs'⟩ := pk_inv (p := p) (o := uval ao.OFFSET) (hel k hk1 _ h2)
          obtain ⟨mi2, hm2, -, hs2⟩ := rd (p := p) hz hp0 (hbk k hkM)
          rw [hm'] at hm2; cases hm2; rw [hs'] at hs2
          rw [h2, iN_ext (hjwf _ (List.getElem_mem hk1)) (ldn_lt _ _ _ _ hz) (Option.some.inj hs2).symm]
          simp [pkJs, hkM]
        · rw [List.getElem?_eq_none (by rw [hlen]; exact Nat.le_of_not_lt hkM), List.getElem?_eq_none (by rw [pkJs_len]; exact Nat.le_of_not_lt hkM)]
      refine ⟨rfl, _, ‹_›, ?_, rfl⟩
      rw [← hjs]
      unfold packV
      rcases hP with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> first
        | (exact absurd (of_decide_eq_true hq) (by decide))
        | (simp only [jl, uN_eta]; exact hpk)

/-! ## 레인 하나 읽기와 쓰기 -/

/-- 정수 레인의 값 -/
def jn : (J : Jnn) → lane_ J.to_lanetype → Nat
  | .I32, v => uval (v : uN 32)
  | .I64, v => uval (v : uN 64)
  | .I8, v => uval (v : uN 8)
  | .I16, v => uval (v : uN 16)
theorem jn_lt {J : Jnn} {c : lane_ J.to_lanetype} (h : lane_.wf J.to_lanetype c) : jn J c < 256 ^ jw J := by
  cases J
  · exact uval_lt (N := 32) h
  · exact uval_lt (N := 64) h
  · exact uval_lt (N := 8) h
  · exact uval_lt (N := 16) h

abbrev jsh (J : Jnn) : shape := .«%X%» J.to_lanetype (.«%» (16 / jw J))
/-- 벡터의 `i`번째 정수 레인 -/
noncomputable def vlane (J : Jnn) (v : vec_ .V128) (i : Nat) : Nat := (((«$lanes_» (jsh J) v)[i]?).map (jn J)).getD 0
/-- `i`번째 레인을 `w`로 바꾼 벡터 -/
def setLaneV (J : Jnn) (v : vec_ .V128) (i w : Nat) (c : vec_ .V128) : Prop :=
  «$inv_lanes_» (jsh J) (List.set (α := lane_ J.to_lanetype) («$lanes_» (jsh J) v) i (jl J w)) = some c

theorem jlanes_len {J : Jnn} {v : vec_ .V128} : («$lanes_» (jsh J) v).length = 16 / jw J := (lanes_ok (t := J.to_lanetype) (M := .«%» (16 / jw J)) (v := v)).1
theorem vlane_get {J : Jnn} {v : vec_ .V128} {i : Nat} (hi : i < 16 / jw J) :
    ∃ c, («$lanes_» (jsh J) v)[i]? = some c ∧ lane_.wf J.to_lanetype c ∧ vlane J v i = jn J c := by
  have hk : i < («$lanes_» (jsh J) v).length := by rw [jlanes_len]; exact hi
  have h := List.getElem?_eq_getElem hk
  refine ⟨_, h, (lanes_ok (t := J.to_lanetype) (M := .«%» (16 / jw J)) (v := v)).2 _ (List.getElem_mem hk), ?_⟩
  unfold vlane; rw [h]; rfl
theorem vlane_lt {J : Jnn} {v : vec_ .V128} {i : Nat} (hi : i < 16 / jw J) : vlane J v i < 256 ^ jw J := by
  obtain ⟨c, -, hw, h⟩ := vlane_get (v := v) hi; rw [h]; exact jn_lt hw

theorem setLane_ex (J : Jnn) {v : vec_ .V128} {i w : Nat} (h : w < 256 ^ jw J) : ∃ c, setLaneV J v i w c ∧ vec_.wf .V128 c := by
  obtain ⟨c, h1, h2, -⟩ := inv_lanes_ok (t := J.to_lanetype) (M := .«%» (16 / jw J)) (cs := («$lanes_» (jsh J) v).set i (jl J w)) (jw_sh J)
    ⟨(List.length_set ..).trans jlanes_len, fun a ha => by
      rcases List.mem_or_eq_of_mem_set ha with ha | rfl
      · exact (lanes_ok (t := J.to_lanetype) (M := .«%» (16 / jw J)) (v := v)).2 a ha
      · exact jl_wf h⟩
  exact ⟨c, h1, h2⟩

theorem mod_get {α : Type} {xs : List α} {i : Nat} {f : α → Option α} {y : α} (hi : i < xs.length) (hf : ∀ a, f a = some y) :
    listModify xs i f = some (xs.set i y) := by
  unfold listModify; rw [List.getElem?_eq_getElem hi]; simp [hf]
theorem lan_intro {α β γ : Type} {a : Option α} {b : Option β} {f : β → Option γ} {a0 : α} {b0 : β} {c : γ} {d : ∀ v, Decidable (c = v)}
    (ha : a = some a0) (hb : b = some b0) (hy : f b0 = some c) :
    (((a >>= fun _ => ((a >>= fun _ => b) >>= fun v => some v) >>= fun v => f v) >>= fun v => some v) >>= fun v => some (@decide (c = v) (d v))) = some true := by
  subst ha hb; simp [bind, Option.bind, hy]
theorem lan_inv {α β γ : Type} {a : Option α} {b : Option β} {f : β → Option γ} {b0 : β} {c : γ} {d : ∀ v, Decidable (c = v)}
    (hb : b = some b0)
    (h : (((a >>= fun _ => ((a >>= fun _ => b) >>= fun v => some v) >>= fun v => f v) >>= fun v => some v) >>= fun v => some (@decide (c = v) (d v))) = some true) :
    f b0 = some c := by
  subst hb; cases a
  · simp [bind, Option.bind] at h
  · simp only [bind, Option.bind] at h
    cases hf : f b0 with
    | none => simp [hf] at h
    | some y => simp [hf] at h; rw [h]

theorem wp_vload_lane (J : Jnn) {j : laneidx} {v1 : vec_ .V128} (hops : V.drop (V.length - 2) = [.CONST .I32 (uN.«%» n), .VCONST .V128 v1])
    (hwo : instr.wf (.VLOAD_LANE .V128 (.«%» (8 * jw J)) x ao j)) (hi : uval j < 16 / jw J)
    (hz : state.wf z) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest) (hn : n < 2 ^ 32)
    (hb : n + uval ao.OFFSET + jw J ≤ (mbytes z x).length)
    (hA : R.acc Fp.wild)
    (hk : ∀ c, vec_.wf .V128 c → setLaneV J v1 (uval j) (ldn (jw J) z x (n + uval ao.OFFSET)) c →
      WPK R Φ z (V.take (V.length - 2) ++ [.VCONST .V128 c] ++ rest)) :
    WPK R Φ z (V ++ [.VLOAD_LANE .V128 (.«%» (8 * jw J)) x ao j] ++ rest) := by
  have hx : idx.wf x := by cases hwo; assumption
  have hao : memarg.wf ao := by cases hwo; assumption
  have hjj : laneidx.wf j := by cases hwo; assumption
  have h1w : vec_.wf .V128 v1 := vwf_in hV (List.mem_of_mem_drop (by rw [hops]; simp))
  obtain ⟨mi, hm, hB, hs⟩ := rd (p := jw J) hz (jw_pos J) hb
  have hlt := ldn_lt (jw J) z x (n + uval ao.OFFSET) hz
  obtain ⟨c, hc, hcw⟩ := setLane_ex J (v := v1) (i := uval j) hlt
  have hil : uval j < («$lanes_» (jsh J) v1).length := by rw [jlanes_len]; exact hi
  have hwfs : ∀ v ∈ [instr.CONST .I32 (uN.«%» n), .VCONST .V128 v1, .VLOAD_LANE .V128 (.«%» (8 * jw J)) x ao j], instr.wf v := by
    intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact .CONST (u32wf _ hn)
    · exact .VCONST h1w
    · exact hwo
  refine wp_vld (p := jw J) (setLaneV J v1 (uval j) (ldn (jw J) z x (n + uval ao.OFFSET))) hops rfl hz hVa hV hrest rfl (by simp) (by simp) hwo
    ⟨c, hcw, hc, ?_⟩ ?_ hk rfl (by intro y hy; simp only [fpI, fpP, List.mem_singleton] at hy; subst hy; exact hA)
  · have hsl := fun d => slice_intro (k := jw J) (o := uval ao.OFFSET) hm (hs.trans (congrArg some (ibytes_leb (jw J) (uN.«%» _)).symm)) (d := d)
    cases J
    · exact «Base.VLOAD_LANE.sound» (.«r_vload_lane-val_I32_I32» (M' := .«%» 4) rfl hz (u32wf _ hn) h1w hx hao hjj hcw (iN_wf hlt) (.«%» rfl)
        (hsl _) rfl (dim_intro (k := 32) (m := 4) (by decide) (by decide))
        (lan_intro (f := «$inv_lanes_» (jsh .I32)) (sh_ok (jw_sh .I32)) (mod_get hil fun _ => (uokb (N := 32) (jlt 4 hlt))) hc) hz hwfs (vconstwf hcw))
    · exact «Base.VLOAD_LANE.sound» (.«r_vload_lane-val_I32_I64» (M' := .«%» 2) rfl hz (u32wf _ hn) h1w hx hao hjj hcw (iN_wf hlt) (.«%» rfl)
        (hsl _) rfl (dim_intro (k := 64) (m := 2) (by decide) (by decide))
        (lan_intro (f := «$inv_lanes_» (jsh .I64)) (sh_ok (jw_sh .I64)) (mod_get hil fun _ => (uokb (N := 64) (jlt 8 hlt))) hc) hz hwfs (vconstwf hcw))
    · exact «Base.VLOAD_LANE.sound» (.«r_vload_lane-val_I32_I8» (M' := .«%» 16) rfl hz (u32wf _ hn) h1w hx hao hjj hcw (iN_wf hlt) (.«%» rfl)
        (hsl _) rfl (dim_intro (k := 8) (m := 16) (by decide) (by decide))
        (lan_intro (f := «$inv_lanes_» (jsh .I8)) (sh_ok (jw_sh .I8)) (mod_get hil fun _ => (uokb (N := 8) (jlt 1 hlt))) hc) hz hwfs (vconstwf hcw))
    · exact «Base.VLOAD_LANE.sound» (.«r_vload_lane-val_I32_I16» (M' := .«%» 8) rfl hz (u32wf _ hn) h1w hx hao hjj hcw (iN_wf hlt) (.«%» rfl)
        (hsl _) rfl (dim_intro (k := 16) (m := 8) (by decide) (by decide))
        (lan_intro (f := «$inv_lanes_» (jsh .I16)) (sh_ok (jw_sh .I16)) (mod_get hil fun _ => (uokb (N := 16) (jlt 2 hlt))) hc) hz hwfs (vconstwf hcw))
  · vm_inv «Base.VLOAD_LANE» [_, _]
    · exact (no_oob (p := jw J) (o := uval ao.OFFSET) (jw_pos J) hb ‹_›).elim
    all_goals
      injection hc' with e3 e4; subst e3 e4
      have hj := rd_uniq (p := jw J) (o := uval ao.OFFSET) hz (jw_pos J) hb ‹_› ‹_›
      subst hj
      have hJ := of_decide_eq_true ‹decide (_ = «$jsize» _) = true›
      have hM := dim_uniq (k := 8 * jw J) (m := 16 / jw J) (jN_pos J) (jN_mul J) ‹_›
      subst hM
      refine ⟨rfl, _, ‹_›, ?_, rfl⟩
      cases J <;> first
        | (exact absurd hJ (by decide))
        | exact lan_inv (f := «$inv_lanes_» (jsh .I32)) (mod_get hil fun _ => (uokb (N := 32) (jlt 4 hlt))) ‹_›
        | exact lan_inv (f := «$inv_lanes_» (jsh .I64)) (mod_get hil fun _ => (uokb (N := 64) (jlt 8 hlt))) ‹_›
        | exact lan_inv (f := «$inv_lanes_» (jsh .I8)) (mod_get hil fun _ => (uokb (N := 8) (jlt 1 hlt))) ‹_›
        | exact lan_inv (f := «$inv_lanes_» (jsh .I16)) (mod_get hil fun _ => (uokb (N := 16) (jlt 2 hlt))) ‹_›

/-! ## 쓰기 -/

/-- 저장 걸음의 공통 꼴: 결과 상태가 `memSet` 하나로 정해진다 -/
theorem wp_vst {i : instr} {k p w : Nat} {ops : List instr}
    (hops : V.drop (V.length - k) = ops) (hkl : ops.length = k) (hp0 : 0 < p)
    (hz : state.wf z) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest)
    (hi : isValI i = false) (hT : i ≠ .TRAP) (hR : i ≠ .THROW_REF) (hwi : instr.wf i)
    (hb : n + uval ao.OFFSET + p ≤ (mbytes z x).length)
    (hstep : «$with_mem» z x (n + uval ao.OFFSET) p (leb p w) = some (memSet z x (n + uval ao.OFFSET) (leb p w)) →
      Step (.«%;%» z (ops ++ [i])) (.«%;%» (memSet z x (n + uval ao.OFFSET) (leb p w)) []))
    (hinv : ∀ V2 z' l'', BaseOf i (.«%;%» z (V2 ++ [i])) (.«%;%» z' l'') → V2.length = k ∧ (V2 = ops →
      l'' = [] ∧ «$with_mem» z x (n + uval ao.OFFSET) p (leb p w) = some z'))
    (hKp : Keep R z (memSet z x (n + uval ao.OFFSET) (leb p w)))
    (hk : state.wf (memSet z x (n + uval ao.OFFSET) (leb p w)) →
      WPK R Φ (memSet z x (n + uval ao.OFFSET) (leb p w)) (V.take (V.length - k) ++ rest))
    (hp : plainB i = true) (hf : ∀ x ∈ fpI («$fof» z) V i, R.acc x) :
    WPK R Φ z (V ++ [i] ++ rest) := by
  have hl : (leb p w).length = p := leb_length _ _
  have hz' := memSet_wf hz (bytes_wf_leb p w) (ea := n + uval ao.OFFSET) (x := x) (by rw [hl]; exact hb)
  have hw := with_mem_eq (z := z) (x := x) (ea := n + uval ao.OFFSET) (bs := leb p w) (by omega) (by omega)
  rw [hl] at hw
  refine wp_ops_e hops hkl hz hVa hV hrest hi hT hR hwi ?_ ?_ hp hf
  · exact ⟨_, _, hstep hw, hz', by simp [WfL]⟩
  · intro V2 z' l'' hb'
    obtain ⟨h1, h2⟩ := hinv V2 z' l'' hb'
    refine ⟨h1, fun he => ?_⟩
    obtain ⟨rfl, hw'⟩ := h2 he
    rw [hw] at hw'; cases hw'
    exact ⟨hKp, by simpa using hk hz'⟩

theorem wp_vstore {c : vec_ .V128} (hops : V.drop (V.length - 2) = [.CONST .I32 (uN.«%» n), .VCONST .V128 c])
    (hwo : instr.wf (.VSTORE .V128 x ao))
    (hz : state.wf z) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest) (hn : n < 2 ^ 32)
    (hb : n + uval ao.OFFSET + 16 ≤ (mbytes z x).length)
    (hA : R.acc Fp.wild)
    (hR : Keep R z (memSet z x (n + uval ao.OFFSET) (leb 16 (uval c))))
    (hk : state.wf (memSet z x (n + uval ao.OFFSET) (leb 16 (uval c))) →
      WPK R Φ (memSet z x (n + uval ao.OFFSET) (leb 16 (uval c))) (V.take (V.length - 2) ++ rest)) :
    WPK R Φ z (V ++ [.VSTORE .V128 x ao] ++ rest) := by
  have hx : idx.wf x := by cases hwo; assumption
  have hao : memarg.wf ao := by cases hwo; assumption
  have hcw : vec_.wf .V128 c := vwf_in hV (List.mem_of_mem_drop (by rw [hops]; simp))
  refine wp_vst (p := 16) hops rfl (by decide) hz hVa hV hrest rfl (by simp) (by simp) hwo hb ?_ ?_ hR hk rfl
    (by intro y hy; simp only [fpI, fpP, List.mem_singleton] at hy; subst hy; exact hA)
  · intro hw
    exact «Base.VSTORE.sound» (.«s_vstore-val_I32» («b*» := leb 16 (uval c)) (wm_intro (k := 16) (o := uval ao.OFFSET) hw)
      hz (u32wf _ hn) hcw hx hao (leb_wf _ _) (dt (ibytes_leb 16 c).symm))
  · vm_inv «Base.VSTORE» [_, _]
    · exact (no_oob (p := 16) (o := uval ao.OFFSET) (by decide) hb ‹_›).elim
    · subst hc'
      rename List byte => bs
      have hbs : bs = «$vbytes_» .V128 c := dq ‹_›
      have hcomp : (_ : Option config) = some _ := ‹_›
      have hh := wm_inv (k := 16) (o := uval ao.OFFSET) hcomp
      refine ⟨hh.1, ?_⟩
      rw [show leb 16 (uval c) = _ from (hbs.trans (ibytes_leb 16 c)).symm]; exact hh.2

theorem stl_eq {α β : Type} {a : Option α} {a0 : α} {l : Option β} {b0 : β} {N v : Nat} {g : β → Nat} {f : uN N → List byte} {bs : List byte} {d : ∀ v, Decidable (bs = v)}
    (ha : a = some a0) (hl : l = some b0) (hv : g b0 = v) (hlt : v < 2 ^ N) :
    (((((((((a >>= fun _ => l) >>= fun v11 => some (g v11)) >>= fun v12 => some v12) >>= fun v13 => some v13) >>= fun v14 =>
      (@uN.«%».ok? N v14) >>= fun _ => some (@uN.«%» N v14)) >>= fun v15 => some v15) >>= fun v16 => some (f v16)) >>= fun v17 => some v17) >>= fun v18 =>
        some (@decide (bs = v18) (d v18))) = some (@decide (bs = f (uN.«%» v)) (d _)) := by
  subst ha hl hv
  have := uok hlt
  simp only [bind, Option.bind] at this ⊢
  rw [this]

theorem wp_vstore_lane (J : Jnn) {j : laneidx} {c : vec_ .V128} (hops : V.drop (V.length - 2) = [.CONST .I32 (uN.«%» n), .VCONST .V128 c])
    (hwo : instr.wf (.VSTORE_LANE .V128 (.«%» (8 * jw J)) x ao j)) (hi : uval j < 16 / jw J)
    (hz : state.wf z) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest) (hn : n < 2 ^ 32)
    (hb : n + uval ao.OFFSET + jw J ≤ (mbytes z x).length)
    (hA : R.acc Fp.wild)
    (hR : Keep R z (memSet z x (n + uval ao.OFFSET) (leb (jw J) (vlane J c (uval j)))))
    (hk : state.wf (memSet z x (n + uval ao.OFFSET) (leb (jw J) (vlane J c (uval j)))) →
      WPK R Φ (memSet z x (n + uval ao.OFFSET) (leb (jw J) (vlane J c (uval j)))) (V.take (V.length - 2) ++ rest)) :
    WPK R Φ z (V ++ [.VSTORE_LANE .V128 (.«%» (8 * jw J)) x ao j] ++ rest) := by
  have hx : idx.wf x := by cases hwo; assumption
  have hao : memarg.wf ao := by cases hwo; assumption
  have hjj : laneidx.wf j := by cases hwo; assumption
  have hcw : vec_.wf .V128 c := vwf_in hV (List.mem_of_mem_drop (by rw [hops]; simp))
  obtain ⟨b, hb1, hb2, hb3⟩ := vlane_get (v := c) hi
  have hlt := vlane_lt (v := c) hi
  have hil : uval j < («$lanes_» (jsh J) c).length := by rw [jlanes_len]; exact hi
  refine wp_vst (p := jw J) hops rfl (jw_pos J) hz hVa hV hrest rfl (by simp) (by simp) hwo hb ?_ ?_ hR hk rfl
    (by intro y hy; simp only [fpI, fpP, List.mem_singleton] at hy; subst hy; exact hA)
  · intro hw
    have hw' := wm_intro (k := jw J) (o := uval ao.OFFSET) hw
    have hbe := fun (f : Nat) => (ibytes_leb (jw J) (uN.«%» (vlane J c (uval j)))).symm
    cases J
    · exact «Base.VSTORE_LANE.sound» (.«s_vstore_lane-val_I32_I32» (M' := .«%» 4) hw' rfl hz (u32wf _ hn) hcw hx hao hjj (leb_wf _ _) (.«%» rfl)
        rfl (dim_intro (k := 32) (m := 4) (by decide) (by decide)) (ok_lt (sh_ok (jw_sh .I32)) (dt hil))
        ((stl_eq (sh_ok (jw_sh .I32)) hb1 hb3.symm (jlt 4 hlt)).trans (congrArg some (dt (hbe 0)))))
    · exact «Base.VSTORE_LANE.sound» (.«s_vstore_lane-val_I32_I64» (M' := .«%» 2) hw' rfl hz (u32wf _ hn) hcw hx hao hjj (leb_wf _ _) (.«%» rfl)
        rfl (dim_intro (k := 64) (m := 2) (by decide) (by decide)) (ok_lt (sh_ok (jw_sh .I64)) (dt hil))
        ((stl_eq (sh_ok (jw_sh .I64)) hb1 hb3.symm (jlt 8 hlt)).trans (congrArg some (dt (hbe 0)))))
    · exact «Base.VSTORE_LANE.sound» (.«s_vstore_lane-val_I32_I8» (M' := .«%» 16) hw' rfl hz (u32wf _ hn) hcw hx hao hjj (leb_wf _ _) (.«%» rfl)
        rfl (dim_intro (k := 8) (m := 16) (by decide) (by decide)) (ok_lt (sh_ok (jw_sh .I8)) (dt hil))
        ((stl_eq (sh_ok (jw_sh .I8)) hb1 hb3.symm (jlt 1 hlt)).trans (congrArg some (dt (hbe 0)))))
    · exact «Base.VSTORE_LANE.sound» (.«s_vstore_lane-val_I32_I16» (M' := .«%» 8) hw' rfl hz (u32wf _ hn) hcw hx hao hjj (leb_wf _ _) (.«%» rfl)
        rfl (dim_intro (k := 16) (m := 8) (by decide) (by decide)) (ok_lt (sh_ok (jw_sh .I16)) (dt hil))
        ((stl_eq (sh_ok (jw_sh .I16)) hb1 hb3.symm (jlt 2 hlt)).trans (congrArg some (dt (hbe 0)))))
  · vm_inv «Base.VSTORE_LANE» [_, _]
    · exact (no_oob (p := jw J) (o := uval ao.OFFSET) (jw_pos J) hb ‹_›).elim
    all_goals
      subst hc'
      have hJ := of_decide_eq_true ‹decide (_ = «$jsize» _) = true›
      have hM := dim_uniq (k := 8 * jw J) (m := 16 / jw J) (jN_pos J) (jN_mul J) ‹_›
      subst hM
      rename List byte => bs
      have hcomp : (_ : Option config) = some _ := ‹_›
      have hh := wm_inv (k := jw J) (o := uval ao.OFFSET) hcomp
      refine ⟨hh.1, ?_⟩
      have key : bs = leb (jw J) (vlane J c (uval j)) := by
        cases J <;> first
          | (exact absurd hJ (by decide))
          | exact (dq (Option.some.inj ((stl_eq (sh_ok (jw_sh .I32)) hb1 hb3.symm (jlt 4 hlt)).symm.trans ‹_›))).trans (ibytes_leb 4 _)
          | exact (dq (Option.some.inj ((stl_eq (sh_ok (jw_sh .I64)) hb1 hb3.symm (jlt 8 hlt)).symm.trans ‹_›))).trans (ibytes_leb 8 _)
          | exact (dq (Option.some.inj ((stl_eq (sh_ok (jw_sh .I8)) hb1 hb3.symm (jlt 1 hlt)).symm.trans ‹_›))).trans (ibytes_leb 1 _)
          | exact (dq (Option.some.inj ((stl_eq (sh_ok (jw_sh .I16)) hb1 hb3.symm (jlt 2 hlt)).symm.trans ‹_›))).trans (ibytes_leb 2 _)
      rw [← key]; exact hh.2

end
end Jeongbon.Rules
