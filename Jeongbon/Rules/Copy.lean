import Jeongbon.Rules.Init
import Jeongbon.Rules.MemN

/-! # `memory.copy` (같은 메모리 안, 무신뢰, design.md 8.8)

명세는 한 바이트씩 푸는 재귀다(`le`는 앞에서, `gt`는 뒤에서). 여기서 닫힌 꼴 하나로 접는다:
옛 메모리의 `[s, s+n)`를 `[d, d+n)`에 쓴다. -/

set_option linter.unusedSectionVars false

namespace Jeongbon.Rules
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]
  {R : Foot}

abbrev ld8 : loadop_ .I32 := loadop_.inst0.«%_%» (.«%» 8) .U

/-- 복사 명령의 피연산자와 명령 -/
abbrev cpl (x : idx) (d s n : Nat) : List instr :=
  [.CONST .I32 (uN.«%» d), .CONST .I32 (uN.«%» s), .CONST .I32 (uN.«%» n), .«MEMORY.COPY» x x]

set_option hygiene false in
macro "else_cases" : tactic => `(tactic| (
  intro h
  generalize hc : config.«%;%» z (cpl x d s n) = cf at h
  cases h
  all_goals (injection hc with e1 e2
             first
               | (have h' := congrArg List.getLast? e2; simp at h'; done)
               | (have h' := congrArg List.length e2; simp at h'; done)
               | (have h' := congrArg (fun l => instr.THROW_REF ∈ l) e2; simp at h'; done)
               | (obtain ⟨h, -⟩ := List.cons.inj e2; injection h with h'; cases h'; done)
               | (obtain ⟨-, h⟩ := List.cons.inj e2; obtain ⟨h, -⟩ := List.cons.inj h; injection h with h'; cases h'; done)
               | (obtain ⟨-, h⟩ := List.cons.inj e2; obtain ⟨-, h⟩ := List.cons.inj h; obtain ⟨h, -⟩ := List.cons.inj h
                  injection h with h'; cases h'; done)
               | skip)
  all_goals (injection e2 with e3 e2; injection e3 with _ e3; cases e3
             injection e2 with e4 e2; injection e4 with _ e4; cases e4
             injection e2 with e5 e2; injection e5 with _ e5; injection e5 with e5
             injection e2 with e6 _; injection e6 with e7 e8
             subst e1 e5 e7 e8)))

theorem not_else167 {z : state} {x : idx} {d s n : Nat} (h1 : d + n ≤ (mbytes z x).length)
    (h2 : s + n ≤ (mbytes z x).length) : ¬ «Step_read.else167» (.«%;%» z (cpl x d s n)) := by
  else_cases
  have h : (_ : Option Bool) = some true := ‹_›
  unfold mbytes at h1 h2
  cases hm : «$mem» z x <;> simp [hm, bind, Option.bind] at h h1 h2 <;> (try omega) <;>
      (rcases h with h | h; exact absurd h1 (Nat.not_le.mpr h); exact absurd h2 (Nat.not_le.mpr h))

theorem not_else175 {z : state} {x : idx} {d s n : Nat} (h1 : d + n ≤ (mbytes z x).length)
    (h2 : s + n ≤ (mbytes z x).length) (hn : n ≠ 0) : ¬ «Step_read.else175» (.«%;%» z (cpl x d s n)) := by
  else_cases
  · have h : (_ : Option Bool) = some true := ‹_›
    unfold mbytes at h1 h2
    cases hm : «$mem» z x <;> simp [hm, bind, Option.bind] at h h1 h2 <;> (try omega) <;>
      (rcases h with h | h; exact absurd h1 (Nat.not_le.mpr h); exact absurd h2 (Nat.not_le.mpr h))
  · exact hn (of_decide_eq_true ‹decide (_ = 0) = true›)

theorem not_else183 {z : state} {x : idx} {d s n : Nat} (h1 : d + n ≤ (mbytes z x).length)
    (h2 : s + n ≤ (mbytes z x).length) (hn : n ≠ 0) (hd : s < d) : ¬ «Step_read.else183» (.«%;%» z (cpl x d s n)) := by
  else_cases
  · have h : (_ : Option Bool) = some true := ‹_›
    unfold mbytes at h1 h2
    cases hm : «$mem» z x <;> simp [hm, bind, Option.bind] at h h1 h2 <;> (try omega) <;>
      (rcases h with h | h; exact absurd h1 (Nat.not_le.mpr h); exact absurd h2 (Nat.not_le.mpr h))
  · exact hn (of_decide_eq_true ‹decide (_ = 0) = true›)
  · have := of_decide_eq_true ‹decide (_ ≤ _) = true›
    simp only at this; omega

/-- 앞에서부터 한 바이트 -/
abbrev cpLe (x : idx) (d s k : Nat) : List instr :=
  [.CONST .I32 (uN.«%» d), .CONST .I32 (uN.«%» s), .LOAD .I32 (some ld8) x ma0, .STORE .I32 (some st8) x ma0,
    .CONST .I32 (uN.«%» (d + 1)), .CONST .I32 (uN.«%» (s + 1)), .CONST .I32 (uN.«%» k), .«MEMORY.COPY» x x]
/-- 뒤에서부터 한 바이트 -/
abbrev cpGt (x : idx) (d s k : Nat) : List instr :=
  [.CONST .I32 (uN.«%» (d + k)), .CONST .I32 (uN.«%» (s + k)), .LOAD .I32 (some ld8) x ma0, .STORE .I32 (some st8) x ma0,
    .CONST .I32 (uN.«%» d), .CONST .I32 (uN.«%» s), .CONST .I32 (uN.«%» k), .«MEMORY.COPY» x x]

theorem ma0_eq : «$memarg0» = some ma0 := by
  simp [«$memarg0», uN.«%».ok?, intToNat, Option.bind]
theorem sz8 : sz.«%».ok? 8 = some (.«%» 8) := rfl
theorem ld8ok : loadop_.inst0.«%_%».ok? Inn.I32 (sz.«%» 8) sx.U = some ld8 := rfl
theorem st8ok : storeop_.inst0.«%».ok? Inn.I32 (sz.«%» 8) = some st8 := rfl

theorem itn (m : Nat) : intToNat ((m : Int)) = some m := by simp [intToNat]
theorem itn1 (m : Nat) : intToNat (((m + 1 : Nat) : Int) - ((1 : Nat) : Int)) = some m := by
  rw [show ((m + 1 : Nat) : Int) - ((1 : Nat) : Int) = (m : Int) by omega]; exact itn m

theorem copy_inv {z z' : state} {x : idx} {V2 l'' : List instr} {d s n : Nat}
    (hd : d + n < 2 ^ 32) (hs : s + n < 2 ^ 32)
    (h1 : d + n ≤ (mbytes z x).length) (h2 : s + n ≤ (mbytes z x).length)
    (hb : BaseOf (.«MEMORY.COPY» x x) (.«%;%» z (V2 ++ [.«MEMORY.COPY» x x])) (.«%;%» z' l'')) :
    V2.length = 3 ∧ (V2 = [.CONST .I32 (uN.«%» d), .CONST .I32 (uN.«%» s), .CONST .I32 (uN.«%» n)] → z' = z ∧
      ((n = 0 ∧ l'' = []) ∨ (∃ k, n = k + 1 ∧ d ≤ s ∧ l'' = cpLe x d s k) ∨
       (∃ k, n = k + 1 ∧ s < d ∧ l'' = cpGt x d s k))) := by
  change «Base.MEMORY.COPY» _ _ at hb
  generalize hc : config.«%;%» z (V2 ++ [instr.«MEMORY.COPY» x x]) = cf at hb
  generalize hc' : config.«%;%» z' l'' = cf' at hb
  cases hb
  all_goals (injection hc with e1 e2; subst e1
             obtain ⟨rfl, hl⟩ := snoc_inv (show V2 ++ _ = [_, _, _] ++ [_] from e2); cases hl
             refine ⟨rfl, fun he => ?_⟩
             first | (cases he; done) | skip)
  all_goals (simp only [List.cons.injEq, and_true] at he
             obtain ⟨g1, g2, g3⟩ := he
             cases g1; cases g2; injection g3 with _ g3; injection g3 with g3; obtain rfl := g3.symm
             injection hc' with e3 e4; subst e3 e4)
  · exfalso
    have h : (_ : Option Bool) = some true := ‹_›
    unfold mbytes at h1 h2
    cases hm : «$mem» z' x <;> simp [hm, bind, Option.bind] at h h1 h2 <;> (try omega) <;>
      (rcases h with h | h; exact absurd h1 (Nat.not_le.mpr h); exact absurd h2 (Nat.not_le.mpr h))
  · exact ⟨rfl, .inl ⟨of_decide_eq_true ‹decide (_ = 0) = true›, rfl⟩⟩
  · refine ⟨rfl, .inr (.inl ?_)⟩
    have hn : n ≠ 0 := by
      intro h0
      refine absurd ?_ ‹¬ «Step_read.else175» _›
      exact .«memory.copy-zero_I32_I32_I32» ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› (not_else167 h1 h2) (decide_eq_true h0)
    obtain ⟨k, rfl⟩ : ∃ k : Nat, n = k + 1 := ⟨n - 1, (Nat.succ_pred_eq_of_ne_zero hn).symm⟩
    refine ⟨k, rfl, of_decide_eq_true ‹decide (_ ≤ _) = true›, ?_⟩
    have heq : (_ : Option (List instr)) = some l'' := ‹_›
    have hd' : d + (k + 1) < 2 ^ 32 := hd
    have hs' : s + (k + 1) < 2 ^ 32 := hs
    have e1 : «$iadd_» («$size» (addrtype.to_numtype .I32)) (@uN.«%» 32 d) (@uN.«%» 32 1) = some (uN.«%» (d + 1)) := iadd1 (by omega)
    have e2 : «$iadd_» («$size» (addrtype.to_numtype .I32)) (@uN.«%» 32 s) (@uN.«%» 32 1) = some (uN.«%» (s + 1)) := iadd1 (by omega)
    simp only [bind, Option.bind, uok32 (show d < 2 ^ 32 by omega), uok32 (show s < 2 ^ 32 by omega), e1, e2, sz8, ld8ok,
      st8ok, ma0_eq, uok32 (show (1 : Nat) < 2 ^ 32 by decide), itn1, uok32 (show d + 1 < 2 ^ 32 by omega),
      uok32 (show s + 1 < 2 ^ 32 by omega), uok32 (show k < 2 ^ 32 by omega)] at heq
    exact (Option.some.inj heq).symm
  · refine ⟨rfl, .inr (.inr ?_)⟩
    have hn : n ≠ 0 := by
      intro h0
      refine absurd ?_ ‹¬ «Step_read.else183» _›
      exact .«memory.copy-zero_I32_I32_I32» ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› (not_else167 h1 h2) (decide_eq_true h0)
    have hlt : s < d := Nat.lt_of_not_le fun hle => by
      refine absurd ?_ ‹¬ «Step_read.else183» _›
      exact .«memory.copy-le_I32_I32_I32» ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› (not_else175 h1 h2 hn) (decide_eq_true hle)
    obtain ⟨k, rfl⟩ : ∃ k : Nat, n = k + 1 := ⟨n - 1, (Nat.succ_pred_eq_of_ne_zero hn).symm⟩
    refine ⟨k, rfl, hlt, ?_⟩
    have heq : (_ : Option (List instr)) = some l'' := ‹_›
    have hd' : d + (k + 1) < 2 ^ 32 := hd
    have hs' : s + (k + 1) < 2 ^ 32 := hs
    simp only [bind, Option.bind, sz8, ld8ok, st8ok, ma0_eq, ← Nat.add_assoc, itn1,
      uok32 (show d + k < 2 ^ 32 by omega), uok32 (show s + k < 2 ^ 32 by omega), uok32 (show k < 2 ^ 32 by omega)] at heq
    exact (Option.some.inj heq).symm

theorem ld8_wf : loadop_.wf .I32 ld8 := loadop_.inst0.wf.«%_%» (sz.wf.«%» (by decide)) (by decide)

theorem ciwf {m : Nat} (h : m < 2 ^ 32) : instr.wf (.CONST .I32 (uN.«%» m)) := instr.wf.CONST (u32wf _ h)

theorem cpl_wf {x : idx} {d s n : Nat} (hx : idx.wf x) (hd : d < 2 ^ 32) (hs : s < 2 ^ 32) (hn : n < 2 ^ 32) :
    WfL (cpl x d s n) := by
  simp only [WfL, cpl, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨ciwf hd, ciwf hs, ciwf hn, instr.wf.«MEMORY.COPY» hx hx⟩

theorem ld8i_wf {x : idx} (hx : idx.wf x) : instr.wf (.LOAD .I32 (some ld8) x ma0) :=
  .LOAD (by intro w hw; cases hw; exact ld8_wf) hx ma0_wf
theorem st8i_wf {x : idx} (hx : idx.wf x) : instr.wf (.STORE .I32 (some st8) x ma0) :=
  .STORE (by intro w hw; cases hw; exact st8_wf) hx ma0_wf

theorem step_copy {z : state} {x : idx} {d s n : Nat} (hz : state.wf z) (hx : idx.wf x)
    (hd : d + n < 2 ^ 32) (hs : s + n < 2 ^ 32)
    (h1 : d + n ≤ (mbytes z x).length) (h2 : s + n ≤ (mbytes z x).length) :
    ∃ r, Step (.«%;%» z (cpl x d s n)) (.«%;%» z r) ∧ WfL r := by
  have hw := cpl_wf hx (show d < 2 ^ 32 by omega) (show s < 2 ^ 32 by omega) (show n < 2 ^ 32 by omega)
  have hid := u32wf d (by omega)
  have his := u32wf s (by omega)
  have hok : (@uN.«%».ok? 32 n).isSome = true := by rw [uok32 (by omega)]; rfl
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨[], «Base.MEMORY.COPY.sound» (.«r_memory.copy-zero_I32_I32_I32» hok hz hid his hx hx (not_else167 h1 h2)
      (by decide) hz hw (by simp)), by simp [WfL]⟩
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rcases Nat.lt_or_ge s d with hlt | hle
    · have hr : WfL (cpGt x d s k) := by
        simp only [WfL, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
        exact ⟨ciwf (by omega), ciwf (by omega), ld8i_wf hx, st8i_wf hx, ciwf (by omega), ciwf (by omega), ciwf (by omega),
          instr.wf.«MEMORY.COPY» hx hx⟩
      refine ⟨_, «Base.MEMORY.COPY.sound» (.«r_memory.copy-gt_I32_I32_I32» ?_ hok hz hid his hx hx
        (not_else183 h1 h2 (by omega) hlt) hz hw hr), hr⟩
      simp only [bind, Option.bind, sz8, ld8ok, st8ok, ma0_eq, ← Nat.add_assoc, itn1,
        uok32 (show d + k < 2 ^ 32 by omega), uok32 (show s + k < 2 ^ 32 by omega), uok32 (show k < 2 ^ 32 by omega)]
      rfl
    · have hr : WfL (cpLe x d s k) := by
        simp only [WfL, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
        exact ⟨ciwf (by omega), ciwf (by omega), ld8i_wf hx, st8i_wf hx, ciwf (by omega), ciwf (by omega), ciwf (by omega),
          instr.wf.«MEMORY.COPY» hx hx⟩
      refine ⟨_, «Base.MEMORY.COPY.sound» (.«r_memory.copy-le_I32_I32_I32» ?_ hok hz hid his hx hx
        (not_else175 h1 h2 (by omega)) (decide_eq_true hle) hz hw hr), hr⟩
      have e1 : «$iadd_» («$size» (addrtype.to_numtype .I32)) (@uN.«%» 32 d) (@uN.«%» 32 1) = some (uN.«%» (d + 1)) := iadd1 (by omega)
      have e2 : «$iadd_» («$size» (addrtype.to_numtype .I32)) (@uN.«%» 32 s) (@uN.«%» 32 1) = some (uN.«%» (s + 1)) := iadd1 (by omega)
      simp only [bind, Option.bind, uok32 (show d < 2 ^ 32 by omega), uok32 (show s < 2 ^ 32 by omega), e1, e2, sz8, ld8ok,
        st8ok, ma0_eq, uok32 (show (1 : Nat) < 2 ^ 32 by decide), itn1, uok32 (show d + 1 < 2 ^ 32 by omega),
        uok32 (show s + 1 < 2 ^ 32 by omega), uok32 (show k < 2 ^ 32 by omega)]
      rfl

/-! ## 닫힌 꼴 -/

/-- 옛 메모리의 `[s, s+n)`를 `[d, d+n)`에 쓴 상태 -/
def cpyL (l : List byte) (d s n : Nat) : List byte := splice l d ((l.drop s).take n)

theorem win_len {l : List byte} {s n : Nat} (h : s + n ≤ l.length) : ((l.drop s).take n).length = n := by simp; omega

theorem cpyL_le {l : List byte} {d s k : Nat} {b : byte} (h1 : d + (k + 1) ≤ l.length) (h2 : s + (k + 1) ≤ l.length)
    (hle : d ≤ s) (hb : l[s]? = some b) : cpyL (splice l d [b]) (d + 1) (s + 1) k = cpyL l d s (k + 1) := by
  apply List.ext_getElem?; intro j
  have hl : (splice l d [b]).length = l.length := splice_length ..
  have w1 : (((splice l d [b]).drop (s + 1)).take k).length = k := win_len (by omega)
  have w2 : ((l.drop s).take (k + 1)).length = k + 1 := win_len h2
  have g : ∀ i, (splice l d [b])[i]? = if i = d then some b else l[i]? := fun i => by
    rw [splice_get (by simp; omega)]
    by_cases h : i = d
    · subst h; simp
    · simp only [h, if_false, List.length_singleton]
      split
      · rfl
      · rw [if_neg (by omega)]
  unfold cpyL
  rw [splice_get (by rw [w1, hl]; omega), splice_get (l := l) (ea := d) (bs := (l.drop s).take (k + 1)) (by rw [w2]; omega), w1, w2, window_get, window_get, g, g]
  by_cases c1 : j < d
  · rw [if_pos (by omega), if_neg (by omega), if_pos c1]
  by_cases c2 : j = d
  · subst c2; rw [if_pos (by omega), if_pos rfl, if_neg (by omega), if_pos (by omega), if_pos (by omega), ← hb]
    congr 1; omega
  by_cases c3 : j < d + 1 + k
  · rw [if_neg (by omega), if_pos c3, if_pos (by omega), if_neg (by omega), if_neg c1, if_pos (by omega), if_pos (by omega)]
    congr 1; omega
  · rw [if_neg (by omega), if_neg c3, if_neg c2, if_neg c1, if_neg (by omega)]

theorem cpyL_gt {l : List byte} {d s k : Nat} {b : byte} (h1 : d + (k + 1) ≤ l.length) (h2 : s + (k + 1) ≤ l.length)
    (hlt : s < d) (hb : l[s + k]? = some b) : cpyL (splice l (d + k) [b]) d s k = cpyL l d s (k + 1) := by
  apply List.ext_getElem?; intro j
  have hl : (splice l (d + k) [b]).length = l.length := splice_length ..
  have w1 : (((splice l (d + k) [b]).drop s).take k).length = k := win_len (by omega)
  have w2 : ((l.drop s).take (k + 1)).length = k + 1 := win_len h2
  have g : ∀ i, (splice l (d + k) [b])[i]? = if i = d + k then some b else l[i]? := fun i => by
    rw [splice_get (by simp; omega)]
    by_cases h : i = d + k
    · subst h; simp
    · simp only [h, if_false, List.length_singleton]
      split
      · rfl
      · rw [if_neg (by omega)]
  unfold cpyL
  rw [splice_get (by rw [w1, hl]; omega), splice_get (l := l) (ea := d) (bs := (l.drop s).take (k + 1)) (by rw [w2]; omega), w1, w2, window_get, window_get, g, g]
  by_cases c1 : j < d
  · rw [if_pos c1, if_neg (by omega), if_pos c1]
  by_cases c2 : j = d + k
  · subst c2; rw [if_neg c1, if_neg (by omega), if_pos rfl, if_neg c1, if_pos (by omega), if_pos (by omega), ← hb]
    congr 1; omega
  by_cases c3 : j < d + k
  · rw [if_neg c1, if_pos c3, if_pos (by omega), if_neg (by omega), if_neg c1, if_pos (by omega), if_pos (by omega)]
  · rw [if_neg c1, if_neg c3, if_neg c2, if_neg c1, if_neg (by omega)]

/-- 상태에서 메모리 `x`의 바이트를 통째로 바꾼 것끼리의 합성 -/
theorem memSet_splice_eq {z : state} {x : idx} {a b c : Nat} {as bs cs : List byte}
    (h : splice (splice (mbytes z x) a as) b bs = splice (mbytes z x) c cs) :
    memSet (memSet z x a as) x b bs = memSet z x c cs := by
  cases z with
  | «%;%» S F =>
  rw [mbytes_mk] at h
  unfold smbytes at h
  unfold memSet smemSet
  cases ha : F.MODULE.MEMS[uval x]? with
  | none => simp [ha]
  | some a =>
    simp only [ha] at h ⊢
    cases hmi : S.MEMS[a]? with
    | none => simp [hmi]
    | some mi =>
      simp only [hmi] at h ⊢
      have hlt : a < S.MEMS.length := (List.getElem?_eq_some_iff.mp hmi).1
      simp [List.getElem?_set_self hlt, h]

/-- 복사한 상태 -/
def memCpy (z : state) (x : idx) (d s n : Nat) : state := memSet z x d (((mbytes z x).drop s).take n)

theorem ld8_get {z : state} {x : idx} {e : Nat} {b : byte} (h : (mbytes z x)[e]? = some b) : ldn 1 z x e = bval b := by
  have hlt : e < (mbytes z x).length := (List.getElem?_eq_some_iff.mp h).1
  have hb : (mbytes z x)[e] = b := by simpa [hlt] using h
  unfold ldn; rw [List.drop_eq_getElem_cons hlt, hb]; simp [ldv]

theorem leb1 {b : byte} (h : bval b < 256) : leb 1 (bval b) = [b] := by
  cases b with
  | «%» v => simp only [bval] at h ⊢; simp [leb, Nat.mod_eq_of_lt h]

/-- 한 바이트 옮기기: 읽고 쓴 뒤 나머지 -/
theorem copy_one {Φ : state → List instr → Prop} {x : idx} (hR : ∀ s s', R.keep s s') (hA : ∀ y, R.acc y) (hx : idx.wf x)
    {z : state} {V rest : List instr} {e p d' s' k : Nat}
    (hz : state.wf z) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest) (he : e < 2 ^ 32) (hp : p < 2 ^ 32)
    (hel : e < (mbytes z x).length) (hpl : p < (mbytes z x).length)
    (hd : d' < 2 ^ 32) (hs : s' < 2 ^ 32) (hk : k < 2 ^ 32)
    (h : ∀ b, (mbytes z x)[e]? = some b → bval b < 256 → ∀ z1, state.wf z1 → (mbytes z1 x).length = (mbytes z x).length →
      z1 = memSet z x p [b] → WPK R Φ z1 (V ++ cpl x d' s' k ++ rest)) :
    WPK R Φ z (V ++ [.CONST .I32 (uN.«%» p), .CONST .I32 (uN.«%» e), .LOAD .I32 (some ld8) x ma0,
      .STORE .I32 (some st8) x ma0, .CONST .I32 (uN.«%» d'), .CONST .I32 (uN.«%» s'), .CONST .I32 (uN.«%» k),
      .«MEMORY.COPY» x x] ++ rest) := by
  obtain ⟨b, hb⟩ : ∃ b, (mbytes z x)[e]? = some b := ⟨_, List.getElem?_eq_getElem hel⟩
  have hlb := ldn_lt 1 z x e hz
  rw [ld8_get hb] at hlb
  have hlb : bval b < 256 := by simpa using hlb
  have hcp := cpl_wf hx hd hs hk
  have hrest2 : WfL (cpl x d' s' k ++ rest) := wfL_append.mpr ⟨hcp, hrest⟩
  have hl := wp_loadn_e (R := R) (Φ := Φ) (load_p32 1 .U (by decide)) (z := z) (x := x) (ao := ma0) (n := e)
    (V := V ++ [.CONST .I32 (uN.«%» p), .CONST .I32 (uN.«%» e)])
    (rest := .STORE .I32 (some st8) x ma0 :: (cpl x d' s' k ++ rest)) (by simp) hz
    (allVal_append.mpr ⟨hVa, by simp [AllVal, isValI]⟩) (wfL_append.mpr ⟨hV, by simp [WfL, ciwf hp, ciwf he]⟩)
    (wfL_append.mpr ⟨(by simp [WfL, st8i_wf hx] : WfL [_]), hrest2⟩) he hx ma0_wf (by simp [uval]; omega) (hA _) (by
      rw [show e + uval ma0.OFFSET = e from rfl, ld8_get hb]
      have hs' := wp_storen_e (R := R) (Φ := Φ) (store_p32 1 (by decide)) (z := z) (x := x) (ao := ma0) (n := p)
        (c := uN.«%» (bval b)) (V := V ++ [.CONST .I32 (uN.«%» p), .CONST .I32 (uN.«%» (bval b))])
        (rest := cpl x d' s' k ++ rest) (by simp) hz
        (allVal_append.mpr ⟨hVa, by simp [AllVal, isValI]⟩)
        (wfL_append.mpr ⟨hV, by simp [WfL, ciwf hp, ciwf (show bval b < 2 ^ 32 by omega)]⟩)
        hrest2 hp hx ma0_wf (by simp [uval]; omega) (hA _) (.inr (hR _ _)) (by
          rw [show p + uval ma0.OFFSET = p from rfl, show uval (uN.«%» (bval b) : num_ .I32) = bval b from rfl, leb1 hlb]
          intro hz1
          simpa using h b hb hlb _ hz1 (by simp) rfl)
      simpa [extv, List.take_append, List.take_of_length_le (Nat.le_succ V.length)] using hs')
  simpa using hl

/-- **`memory.copy`**: 경계 안이면 옛 메모리의 `[s, s+n)`를 `[d, d+n)`에 쓴 상태로 넘어간다 -/
theorem wp_copy_run {Φ : state → List instr → Prop} {x : idx} (hR : ∀ s s', R.keep s s') (hA : ∀ y, R.acc y) (hx : idx.wf x) :
    ∀ (n : Nat) {z : state} {V rest : List instr} {d s : Nat},
      state.wf z → AllVal V → WfL V → WfL rest → d + n < 2 ^ 32 → s + n < 2 ^ 32 →
      d + n ≤ (mbytes z x).length → s + n ≤ (mbytes z x).length →
      (state.wf (memCpy z x d s n) → WPK R Φ (memCpy z x d s n) (V ++ rest)) →
      WPK R Φ z (V ++ cpl x d s n ++ rest) := by
  intro n
  induction n with
  | zero =>
    intro z V rest d s hz hVa hV hrest hd hs h1 h2 hk
    have e : memCpy z x d s 0 = z := by unfold memCpy; simpa using memSet_nil (by omega)
    rw [e] at hk
    have := wp_ops_e (R := R) (Φ := Φ) (z := z) (V := V ++ [.CONST .I32 (uN.«%» d), .CONST .I32 (uN.«%» s), .CONST .I32 (uN.«%» 0)])
      (rest := rest) (i := .«MEMORY.COPY» x x) (k := 3) (ops := [.CONST .I32 (uN.«%» d), .CONST .I32 (uN.«%» s), .CONST .I32 (uN.«%» 0)]) (by simp) rfl hz
      (allVal_append.mpr ⟨hVa, by simp [AllVal, isValI]⟩)
      (wfL_append.mpr ⟨hV, by simp [WfL, ciwf (show d < 2 ^ 32 by omega), ciwf (show s < 2 ^ 32 by omega), ciwf (show 0 < 2 ^ 32 by decide)]⟩)
      hrest rfl (by simp) (by simp) (.«MEMORY.COPY» hx hx)
      (by obtain ⟨r, h, hr⟩ := step_copy hz hx hd hs h1 h2; exact ⟨z, r, h, hz, hr⟩)
      (by
        intro V2 z' l'' hb
        obtain ⟨h3, h4⟩ := copy_inv hd hs h1 h2 hb
        refine ⟨h3, fun he => ?_⟩
        obtain ⟨rfl, h⟩ := h4 (by simpa using he)
        rcases h with ⟨-, rfl⟩ | ⟨k, h, -⟩ | ⟨k, h, -⟩
        · exact ⟨keep_refl _, by simpa using hk hz⟩
        · omega
        · omega)
    simpa using this
  | succ k ih =>
    intro z V rest d s hz hVa hV hrest hd hs h1 h2 hk
    have := wp_ops_e (R := R) (Φ := Φ) (z := z) (V := V ++ [.CONST .I32 (uN.«%» d), .CONST .I32 (uN.«%» s), .CONST .I32 (uN.«%» (k + 1))])
      (rest := rest) (i := .«MEMORY.COPY» x x) (k := 3) (ops := [.CONST .I32 (uN.«%» d), .CONST .I32 (uN.«%» s), .CONST .I32 (uN.«%» (k + 1))]) (by simp) rfl hz
      (allVal_append.mpr ⟨hVa, by simp [AllVal, isValI]⟩)
      (wfL_append.mpr ⟨hV, by simp [WfL, ciwf (show d < 2 ^ 32 by omega), ciwf (show s < 2 ^ 32 by omega), ciwf (show k + 1 < 2 ^ 32 by omega)]⟩)
      hrest rfl (by simp) (by simp) (.«MEMORY.COPY» hx hx)
      (by obtain ⟨r, h, hr⟩ := step_copy hz hx hd hs h1 h2; exact ⟨z, r, h, hz, hr⟩)
      (by
        intro V2 z' l'' hb
        obtain ⟨h3, h4⟩ := copy_inv hd hs h1 h2 hb
        refine ⟨h3, fun he => ?_⟩
        obtain ⟨rfl, h⟩ := h4 (by simpa using he)
        refine ⟨keep_refl _, ?_⟩
        have hV0 : (V ++ [instr.CONST .I32 (uN.«%» d), .CONST .I32 (uN.«%» s), .CONST .I32 (uN.«%» (k + 1))]).take
            ((V ++ [instr.CONST .I32 (uN.«%» d), .CONST .I32 (uN.«%» s), .CONST .I32 (uN.«%» (k + 1))]).length - 3) = V := by simp
        rw [hV0]
        rcases h with ⟨h, -⟩ | ⟨k', h, hle, rfl⟩ | ⟨k', h, hlt, rfl⟩
        · omega
        · obtain rfl : k' = k := by omega
          exact copy_one (e := s) (p := d) hR hA hx hz hVa hV hrest (by omega) (by omega) (by omega) (by omega)
            (d' := d + 1) (s' := s + 1) (k := k') (by omega) (by omega) (by omega) (fun b hb hb' z1 hz1 hm1 h1' => by
              subst h1'
              refine ih hz1 hVa hV hrest (by omega) (by omega) (by rw [hm1]; omega) (by rw [hm1]; omega) ?_
              have : memCpy (memSet z' x d [b]) x (d + 1) (s + 1) k' = memCpy z' x d s (k' + 1) := by
                unfold memCpy; apply memSet_splice_eq; rw [mbytes_memSet]; exact cpyL_le h1 h2 hle hb
              rw [this]; exact hk)
        · obtain rfl : k' = k := by omega
          exact copy_one (e := s + k') (p := d + k') hR hA hx hz hVa hV hrest (by omega) (by omega) (by omega) (by omega)
            (d' := d) (s' := s) (k := k') (by omega) (by omega) (by omega) (fun b hb hb' z1 hz1 hm1 h1' => by
              subst h1'
              refine ih hz1 hVa hV hrest (by omega) (by omega) (by rw [hm1]; omega) (by rw [hm1]; omega) ?_
              have : memCpy (memSet z' x (d + k') [b]) x d s k' = memCpy z' x d s (k' + 1) := by
                unfold memCpy; apply memSet_splice_eq; rw [mbytes_memSet]; exact cpyL_gt h1 h2 hlt hb
              rw [this]; exact hk))
    simpa using this

/-- 저장소 꼴의 복사 규칙 (엘라보레이터용) -/
theorem wp_memcopy_e {Φ : state → List instr → Prop} {x : idx} {n : Nat} {S : store} {F : frame} {V rest : List instr} {d s : Nat}
    (hR : ∀ s s', R.keep s s') (hA : ∀ y, R.acc y)
    (hops : V.drop (V.length - 3) = [.CONST .I32 (uN.«%» d), .CONST .I32 (uN.«%» s), .CONST .I32 (uN.«%» n)])
    (hz : state.wf (.«%;%» S F)) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest) (hx : idx.wf x)
    (hd : d + n < 2 ^ 32) (hs : s + n < 2 ^ 32)
    (h1 : d + n ≤ (smbytes S F.MODULE x).length) (h2 : s + n ≤ (smbytes S F.MODULE x).length)
    (hk : state.wf (.«%;%» (smemSet S F.MODULE x d (((smbytes S F.MODULE x).drop s).take n)) F) →
      WPK R Φ (.«%;%» (smemSet S F.MODULE x d (((smbytes S F.MODULE x).drop s).take n)) F) (V.take (V.length - 3) ++ rest)) :
    WPK R Φ (.«%;%» S F) (V ++ [.«MEMORY.COPY» x x] ++ rest) := by
  have e := take_drop_eq hops
  have := wp_copy_run (R := R) (Φ := Φ) hR hA hx n (z := .«%;%» S F) (V := V.take (V.length - 3)) (rest := rest) (d := d) (s := s)
    hz (fun v hv => hVa v (List.mem_of_mem_take hv)) (wfL_take hV _) hrest hd hs (by rwa [mbytes_mk]) (by rwa [mbytes_mk])
    (by unfold memCpy; rw [mbytes_mk]; exact hk)
  rw [e]; simpa using this

end
end Jeongbon.Rules
