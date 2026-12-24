import Jeongbon.Rules.Attr
import Jeongbon.Rules.Mem
import Jeongbon.Logic.MemMono
import Jeongbon.Elab.Rules

/-!
# 부팅 명령 규칙 (무신뢰, design.md 단계 6 일반 조립)

인스턴스화가 남기는 부팅 명령(데이터 세그먼트의 `memory.init`·`data.drop`, 원소 세그먼트의
`table.init`·`elem.drop`)의 WP 규칙. `memory.init n`은 IL에서 바이트 하나씩 `i32.store8`로 풀리므로,
한 바이트 규칙을 세그먼트 길이에 대한 귀납으로 묶어 "구간 전체를 덮어쓴 상태"로 한 번에 넘어간다
(`wp_memory_init_run`). 메모리 내용은 끝까지 기호(`memSet`)로 남는다.
-/

set_option linter.unusedSectionVars false

namespace Jeongbon.Rules
open Jeongbon.Wasm Jeongbon.Logic

/-! ## `i32.store8` -/

abbrev st8 : storeop_ .I32 := @storeop_.inst0.«%» .I32 (sz.«%» 8)

theorem ibytes8 (c : num_ .I32) (hv : uval c < 256) :
    «$ibytes_» 8 («$wrap__» («$size» (Inn.to_numtype .I32)) 8 c) = [byte.«%» (uval c)] := by
  have h := ibytes_leb 1 («$wrap__» («$size» (Inn.to_numtype .I32)) 8 c)
  rw [show «$ibytes_» 8 = «$ibytes_» (8 * 1) from rfl, h]
  cases c with
  | «%» v => simp [leb, «$wrap__», mkuN, uval] at hv ⊢; omega

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]

theorem base_store8 {z z' : state} {x : idx} {ao : memarg} {V2 l'' W Vp : List instr} {a v : num_ .I32}
    (hV : Vp ++ [.CONST .I32 a, .CONST .I32 v] = W ++ V2)
    (hb : BaseOf (.STORE .I32 (some st8) x ao) (.«%;%» z (V2 ++ [.STORE .I32 (some st8) x ao])) (.«%;%» z' l'')) :
    V2 = [.CONST .I32 a, .CONST .I32 v] ∧
      ((l'' = [] ∧ «$with_mem» z x (uval a + uval ao.OFFSET) 1
          («$ibytes_» 8 («$wrap__» («$size» (Inn.to_numtype .I32)) 8 v)) = some z') ∨
       (l'' = [.TRAP] ∧ z' = z ∧ ∃ mi, «$mem» z x = some mi ∧ mi.BYTES.length < uval a + uval ao.OFFSET + 1)) := by
  change «Base.STORE» _ _ at hb
  generalize hc : config.«%;%» z (V2 ++ [instr.STORE .I32 (some st8) x ao]) = c at hb
  generalize hc' : config.«%;%» z' l'' = c' at hb
  cases hb
  all_goals (injection hc with e1 e2; subst e1
             obtain ⟨rfl, hl⟩ := snoc_inv (show V2 ++ _ = [_, _] ++ [_] from e2)
             obtain ⟨-, ha1, ha2⟩ := snoc2_inv hV
             cases hl <;> cases ha1 <;> cases ha2)
  · injection hc' with e3 e4; subst e4
    refine ⟨rfl, .inr ⟨rfl, e3, ?_⟩⟩
    have hh : (_ : Option Bool) = some true := ‹_›
    rw [show ((8 : Nat) : Rat) = ((8 * 1 : Nat) : Rat) from rfl, rat_div8] at hh
    cases a with
    | «%» n =>
      cases hm : («$mem» z x) with
      | none => simp [hm, bind, Option.bind] at hh
      | some mi =>
        refine ⟨mi, rfl, ?_⟩
        cases ho : ao.OFFSET
        simp only [hm, ho, bind, Option.bind, Option.some.injEq, decide_eq_true_eq] at hh
        rw [← Rat.natCast_add, gt_iff_lt, Rat.natCast_lt_natCast] at hh
        simpa [uval] using hh
  · subst hc'
    simp only [decide_eq_true_eq] at *
    subst_vars
    have hcomp : (_ : Option config) = some _ := ‹_ = some (config.«%;%» z' l'')›
    rw [show ((8 : Nat) : Rat) = ((8 * 1 : Nat) : Rat) from rfl, rat_div8] at hcomp
    simp only [bind, Option.bind, rat_toNat] at hcomp
    cases a with
    | «%» n =>
    cases ho : ao.OFFSET with
    | «%» o =>
    simp only [ho] at hcomp
    cases hw : «$with_mem» z x (n + o) 1 («$ibytes_» 8 («$wrap__» («$size» (Inn.to_numtype .I32)) 8 v)) with
    | none => simp [hw] at hcomp
    | some z2 =>
      simp only [hw, Option.some.injEq, config.«%;%».injEq] at hcomp
      obtain ⟨rfl, rfl⟩ := hcomp
      exact ⟨rfl, .inl ⟨rfl, by simp [uval, ho, hw]⟩⟩

theorem step_store8 {z : state} {x : idx} {ao : memarg} {n v : Nat}
    (hz : state.wf z) (hn : n < 2 ^ 32) (hv : v < 256) (hx : idx.wf x) (hao : memarg.wf ao)
    (hb : n + uval ao.OFFSET + 1 ≤ (mbytes z x).length) :
    Step (.«%;%» z [.CONST .I32 (uN.«%» n), .CONST .I32 (uN.«%» v), .STORE .I32 (some st8) x ao])
      (.«%;%» (memSet z x (n + uval ao.OFFSET) [byte.«%» v]) []) := by
  have hnw : num_.wf (addrtype.to_numtype .I32) (uN.«%» n : num_ .I32) := u32wf _ hn
  have hvw : num_.wf .I32 (uN.«%» v : num_ .I32) := u32wf _ (by omega)
  have hw := with_mem_eq (z := z) (x := x) (ea := n + uval ao.OFFSET) (bs := [byte.«%» v]) (by simp) (by simpa using hb)
  refine «Base.STORE.sound» (.«s_store-pack-val_I32_I32» («b*» := [byte.«%» v]) ?_ (by decide) hz hnw hvw hx hao
    (fun b hb => by simp at hb; subst hb; exact byte_wf_of (by simp [bval]; omega)) ?_)
  · rw [show ((8 : Nat) : Rat) = ((8 * 1 : Nat) : Rat) from rfl, rat_div8]
    have h1 : ratToNat 1 = some 1 := by simpa using rat_toNat 1
    cases ho : ao.OFFSET with
    | «%» o =>
      simp only [ho, uval, List.length_singleton] at hw
      simp [bind, Option.bind, h1, hw, uval]
  · simp only [decide_eq_true_eq]; rw [ibytes8 _ (by simpa [uval] using hv)]; rfl

/-- `i32.store8`의 WP 규칙 -/
theorem wp_store8 {R : Foot} {Φ : state → List instr → Prop} {z : state} {vals : List val}
    {rest : List instr} {x : idx} {ao : memarg} {n v : Nat}
    (hz : state.wf z) (hvals : ∀ v ∈ vals, val.wf v) (hrest : WfL rest) (hn : n < 2 ^ 32) (hv : v < 256)
    (hx : idx.wf x) (hao : memarg.wf ao) (hb : n + uval ao.OFFSET + 1 ≤ (mbytes z x).length)
    (hA : AccOk R z x (n + uval ao.OFFSET) 1 true)
    (hR : Keep R z (memSet z x (n + uval ao.OFFSET) [byte.«%» v]))
    (hk : WPK R Φ (memSet z x (n + uval ao.OFFSET) [byte.«%» v]) (vals.map val.to_instr ++ rest)) :
    WPK R Φ z (vals.map val.to_instr ++ [.CONST .I32 (uN.«%» n), .CONST .I32 (uN.«%» v)] ++
      [.STORE .I32 (some st8) x ao] ++ rest) := by
  have hnw : num_.wf .I32 (uN.«%» n : num_ .I32) := u32wf _ hn
  have hvw : num_.wf .I32 (uN.«%» v : num_ .I32) := u32wf _ (by omega)
  have hws : instr.wf (.STORE .I32 (some st8) x ao) :=
    instr.wf.STORE (by intro w hw; cases hw; exact storeop_.inst0.wf.«%» (sz.wf.«%» (by decide)) (by decide)) hx hao
  have hbw : ∀ b ∈ [byte.«%» v], bval b < 256 := by intro b hb; simp at hb; subst hb; simp [bval]; omega
  have hz' := memSet_wf hz hbw (ea := n + uval ao.OFFSET) (x := x) (by simpa using hb)
  refine wp_base hz (allVal_append.mpr ⟨allVal_map _, by simp [AllVal, isValI]⟩)
    (wfL_append.mpr ⟨wfL_vals hvals, by simp [WfL, instr.wf.CONST hnw, instr.wf.CONST hvw]⟩) rfl (by simp)
    (by simp) hws hrest ?_ ?_ rfl
    (by intro y hy; simp only [fpI, fpP, effAddr_2', List.mem_singleton] at hy; subst hy; exact hA)
  · refine ⟨_, vals.map val.to_instr, ?_, hz', wfL_vals hvals⟩
    have := step_ctxt (is1 := []) hz hvals
      (by intro w hw; simp at hw
          rcases hw with rfl | rfl | rfl <;> first | exact instr.wf.CONST hnw | exact instr.wf.CONST hvw | exact hws)
      (by simp) hz' (by simp) (step_store8 hz hn hv hx hao hb)
    simpa using this
  · intro W V2 z' l'' hV hb'
    obtain ⟨rfl, h⟩ := base_store8 hV hb'
    have hW : vals.map val.to_instr = W := List.append_cancel_right hV
    subst hW
    rcases h with ⟨rfl, hw⟩ | ⟨rfl, rfl, mi, hm, hlt⟩
    · have hw2 := with_mem_eq (z := z) (x := x) (ea := n + uval ao.OFFSET) (bs := [byte.«%» v]) (by simp)
        (by simpa using hb)
      rw [ibytes8 _ (by simpa [uval] using hv)] at hw
      simp only [uval_mk] at hw
      rw [show [byte.«%» v].length = 1 from rfl] at hw2
      rw [hw2] at hw; cases hw
      exact ⟨hR, by simpa using hk⟩
    · obtain ⟨mi', hm', hB⟩ := mem_of_mbytes (z := z') (x := x) (by omega)
      rw [hm] at hm'; cases hm'
      simp only [uval_mk] at hlt; rw [hB] at hlt; omega

/-! ## `memory.init` -/

/-- 데이터 세그먼트 `y`의 바이트 (없으면 빈 목록) -/
def segBytes (z : state) (y : idx) : List byte :=
  match «$data» z y with
  | some di => di.BYTES
  | none => []

theorem segBytes_get {z : state} {y : idx} {di : datainst} {j : Nat} {bt : byte} (hd : «$data» z y = some di)
    (h : di.BYTES[j]? = some bt) : (segBytes z y)[j]? = some bt := by simp [segBytes, hd, h]

theorem succ_of_intToNat {n k : Nat} (h : intToNat ((n : Int) - ((1 : Nat) : Int)) = some k) :
    uval (uN.«%» n : uN 32) = k + 1 := by
  simp only [intToNat] at h
  split at h
  · simp only [Option.some.injEq] at h; simp [uval]; omega
  · simp at h

abbrev ma0 : memarg := { ALIGN := uN.«%» 0, OFFSET := uN.«%» 0 }

theorem base_memory_init {z z' : state} {x y : idx} {V2 l'' W Vp : List instr} {a b c : num_ .I32}
    (hV : Vp ++ [.CONST .I32 a, .CONST .I32 b, .CONST .I32 c] = W ++ V2)
    (hb : BaseOf (.«MEMORY.INIT» x y) (.«%;%» z (V2 ++ [.«MEMORY.INIT» x y])) (.«%;%» z' l'')) :
    V2 = [.CONST .I32 a, .CONST .I32 b, .CONST .I32 c] ∧ z' = z ∧
      ((l'' = [.TRAP] ∧ ((mbytes z x).length < uval a + uval c ∨ (segBytes z y).length < uval b + uval c)) ∨
       (uval c = 0 ∧ l'' = []) ∨
       (∃ k bt a' b', uval c = k + 1 ∧ (segBytes z y)[uval b]? = some bt ∧
         «$iadd_» 32 (uN.«%» (uval a)) (uN.«%» 1) = some a' ∧ «$iadd_» 32 b (uN.«%» 1) = some b' ∧
         l'' = [.CONST .I32 a, .CONST .I32 (uN.«%» (bval bt)), .STORE .I32 (some st8) x ma0,
           .CONST .I32 a', .CONST .I32 b', .CONST .I32 (uN.«%» k), .«MEMORY.INIT» x y])) := by
  change «Base.MEMORY.INIT» _ _ at hb
  generalize hc : config.«%;%» z (V2 ++ [instr.«MEMORY.INIT» x y]) = cf at hb
  generalize hc' : config.«%;%» z' l'' = cf' at hb
  cases hb
  all_goals (injection hc with e1 e2; subst e1
             obtain ⟨rfl, hl⟩ := snoc_inv (show V2 ++ _ = [_, _, _] ++ [_] from e2)
             obtain ⟨-, ha1, ha2, ha3⟩ := snoc3_inv hV
             cases hl <;> cases ha1 <;> cases ha2 <;> cases ha3)
  all_goals (injection hc' with e3 e4; subst e3 e4)
  · refine ⟨rfl, rfl, .inl ⟨rfl, ?_⟩⟩
    have hh : (_ : Option Bool) = some true := ‹_›
    unfold mbytes segBytes
    cases hm : «$mem» z' x <;> cases hd : «$data» z' y <;>
      simp [hm, hd, bind, Option.bind, uval] at hh ⊢ <;> omega
  · refine ⟨rfl, rfl, .inr (.inl ⟨by simpa [uval] using of_decide_eq_true ‹decide (_ = 0) = true›, rfl⟩)⟩
  · refine ⟨rfl, rfl, .inr (.inr ?_)⟩
    have hh : (_ : Option (List instr)) = some l'' := ‹_›
    simp only [bind, Option.bind_eq_some_iff, Option.some.injEq] at hh
    destr; subst_vars
    have hk := ‹intToNat _ = some _›
    have hd := ‹«$data» z' y = some _›
    have hbt := ‹(_ : datainst).BYTES[_]? = some _›
    have hia := ‹«$iadd_» («$size» _) _ _ = some _›
    have hib := ‹«$iadd_» 32 b _ = some _›
    have hma := ‹«$memarg0» = some _›
    simp [«$memarg0», uN.«%».ok?, intToNat] at hma; subst hma
    refine ⟨_, _, _, _, succ_of_intToNat hk, segBytes_get hd hbt, hia, hib, ?_⟩
    have e : ∀ u : uN 32, uN.«%» u.1 = u := fun u => by cases u; rfl
    simp only [e]; rfl

theorem not_else193_mi {z : state} {x y : idx} {i j : num_ .I32} {n : Nat}
    (h1 : uval i + n ≤ (mbytes z x).length) (h2 : uval j + n ≤ (segBytes z y).length) :
    ¬ «Step_read.else193» (.«%;%» z [.CONST (addrtype.to_numtype .I32) i, .CONST .I32 j, .CONST .I32 (uN.«%» n),
      .«MEMORY.INIT» x y]) := by
  intro h
  generalize hc : config.«%;%» z [.CONST (addrtype.to_numtype .I32) i, .CONST .I32 j, .CONST .I32 (uN.«%» n),
      .«MEMORY.INIT» x y] = cf at h
  cases h
  all_goals (injection hc with e1 e2
             first
               | (have h' := congrArg List.getLast? e2; simp at h'; done)
               | (have h' := congrArg List.length e2; simp at h'; done)
               | (have h' := congrArg (fun l => instr.THROW_REF ∈ l) e2; simp at h'; done)
               | skip)
  · subst e1
    injection e2 with e3 e2; injection e3 with _ e3; cases e3
    injection e2 with e4 e2; injection e4 with _ e4; cases e4
    injection e2 with e5 e2; injection e5 with _ e5
    injection e5 with e5; subst e5
    injection e2 with e6 _; injection e6 with e7 e8; subst e7 e8
    have hh : (_ : Option Bool) = some true := ‹_›
    unfold mbytes segBytes at *
    cases i; cases j
    cases hm : «$mem» z x <;> cases hd : «$data» z y <;>
      simp [hm, hd, bind, Option.bind, uval] at hh h1 h2 <;> (try omega) <;> (rcases hh with hh | hh; exact absurd h1 (Nat.not_le.mpr hh); exact absurd h2 (Nat.not_le.mpr hh))
  · obtain ⟨h, -⟩ := List.cons.inj e2
    injection h with h'
    cases h' 

theorem not_else195_mi {z : state} {x y : idx} {i j : num_ .I32} {n : Nat}
    (h1 : uval i + n ≤ (mbytes z x).length) (h2 : uval j + n ≤ (segBytes z y).length) (hn : n ≠ 0) :
    ¬ «Step_read.else195» (.«%;%» z [.CONST (addrtype.to_numtype .I32) i, .CONST .I32 j, .CONST .I32 (uN.«%» n),
      .«MEMORY.INIT» x y]) := by
  intro h
  generalize hc : config.«%;%» z [.CONST (addrtype.to_numtype .I32) i, .CONST .I32 j, .CONST .I32 (uN.«%» n),
      .«MEMORY.INIT» x y] = cf at h
  cases h
  all_goals (injection hc with e1 e2
             first
               | (have h' := congrArg List.getLast? e2; simp at h'; done)
               | (have h' := congrArg List.length e2; simp at h'; done)
               | (have h' := congrArg (fun l => instr.THROW_REF ∈ l) e2; simp at h'; done)
               | skip)
  · subst e1
    injection e2 with e3 e2; injection e3 with _ e3; cases e3
    injection e2 with e4 e2; injection e4 with _ e4; cases e4
    injection e2 with e5 e2; injection e5 with _ e5
    injection e5 with e5; subst e5
    injection e2 with e6 _; injection e6 with e7 e8; subst e7 e8
    have hh : (_ : Option Bool) = some true := ‹_›
    unfold mbytes segBytes at *
    cases i; cases j
    cases hm : «$mem» z x <;> cases hd : «$data» z y <;>
      simp [hm, hd, bind, Option.bind, uval] at hh h1 h2 <;> (try omega) <;> (rcases hh with hh | hh; exact absurd h1 (Nat.not_le.mpr hh); exact absurd h2 (Nat.not_le.mpr hh))
  · obtain ⟨h, -⟩ := List.cons.inj e2
    injection h with h'
    cases h'
  · subst e1
    injection e2 with e3 e2
    injection e2 with e4 e2
    injection e2 with e5 e2; injection e5 with _ e5
    injection e5 with e5; subst e5
    exact hn (of_decide_eq_true ‹decide (_ = 0) = true›)
  · obtain ⟨h, -⟩ := List.cons.inj e2
    injection h with h'
    cases h'

/-! ### 덮어쓰기의 합성 -/

theorem splice_nil {l : List byte} {ea : Nat} (h : ea ≤ l.length) : splice l ea [] = l := by
  simp [splice, h]

theorem splice_cons {l : List byte} {ea : Nat} {b : byte} {bs : List byte} (h : ea + 1 + bs.length ≤ l.length) :
    splice (splice l ea [b]) (ea + 1) bs = splice l ea (b :: bs) := by
  obtain ⟨A, R0, rfl, hA⟩ : ∃ A R, l = A ++ R ∧ A.length = ea :=
    ⟨l.take ea, l.drop ea, by simp, by simp; omega⟩
  subst hA
  cases R0 with
  | nil => simp at h; omega
  | cons c R =>
    simp only [List.length_append, List.length_cons] at h
    have e1 : splice (A ++ c :: R) A.length [b] = A ++ b :: R := by
      rw [splice_in (by simp)]; simp
    rw [e1, splice_in (by simp; omega), splice_in (by simp; omega)]
    have e2 : A.length + 1 = (A ++ [b]).length := by simp
    rw [show A ++ b :: R = (A ++ [b]) ++ R by simp, e2, List.take_left' rfl, List.length_cons]
    rw [show A.length + (bs.length + 1) = A.length + 1 + bs.length by omega]
    simp only [List.drop_append, List.length_append, List.length_cons]
    rw [show A.length + 1 + bs.length - A.length = bs.length + 1 by omega]
    simp
    omega

theorem memSet_nil {z : state} {x : idx} {ea : Nat} (h : ea ≤ (mbytes z x).length) : memSet z x ea [] = z := by
  cases z with
  | «%;%» S F =>
  cases x with
  | «%» k =>
  unfold mbytes «$mem» at h
  unfold memSet smemSet
  simp only [«$fof», «$frame», «$sof», «$store», uval, bind, Option.bind] at h ⊢
  cases ha : F.MODULE.MEMS[k]? with
  | none => rfl
  | some a =>
    simp only [ha] at h ⊢
    cases hmi : S.MEMS[a]? with
    | none => rfl
    | some mi =>
      simp only [hmi] at h ⊢
      rw [splice_nil h]
      have hlt : a < S.MEMS.length := (List.getElem?_eq_some_iff.mp hmi).1
      have hm : S.MEMS[a] = mi := by simpa [hlt] using hmi
      have e : S.MEMS.set a { mi with BYTES := mi.BYTES } = S.MEMS := by
        rw [show ({ mi with BYTES := mi.BYTES } : meminst) = mi from rfl, ← hm]; simp
      rw [e]

theorem memSet_cons {z : state} {x : idx} {ea : Nat} {b : byte} {bs : List byte}
    (h : ea + 1 + bs.length ≤ (mbytes z x).length) :
    memSet (memSet z x ea [b]) x (ea + 1) bs = memSet z x ea (b :: bs) := by
  cases z with
  | «%;%» S F =>
  cases x with
  | «%» k =>
  unfold mbytes «$mem» at h
  unfold memSet smemSet
  simp only [«$fof», «$frame», «$sof», «$store», uval, bind, Option.bind] at h ⊢
  cases ha : F.MODULE.MEMS[k]? with
  | none => rfl
  | some a =>
    simp only [ha] at h ⊢
    cases hmi : S.MEMS[a]? with
    | none => simp [hmi]
    | some mi =>
      simp only [hmi] at h ⊢
      have hlt : a < S.MEMS.length := (List.getElem?_eq_some_iff.mp hmi).1
      simp [List.getElem?_set_self hlt, splice_cons h]

theorem smemSet_DATAS (S : store) (m : moduleinst) (x : idx) (ea : Nat) (bs : List byte) :
    (smemSet S m x ea bs).DATAS = S.DATAS := by
  unfold smemSet; split <;> (try split) <;> rfl

theorem segBytes_memSet {z : state} {x y : idx} {ea : Nat} {bs : List byte} :
    segBytes (memSet z x ea bs) y = segBytes z y := by
  cases z with
  | «%;%» S F =>
  unfold segBytes «$data» memSet
  simp only [«$fof», «$frame», «$sof», «$store», smemSet_DATAS]

/-! ### `memory.init` 스텝 -/

theorem uok32 {m : Nat} (h : m < 2 ^ 32) : @uN.«%».ok? 32 m = some (uN.«%» m) := by
  have h' : m ≤ 4294967295 := by omega
  simp [uN.«%».ok?, intToNat, Option.bind, h']

theorem iadd1 {i : Nat} (h : i + 1 < 2 ^ 32) : «$iadd_» 32 (uN.«%» i) (uN.«%» 1) = some (uN.«%» (i + 1)) := by
  have h' : i + 1 ≤ 4294967295 := by omega
  simp [«$iadd_», natMod, uN.«%».ok?, intToNat, Option.bind, Nat.mod_eq_of_lt h, h']

theorem st8_wf : storeop_.wf .I32 st8 := storeop_.inst0.wf.«%» (sz.wf.«%» (by decide)) (by decide)

theorem ma0_wf : memarg.wf ma0 := by
  constructor <;> (show uN.wf _ _; exact uN.wf.«%» (by simp [intToNat, Option.bind]))

theorem step_mi_zero {z : state} {x y : idx} {i j : Nat} (hz : state.wf z) (hi : i < 2 ^ 32) (hj : j < 2 ^ 32)
    (hx : idx.wf x) (hy : idx.wf y) (h1 : i ≤ (mbytes z x).length) (h2 : j ≤ (segBytes z y).length) :
    Step (.«%;%» z [.CONST .I32 (uN.«%» i), .CONST .I32 (uN.«%» j), .CONST .I32 (uN.«%» 0), .«MEMORY.INIT» x y])
      (.«%;%» z []) := by
  refine «Base.MEMORY.INIT.sound» (.«r_memory.init-zero_I32» (by simp [uok32]) hz (u32wf _ hi) (u32wf _ hj) hx hy
    (not_else193_mi (by simpa [uval] using h1) (by simpa [uval] using h2)) (by decide) hz ?_ (by simp))
  intro v hv
  simp only [cfgL, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact instr.wf.CONST (u32wf _ hi)
  · exact instr.wf.CONST (u32wf _ hj)
  · exact instr.wf.CONST (u32wf _ (by decide))
  · exact instr.wf.«MEMORY.INIT» hx hy

theorem data_of_segBytes {z : state} {y : idx} {j : Nat} {bt : byte} (h : (segBytes z y)[j]? = some bt) :
    ∃ di, «$data» z y = some di ∧ di.BYTES[j]? = some bt := by
  unfold segBytes at h
  cases hd : «$data» z y with
  | none => simp [hd] at h
  | some di => exact ⟨di, rfl, by simpa [hd] using h⟩

theorem data_bytes_lt {z : state} {y : idx} (hz : state.wf z) : ∀ b ∈ segBytes z y, bval b < 256 := by
  intro b hb
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hb
  obtain ⟨di, hd, hdb⟩ := data_of_segBytes hj
  cases hz with
  | «%;%» hs _ =>
    rename_i S f
    cases hs with
    | mk _ _ _ _ _ hds =>
      unfold «$data» at hd
      simp only [«$fof», «$frame», «$sof», «$store», bind, Option.bind_eq_some_iff, Option.some.injEq,
        exists_eq_right] at hd
      obtain ⟨a, -, hda⟩ := hd
      have hw := hds di (List.mem_of_getElem? hda)
      cases hw with
      | mk hbw =>
        have := hbw b (List.mem_of_getElem? hdb)
        cases this with
        | «%» h => simp [bval] at h ⊢; omega

theorem step_mi_succ {z : state} {x y : idx} {i j k : Nat} {bt : byte} (hz : state.wf z)
    (hi : i + k + 1 < 2 ^ 32) (hj : j + k + 1 < 2 ^ 32)
    (hx : idx.wf x) (hy : idx.wf y) (h1 : i + k + 1 ≤ (mbytes z x).length) (h2 : j + k + 1 ≤ (segBytes z y).length)
    (hbt : (segBytes z y)[j]? = some bt) :
    Step (.«%;%» z [.CONST .I32 (uN.«%» i), .CONST .I32 (uN.«%» j), .CONST .I32 (uN.«%» (k + 1)),
        .«MEMORY.INIT» x y])
      (.«%;%» z [.CONST .I32 (uN.«%» i), .CONST .I32 (uN.«%» (bval bt)), .STORE .I32 (some st8) x ma0,
        .CONST .I32 (uN.«%» (i + 1)), .CONST .I32 (uN.«%» (j + 1)), .CONST .I32 (uN.«%» k), .«MEMORY.INIT» x y]) := by
  have hb256 : bval bt < 256 := data_bytes_lt hz bt (List.mem_of_getElem? hbt)
  obtain ⟨di, hd, hdb⟩ := data_of_segBytes hbt
  have hjl : j < di.BYTES.length := (List.getElem?_eq_some_iff.mp hdb).1
  refine «Base.MEMORY.INIT.sound» (.«r_memory.init-succ_I32» ?_ (by simp [uok32 (show k + 1 < 2 ^ 32 by omega)])
    hz (u32wf _ (by omega)) (u32wf _ (by omega)) hx hy ?_
    (not_else195_mi (by simp [uval]; omega) (by simp [uval]; omega) (by omega)) hz ?_ ?_)
  · cases bt with
    | «%» bv =>
    simp only [bval] at hb256
    have hb' : bv ≤ 4294967295 := by omega
    have hi' : i ≤ 4294967295 := by omega
    have hi1 : i + 1 ≤ 4294967295 := by omega
    have hj1 : j + 1 ≤ 4294967295 := by omega
    have hk' : k ≤ 4294967295 := by omega
    have e1 : «$iadd_» («$size» (addrtype.to_numtype .I32)) (uN.«%» i) (uN.«%» 1) = some (uN.«%» (i + 1)) :=
      iadd1 (by omega)
    simp [hd, hdb, bind, Option.bind, uok32 (show bv < 2 ^ 32 by omega), uok32 (show i < 2 ^ 32 by omega),
      uok32 (show (1 : Nat) < 2 ^ 32 by decide), e1, iadd1 (show j + 1 < 2 ^ 32 by omega),
      uok32 (show i + 1 < 2 ^ 32 by omega), uok32 (show k < 2 ^ 32 by omega), intToNat, «$memarg0»,
      uok32 (show (0 : Nat) < 2 ^ 32 by decide), sz.«%».ok?, storeop_.inst0.«%».ok?, «$sizenn», uN.«%».ok?,
      hb', hi', hi1, hj1, hk', «$size», Inn.to_numtype, addrtype.to_numtype, iadd1 (show i + 1 < 2 ^ 32 by omega)]
    rfl
  · simp [hd, bind, Option.bind, uval, hjl]
  · intro v hv
    simp only [cfgL, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact instr.wf.CONST (u32wf _ (by omega))
    · exact instr.wf.CONST (u32wf _ (by omega))
    · exact instr.wf.CONST (u32wf _ (by omega))
    · exact instr.wf.«MEMORY.INIT» hx hy
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact instr.wf.CONST (u32wf _ (by omega))
    · exact instr.wf.CONST (u32wf _ (by omega))
    · exact instr.wf.STORE (by intro w hw; cases hw; exact st8_wf) hx ma0_wf
    · exact instr.wf.CONST (u32wf _ (by omega))
    · exact instr.wf.CONST (u32wf _ (by omega))
    · exact instr.wf.CONST (u32wf _ (by omega))
    · exact instr.wf.«MEMORY.INIT» hx hy

theorem take_drop_succ {d : List byte} {j k : Nat} {bt : byte} (h : d[j]? = some bt) :
    (d.drop j).take (k + 1) = bt :: (d.drop (j + 1)).take k := by
  have hj : j < d.length := (List.getElem?_eq_some_iff.mp h).1
  have hb : d[j] = bt := by simpa [hj] using h
  rw [List.drop_eq_getElem_cons hj, hb]; rfl

theorem iadd1_inv {i : Nat} {a' : iN 32} (hi : i + 1 < 2 ^ 32)
    (h : «$iadd_» 32 (uN.«%» i) (uN.«%» 1) = some a') : a' = uN.«%» (i + 1) := by
  rw [iadd1 hi] at h; exact (Option.some.inj h).symm

/-- **`memory.init` 전체**: 경계 안이면 세그먼트의 `[j, j+n)`을 메모리 `[i, i+n)`에 덮어쓴 상태로 넘어간다 -/
theorem wp_memory_init_run {R : Foot} {Φ : state → List instr → Prop} {x y : idx}
    (hR : ∀ s s', R.keep s s') (hA : ∀ y, R.acc y) (hx : idx.wf x) (hy : idx.wf y) :
    ∀ (n : Nat) {z : state} {vals : List val} {rest : List instr} {i j : Nat},
      state.wf z → (∀ v ∈ vals, val.wf v) → WfL rest →
      i + n < 2 ^ 32 → j + n < 2 ^ 32 → i + n ≤ (mbytes z x).length → j + n ≤ (segBytes z y).length →
      WPK R Φ (memSet z x i (((segBytes z y).drop j).take n)) (vals.map val.to_instr ++ rest) →
      WPK R Φ z (vals.map val.to_instr ++ [.CONST .I32 (uN.«%» i), .CONST .I32 (uN.«%» j), .CONST .I32 (uN.«%» n)] ++
        [.«MEMORY.INIT» x y] ++ rest) := by
  intro n
  induction n with
  | zero =>
    intro z vals rest i j hz hvals hrest hi hj h1 h2 hk
    have hz0 : memSet z x i (((segBytes z y).drop j).take 0) = z := by simpa using memSet_nil (by omega)
    rw [hz0] at hk
    refine wp_base hz (allVal_append.mpr ⟨allVal_map _, by simp [AllVal, isValI]⟩)
      (wfL_append.mpr ⟨wfL_vals hvals, by simp [WfL, instr.wf.CONST (u32wf _ (show i < 2 ^ 32 by omega)),
        instr.wf.CONST (u32wf _ (show j < 2 ^ 32 by omega)), instr.wf.CONST (u32wf _ (show 0 < 2 ^ 32 by decide))]⟩)
      rfl (by simp) (by simp) (instr.wf.«MEMORY.INIT» hx hy) hrest ?_ ?_
    · refine ⟨_, vals.map val.to_instr, ?_, hz, wfL_vals hvals⟩
      have := step_ctxt (is1 := []) hz hvals
        (by intro w hw; simp at hw
            rcases hw with rfl | rfl | rfl | rfl
            · exact instr.wf.CONST (u32wf _ (show i < 2 ^ 32 by omega))
            · exact instr.wf.CONST (u32wf _ (show j < 2 ^ 32 by omega))
            · exact instr.wf.CONST (u32wf _ (by decide))
            · exact instr.wf.«MEMORY.INIT» hx hy)
        (by simp) hz (by simp) (step_mi_zero hz (show i < 2 ^ 32 by omega) (show j < 2 ^ 32 by omega) hx hy
          (by omega) (by omega))
      simpa using this
    · intro W V2 z' l'' hV hb'
      obtain ⟨rfl, rfl, h⟩ := base_memory_init hV hb'
      have hW : vals.map val.to_instr = W := List.append_cancel_right hV
      subst hW
      rcases h with ⟨rfl, hc⟩ | ⟨-, rfl⟩ | ⟨k, bt, a', b', hk0, -⟩
      · simp [uval] at hc; omega
      · exact ⟨keep_refl _, by simpa using hk⟩
      · simp [uval] at hk0
  | succ k ih =>
    intro z vals rest i j hz hvals hrest hi hj h1 h2 hk
    obtain ⟨bt, hbt⟩ : ∃ bt, (segBytes z y)[j]? = some bt :=
      ⟨(segBytes z y)[j]'(by omega), List.getElem?_eq_getElem (by omega)⟩
    have hb256 : bval bt < 256 := data_bytes_lt hz bt (List.mem_of_getElem? hbt)
    have hwi : ∀ m, m < 2 ^ 32 → instr.wf (.CONST .I32 (uN.«%» m)) := fun m hm => instr.wf.CONST (u32wf _ hm)
    have hws : instr.wf (.STORE .I32 (some st8) x ma0) := instr.wf.STORE (by intro w hw; cases hw; exact st8_wf) hx ma0_wf
    refine wp_base hz (allVal_append.mpr ⟨allVal_map _, by simp [AllVal, isValI]⟩)
      (wfL_append.mpr ⟨wfL_vals hvals, by simp [WfL, hwi i (by omega), hwi j (by omega), hwi (k + 1) (by omega)]⟩)
      rfl (by simp) (by simp) (instr.wf.«MEMORY.INIT» hx hy) hrest ?_ ?_
    · refine ⟨_, vals.map val.to_instr ++ [.CONST .I32 (uN.«%» i), .CONST .I32 (uN.«%» (bval bt)),
        .STORE .I32 (some st8) x ma0, .CONST .I32 (uN.«%» (i + 1)), .CONST .I32 (uN.«%» (j + 1)),
        .CONST .I32 (uN.«%» k), .«MEMORY.INIT» x y], ?_, hz, ?_⟩
      · have := step_ctxt (is1 := []) hz hvals
          (by intro w hw; simp at hw
              rcases hw with rfl | rfl | rfl | rfl
              · exact hwi i (by omega)
              · exact hwi j (by omega)
              · exact hwi (k + 1) (by omega)
              · exact instr.wf.«MEMORY.INIT» hx hy)
          (by simp) hz
          (by intro w hw; simp at hw
              rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact hwi i (by omega)
              · exact hwi _ (by omega)
              · exact hws
              · exact hwi (i + 1) (by omega)
              · exact hwi (j + 1) (by omega)
              · exact hwi k (by omega)
              · exact instr.wf.«MEMORY.INIT» hx hy)
          (step_mi_succ hz (by omega) (by omega) hx hy (by omega) (by omega) hbt)
        simpa using this
      · refine wfL_append.mpr ⟨wfL_vals hvals, ?_⟩
        simp [WfL, hwi i (by omega), hwi _ (show bval bt < 2 ^ 32 by omega), hws, hwi (i + 1) (by omega),
          hwi (j + 1) (by omega), hwi k (by omega), instr.wf.«MEMORY.INIT» hx hy]
    · intro W V2 z' l'' hV hb'
      obtain ⟨rfl, hzz, h⟩ := base_memory_init hV hb'
      subst z'
      have hW : vals.map val.to_instr = W := List.append_cancel_right hV
      subst hW
      rcases h with ⟨rfl, hc⟩ | ⟨hc, -⟩ | ⟨k', bt', a', b', hk0, hbt', ha', hb'', rfl⟩
      · simp [uval] at hc; omega
      · simp [uval] at hc
      · simp only [uval, Nat.add_right_cancel_iff] at hk0
        subst hk0
        simp only [uval] at hbt'; rw [hbt] at hbt'; cases hbt'
        simp only [uval] at ha'
        obtain rfl := iadd1_inv (by omega) ha'
        obtain rfl := iadd1_inv (by omega) hb''
        refine ⟨.inr (hR _ _), ?_⟩
        have hb1 : i + uval ma0.OFFSET + 1 ≤ (mbytes z x).length := by simp [uval]; omega
        have hbv : (byte.«%» (bval bt)) = bt := by cases bt; rfl
        have hz1 : state.wf (memSet z x i [bt]) := memSet_wf hz (by simpa using hb256) (by simp; omega)
        have hrest' : WfL ([.CONST .I32 (uN.«%» (i + 1)), .CONST .I32 (uN.«%» (j + 1)), .CONST .I32 (uN.«%» k)] ++
            [.«MEMORY.INIT» x y] ++ rest) := by
          simp [WfL, hwi (i + 1) (by omega), hwi (j + 1) (by omega), hwi k (by omega),
            instr.wf.«MEMORY.INIT» hx hy]
          exact hrest
        have hk' : WPK R Φ (memSet z x (i + uval ma0.OFFSET) [byte.«%» (bval bt)])
            (vals.map val.to_instr ++ ([.CONST .I32 (uN.«%» (i + 1)), .CONST .I32 (uN.«%» (j + 1)),
              .CONST .I32 (uN.«%» k)] ++ [.«MEMORY.INIT» x y] ++ rest)) := by
          simp only [uval, Nat.add_zero, hbv]
          have := ih hz1 hvals hrest (i := i + 1) (j := j + 1) (by omega) (by omega) (by simp; omega)
            (by rw [segBytes_memSet]; omega) (by
              rw [segBytes_memSet, memSet_cons (by simp; omega), ← take_drop_succ hbt]
              exact hk)
          simpa using this
        have key := wp_store8 hz hvals hrest' (by omega) hb256 hx ma0_wf hb1 (hA _) (.inr (hR _ _)) hk'
        simp only [List.append_assoc, List.cons_append, List.nil_append] at key ⊢
        exact key

/-! ## `data.drop` -/

/-- 데이터 세그먼트 `y`를 비운 상태 -/
def sdataDrop (S : store) (m : moduleinst) (y : idx) : store :=
  match m.DATAS[y.1]? with
  | some a => { S with DATAS := S.DATAS.set a { BYTES := [] } }
  | none => S

@[simp, wpe_keep] theorem sdataDrop_FUNCS (S : store) (m : moduleinst) (y : idx) :
    (sdataDrop S m y).FUNCS = S.FUNCS := by
  unfold sdataDrop; split <;> rfl

def dataDrop (z : state) (y : idx) : state :=
  match z with
  | .«%;%» S F => .«%;%» (sdataDrop S F.MODULE y) F

theorem with_data_eq {z : state} {y : idx} (h : («$data» z y).isSome) :
    «$with_data» z y [] = some (dataDrop z y) := by
  cases z with
  | «%;%» S F =>
  unfold «$data» at h
  unfold «$with_data» dataDrop sdataDrop
  simp only [«$fof», «$frame», «$sof», «$store», bind, Option.bind] at h ⊢
  cases ha : F.MODULE.DATAS[y.1]? with
  | none => simp [ha] at h
  | some a =>
    simp only [ha] at h ⊢
    cases hd : S.DATAS[a]? with
    | none => simp [hd] at h
    | some di => simp [listModify, hd]

theorem dataDrop_wf {z : state} {y : idx} (hz : state.wf z) : state.wf (dataDrop z y) := by
  cases z with
  | «%;%» S F =>
  cases hz with
  | «%;%» hS hF =>
  refine state.wf.«%;%» ?_ hF
  unfold sdataDrop
  split
  · cases S with
    | mk t g ms tb fs ds es ss as xs =>
    cases hS with
    | mk h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
    refine store.wf.mk h0 h1 h2 h3 h4 ?_ h6 h7 h8 h9
    intro d hd
    rcases List.mem_or_eq_of_mem_set hd with hd | rfl
    · exact h5 d hd
    · exact datainst.wf.mk (by simp)
  · exact hS

@[simp] theorem mbytes_dataDrop (z : state) (x y : idx) : mbytes (dataDrop z y) x = mbytes z x := by
  cases z with
  | «%;%» S F =>
  have e : (sdataDrop S F.MODULE y).MEMS = S.MEMS := by unfold sdataDrop; split <;> rfl
  unfold dataDrop mbytes «$mem»; simp only [«$fof», «$frame», «$sof», «$store», e]

theorem segBytes_dataDrop_ne {S : store} {F : frame} {y y' : idx} (h : F.MODULE.DATAS[y.1]? ≠ F.MODULE.DATAS[y'.1]?) :
    segBytes (dataDrop (.«%;%» S F) y) y' = segBytes (.«%;%» S F) y' := by
  unfold dataDrop sdataDrop segBytes «$data»
  simp only [«$fof», «$frame», «$sof», «$store», bind, Option.bind]
  cases ha : F.MODULE.DATAS[y.1]? with
  | none => rfl
  | some a =>
    rw [ha] at h
    cases hb : F.MODULE.DATAS[y'.1]? with
    | none => rfl
    | some b =>
      rw [hb] at h
      have hab : a ≠ b := fun e => h (by rw [e])
      simp [List.getElem?_set_ne hab]

theorem step_data_drop {z : state} {y : idx} (hz : state.wf z) (hy : idx.wf y) (h : («$data» z y).isSome) :
    Step (.«%;%» z [.«DATA.DROP» y]) (.«%;%» (dataDrop z y) []) :=
  «Base.DATA.DROP.sound» (.«s_data.drop» (by simp [with_data_eq h, bind, Option.bind]) hz hy)

theorem wp_memory_init_e {R : Foot} {Φ : state → List instr → Prop} {S : store} {F : frame}
    {V rest : List instr} {x y : idx} {i j n : Nat} (hR : ∀ s s', R.keep s s') (hA : ∀ y, R.acc y)
    (hops : V.drop (V.length - 3) = [.CONST .I32 (uN.«%» i), .CONST .I32 (uN.«%» j), .CONST .I32 (uN.«%» n)])
    (hz : state.wf (.«%;%» S F)) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest)
    (hx : idx.wf x) (hy : idx.wf y)
    (hi : i + n < 2 ^ 32) (hj : j + n < 2 ^ 32)
    (h1 : i + n ≤ (smbytes S F.MODULE x).length) (h2 : j + n ≤ (segBytes (.«%;%» S F) y).length)
    (hk : state.wf (.«%;%» (smemSet S F.MODULE x i (((segBytes (.«%;%» S F) y).drop j).take n)) F) →
      WPK R Φ (.«%;%» (smemSet S F.MODULE x i (((segBytes (.«%;%» S F) y).drop j).take n)) F)
        (V.take (V.length - 3) ++ rest)) :
    WPK R Φ (.«%;%» S F) (V ++ [.«MEMORY.INIT» x y] ++ rest) := by
  have e := Jeongbon.Elab.take_drop_eq hops
  have hVa' : AllVal (V.take (V.length - 3)) := fun v hv => hVa v (List.mem_of_mem_take hv)
  obtain ⟨vals, e2, hvals⟩ := vals_of_allVal hVa' (Jeongbon.Elab.wfL_take hV _)
  rw [e2] at e hk; rw [e]
  have hrun := wp_memory_init_run (R := R) (Φ := Φ) (x := x) (y := y)
    hR hA hx hy n
    (z := .«%;%» S F) (vals := vals) (rest := rest) (i := i) (j := j) hz hvals hrest hi hj
    (by simpa [mbytes_mk] using h1) h2
  have hz' : state.wf (memSet (.«%;%» S F) x i (((segBytes (.«%;%» S F) y).drop j).take n)) := by
    have hb : ∀ b ∈ (((segBytes (.«%;%» S F) y).drop j).take n), bval b < 256 := by
      intro b hb
      have hb2 : b ∈ segBytes (.«%;%» S F) y := List.mem_of_mem_drop (List.mem_of_mem_take hb)
      exact data_bytes_lt hz b hb2
    exact memSet_wf hz hb (by simp; omega)
  exact hrun (hk hz')

theorem wp_data_drop {R : Foot} {Φ : state → List instr → Prop} {z : state} {vals : List val}
    {rest : List instr} {y : idx} (hR : ∀ s s', R.keep s s')
    (hz : state.wf z) (hvals : ∀ v ∈ vals, val.wf v) (hrest : WfL rest) (hy : idx.wf y) (h : («$data» z y).isSome)
    (hk : WPK R Φ (dataDrop z y) (vals.map val.to_instr ++ rest)) :
    WPK R Φ z (vals.map val.to_instr ++ [.«DATA.DROP» y] ++ rest) := by
  refine wp_base hz (allVal_map _) (wfL_vals hvals) rfl (by simp) (by simp) (instr.wf.«DATA.DROP» hy) hrest ?_ ?_
  · refine ⟨dataDrop z y, vals.map val.to_instr, ?_, dataDrop_wf hz, wfL_vals hvals⟩
    have := step_ctxt (is1 := []) hz hvals (by intro w hw; simp at hw; subst hw; exact instr.wf.«DATA.DROP» hy)
      (by simp) (dataDrop_wf hz) (by simp) (step_data_drop hz hy h)
    simpa using this
  · intro W V2 z' l'' hV hb'
    change «Base.DATA.DROP» _ _ at hb'
    generalize hc : config.«%;%» z (V2 ++ [instr.«DATA.DROP» y]) = cf at hb'
    generalize hc' : config.«%;%» z' l'' = cf' at hb'
    cases hb'
    injection hc with e1 e2; subst e1
    have hV2 : V2 = [] := by
      have := congrArg List.length e2; simpa using this
    subst hV2
    simp at e2; subst e2
    simp only [List.append_nil] at hV; subst hV
    have hw : (_ : Option config) = some _ := ‹_›
    rw [with_data_eq h] at hw
    simp [bind, Option.bind] at hw
    rw [← hw] at hc'; injection hc' with e3 e4; subst e3 e4
    exact ⟨.inr (hR _ _), by simpa using hk⟩

/-- 엘라보레이터 꼴의 `data.drop` -/
theorem wp_data_drop_e {R : Foot} {Φ : state → List instr → Prop} {S : store} {F : frame}
    {V rest : List instr} {y : idx} (hR : ∀ s s', R.keep s s')
    (hz : state.wf (.«%;%» S F)) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest)
    (hy : idx.wf y) (h : («$data» (.«%;%» S F) y).isSome)
    (hk : state.wf (dataDrop (.«%;%» S F) y) →
      WPK R Φ (dataDrop (.«%;%» S F) y) (V ++ rest)) :
    WPK R Φ (.«%;%» S F) (V ++ [.«DATA.DROP» y] ++ rest) := by
  obtain ⟨vals, rfl, hvals⟩ := vals_of_allVal hVa hV
  exact wp_data_drop (R := R) (Φ := Φ) hR hz hvals hrest hy h (hk (dataDrop_wf hz))

end

end Jeongbon.Rules
