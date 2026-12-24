import Jeongbon.Rules.Gen
import Jeongbon.Rules.Bytes

/-!
# 선형 메모리 규칙 (무신뢰, design.md 8.8 단계 3)

메모리는 배열 이론으로 다룬다. 기호 상태의 꼴 `S ; 프레임`을 지키도록 저장은 저장소만 바꾸는
`smemSet`으로 쓴다.
- `mbytes z x`: 메모리 `x`의 바이트 (없으면 빈 목록).
- `ld32 z x ea`: `ea`부터 4바이트를 낮은 바이트부터 읽은 수.
- `memSet z x ea bs`: `ea`부터 `bs`로 덮어쓴 상태 (프레임은 그대로).
읽기-쓰기 보조정리(`ld32_set_same`, `ld32_set_disj`)가 분리 논리의 틀 규칙 노릇을 한다:
겹치지 않는 구간의 값은 저장 뒤에도 그대로다.
-/

set_option linter.unusedSectionVars false

namespace Jeongbon.Rules
open Jeongbon.Wasm Jeongbon.Logic

theorem rat_div8 (k : Nat) : ratDiv ((8 * k : Nat) : Rat) ((8 : Nat) : Rat) = some ((k : Nat) : Rat) := by
  unfold ratDiv; simp; rw [Rat.mul_comm]; exact Rat.mul_div_cancel (by decide)
theorem rat_toNat (k : Nat) : ratToNat ((k : Nat) : Rat) = some k := by
  simp [ratToNat, ratToInt, intToNat]

theorem size_bytes_i32 :
    (ratDiv (((«$size» numtype.I32 : Nat) : Rat)) (((8 : Nat) : Nat) : Rat) >>= fun v1 => ratToNat v1) = some 4 := by
  rw [show «$size» numtype.I32 = 8 * 4 from rfl, rat_div8]; exact rat_toNat 4

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]

theorem base_load_i32 {z z' : state} {x : idx} {ao : memarg} {V2 l'' W Vp : List instr} {a : num_ .I32}
    (hV : Vp ++ [.CONST .I32 a] = W ++ V2)
    (hb : BaseOf (.LOAD .I32 none x ao) (.«%;%» z (V2 ++ [.LOAD .I32 none x ao])) (.«%;%» z' l'')) :
    V2 = [.CONST .I32 a] ∧ z' = z ∧
      ((∃ c : num_ .I32, num_.wf .I32 c ∧
          ((((«$mem» z x) >>= fun v2 => some v2.BYTES) >>= fun v3 =>
            listSlice v3 (uval a + uval ao.OFFSET) 4) = some («$nbytes_» .I32 c)) ∧ l'' = [.CONST .I32 c]) ∨
       (l'' = [.TRAP] ∧ ∃ mi, «$mem» z x = some mi ∧ mi.BYTES.length < uval a + uval ao.OFFSET + 4)) := by
  change «Base.LOAD» _ _ at hb
  generalize hc : config.«%;%» z (V2 ++ [instr.LOAD .I32 none x ao]) = c at hb
  generalize hc' : config.«%;%» z' l'' = c' at hb
  cases hb
  all_goals (injection hc' with e3 e4; injection hc with e1 e2; subst e1 e3 e4
             obtain ⟨rfl, hl⟩ := snoc_inv (show V2 ++ _ = [_] ++ [_] from e2)
             obtain ⟨-, ha⟩ := snoc_inv hV
             cases hl <;> cases ha)
  · refine ⟨rfl, rfl, .inr ⟨rfl, ?_⟩⟩
    rename_i hh _ _
    rw [show «$size» numtype.I32 = 8 * 4 from rfl, rat_div8] at hh
    cases a with
    | «%» n =>
      cases hm : («$mem» z' x) with
      | none => simp [hm, bind, Option.bind] at hh
      | some mi =>
        refine ⟨mi, rfl, ?_⟩
        cases ho : ao.OFFSET
        simp only [hm, ho, bind, Option.bind, Option.some.injEq, decide_eq_true_eq] at hh
        rw [← Rat.natCast_add, gt_iff_lt, Rat.natCast_lt_natCast] at hh
        simpa [uval] using hh
  · refine ⟨rfl, rfl, .inl ⟨_, ‹_›, ?_, rfl⟩⟩
    rename_i hh _ _
    rw [size_bytes_i32] at hh
    cases a with
    | «%» n =>
      cases hm : («$mem» z' x) with
      | none => simp [hm, bind, Option.bind] at hh
      | some mi =>
        simp only [hm, bind, Option.bind] at hh ⊢
        cases hs : listSlice mi.BYTES (n + uval ao.OFFSET) 4 with
        | none => cases ho : ao.OFFSET; simp [uval, ho] at hs; simp [ho, hs] at hh
        | some bs =>
          cases ho : ao.OFFSET; simp only [uval, ho] at hs ⊢; simp only [ho, hs] at hh
          simp at hh; rw [hh]; exact hs

theorem mem_bytes_lt {z : state} {x : idx} {mi : meminst} (hz : state.wf z) (hm : «$mem» z x = some mi) :
    ∀ b ∈ mi.BYTES, bval b < 256 := by
  cases hz with
  | «%;%» hs _ =>
    rename_i S f
    cases hs with
    | mk _ _ hms =>
      unfold «$mem» at hm
      simp only [bind, Option.bind_eq_some_iff, Option.some.injEq, exists_eq_right] at hm
      obtain ⟨a, -, hm⟩ := hm
      · have hmem : mi ∈ _ := List.mem_of_getElem? hm
        have hw := hms mi hmem
        cases hw with
        | mk _ hb =>
          intro b hbm
          have := hb b hbm
          cases this with
          | «%» h => simp [bval] at h ⊢; omega

theorem slice_some {l : List byte} {i n : Nat} (h : i + n ≤ l.length) :
    listSlice l i n = some ((l.drop i).take n) := by simp [listSlice, h]

theorem nbytes_i32 (c : num_ .I32) : «$nbytes_» .I32 c = leb 4 (uval c) := ibytes_leb 4 c

theorem load_val {bs : List byte} (hl : bs.length = 4) (hb : ∀ b ∈ bs, bval b < 256) :
    «$nbytes_» .I32 (uN.«%» (ldv bs) : num_ .I32) = bs := by
  rw [nbytes_i32]; show leb 4 (ldv bs) = bs; rw [← hl]; exact leb_ldv bs hb

theorem uval_mk {N : Nat} (n : Nat) : uval (uN.«%» n : uN N) = n := rfl

theorem u32wf_inv {k : Nat} (h : num_.wf .I32 (uN.«%» k : num_ .I32)) : k < 2 ^ 32 := by
  cases h with
  | «%» h => simp [intToNat, «$sizenn», «$size», Inn.to_numtype, Option.bind] at h; omega

theorem load_uniq {bs : List byte} {c : num_ .I32} (hc : num_.wf .I32 c) (h : «$nbytes_» .I32 c = bs) :
    c = uN.«%» (ldv bs) := by
  rw [nbytes_i32] at h; subst h
  cases c with
  | «%» k =>
    have hk := u32wf_inv hc
    simp only [uval, ldv_leb]
    congr; exact (Nat.mod_eq_of_lt (by simpa using hk)).symm

/-- 메모리에서 읽은 4바이트 -/
def rd32 (mi : meminst) (ea : Nat) : Nat := ldv ((mi.BYTES.drop ea).take 4)

theorem rd32_lt (mi : meminst) (ea : Nat) (hb : ∀ b ∈ mi.BYTES, bval b < 256) : rd32 mi ea < 2 ^ 32 := by
  have := ldv_lt ((mi.BYTES.drop ea).take 4) (fun b h => hb b (List.mem_of_mem_drop (List.mem_of_mem_take h)))
  unfold rd32
  have hl : ((mi.BYTES.drop ea).take 4).length ≤ 4 := List.length_take_le _ _
  calc _ < 256 ^ ((mi.BYTES.drop ea).take 4).length := this
    _ ≤ 256 ^ 4 := Nat.pow_le_pow_right (by decide) hl
    _ = 2 ^ 32 := by decide

theorem step_load_i32 {z : state} {x : idx} {ao : memarg} {n : Nat} {mi : meminst}
    (hz : state.wf z) (hn : n < 2 ^ 32) (hx : idx.wf x) (hao : memarg.wf ao) (hm : «$mem» z x = some mi)
    (hb : n + uval ao.OFFSET + 4 ≤ mi.BYTES.length) :
    Step (.«%;%» z [.CONST .I32 (uN.«%» n), .LOAD .I32 none x ao])
      (.«%;%» z [.CONST .I32 (uN.«%» (rd32 mi (n + uval ao.OFFSET)))]) := by
  have hbl := mem_bytes_lt hz hm
  have hlt := rd32_lt mi (n + uval ao.OFFSET) hbl
  have hcw : num_.wf .I32 (uN.«%» (rd32 mi (n + uval ao.OFFSET)) : num_ .I32) := u32wf _ hlt
  have hnw : num_.wf (addrtype.to_numtype .I32) (uN.«%» n : num_ .I32) := u32wf _ hn
  refine «Base.LOAD.sound» (.«r_load-num-val_I32_I32» hz hnw hx hao hcw ?_ hz ?_ ?_)
  · rw [size_bytes_i32]
    have hsl := slice_some (l := mi.BYTES) (i := n + uval ao.OFFSET) (n := 4) (by omega)
    have hv := load_val (bs := (mi.BYTES.drop (n + uval ao.OFFSET)).take 4) (by simp; omega)
      (fun b h => hbl b (List.mem_of_mem_drop (List.mem_of_mem_take h)))
    cases ho : ao.OFFSET with
    | «%» o =>
      simp only [ho, uval] at hsl hv
      simp [hm, bind, Option.bind, hsl, rd32, ho, uval, hv]
  · intro v hv; simp only [cfgL, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact instr.wf.CONST hnw
    · exact instr.wf.LOAD (by simp) hx hao
  · intro v hv; simp at hv; subst hv; exact instr.wf.CONST hcw

/-- `i32.load`의 WP 규칙: 경계 안이면 그 4바이트를 읽은 값 -/
theorem wp_load_i32 {R : Foot} {Φ : state → List instr → Prop} {z : state} {vals : List val}
    {rest : List instr} {x : idx} {ao : memarg} {n : Nat} {mi : meminst}
    (hz : state.wf z) (hvals : ∀ v ∈ vals, val.wf v) (hrest : WfL rest) (hn : n < 2 ^ 32)
    (hx : idx.wf x) (hao : memarg.wf ao) (hm : «$mem» z x = some mi)
    (hb : n + uval ao.OFFSET + 4 ≤ mi.BYTES.length)
    (hA : AccOk R z x (n + uval ao.OFFSET) 4 false)
    (hk : WPK R Φ z (vals.map val.to_instr ++ [.CONST .I32 (uN.«%» (rd32 mi (n + uval ao.OFFSET)))] ++ rest)) :
    WPK R Φ z (vals.map val.to_instr ++ [.CONST .I32 (uN.«%» n)] ++ [.LOAD .I32 none x ao] ++ rest) := by
  have hnw : num_.wf .I32 (uN.«%» n : num_ .I32) := u32wf _ hn
  have hcw := u32wf _ (rd32_lt mi (n + uval ao.OFFSET) (mem_bytes_lt hz hm))
  have hwl : instr.wf (.LOAD .I32 none x ao) := instr.wf.LOAD (by simp) hx hao
  refine wp_base hz (allVal_append.mpr ⟨allVal_map _, by simp [AllVal, isValI]⟩)
    (wfL_append.mpr ⟨wfL_vals hvals, by simp [WfL, instr.wf.CONST hnw]⟩) rfl (by simp) (by simp) hwl hrest
    ?_ ?_ rfl (by intro y hy; simp only [fpI, fpP, effAddr_1', List.mem_singleton] at hy; subst hy; exact hA)
  · refine ⟨z, vals.map val.to_instr ++ [.CONST .I32 (uN.«%» (rd32 mi (n + uval ao.OFFSET)))], ?_, hz,
      wfL_append.mpr ⟨wfL_vals hvals, by simp [WfL, instr.wf.CONST hcw]⟩⟩
    have := step_ctxt (is1 := []) hz hvals
      (by intro v hv; simp at hv; rcases hv with rfl | rfl <;> first | exact instr.wf.CONST hnw | exact hwl) (by simp) hz
      (by intro v hv; simp at hv; subst hv; exact instr.wf.CONST hcw)
      (step_load_i32 hz hn hx hao hm hb)
    simpa using this
  · intro W V2 z' l'' hV hb'
    obtain ⟨rfl, rfl, h⟩ := base_load_i32 hV hb'
    obtain ⟨rfl, -⟩ := snoc_inv hV
    rcases h with ⟨c, hcw', hc, rfl⟩ | ⟨rfl, mi', hm', hlt⟩
    · rw [hm] at hc
      simp only [bind, Option.bind, uval_mk] at hc
      rw [slice_some hb, Option.some.injEq] at hc
      have := load_uniq hcw' hc.symm
      subst this
      exact ⟨keep_refl _, hk⟩
    · rw [hm] at hm'; cases hm'; simp only [uval_mk] at hlt; omega

/-! ## 상태 위의 메모리 보기 -/

/-- 메모리 `x`의 바이트 (없으면 빈 목록) -/
def mbytes (z : state) (x : idx) : List byte :=
  match «$mem» z x with
  | some mi => mi.BYTES
  | none => []

theorem mem_of_mbytes {z : state} {x : idx} (h : 0 < (mbytes z x).length) :
    ∃ mi, «$mem» z x = some mi ∧ mi.BYTES = mbytes z x := by
  unfold mbytes at *
  cases hm : «$mem» z x with
  | none => simp [hm] at h
  | some mi => exact ⟨mi, rfl, rfl⟩

/-- `ea`부터 4바이트를 낮은 바이트부터 읽은 수 -/
def ld32 (z : state) (x : idx) (ea : Nat) : Nat := ldv (((mbytes z x).drop ea).take 4)

/-- `i32.load` (메모리 보기 꼴) -/
theorem wp_load32 {R : Foot} {Φ : state → List instr → Prop} {z : state} {vals : List val}
    {rest : List instr} {x : idx} {ao : memarg} {n : Nat}
    (hz : state.wf z) (hvals : ∀ v ∈ vals, val.wf v) (hrest : WfL rest) (hn : n < 2 ^ 32)
    (hx : idx.wf x) (hao : memarg.wf ao) (hb : n + uval ao.OFFSET + 4 ≤ (mbytes z x).length)
    (hA : AccOk R z x (n + uval ao.OFFSET) 4 false)
    (hk : WPK R Φ z (vals.map val.to_instr ++ [.CONST .I32 (uN.«%» (ld32 z x (n + uval ao.OFFSET)))] ++ rest)) :
    WPK R Φ z (vals.map val.to_instr ++ [.CONST .I32 (uN.«%» n)] ++ [.LOAD .I32 none x ao] ++ rest) := by
  obtain ⟨mi, hm, hB⟩ := mem_of_mbytes (z := z) (x := x) (by omega)
  have e : rd32 mi (n + uval ao.OFFSET) = ld32 z x (n + uval ao.OFFSET) := by
    unfold rd32 ld32; rw [hB]
  exact wp_load_i32 hz hvals hrest hn hx hao hm (by rw [hB]; exact hb) hA (by rw [e]; exact hk)

/-! ## 저장 -/

/-- 바이트 목록의 `[ea, ea + |bs|)`를 `bs`로 바꾼다 (범위 밖이면 그대로) -/
def splice (l : List byte) (ea : Nat) (bs : List byte) : List byte :=
  if ea + bs.length ≤ l.length then l.take ea ++ bs ++ l.drop (ea + bs.length) else l

theorem splice_in {l : List byte} {ea : Nat} {bs : List byte} (h : ea + bs.length ≤ l.length) :
    splice l ea bs = l.take ea ++ bs ++ l.drop (ea + bs.length) := by simp [splice, h]

/-- 저장소에서 모듈 `m`의 메모리 `x`를 덮어쓴다 -/
def smemSet (S : store) (m : moduleinst) (x : idx) (ea : Nat) (bs : List byte) : store :=
  match m.MEMS[uval x]? with
  | some a =>
    match S.MEMS[a]? with
    | some mi => { S with MEMS := S.MEMS.set a { mi with BYTES := splice mi.BYTES ea bs } }
    | none => S
  | none => S

/-- 메모리 `x`의 `ea`부터 `bs`로 덮어쓴 상태 (프레임은 그대로) -/
def memSet (z : state) (x : idx) (ea : Nat) (bs : List byte) : state :=
  match z with
  | .«%;%» S F => .«%;%» (smemSet S F.MODULE x ea bs) F

@[simp] theorem splice_length (l : List byte) (ea : Nat) (bs : List byte) :
    (splice l ea bs).length = l.length := by
  unfold splice; split
  · simp; omega
  · rfl

theorem with_mem_eq {z : state} {x : idx} {ea : Nat} {bs : List byte}
    (hpos : 0 < bs.length) (h : ea + bs.length ≤ (mbytes z x).length) :
    «$with_mem» z x ea bs.length bs = some (memSet z x ea bs) := by
  cases z with
  | «%;%» S F =>
  cases x with
  | «%» k =>
  unfold mbytes «$mem» at h
  unfold «$with_mem» memSet smemSet
  simp only [«$fof», «$frame», «$sof», «$store», uval, bind, Option.bind] at h ⊢
  cases ha : F.MODULE.MEMS[k]? with
  | none => simp [ha] at h; obtain ⟨-, rfl⟩ := h; simp at hpos
  | some a =>
    simp only [ha] at h ⊢
    cases hmi : S.MEMS[a]? with
    | none => simp [hmi] at h; obtain ⟨-, rfl⟩ := h; simp at hpos
    | some mi =>
      simp only [hmi] at h
      simp [listModify, hmi, listSpliceM, h, splice_in h]

@[simp] theorem mbytes_memSet (z : state) (x : idx) (ea : Nat) (bs : List byte) :
    mbytes (memSet z x ea bs) x = splice (mbytes z x) ea bs := by
  cases z with
  | «%;%» S F =>
  cases x with
  | «%» k =>
  unfold mbytes «$mem»
  unfold memSet smemSet
  simp only [«$fof», «$frame», «$sof», «$store», uval, bind, Option.bind]
  cases ha : F.MODULE.MEMS[k]? with
  | none => simp [splice]
  | some a =>
    simp only
    cases hmi : S.MEMS[a]? with
    | none => simp [hmi, splice]
    | some mi =>
      have hlt : a < S.MEMS.length := (List.getElem?_eq_some_iff.mp hmi).1
      simp [List.getElem?_set_self hlt]

theorem byte_wf_of {b : byte} (h : bval b < 256) : byte.wf b := by
  cases b with
  | «%» i => exact byte.wf.«%» (by simp [bval] at h ⊢; omega)

theorem memSet_wf {z : state} {x : idx} {ea : Nat} {bs : List byte} (hz : state.wf z)
    (hb : ∀ b ∈ bs, bval b < 256) (h : ea + bs.length ≤ (mbytes z x).length) :
    state.wf (memSet z x ea bs) := by
  cases z with
  | «%;%» S F =>
  cases hz with
  | «%;%» hS hF =>
  refine state.wf.«%;%» ?_ hF
  unfold smemSet
  split
  · rename_i a _
    split
    · rename_i mi hmi
      cases S with
      | mk t g ms tb fs ds es ss as xs =>
      cases hS with
      | mk h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
      refine store.wf.mk h0 h1 ?_ h3 h4 h5 h6 h7 h8 h9
      intro m hm
      rcases List.mem_or_eq_of_mem_set hm with hm | rfl
      · exact h2 m hm
      · have hw := h2 mi (List.mem_of_getElem? hmi)
        cases mi with
        | mk ty B =>
        cases hw with
        | mk hty hB =>
        refine meminst.wf.mk hty ?_
        intro b hbm
        unfold splice at hbm
        split at hbm
        · simp only [List.mem_append] at hbm
          rcases hbm with (hbm | hbm) | hbm
          · exact hB b (List.mem_of_mem_take hbm)
          · exact byte_wf_of (hb b hbm)
          · exact hB b (List.mem_of_mem_drop hbm)
        · exact hB b hbm
    · exact hS
  · exact hS

theorem bytes_wf_leb (k w : Nat) : ∀ b ∈ leb k w, bval b < 256 := by
  induction k generalizing w with
  | zero => simp [leb]
  | succ k ih =>
    intro b hb
    simp only [leb, List.mem_cons] at hb
    rcases hb with rfl | hb
    · simp [bval]; omega
    · exact ih _ b hb

theorem base_store_i32 {z z' : state} {x : idx} {ao : memarg} {V2 l'' W Vp : List instr} {a v : num_ .I32}
    (hV : Vp ++ [.CONST .I32 a, .CONST .I32 v] = W ++ V2)
    (hb : BaseOf (.STORE .I32 none x ao) (.«%;%» z (V2 ++ [.STORE .I32 none x ao])) (.«%;%» z' l'')) :
    V2 = [.CONST .I32 a, .CONST .I32 v] ∧
      ((l'' = [] ∧ «$with_mem» z x (uval a + uval ao.OFFSET) 4 («$nbytes_» .I32 v) = some z') ∨
       (l'' = [.TRAP] ∧ z' = z ∧ ∃ mi, «$mem» z x = some mi ∧ mi.BYTES.length < uval a + uval ao.OFFSET + 4)) := by
  change «Base.STORE» _ _ at hb
  generalize hc : config.«%;%» z (V2 ++ [instr.STORE .I32 none x ao]) = c at hb
  generalize hc' : config.«%;%» z' l'' = c' at hb
  cases hb
  all_goals (injection hc with e1 e2; subst e1
             obtain ⟨rfl, hl⟩ := snoc_inv (show V2 ++ _ = [_, _] ++ [_] from e2)
             obtain ⟨-, ha1, ha2⟩ := snoc2_inv hV
             cases hl <;> cases ha1 <;> cases ha2)
  · injection hc' with e3 e4; subst e4
    refine ⟨rfl, .inr ⟨rfl, e3, ?_⟩⟩
    have hh : (_ : Option Bool) = some true := ‹_›
    rw [show «$size» numtype.I32 = 8 * 4 from rfl, rat_div8] at hh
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
    rename_i hbs hcomp
    simp only [decide_eq_true_eq] at hbs; subst hbs
    rw [size_bytes_i32] at hcomp
    cases a with
    | «%» n =>
    cases ho : ao.OFFSET with
    | «%» o =>
    simp only [bind, Option.bind, ho] at hcomp
    cases hw : «$with_mem» z x (n + o) 4 («$nbytes_» numtype.I32 v) with
    | none => simp [hw] at hcomp
    | some z2 =>
      simp only [hw, Option.some.injEq, config.«%;%».injEq] at hcomp
      obtain ⟨rfl, rfl⟩ := hcomp
      exact ⟨rfl, .inl ⟨rfl, by simp [uval, ho, hw]⟩⟩

theorem step_store_i32 {z : state} {x : idx} {ao : memarg} {n v : Nat}
    (hz : state.wf z) (hn : n < 2 ^ 32) (hv : v < 2 ^ 32) (hx : idx.wf x) (hao : memarg.wf ao)
    (hb : n + uval ao.OFFSET + 4 ≤ (mbytes z x).length) :
    Step (.«%;%» z [.CONST .I32 (uN.«%» n), .CONST .I32 (uN.«%» v), .STORE .I32 none x ao])
      (.«%;%» (memSet z x (n + uval ao.OFFSET) (leb 4 v)) []) := by
  have hnw : num_.wf (addrtype.to_numtype .I32) (uN.«%» n : num_ .I32) := u32wf _ hn
  have hvw : num_.wf .I32 (uN.«%» v : num_ .I32) := u32wf _ hv
  have hl : (leb 4 v).length = 4 := leb_length 4 v
  have hw := with_mem_eq (z := z) (x := x) (ea := n + uval ao.OFFSET) (bs := leb 4 v) (by omega) (by omega)
  rw [hl] at hw
  refine «Base.STORE.sound» (.«s_store-num-val_I32_I32» («b*» := leb 4 v) ?_ hz hnw hvw hx hao
    (fun b hb => byte_wf_of (bytes_wf_leb 4 v b hb)) ?_)
  · rw [size_bytes_i32]
    cases ho : ao.OFFSET with
    | «%» o =>
      simp only [ho, uval] at hw
      simp [bind, Option.bind, hw, uval]
  · simp only [decide_eq_true_eq]; rw [nbytes_i32]; rfl

/-- `i32.store`의 WP 규칙: 경계 안이면 그 4바이트를 덮어쓴 상태로 이어 간다 -/
theorem wp_store32 {R : Foot} {Φ : state → List instr → Prop} {z : state} {vals : List val}
    {rest : List instr} {x : idx} {ao : memarg} {n v : Nat}
    (hz : state.wf z) (hvals : ∀ v ∈ vals, val.wf v) (hrest : WfL rest) (hn : n < 2 ^ 32) (hv : v < 2 ^ 32)
    (hx : idx.wf x) (hao : memarg.wf ao) (hb : n + uval ao.OFFSET + 4 ≤ (mbytes z x).length)
    (hA : AccOk R z x (n + uval ao.OFFSET) 4 true)
    (hR : Keep R z (memSet z x (n + uval ao.OFFSET) (leb 4 v)))
    (hk : WPK R Φ (memSet z x (n + uval ao.OFFSET) (leb 4 v)) (vals.map val.to_instr ++ rest)) :
    WPK R Φ z (vals.map val.to_instr ++ [.CONST .I32 (uN.«%» n), .CONST .I32 (uN.«%» v)] ++
      [.STORE .I32 none x ao] ++ rest) := by
  have hnw : num_.wf .I32 (uN.«%» n : num_ .I32) := u32wf _ hn
  have hvw : num_.wf .I32 (uN.«%» v : num_ .I32) := u32wf _ hv
  have hws : instr.wf (.STORE .I32 none x ao) := instr.wf.STORE (by simp) hx hao
  have hl : (leb 4 v).length = 4 := leb_length 4 v
  have hz' := memSet_wf hz (bytes_wf_leb 4 v) (ea := n + uval ao.OFFSET) (x := x) (by omega)
  refine wp_base hz (allVal_append.mpr ⟨allVal_map _, by simp [AllVal, isValI]⟩)
    (wfL_append.mpr ⟨wfL_vals hvals, by simp [WfL, instr.wf.CONST hnw, instr.wf.CONST hvw]⟩) rfl (by simp)
    (by simp) hws hrest ?_ ?_ rfl
    (by intro y hy; simp only [fpI, fpP, effAddr_2', List.mem_singleton] at hy; subst hy; exact hA)
  · refine ⟨_, vals.map val.to_instr, ?_, hz', wfL_vals hvals⟩
    have := step_ctxt (is1 := []) hz hvals
      (by intro w hw; simp at hw
          rcases hw with rfl | rfl | rfl <;> first | exact instr.wf.CONST hnw | exact instr.wf.CONST hvw | exact hws)
      (by simp) hz' (by simp) (step_store_i32 hz hn hv hx hao hb)
    simpa using this
  · intro W V2 z' l'' hV hb'
    obtain ⟨rfl, h⟩ := base_store_i32 hV hb'
    have hW : vals.map val.to_instr = W := List.append_cancel_right hV
    subst hW
    rcases h with ⟨rfl, hw⟩ | ⟨rfl, rfl, mi, hm, hlt⟩
    · have hw2 := with_mem_eq (z := z) (x := x) (ea := n + uval ao.OFFSET) (bs := leb 4 v) (by omega) (by omega)
      rw [hl] at hw2
      rw [nbytes_i32] at hw
      simp only [uval_mk] at hw
      rw [hw2] at hw; cases hw
      exact ⟨hR, by simpa using hk⟩
    · obtain ⟨mi', hm', hB⟩ := mem_of_mbytes (z := z') (x := x) (by omega)
      rw [hm] at hm'; cases hm'
      simp only [uval_mk] at hlt; rw [hB] at hlt; omega

/-! ## 읽기-쓰기 (틀 규칙) -/

theorem splice_get {l bs : List byte} {ea : Nat} (h : ea + bs.length ≤ l.length) (i : Nat) :
    (splice l ea bs)[i]? = if i < ea then l[i]? else if i < ea + bs.length then bs[i - ea]? else l[i]? := by
  rw [splice_in h, List.append_assoc, List.getElem?_append]
  have ht : (l.take ea).length = ea := by simp; omega
  rw [ht]
  split
  · rw [List.getElem?_take]; simp [*]
  · rw [List.getElem?_append]
    split
    · rw [if_pos (by omega)]
    · rw [if_neg (by omega), List.getElem?_drop]; congr 1; omega

theorem window_get (L : List byte) (e k j : Nat) : ((L.drop e).take k)[j]? = if j < k then L[e + j]? else none := by
  rw [List.getElem?_take, List.getElem?_drop]

theorem window_same {l bs : List byte} {ea : Nat} (h : ea + bs.length ≤ l.length) :
    ((splice l ea bs).drop ea).take bs.length = bs := by
  apply List.ext_getElem?; intro j
  rw [window_get, splice_get h]
  by_cases hj : j < bs.length
  · simp [hj, show ¬ ea + j < ea by omega, show ea + j < ea + bs.length by omega]
  · simp [hj]

theorem window_disj {l bs : List byte} {ea e k : Nat} (h : ea + bs.length ≤ l.length)
    (hd : e + k ≤ ea ∨ ea + bs.length ≤ e) :
    ((splice l ea bs).drop e).take k = (l.drop e).take k := by
  apply List.ext_getElem?; intro j
  rw [window_get, window_get, splice_get h]
  by_cases hj : j < k
  · simp only [hj, if_true]
    rcases hd with hd | hd
    · rw [if_pos (by omega)]
    · rw [if_neg (by omega), if_neg (by omega)]
  · simp [hj]

theorem mbytes_memSet_length (z : state) (x : idx) (ea : Nat) (bs : List byte) :
    (mbytes (memSet z x ea bs) x).length = (mbytes z x).length := by simp

/-- 같은 자리를 읽으면 쓴 값 -/
theorem ld32_set_same {z : state} {x : idx} {ea v : Nat} (hv : v < 2 ^ 32)
    (h : ea + 4 ≤ (mbytes z x).length) : ld32 (memSet z x ea (leb 4 v)) x ea = v := by
  have hl : (leb 4 v).length = 4 := leb_length 4 v
  unfold ld32
  rw [mbytes_memSet]
  have := window_same (l := mbytes z x) (bs := leb 4 v) (ea := ea) (by omega)
  rw [hl] at this; rw [this, ldv_leb]; exact Nat.mod_eq_of_lt (by simpa using hv)

/-- 겹치지 않는 자리는 그대로 -/
theorem ld32_set_disj {z : state} {x : idx} {ea e : Nat} {bs : List byte}
    (h : ea + bs.length ≤ (mbytes z x).length) (hd : e + 4 ≤ ea ∨ ea + bs.length ≤ e) :
    ld32 (memSet z x ea bs) x e = ld32 z x e := by
  unfold ld32
  rw [mbytes_memSet, window_disj h hd]

theorem ld32_lt (z : state) (x : idx) (ea : Nat) (hz : state.wf z) : ld32 z x ea < 2 ^ 32 := by
  unfold ld32 mbytes
  cases hm : «$mem» z x with
  | none => simp [ldv]
  | some mi => exact rd32_lt mi ea (mem_bytes_lt hz hm)

/-! ## 저장소 수준 (기호 상태 `S ; 프레임`에서 프레임과 떨어진 꼴) -/

/-- 저장소 `S`에서 모듈 `m`의 메모리 `x`의 바이트 -/
def smbytes (S : store) (m : moduleinst) (x : idx) : List byte :=
  match m.MEMS[uval x]? with
  | some a =>
    match S.MEMS[a]? with
    | some mi => mi.BYTES
    | none => []
  | none => []

/-- 저장소 수준 4바이트 읽기 -/
def sld32 (S : store) (m : moduleinst) (x : idx) (ea : Nat) : Nat := ldv (((smbytes S m x).drop ea).take 4)

@[simp] theorem mbytes_mk (S : store) (F : frame) (x : idx) : mbytes (.«%;%» S F) x = smbytes S F.MODULE x := by
  cases x with
  | «%» k =>
  unfold mbytes «$mem» smbytes
  simp only [«$fof», «$frame», «$sof», «$store», uval, bind, Option.bind]
  cases ha : F.MODULE.MEMS[k]? with
  | none => rfl
  | some a => simp only; cases S.MEMS[a]? <;> rfl

@[simp] theorem ld32_mk (S : store) (F : frame) (x : idx) (ea : Nat) :
    ld32 (.«%;%» S F) x ea = sld32 S F.MODULE x ea := by
  unfold ld32 sld32; rw [mbytes_mk]

@[simp] theorem memSet_mk (S : store) (F : frame) (x : idx) (ea : Nat) (bs : List byte) :
    memSet (.«%;%» S F) x ea bs = .«%;%» (smemSet S F.MODULE x ea bs) F := rfl

@[simp] theorem smbytes_set (S : store) (m : moduleinst) (x : idx) (ea : Nat) (bs : List byte) :
    smbytes (smemSet S m x ea bs) m x = splice (smbytes S m x) ea bs := by
  have := mbytes_memSet (.«%;%» S ⟨[], m⟩) x ea bs
  simpa using this

theorem sld32_set_same {S : store} {m : moduleinst} {x : idx} {ea v : Nat} (hv : v < 2 ^ 32)
    (h : ea + 4 ≤ (smbytes S m x).length) : sld32 (smemSet S m x ea (leb 4 v)) m x ea = v := by
  have := ld32_set_same (z := .«%;%» S ⟨[], m⟩) (x := x) (ea := ea) hv (by simpa using h)
  simpa using this

theorem sld32_set_disj {S : store} {m : moduleinst} {x : idx} {ea e : Nat} {bs : List byte}
    (h : ea + bs.length ≤ (smbytes S m x).length) (hd : e + 4 ≤ ea ∨ ea + bs.length ≤ e) :
    sld32 (smemSet S m x ea bs) m x e = sld32 S m x e := by
  have := ld32_set_disj (z := .«%;%» S ⟨[], m⟩) (x := x) (ea := ea) (e := e) (bs := bs) (by simpa using h) hd
  simpa using this


/-- 같은 저장소·모듈에서 지역 변수만 바뀐 상태의 잘 형성됨 -/
theorem state_wf_locals {S : store} {ls ls' : List (Option val)} {m : moduleinst}
    (hz : state.wf (.«%;%» S ⟨ls, m⟩)) (h : ∀ v ∈ ls', ∀ w, v = some w → val.wf w) :
    state.wf (.«%;%» S ⟨ls', m⟩) := by
  cases hz with
  | «%;%» hs hf =>
    cases hf with
    | mk _ hm => exact .«%;%» hs (.mk h hm)

/-- 지역 변수에 든 i32 값은 2^32 미만 -/
theorem local_i32_lt {S : store} {ls : List (Option val)} {m : moduleinst} {a : Nat}
    (hz : state.wf (.«%;%» S ⟨ls, m⟩)) (h : some (val.CONST .I32 (uN.«%» a)) ∈ ls) : a < 2 ^ 32 := by
  cases hz with
  | «%;%» _ hf =>
    cases hf with
    | mk hl _ =>
      have hv := hl _ h _ rfl
      cases hv with
      | CONST hc => exact u32wf_inv hc

/-- 읽은 값은 32비트 범위 (적격 상태) -/
theorem sld32_lt {S : store} {ls : List (Option val)} {m : moduleinst} (x : idx) (e : Nat)
    (hz : state.wf (.«%;%» S ⟨ls, m⟩)) : sld32 S m x e < 2 ^ 32 := by
  have := ld32_lt (.«%;%» S ⟨ls, m⟩) x e hz
  simpa using this
end

end Jeongbon.Rules
