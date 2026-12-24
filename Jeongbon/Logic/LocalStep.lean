import Jeongbon.Logic.Local
import Jeongbon.Logic.FpSome
import Jeongbon.Logic.Bound
import Jeongbon.Logic.Struct

/-!
# 스텝의 국소성: `Step` (무신뢰, design.md 8.6 "가상 저장소")

`step_local`: 메모리만 다른 두 저장소에서 발자국의 바이트가 같으면 같은 스텝이 되고, 결과도 메모리만 다르다.
-/

namespace Jeongbon.Logic
open Jeongbon.Wasm Lean Meta Elab Tactic
set_option linter.unusedSectionVars false

@[reducible] def pz (M : List meminst) : state → state
  | .«%;%» s f => .«%;%» (pm M s) f

/-- `tac`를 돌려도 가지 이름을 잃지 않는다 -/
elab "keep_tag " t:tacticSeq : tactic => do
  let tag ← (← getMainGoal).getTag
  evalTactic t
  for g in ← getGoals do g.setTag tag

elab "set_tag " n:ident : tactic => do (← getMainGoal).setTag n.getId
section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]

macro "kp_tac " d:ident : tactic => `(tactic| (
  unfold $d
  simp only [«$fof», «$sof», «$store», «$frame», listModify, bind, Option.bind_some, Option.bind_assoc, Option.map_eq_bind]
  repeat' (first
    | rfl
    | (simp only [Option.bind_none, Option.bind_some, Function.comp]; done)
    | (generalize hq : (_ : Option _) = q; cases q)
    | split)))

theorem kp_local (M : List meminst) (s : store) (f : frame) (x : localidx) (v : val) :
    «$with_local» (.«%;%» (pm M s) f) x v = («$with_local» (.«%;%» s f) x v).map (pz M) := by
  kp_tac «$with_local»

theorem kp_global (M : List meminst) (s : store) (f : frame) (x : globalidx) (v : val) :
    «$with_global» (.«%;%» (pm M s) f) x v = («$with_global» (.«%;%» s f) x v).map (pz M) := by
  kp_tac «$with_global»

theorem kp_table (M : List meminst) (s : store) (f : frame) (x : tableidx) (i : Nat) (r : ref) :
    «$with_table» (.«%;%» (pm M s) f) x i r = («$with_table» (.«%;%» s f) x i r).map (pz M) := by
  kp_tac «$with_table»

theorem kp_tableinst (M : List meminst) (s : store) (f : frame) (x : tableidx) (t : tableinst) :
    «$with_tableinst» (.«%;%» (pm M s) f) x t = («$with_tableinst» (.«%;%» s f) x t).map (pz M) := by
  kp_tac «$with_tableinst»

theorem kp_elem (M : List meminst) (s : store) (f : frame) (x : elemidx) (r : List ref) :
    «$with_elem» (.«%;%» (pm M s) f) x r = («$with_elem» (.«%;%» s f) x r).map (pz M) := by
  kp_tac «$with_elem»

theorem kp_data (M : List meminst) (s : store) (f : frame) (x : dataidx) (r : List byte) :
    «$with_data» (.«%;%» (pm M s) f) x r = («$with_data» (.«%;%» s f) x r).map (pz M) := by
  kp_tac «$with_data»

theorem kp_struct (M : List meminst) (s : store) (f : frame) (a : structaddr) (i : Nat) (r : fieldval) :
    «$with_struct» (.«%;%» (pm M s) f) a i r = («$with_struct» (.«%;%» s f) a i r).map (pz M) := by
  kp_tac «$with_struct»

theorem kp_array (M : List meminst) (s : store) (f : frame) (a : arrayaddr) (i : Nat) (r : fieldval) :
    «$with_array» (.«%;%» (pm M s) f) a i r = («$with_array» (.«%;%» s f) a i r).map (pz M) := by
  kp_tac «$with_array»

theorem simM_wr {M1 M2 : List meminst} (h : SimM M1 M2) (a ea : Nat) (bs : List byte) :
    SimM (wrM M1 a ea bs) (wrM M2 a ea bs) := by
  refine ⟨by simp [wrM, h.1], fun b m1 m2 h1 h2 => ?_⟩
  simp only [wrM, List.getElem?_modify] at h1 h2
  rcases simM_get h b with ⟨e1, e2⟩ | ⟨n1, n2, e1, e2, e3⟩
  · simp [e1] at h1
  · simp only [e1, e2, Option.map_eq_map, Option.map_some, Option.some.injEq] at h1 h2
    subst h1 h2
    split <;> simp [e3]

theorem updM_sim {fp : List Fp} {M1 M2 M1' M2' : List meminst} (h : UpdM fp M1 M2 M1' M2') (hS : SimM M1 M2) :
    SimM M1' M2' := by
  rcases h with ⟨rfl, rfl, -⟩ | ⟨a, ea, bs, -, -, -, rfl, rfl, -⟩
  · exact hS
  · exact simM_wr hS _ _ _

theorem mem_wf_wr {M : List meminst} (h : ∀ m ∈ M, meminst.wf m) {bs : List byte} (hb : ∀ b ∈ bs, byte.wf b) (a ea : Nat) :
    ∀ m ∈ wrM M a ea bs, meminst.wf m := by
  intro m hm
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hm
  simp only [wrM, List.getElem?_modify] at hk
  cases hq : M[k]? with
  | none => simp [hq] at hk
  | some m0 =>
    have h0 := h m0 (List.mem_of_getElem? hq)
    simp only [hq, Option.map_eq_map, Option.map_some, Option.some.injEq] at hk
    subst hk
    split
    · cases h0 with
      | mk h1 h2 =>
        refine .mk h1 fun b hb' => ?_
        simp only [List.mem_append] at hb'
        rcases hb' with (h | h) | h
        · exact h2 b (List.mem_of_mem_take h)
        · exact hb b h
        · exact h2 b (List.mem_of_mem_drop h)
    · exact h0

theorem updM_wf {fp : List Fp} {s s' : store} {M M' : List meminst} (h : UpdM fp s.MEMS M s'.MEMS M')
    (h1 : store.wf s') (h2 : store.wf (pm M s)) : store.wf (pm M' s') := by
  have hM : ∀ m ∈ M, meminst.wf m := by cases h2; assumption
  have hM' : ∀ m ∈ M', meminst.wf m := by
    rcases h with ⟨-, rfl, -⟩ | ⟨a, ea, bs, -, -, hb, -, rfl, -⟩
    · exact hM
    · exact mem_wf_wr hM hb _ _
  cases h1; constructor <;> assumption

theorem wrM_set {M : List meminst} {a ea : Nat} {bs : List byte} {m : meminst} (h : M[a]? = some m) :
    wrM M a ea bs = M.set a { m with BYTES := m.BYTES.take ea ++ (bs ++ m.BYTES.drop (ea + bs.length)) } := by
  apply List.ext_getElem?
  intro k
  simp only [wrM, List.getElem?_modify, List.getElem?_set]
  by_cases hk : a = k
  · subst hk
    rw [h]
    have : a < M.length := by
      rcases Nat.lt_or_ge a M.length with h' | h'
      · exact h'
      · rw [List.getElem?_eq_none h'] at h; cases h
    simp [this]
  · simp [hk]

theorem kp_mem {s : store} {f : frame} {x : memidx} {ea n : Nat} {bs : List byte} {z' : state} {M : List meminst}
    (h : «$with_mem» (.«%;%» s f) x ea n bs = some z') (hS : SimM s.MEMS M)
    (hL : LnEq s.MEMS M (maddr f x)) :
    ∃ a, maddr f x = some a ∧ bs.length = n ∧ z' = .«%;%» (pm (wrM s.MEMS a ea bs) s) f ∧
      «$with_mem» (.«%;%» (pm M s) f) x ea n bs = some (.«%;%» (pm (wrM M a ea bs) s) f) ∧
      ∃ m, s.MEMS[a]? = some m ∧ ea + bs.length ≤ m.BYTES.length := by
  cases x with | _ x =>
  simp only [«$with_mem», «$fof», «$sof», «$store», «$frame», listModify, listSpliceM, maddr, uNval, bind] at h hL ⊢
  cases ha : f.MODULE.MEMS[x]? with
  | none => simp [ha] at h
  | some a =>
    rcases simM_get hS a with ⟨h1, h2⟩ | ⟨m1, m2, h1, h2, -⟩
    · simp [ha, h1] at h
    · have h3 := hL a m1 m2 ha h1 h2
      by_cases hl : ea + n ≤ m1.BYTES.length
      · by_cases hb : bs.length = n
        · subst hb
          simp [ha, h1, hl] at h
          subst h
          refine ⟨a, rfl, rfl, ?_, ?_, m1, h1, hl⟩
          · congr 2; exact (wrM_set h1).symm
          · simp [ha, h2, ← h3, hl]; exact (wrM_set h2).symm
        · simp [ha, h1, hl, hb] at h
      · simp [ha, h1, hl] at h

/-- 설정에서 메모리만 바꾼다 -/
@[reducible] def pc (M : List meminst) : config → config
  | .«%;%» z l => .«%;%» (pz M z) l

/-- 스텝이 다른 메모리에서도 된다 -/
def SLoc (c c' : config) : Prop :=
  ∀ s f l s' f' l', c = .«%;%» (.«%;%» s f) l → c' = .«%;%» (.«%;%» s' f') l' →
    ∀ M, SimM s.MEMS M → store.wf s → store.wf (pm M s) → frame.wf f →
      (∀ x ∈ lnF f l, LnEq s.MEMS M x) → (∀ x ∈ fpF f l, Agr s.MEMS M x) →
      ∃ M', UpdM (fpF f l) s.MEMS M s'.MEMS M' ∧
        Step (.«%;%» (.«%;%» (pm M s) f) l) (.«%;%» (.«%;%» (pm M' s') f') l')

/-- 메모리를 안 바꾸는 스텝 -/
theorem sloc_same {s : store} {f : frame} {l : List instr} {v : config} {G : state → Option config}
    {s' : store} {f' : frame} {l' : List instr} {M : List meminst}
    (hE : G (.«%;%» s f) = some (.«%;%» (.«%;%» s' f') l'))
    (hG : ∀ M, G (.«%;%» (pm M s) f) = (G (.«%;%» s f)).map (pc M)) :
    s'.MEMS = s.MEMS ∧ G (.«%;%» (pm M s) f) = some (.«%;%» (.«%;%» (pm M s') f') l') := by
  have h1 := hG s.MEMS
  have h2 := hG M
  rw [hE] at h2
  refine ⟨?_, h2⟩
  change G (.«%;%» s f) = _ at h1
  rw [hE] at h1
  injection h1 with h1; injection h1 with h1; injection h1 with h1
  rw [h1]

theorem updM_refl {fp : List Fp} {M1 : List meminst} (h : NoW fp M1) (M2 : List meminst) : UpdM fp M1 M2 M1 M2 := .inl ⟨rfl, rfl, h⟩

set_option hygiene false in
/-- 결과 식에서 `with_…`를 뽑아 본다 -/
macro "kp_out" h:ident : tactic => `(tactic| (
  simp only [bind, Option.bind_eq_some_iff, Option.some.injEq] at $h:ident
  repeat' (first
    | (obtain ⟨_, $h, h2⟩ := $h; clear h2)
    | skip)))

theorem tb_pm (M : List meminst) (s : store) (f : frame) (x : tableidx) :
    «$table» (.«%;%» (pm M s) f) x = «$table» (.«%;%» s f) x := rfl

theorem gfE {C : Option (List instr)} {z z' : state} {l : List instr}
    (h : ((C >>= fun v => some (config.«%;%» z v)) >>= fun v => some v) = some (.«%;%» z l)) :
    ((C >>= fun v => some (config.«%;%» z' v)) >>= fun v => some v) = some (.«%;%» z' l) := by
  cases C with
  | none => cases h
  | some c => injection h with h; injection h with _ h; subst h; rfl

theorem wmE {X : Option Nat} {n : Nat} {W : Nat → Option state} {z : state} {l : List instr} (h : X = some n)
    (hw : W n = some z) : (((((X >>= fun v => some v) >>= W) >>= fun v => some v) >>= fun v => some (config.«%;%» v l)) >>=
      fun v => some v) = some (.«%;%» z l) := by
  subst h; show (((W n >>= fun v => some v) >>= fun v => some (config.«%;%» v l)) >>= fun v => some v) = _
  rw [hw]; rfl

theorem ln_label (F : frame) (n : n) (c : List instr) (b : List instr) : lnF F [.«LABEL_%{%}%» n c b] = lnF F b := by
  simp only [lnF, foc, isValI, Bool.false_eq_true, ite_false]
  cases foc F [] b with
  | none => rfl
  | some p => rfl

theorem ln_handler (F : frame) (n : n) (c : List «catch») (b : List instr) : lnF F [.«HANDLER_%{%}%» n c b] = lnF F b := by
  simp only [lnF, foc, isValI, Bool.false_eq_true, ite_false]
  cases foc F [] b with
  | none => rfl
  | some p => rfl

theorem ln_frame (F : frame) (n : n) (c : frame) (b : List instr) : lnF F [.«FRAME_%{%}%» n c b] = lnF c b := by
  simp only [lnF, foc, isValI, Bool.false_eq_true, ite_false]
  cases foc c [] b with
  | none => rfl
  | some p => rfl

theorem lnF_ctx {F : frame} {V A B : List instr} (hV : AllVal V) (h : HasNV A) :
    lnF F (V ++ (A ++ B)) = lnF F A := by
  obtain ⟨g, vs, i, h1, h2⟩ := foc_ctx (F := F) (B := B) hV h
  simp only [lnF, h1]
  rcases h2 with h2 | h2 <;> simp only [h2]

theorem lnF_ctx_le {F : frame} {V A B : List instr} (hV : AllVal V) (h : HasNV A) :
    ∀ x ∈ lnF F A, x ∈ lnF F (V ++ (A ++ B)) := by
  rw [lnF_ctx hV h]; exact fun _ h => h

theorem mems_eq {E : Option state} {s s1 : store} {f1 : frame} (h : E = E.map (pz s.MEMS))
    (h1 : E = some (.«%;%» s1 f1)) : s1.MEMS = s.MEMS := by
  rw [h1] at h; injection h with h; injection h with h; rw [h]

theorem ratDiv_toNat {a b q : Rat} {n : Nat} (h1 : ratDiv a b = some q) (h2 : ratToNat q = some n) :
    (ratDiv a b >>= fun v => ratToNat v) = some n := by simp [h1, h2, bind]

theorem rdE {X : Option meminst} {N ea n : Nat} {m : meminst} {bs : List byte} {_ : ∀ v : List byte, Decidable (bs = v)}
    (hn : (ratDiv ((N : Nat) : Rat) (((8 : Nat) : Nat) : Rat) >>= fun v => ratToNat v) = some n) (hX : X = some m)
    (h : ((((X >>= fun v14 => some v14.BYTES) >>= fun v15 => ((ratDiv ((N : Nat) : Rat) (((8 : Nat) : Nat) : Rat)) >>= fun v13 => ratToNat v13) >>=
      fun v16 => listSlice v15 ea v16) >>= fun v17 => some v17) >>= fun v18 => some (decide (bs = v18))) = some true) :
    bs = (m.BYTES.drop ea).take n := by
  subst hX
  rw [hn] at h
  simp only [bind, Option.bind_some, listSlice] at h
  split at h
  · simp only [Option.bind_some, Option.some.injEq, decide_eq_true_eq] at h; exact h
  · cases h

theorem cxE {M N A k : Nat} {c2 : iN M} {cr : iN N} {exp : Option (List byte)} {bs : List byte} {I : Decidable (cr = «$wrap__» M N c2)} {J : Decidable (N = A)}
    (hw : @decide _ I = true) (hN : @decide _ J = true) (hk : uval c2 = k) (hr : «$ibytes_» N cr = bs)
    (h : exp = some («$ibytes_» A («$wrap__» M A (uN.«%» k)))) : some bs = exp := by
  have h1 := of_decide_eq_true hw
  have h2 := of_decide_eq_true hN
  subst h2 h1 hk hr
  rw [h]; rfl

theorem wrE {N : Nat} {cr : iN N} {b bs : List byte} {I : Decidable (b = «$ibytes_» N cr)}
    (h : @decide _ I = true) (hr : «$ibytes_» N cr = bs) : b = bs := (of_decide_eq_true h).trans hr

theorem mem_fp {f : frame} {x : memidx} {a ea n N : Nat} {fp : List Fp} {bs : List byte}
    (h : .mem (maddr f x) (some ea) (N / 8) true ∈ fp) (ha : maddr f x = some a) (hl : bs.length = n)
    (hn : (ratDiv ((N : Nat) : Rat) (((8 : Nat) : Nat) : Rat) >>= fun v => ratToNat v) = some n) :
    .mem (some a) (some ea) bs.length true ∈ fp := by
  have := rat_div8_inv hn
  rw [ha, show N / 8 = n by omega] at h; rw [hl]; exact h

set_option hygiene false in
/-- `now_tac`에 저장 명령의 trap을 더한 것 -/
macro "now_st" : tactic => `(tactic| first
  | now_tac
  | (intro a ea n h
     simp only [fpF, foc, isValI, fpP, Bool.false_eq_true, ite_true, ite_false, List.nil_append, List.cons_append, List.mem_cons,
       List.not_mem_nil, or_false, Fp.mem.injEq, reduceCtorEq, and_true, false_or] at h
     refine .inr ?_
     obtain ⟨h1, h2, rfl⟩ := h
     have h2 := Option.some.inj h2
     subst h2
     first
       | (refine .inl fun m hm => ?_
          refine oobE ?_ ?_ (by assumption)
          · first | decide | exact dvd_sz ‹_›
          · rw [mem_s, ← h1]; exact hm)
       | (have hN := of_decide_eq_true ‹decide (_ = «$atomsize» _ _) = true›
          have h8 := fun ht => dvd_atom ht ‹decide (_ = «$atomsize» _ _) = true› ‹_›
          replace h8 := h8 (by first | exact .inl rfl | exact .inr rfl)
          rw [← hN]
          apply Classical.byContradiction
          intro hc
          apply hc
          refine .inl fun m hm => ?_
          have q := fun hX => oobA (m := m) h8 hX ‹_›
          rcases q (by rw [mem_s, ← h1]; exact hm) with q | q
          · exact q
          · exact absurd (.inr ⟨by simp only [fpF, foc, isValI, fpP, Bool.false_eq_true, ite_true, ite_false, List.nil_append, List.cons_append]; rw [← hN]; exact .tail _ (.head _), q⟩) hc)))

set_option hygiene false in
macro "leaf_none" : tactic => `(tactic| (
       injection hz' with e1 e2; subst e1 e2
       keep_tag refine ⟨M, updM_refl (by now_st) _, ?_⟩
       same_ctor s (pm M s) with mark hs2 hz2
       all_goals first
         | (intro h; exact h)
         | (intro h; exact gfE h)))

set_option hygiene false in
macro "leaf_with" : tactic => `(tactic| (
       subst hz'
       have hm : s1.MEMS = s.MEMS := by
         first
         | exact mems_eq (kp_local s.MEMS s f _ _) ‹_›
         | exact mems_eq (kp_global s.MEMS s f _ _) ‹_›
         | exact mems_eq (kp_table s.MEMS s f _ _ _) ‹_›
         | exact mems_eq (kp_tableinst s.MEMS s f _ _) ‹_›
         | exact mems_eq (kp_elem s.MEMS s f _ _) ‹_›
         | exact mems_eq (kp_data s.MEMS s f _ _) ‹_›
         | exact mems_eq (kp_struct s.MEMS s f _ _ _) ‹_›
         | exact mems_eq (kp_array s.MEMS s f _ _ _) ‹_›
       keep_tag refine ⟨M, .inl ⟨hm, rfl, by now_tac⟩, ?_⟩
       same_ctor s (pm M s) with mark hs2 hz2
       all_goals first
         | (intro h; exact h)
         | (simp only [kp_local, kp_global, kp_table, kp_tableinst, kp_elem, kp_data, kp_struct, kp_array]
            simp [*, bind, tb_pm]; done)))

set_option hygiene false in
macro "leaf_mem" : tactic => `(tactic| (
       subst hz'
       simp only [lnF, foc_val, foc, isValI, isValI_to_instr, lnP, Bool.false_eq_true, ite_true, ite_false, List.nil_append, List.cons_append] at hL
       have hl0 := hL _ (List.Mem.head _)
       have hw := ‹«$with_mem» _ _ _ _ _ = _›
       obtain ⟨a, ha, hbl, hz, hw', hbd⟩ := kp_mem hw hS hl0
       injection hz with e1 e2; subst e1 e2
       have hn := ratDiv_toNat ‹ratDiv _ _ = some _› ‹ratToNat _ = some _›
       keep_tag refine ⟨wrM M a _ _, .inr ⟨a, _, _, ?_, hbd, ‹∀ v ∈ _, byte.wf v›, rfl, rfl, ?_⟩, ?_⟩
       · first
           | exact mem_fp (by simp only [fpF, foc, isValI, fpP, Bool.false_eq_true, ite_true, ite_false, List.nil_append, List.cons_append]; first | exact .head _ | exact .tail _ (.head _)) ha hbl hn
           | (have hN := of_decide_eq_true ‹decide (_ = «$atomsize» _ _) = true›; exact mem_fp (by rw [hN]; exact (by simp only [fpF, foc, isValI, fpP, Bool.false_eq_true, ite_true, ite_false, List.nil_append, List.cons_append]; first | exact .head _ | exact .tail _ (.head _))) ha hbl hn)
       · intro exp h m hm hne
         first
           | (simp only [fpF, foc, isValI, fpP, Bool.false_eq_true, ite_true, ite_false, List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false, false_or, reduceCtorEq, Fp.cx.injEq] at h; done)
           | (have hr := fun hX => rdE (m := m) hn hX ‹_›
              replace hr := hr (by rw [mem_s, ha]; exact hm)
              rw [hbl] at hne ⊢
              first
                | exact wrE (by assumption) hr
                | (exfalso; apply hne
                   simp only [fpF, foc, isValI, fpP, Bool.false_eq_true, ite_true, ite_false, List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false, false_or, reduceCtorEq, Fp.cx.injEq] at h
                   refine cxE (I := ?_) (J := ?_) (c2 := ?_) ?_ ?_ ?_ hr h
                   rotate_left 3
                   · assumption
                   · assumption
                   · rfl))
       same_ctor s (pm M s) with mark hs2 hz2
       all_goals first
         | (intro _; exact wmE hn hw')
         | (intro h; simp only [mem_len hS _ _ hl0, mem_ty hS]; exact h)
         | (simp only [fpF, foc, isValI, fpP, Bool.false_eq_true, ite_true, ite_false, List.nil_append, List.cons_append] at hA
            have hh := hA _ (List.Mem.head _)
            intro h
            have hN := of_decide_eq_true ‹decide (_ = «$atomsize» _ _) = true›
            rw [← hN] at hh
            have q := mem_slice hS f1 _ _ _ _ rfl hl0 hh; first | exact rd1 q h | exact rd2 q h)))

set_option maxHeartbeats 8000000 in
theorem step_sloc (hH : ∀ hf s a, «$hostcall» hf s a = []) {c c' : config} (hr : Step c c') : SLoc c c' := by
  have mark : True := trivial
  induction hr
  all_goals (intro s f l s1 f1 l1 hc hc' M hS hs1 hs2 hf hL hA)
  all_goals (injection hc with hz hl)
  case «ctxt-instrs» ih =>
    subst hz hl; injection hc' with hz' hl'; subst hz' hl'
    have hst0 := ‹Step (.«%;%» (.«%;%» s f) _) (.«%;%» (.«%;%» s1 f1) _)›
    have hN := hasNV_of_step hst0
    have hF := step_fps hst0 _ _ _ rfl
    obtain ⟨M', hU, hst⟩ := ih _ _ _ _ _ _ rfl rfl M hS hs1 hs2 hf
      (fun x hx => hL x (lnF_ctx_le (allVal_map _) (hasNV_of_step ‹_›) x hx)) (fun x hx => hA x (fpF_ctx_mem (allVal_map _) hN hF x hx))
    refine ⟨M', updM_ctx (allVal_map _) hN hF hU, ?_⟩
    have hw := updM_wf hU (by cases ‹state.wf (.«%;%» s1 f1)›; assumption) hs2
    have hf1 : frame.wf f1 := by cases ‹state.wf (.«%;%» s1 f1)›; assumption
    exact .«ctxt-instrs» (.«%;%» hs2 hf) ‹_› ‹_› ‹_› (.«%;%» hw hf1) ‹_› hst ‹_›
  case «ctxt-label» ih =>
    subst hz hl; injection hc' with hz' hl'; subst hz' hl'
    rw [fp_label] at hA ⊢; rw [ln_label] at hL
    obtain ⟨M', hU, hst⟩ := ih _ _ _ _ _ _ rfl rfl M hS hs1 hs2 hf hL hA
    refine ⟨M', hU, ?_⟩
    have hw := updM_wf hU (by cases ‹state.wf (.«%;%» s1 f1)›; assumption) hs2
    have hf1 : frame.wf f1 := by cases ‹state.wf (.«%;%» s1 f1)›; assumption
    exact .«ctxt-label» (.«%;%» hs2 hf) ‹_› ‹_› (.«%;%» hw hf1) ‹_› hst
  case «ctxt-handler» ih =>
    subst hz hl; injection hc' with hz' hl'; subst hz' hl'
    rw [fp_handler] at hA ⊢; rw [ln_handler] at hL
    obtain ⟨M', hU, hst⟩ := ih _ _ _ _ _ _ rfl rfl M hS hs1 hs2 hf hL hA
    refine ⟨M', hU, ?_⟩
    have hw := updM_wf hU (by cases ‹state.wf (.«%;%» s1 f1)›; assumption) hs2
    have hf1 : frame.wf f1 := by cases ‹state.wf (.«%;%» s1 f1)›; assumption
    exact .«ctxt-handler» (.«%;%» hs2 hf) ‹_› ‹_› (.«%;%» hw hf1) ‹_› hst
  case «ctxt-frame» ih =>
    injection hz with hz1 hz2; subst hz1 hz2 hl; injection hc' with hz' hl'; injection hz' with hz1 hz2; subst hz1 hz2 hl'
    rw [fp_frame] at hA ⊢; rw [ln_frame] at hL
    obtain ⟨M', hU, hst⟩ := ih _ _ _ _ _ _ rfl rfl M hS hs1 hs2 ‹_› hL hA
    refine ⟨M', hU, ?_⟩
    have hw := updM_wf hU ‹_› hs2
    exact .«ctxt-frame» hs2 ‹_› ‹_› ‹_› hw ‹_› ‹_› hst
  case pure =>
    subst hz hl; injection hc' with hz' hl'; injection hz' with hz1 hz2; subst hz1 hz2 hl'
    exact ⟨M, updM_refl (pure_now ‹_› _) _, .pure (.«%;%» hs2 hf) ‹_› ‹_› ‹_›⟩
  case read =>
    subst hz hl; injection hc' with hz' hl'; injection hz' with hz1 hz2; subst hz1 hz2 hl'
    exact ⟨M, updM_refl (read_now (z := .«%;%» s f) ‹_› _) _, .read (.«%;%» hs2 hf) ‹_› ‹_› (read_moves _ _ _ _ _ ‹_› hS hs1 (.«%;%» hs1 hf) hs2 (.«%;%» hs2 hf) hL hA)⟩
  case «call_ref-hostfunc-res» => rename_i h; simp [hH, bind, Option.bind] at h; split at h <;> simp at h
  case «call_ref-hostfunc-div» => rename_i h; simp [hH, bind, Option.bind] at h; split at h <;> simp at h
  all_goals (first | (exfalso; refine hA .wild ?_; subst hl; simp [fpF, foc, isValI, fpP, foc_vals]; done) | skip)
  all_goals (try subst hz)
  all_goals (try subst hl)
  all_goals have hz2 := state.wf.«%;%» hs2 hf
  all_goals first
    | (injection hc' with hz' hl'; injection hz' with e1 e2; subst e1 e2 hl'
       keep_tag refine ⟨M, updM_refl (by now_st) _, ?_⟩
       same_ctor s (pm M s) with mark hs2 hz2
       all_goals first
         | (intro h; exact h)
         | (simp only [lnF, foc_val, foc, isValI, isValI_to_instr, lnP, Bool.false_eq_true, ite_true, ite_false, List.nil_append, List.cons_append] at hL
            intro h; simp only [mem_len hS _ _ (hL _ (List.Mem.head _))]; exact h))
    | skip
  all_goals (try subst hc')
  all_goals have hE := ‹_ = some (config.«%;%» (.«%;%» s1 f1) l1)›
  all_goals have hc := hE
  all_goals (simp only [bind, Option.bind_eq_some_iff, Option.some.injEq] at hc; destr; subst_vars)
  all_goals (injection ‹config.«%;%» _ _ = _› with hz' hl'; subst hl')
  all_goals first | leaf_none | leaf_with | leaf_mem

set_option maxHeartbeats 4000000 in
theorem step_src_wf {c c' : config} (h : Step c c') : ∀ z l, c = .«%;%» z l → state.wf z := by
  cases h <;> (intro z l hc; injection hc with hz hl; subst hz; first | assumption | exact .«%;%» ‹_› ‹_›)

end
end Jeongbon.Logic
