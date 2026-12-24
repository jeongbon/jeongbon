import Jeongbon.Rules.MemN
import Jeongbon.Logic.StoreMono

/-! # `memory.size`, `memory.grow` (무신뢰, design.md 8.8)

`memory.grow`는 늘 실패할 수 있다(명세의 비결정). 그래서 규칙은 두 갈래를 모두 요구한다. -/

set_option linter.unusedSectionVars false

namespace Jeongbon.Rules
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]
  {R : Foot}

/-- 메모리 `x`의 실체 -/
def smem (S : store) (m : moduleinst) (x : idx) : Option meminst := (m.MEMS[uval x]?).bind fun a => S.MEMS[a]?

/-- 쪽 단위의 32비트 메모리 -/
def MemOk (S : store) (m : moduleinst) (x : idx) : Prop :=
  ∃ mi lim sh n, smem S m x = some mi ∧ mi.TYPE = .«%%PAGE%» .I32 lim sh ∧ limits.wf lim ∧
    mi.BYTES.length = 65536 * n ∧ n ≤ 65536

theorem smem_eq (S : store) (F : frame) (x : idx) : «$mem» (.«%;%» S F) x = smem S F.MODULE x := by
  cases x
  unfold «$mem» smem
  simp only [«$fof», «$frame», «$sof», «$store», uval, bind, Option.bind]
  rename_i k
  cases F.MODULE.MEMS[k]? with
  | none => rfl
  | some a => cases h : S.MEMS[a]? <;> simp [h]

theorem smbytes_eq (S : store) (m : moduleinst) (x : idx) :
    smbytes S m x = (match smem S m x with | some mi => mi.BYTES | none => []) := by
  unfold smbytes smem
  cases m.MEMS[uval x]? <;> simp [Option.bind]
  rename_i a; cases S.MEMS[a]? <;> rfl

theorem MemOk.len {S : store} {m : moduleinst} {x : idx} (h : MemOk S m x) :
    ∃ n, (smbytes S m x).length = 65536 * n ∧ n ≤ 65536 := by
  obtain ⟨mi, lim, sh, n, h1, -, -, h2, h3⟩ := h
  exact ⟨n, by rw [smbytes_eq, h1]; exact h2, h3⟩

theorem smem_smemSet {S : store} {m : moduleinst} {x : idx} {mi : meminst} (ea : Nat) (bs : List byte)
    (h : smem S m x = some mi) : smem (smemSet S m x ea bs) m x = some { mi with BYTES := splice mi.BYTES ea bs } := by
  unfold smem at h ⊢; unfold smemSet
  cases ha : m.MEMS[uval x]? with
  | none => simp [ha] at h
  | some a =>
    simp only [ha, Option.bind_some] at h ⊢
    have hl : a < S.MEMS.length := (List.getElem?_eq_some_iff.mp h).1
    simp [h, List.getElem?_set_self hl]

@[wpe_ld] theorem memOk_smemSet {S : store} {m : moduleinst} {x : idx} (ea : Nat) (bs : List byte)
    (h : MemOk S m x) : MemOk (smemSet S m x ea bs) m x ↔ True := by
  refine ⟨fun _ => trivial, fun _ => ?_⟩
  obtain ⟨mi, lim, sh, n, h1, h2, h3, h4, h5⟩ := h
  exact ⟨_, lim, sh, n, smem_smemSet ea bs h1, h2, h3, by simpa using h4, h5⟩

@[wpe_ld] theorem memOk_sgSet (S : store) (m m' : moduleinst) (x y : idx) (v : val) :
    MemOk (sgSet S m' y v) m x ↔ MemOk S m x := by
  unfold MemOk smem; rw [(sgSet_fields S m' y v).1]

/-- 명령 하나의 규칙 틀: 깊이 조건을 직접 보이는 꼴 (`plainB`가 아닌 명령용) -/
theorem wp_ops_d {Φ : state → List instr → Prop} {z : state} {V rest ops : List instr} {i : instr} {k : Nat}
    (hops : V.drop (V.length - k) = ops) (hk : ops.length = k)
    (hz : state.wf z) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest)
    (hi : isValI i = false) (hT : i ≠ .TRAP) (hR : i ≠ .THROW_REF) (hwi : instr.wf i)
    (hstep : ∃ z' r, Step (.«%;%» z (ops ++ [i])) (.«%;%» z' r) ∧ state.wf z' ∧ WfL r)
    (hinv : ∀ V2 z' l'', BaseOf i (.«%;%» z (V2 ++ [i])) (.«%;%» z' l'') → V2.length = k ∧ sdepth l'' = 0 ∧
      (V2 = ops → Keep R z z' ∧ WPK R Φ z' (V.take (V.length - k) ++ l'' ++ rest)))
    (hf : ∀ x ∈ fpI («$fof» z) V i, R.acc x := by fp_none) :
    WPK R Φ z (V ++ [i] ++ rest) := by
  have e := take_drop_eq hops
  have hVa' : AllVal (V.take (V.length - k)) := fun v hv => hVa v (List.mem_of_mem_take hv)
  obtain ⟨vals, e2, hvals⟩ := vals_of_allVal hVa' (wfL_take hV _)
  have hopsw : WfL ops := by rw [← hops]; intro v hv; exact hV v (List.mem_of_mem_drop hv)
  refine wp_instr hz hVa hV hi hT hR hwi hrest ?_ ?_ hf
  · obtain ⟨z', r, hs, hz', hr⟩ := hstep
    refine ⟨z', vals.map val.to_instr ++ r, ?_, hz', wfL_append.mpr ⟨wfL_vals hvals, hr⟩⟩
    have := step_ctxt (is1 := []) hz hvals (wfL_append.mpr ⟨hopsw, by simp [WfL]; exact hwi⟩) (by simp) hz' hr hs
    rw [e, e2]; simpa using this
  · intro z' l' hs
    obtain ⟨W, V2, l'', hWV, rfl, hb⟩ := step_inv hVa hi hT hR hs
    obtain ⟨hl, hd, h⟩ := hinv V2 z' l'' hb
    have h1 : V.take (V.length - k) ++ ops = W ++ V2 := by rw [← e]; exact hWV
    obtain ⟨h2, h3⟩ := List.append_inj' h1 (by omega)
    obtain ⟨h4, h5⟩ := h h3.symm
    refine ⟨h4, deep_of_le ?_, by rw [← h2]; simpa using h5⟩
    subst hWV
    simp only [sdepth_append]; omega

/-! ## memory.size -/

theorem wp_memsize_e {Φ : state → List instr → Prop} {S : store} {F : frame} {V rest : List instr} {x : idx}
    (hz : state.wf (.«%;%» S F)) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest) (hx : idx.wf x)
    (hm : MemOk S F.MODULE x)
    (hk : ∀ n, (smbytes S F.MODULE x).length = 65536 * n → n ≤ 65536 →
      WPK R Φ (.«%;%» S F) (V ++ [.CONST .I32 (uN.«%» n)] ++ rest)) :
    WPK R Φ (.«%;%» S F) (V ++ [.«MEMORY.SIZE» x] ++ rest) := by
  obtain ⟨mi, lim, sh, n, h1, h2, h3, h4, h5⟩ := hm
  have hlen : (smbytes S F.MODULE x).length = 65536 * n := by rw [smbytes_eq, h1]; exact h4
  have hmem : «$mem» (.«%;%» S F) x = some mi := by rw [smem_eq]; exact h1
  have hi : instr.wf (.«MEMORY.SIZE» x) := .«MEMORY.SIZE» hx
  refine wp_ops_e (ops := []) (k := 0) (by simp) rfl hz hVa hV hrest rfl (by simp) (by simp) hi ?_ ?_
  · refine ⟨_, [.CONST .I32 (uN.«%» n)], «Base.MEMORY.SIZE.sound» (.«r_memory.size_I32» (lim := lim) (share' := sh)
      ?_ hz hx h3 ?_ ?_ hz ?_ ?_), hz, constwf (u32wf n (Nat.lt_of_le_of_lt h5 (by decide)))⟩
    · rw [uok (Nat.lt_of_le_of_lt h5 (by decide))]; rfl
    · rw [hmem]; simp only [bind, Option.bind, «$Ki», h4]; exact congrArg some (decide_eq_true (Nat.mul_comm n 65536))
    · rw [hmem]; simp [bind, Option.bind, h2]
    · intro v hv; simp [cfgL] at hv; subst hv; exact hi
    · exact constwf (u32wf n (Nat.lt_of_le_of_lt h5 (by decide)))
  · intro V2 z' l'' hb
    change «Base.MEMORY.SIZE» _ _ at hb
    generalize hc : config.«%;%» (state.«%;%» S F) (V2 ++ [instr.«MEMORY.SIZE» x]) = c at hb
    generalize hc' : config.«%;%» z' l'' = c' at hb
    cases hb with
    | «r_memory.size_I32» a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
      injection hc with e1 e2; subst e1
      obtain ⟨rfl, hl⟩ := snoc_inv (show V2 ++ _ = [] ++ [_] from e2); cases hl
      injection hc' with e3 e4; subst e3 e4
      rw [hmem] at a5; simp only [bind, Option.bind, «$Ki», h4, Option.some.injEq] at a5
      have a5 := ofDec a5
      rename_i n1 _ _ _
      have a5 : n1 * 65536 = 65536 * n := a5
      obtain rfl : n1 = n := Nat.eq_of_mul_eq_mul_right (show 0 < 65536 by decide) (a5.trans (Nat.mul_comm _ _))
      refine ⟨rfl, fun _ => ⟨keep_refl _, ?_⟩⟩
      have := hk _ hlen (by omega)
      simp only [List.take_length, Nat.sub_zero, cfgS]; exact this
    | «r_memory.size_I64» a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
      injection hc with e1 e2; subst e1
      obtain ⟨rfl, hl⟩ := snoc_inv (show V2 ++ _ = [] ++ [_] from e2); cases hl
      rw [hmem] at a6; simp [bind, Option.bind, h2] at a6

/-! ## memory.grow -/

/-- 메모리 하나를 `n`쪽 늘린 것 -/
def growm (mi : meminst) (n : Nat) : meminst :=
  match mi.TYPE with
  | .«%%PAGE%» a (.«[%..%]» _ j) sh =>
    { TYPE := .«%%PAGE%» a (.«[%..%]» (uN.«%» (mi.BYTES.length / 65536 + n)) j) sh,
      BYTES := mi.BYTES ++ List.replicate (n * 65536) (byte.«%» 0) }

def sgrow (S : store) (m : moduleinst) (x : idx) (n : Nat) : store :=
  match m.MEMS[uval x]? with
  | some a =>
    match S.MEMS[a]? with
    | some mi => { S with MEMS := S.MEMS.set a (growm mi n) }
    | none => S
  | none => S

theorem rat_page (k : Nat) : ratDiv ((65536 * k : Nat) : Rat) ((64 * «$Ki» : Nat) : Rat) = some ((k : Nat) : Rat) := by
  unfold ratDiv «$Ki»; simp; rw [Rat.mul_comm]; exact Rat.mul_div_cancel (by decide)

theorem growmem_fin {mi' : meminst} {at0 : addrtype} {i0 i1 : u64} {j0 : Option u64} {sh0 sh : share} {lim : limits}
    {bs : List byte} {n k w : Nat} {q : Rat}
    (hT : (memtype.«%%PAGE%» at0 (.«[%..%]» i0 j0) sh0) = memtype.«%%PAGE%» .I32 lim sh)
    (hl : bs.length = 65536 * k)
    (hq : ratDiv ((bs.length : Nat) : Rat) ((64 * «$Ki» : Nat) : Rat) = some q)
    (hw : intToNat (((«$size» at0.to_numtype : Nat) : Int) - ((16 : Nat) : Int)) = some w)
    (hm : mi' = { TYPE := .«%%PAGE%» at0 (.«[%..%]» i1 j0) sh0,
                  BYTES := bs.append (List.replicate (n * (64 * «$Ki»)) (byte.«%» 0)) })
    (hi : ((i1.1 : Nat) : Rat) = q + ((n : Nat) : Rat)) (hb : i1.1 ≤ 2 ^ w) :
    mi' = growm { TYPE := .«%%PAGE%» at0 (.«[%..%]» i0 j0) sh0, BYTES := bs } n ∧ k + n ≤ 65536 := by
  cases hT
  rw [hl, rat_page] at hq
  cases hq
  rw [← Rat.natCast_add, Rat.natCast_inj] at hi
  have h16 : w = 16 := by simpa [intToNat, «$size», addrtype.to_numtype] using hw.symm
  subst h16
  cases i1 with
  | «%» v =>
  simp only at hi hb
  subst hi hm
  refine ⟨?_, by omega⟩
  simp only [growm, hl, Nat.mul_div_cancel_left k (show 0 < 65536 by decide)]
  rfl

theorem growmem_inv {mi mi' : meminst} {lim : limits} {sh : share} {n : Nat} (hT : mi.TYPE = .«%%PAGE%» .I32 lim sh)
    {k : Nat} (hl : mi.BYTES.length = 65536 * k)
    (h : «$growmem» mi n = some (some mi')) : mi' = growm mi n ∧ k + n ≤ 65536 := by
  unfold «$growmem» at h
  simp only at h
  split at h
  · simp at h
  · rename_i v hv
    subst h
    obtain ⟨g, -, hk⟩ := guessC_some hv
    clear hv
    destr
    try simp only at hk
    peel hk
    simp only [Option.some.injEq, bind, Option.bind_eq_some_iff, decide_eq_true_eq] at *
    destr; undec; subst_vars
    exact growmem_fin hT hl ‹ratDiv _ _ = some _› ‹intToNat _ = some _› (ofDec ‹_›) (ofDec ‹_›) (ofDec ‹_›)

/-- 늘린 뒤의 메모리 -/
theorem smem_sgrow {S : store} {m : moduleinst} {x : idx} {mi : meminst} (n : Nat)
    (h : smem S m x = some mi) : smem (sgrow S m x n) m x = some (growm mi n) := by
  unfold smem at h ⊢; unfold sgrow
  cases ha : m.MEMS[uval x]? with
  | none => simp [ha] at h
  | some a =>
    simp only [ha, Option.bind_some] at h ⊢
    have hl : a < S.MEMS.length := (List.getElem?_eq_some_iff.mp h).1
    simp [h, List.getElem?_set_self hl]

@[simp, wpe_keep] theorem sgrow_FUNCS (S : store) (m : moduleinst) (x : idx) (n : Nat) :
    (sgrow S m x n).FUNCS = S.FUNCS := by
  unfold sgrow; split
  · split <;> rfl
  · rfl

theorem sgrow_fields (S : store) (m : moduleinst) (x : idx) (n : Nat) :
    (sgrow S m x n).GLOBALS = S.GLOBALS ∧ (sgrow S m x n).TABLES = S.TABLES ∧ (sgrow S m x n).FUNCS = S.FUNCS ∧
    (sgrow S m x n).STRUCTS = S.STRUCTS ∧ (sgrow S m x n).ARRAYS = S.ARRAYS ∧ (sgrow S m x n).EXNS = S.EXNS := by
  unfold sgrow; split
  · split <;> simp
  · simp

theorem growm_bytes (mi : meminst) (n : Nat) :
    (growm mi n).BYTES = mi.BYTES ++ List.replicate (n * 65536) (byte.«%» 0) := by
  unfold growm; split; rfl

theorem smbytes_sgrow {S : store} {m : moduleinst} {x : idx} (n : Nat) (h : MemOk S m x) :
    smbytes (sgrow S m x n) m x = smbytes S m x ++ List.replicate (n * 65536) (byte.«%» 0) := by
  obtain ⟨mi, lim, sh, k, h1, -⟩ := h
  rw [smbytes_eq, smbytes_eq, smem_sgrow n h1, h1]; exact growm_bytes mi n

theorem smbytes_sgrow_len {S : store} {m : moduleinst} {x : idx} {n : Nat} (h : MemOk S m x) :
    (smbytes (sgrow S m x n) m x).length = (smbytes S m x).length + 65536 * n := by
  rw [smbytes_sgrow n h]; simp; omega

theorem sld_sgrow {S : store} {m : moduleinst} {x : idx} {n k e : Nat} (h : MemOk S m x)
    (hb : e + k ≤ (smbytes S m x).length) : sld k (sgrow S m x n) m x e = sld k S m x e := by
  unfold sld; rw [smbytes_sgrow n h, List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]

@[wpe_ld] theorem sgval_sgrow (S : store) (m m' : moduleinst) (x y : idx) (n : Nat) :
    sgval (sgrow S m' y n) m x = sgval S m x := by
  simp only [sgval, (sgrow_fields S m' y n).1]

theorem memOk_sgrow {S : store} {m : moduleinst} {x : idx} {n k : Nat} (h : MemOk S m x)
    (hk : (smbytes S m x).length = 65536 * k) (hn : k + n ≤ 65536) : MemOk (sgrow S m x n) m x := by
  obtain ⟨mi, lim, sh, k', h1, h2, h3, h4, h5⟩ := h
  rw [smbytes_eq, h1] at hk
  obtain rfl : k' = k := by simp only at hk; omega
  cases lim with
  | «[%..%]» i j =>
  refine ⟨_, .«[%..%]» (uN.«%» (k' + n)) j, sh, k' + n, smem_sgrow n h1, ?_, ?_, ?_, hn⟩
  · unfold growm; simp only [h2, h4, Nat.mul_div_cancel_left k' (show 0 < 65536 by decide)]
  · cases h3 with
    | «[%..%]» a b =>
      refine .«[%..%]» ?_ b
      exact uN.wf.«%» (by simp [intToNat, Option.bind]; omega)
  · rw [growm_bytes]; simp [h4]; omega

theorem wp_memgrow_e {Φ : state → List instr → Prop} {S : store} {F : frame} {V rest : List instr} {x : idx} {n : Nat}
    (hops : V.drop (V.length - 1) = [.CONST .I32 (uN.«%» n)])
    (hz : state.wf (.«%;%» S F)) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest) (hx : idx.wf x) (hn : n < 2 ^ 32)
    (hm : MemOk S F.MODULE x) (hA : R.acc .wild) (hR : Keep R (.«%;%» S F) (.«%;%» (sgrow S F.MODULE x n) F))
    (hfail : WPK R Φ (.«%;%» S F) (V.take (V.length - 1) ++ [.CONST .I32 (uN.«%» 4294967295)] ++ rest))
    (hk : ∀ k, (smbytes S F.MODULE x).length = 65536 * k → k + n ≤ 65536 →
      state.wf (.«%;%» (sgrow S F.MODULE x n) F) →
      WPK R Φ (.«%;%» (sgrow S F.MODULE x n) F) (V.take (V.length - 1) ++ [.CONST .I32 (uN.«%» k)] ++ rest)) :
    WPK R Φ (.«%;%» S F) (V ++ [.«MEMORY.GROW» x] ++ rest) := by
  have hi : instr.wf (.«MEMORY.GROW» x) := .«MEMORY.GROW» hx
  have h32 : (((@uN.«%».ok? 32 n)).isSome = true) := by rw [uok hn]; rfl
  obtain ⟨mi, lim, sh, k, h1, h2, h3, h4, h5⟩ := hm
  have hlen : (smbytes S F.MODULE x).length = 65536 * k := by rw [smbytes_eq, h1]; exact h4
  have hmem : «$mem» (.«%;%» S F) x = some mi := by rw [smem_eq]; exact h1
  refine wp_ops_d hops rfl hz hVa hV hrest rfl (by simp) (by simp) hi ?_ ?_
    (by intro y hy; simp only [fpI, fpP, List.mem_singleton] at hy; subst hy; exact hA)
  · exact ⟨_, [.CONST .I32 (uN.«%» 4294967295)], «Base.MEMORY.GROW.sound» (.«s_memory.grow-fail_I32» rfl h32 hz hx), hz,
      constwf (u32wf _ (by decide))⟩
  · intro V2 z' l'' hb
    change «Base.MEMORY.GROW» _ _ at hb
    generalize hc : config.«%;%» (state.«%;%» S F) (V2 ++ [instr.«MEMORY.GROW» x]) = c at hb
    generalize hc' : config.«%;%» z' l'' = c' at hb
    cases hb with
    | «s_memory.grow-succeed_I32» a1 a2 a3 a4 a5 a6 a7 =>
      injection hc with e1 e2; subst e1
      obtain ⟨rfl, hl⟩ := snoc_inv (show V2 ++ _ = [_] ++ [_] from e2); cases hl
      subst hc'
      rename_i n1 mi1
      rw [hmem] at a7 a1
      have hg : «$growmem» mi n1 = some (some mi1) := by
        cases hg : «$growmem» mi n1 with
        | none => simp [hg, bind, Option.bind] at a7
        | some r =>
          cases r with
          | none => simp [hg, bind, Option.bind] at a7
          | some mi2 =>
            simp only [hg, bind, Option.bind, id, Option.some.injEq] at a7
            rw [ofDec a7]
      obtain ⟨rfl, hle⟩ := growmem_inv h2 h4 hg
      have hw : «$with_meminst» (.«%;%» S F) x (growm mi n1) = some (.«%;%» (sgrow S F.MODULE x n1) F) := by
        cases x with
        | «%» xk =>
        unfold smem at h1
        unfold «$with_meminst» sgrow
        simp only [«$fof», «$frame», «$sof», «$store», uval, bind, Option.bind] at h1 ⊢
        cases ha : F.MODULE.MEMS[xk]? with
        | none => simp [ha] at h1
        | some a =>
          simp only [ha] at h1 ⊢
          simp [listModify, h1]
      rw [hw] at a1
      simp only [bind, Option.bind, h4, rat_page, rat_toNat, uok (show k < 2 ^ 32 by omega), Option.some.injEq,
        config.«%;%».injEq] at a1
      obtain ⟨rfl, rfl⟩ := a1
      refine ⟨rfl, by simp [sdepth], fun he => ?_⟩
      simp only [List.cons.injEq, and_true] at he
      cases he
      refine ⟨hR, hk k hlen hle ?_⟩
      cases hz with
      | «%;%» hS hF =>
      refine state.wf.«%;%» ?_ hF
      unfold sgrow
      split
      · split
        · cases S with
          | mk t g ms tb fs ds es ss as xs =>
          cases hS with
          | mk q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 =>
          refine store.wf.mk q0 q1 ?_ q3 q4 q5 q6 q7 q8 q9
          intro m hm
          rename_i a _ _ mi' hmi'
          have : mi' = mi := by
            unfold smem at h1; simp_all
          subst this
          rcases List.mem_or_eq_of_mem_set hm with hm | rfl
          · exact q2 m hm
          · assumption
        · exact hS
      · exact hS
    | «s_memory.grow-fail_I32» a1 a2 a3 a4 =>
      injection hc with e1 e2; subst e1
      obtain ⟨rfl, hl⟩ := snoc_inv (show V2 ++ _ = [_] ++ [_] from e2); cases hl
      have a1 : some (config.«%;%» (.«%;%» S F) [.CONST .I32 (uN.«%» 4294967295)]) = some _ := a1
      cases a1; injection hc' with e3 e4; subst e3 e4
      refine ⟨rfl, by simp [sdepth], fun _ => ⟨keep_refl _, hfail⟩⟩
    | «s_memory.grow-succeed_I64» a1 a2 a3 a4 a5 a6 a7 =>
      injection hc with e1 e2; subst e1
      obtain ⟨rfl, hl⟩ := snoc_inv (show V2 ++ _ = [_] ++ [_] from e2); cases hl
      subst hc'
      refine ⟨rfl, ?_, fun he => by cases he⟩
      obtain ⟨c1, a1, a1'⟩ := Option.bind_eq_some_iff.mp a1
      cases a1'
      obtain ⟨c2, -, a1⟩ := Option.bind_eq_some_iff.mp a1
      obtain ⟨c3, a1, a1'⟩ := Option.bind_eq_some_iff.mp a1
      cases a1'
      obtain ⟨c4, a1, a1'⟩ := Option.bind_eq_some_iff.mp a1
      cases a1'
      obtain ⟨c5, a1, a1'⟩ := Option.bind_eq_some_iff.mp a1
      cases a1'
      obtain ⟨c6, a1, a1'⟩ := Option.bind_eq_some_iff.mp a1
      cases a1'
      obtain ⟨c7, a1, a1'⟩ := Option.bind_eq_some_iff.mp a1
      cases a1'
      first | rfl | exact (sdepth_val (.CONST _ _) []).trans sdepth_nil | simp [sdepth]
    | «s_memory.grow-fail_I64» a1 a2 a3 a4 =>
      injection hc with e1 e2; subst e1
      obtain ⟨rfl, hl⟩ := snoc_inv (show V2 ++ _ = [_] ++ [_] from e2); cases hl
      have a1 : some (config.«%;%» (.«%;%» S F) [.CONST .I64 (uN.«%» 18446744073709551615)]) = some _ := a1
      cases a1; injection hc' with e3 e4; subst e3 e4
      exact ⟨rfl, by simp [sdepth], fun he => by cases he⟩

end
end Jeongbon.Rules
