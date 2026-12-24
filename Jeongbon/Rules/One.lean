import Jeongbon.Rules.Ops
import Jeongbon.Decode.FBytes
import Jeongbon.Num.Inv

/-!
# 명령 하나의 규칙 틀 (무신뢰, design.md 8.8)

새 명령을 더하는 일은 두 가지만 보이면 된다.
1. 피연산자 `ops` 뒤의 명령 `i`가 한 스텝 간다 (`hstep`).
2. 기본 스텝을 뒤집으면 피연산자 개수가 `k`이고, 결과마다 이어 갈 수 있다 (`hinv`).
-/

set_option linter.unusedSectionVars false

namespace Jeongbon.Rules
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab Jeongbon.Num Jeongbon.Decode

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]
  {R : Foot}

theorem wp_ops_e {Φ : state → List instr → Prop} {z : state} {V rest ops : List instr} {i : instr} {k : Nat}
    (hops : V.drop (V.length - k) = ops) (hk : ops.length = k)
    (hz : state.wf z) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest)
    (hi : isValI i = false) (hT : i ≠ .TRAP) (hR : i ≠ .THROW_REF) (hwi : instr.wf i)
    (hstep : ∃ z' r, Step (.«%;%» z (ops ++ [i])) (.«%;%» z' r) ∧ state.wf z' ∧ WfL r)
    (hinv : ∀ V2 z' l'', BaseOf i (.«%;%» z (V2 ++ [i])) (.«%;%» z' l'') → V2.length = k ∧
      (V2 = ops → Keep R z z' ∧ WPK R Φ z' (V.take (V.length - k) ++ l'' ++ rest)))
    (hp : plainB i = true := by rfl)
    (hf : ∀ x ∈ fpI («$fof» z) V i, R.acc x := by fp_none) :
    WPK R Φ z (V ++ [i] ++ rest) := by
  have e := take_drop_eq hops
  have hVa' : AllVal (V.take (V.length - k)) := fun v hv => hVa v (List.mem_of_mem_take hv)
  obtain ⟨vals, e2, hvals⟩ := vals_of_allVal hVa' (wfL_take hV _)
  have hopsw : WfL ops := by rw [← hops]; intro v hv; exact hV v (List.mem_of_mem_drop hv)
  refine wp_base hz hVa hV hi hT hR hwi hrest ?_ ?_ hp hf
  · obtain ⟨z', r, hs, hz', hr⟩ := hstep
    refine ⟨z', vals.map val.to_instr ++ r, ?_, hz', wfL_append.mpr ⟨wfL_vals hvals, hr⟩⟩
    have := step_ctxt (is1 := []) hz hvals (wfL_append.mpr ⟨hopsw, by simp [WfL]; exact hwi⟩) (by simp) hz' hr hs
    rw [e, e2]; simpa using this
  · intro W V2 z' l'' hWV hb
    obtain ⟨hl, h⟩ := hinv V2 z' l'' hb
    have h1 : V.take (V.length - k) ++ ops = W ++ V2 := by rw [← e]; exact hWV
    obtain ⟨h2, h3⟩ := List.append_inj' h1 (by omega)
    obtain ⟨h4, h5⟩ := h h3.symm
    rw [← h2]; exact ⟨h4, h5⟩

/-! ## 32·64비트 값의 적격성 -/

theorem u64wf (a : Nat) (h : a < 2^64) : num_.wf .I64 (uN.«%» a) := by
  show uN.wf _ _
  exact uN.wf.«%» (by simp [intToNat, «$sizenn», «$size», Inn.to_numtype, Option.bind]; omega)

theorem u64wf_inv {k : Nat} (h : num_.wf .I64 (uN.«%» k : num_ .I64)) : k < 2 ^ 64 := by
  cases h with
  | «%» h => simp [intToNat, «$sizenn», «$size», Inn.to_numtype, Option.bind] at h; omega

/-! ## 읽기: 폭과 뜻 -/

/-- 읽기 명령 `LOAD t lo`는 `k`바이트를 읽어 낮은 바이트부터 읽은 수 `v`로 `f v`를 낸다 -/
structure LoadSem (t : numtype) (lo : Option (loadop_ t)) (k : Nat) (f : Nat → num_ t) : Prop where
  pos : 0 < k
  width : loadN t lo / 8 = k
  wf : ∀ v, v < 256 ^ k → num_.wf t (f v)
  iwf : ∀ x ao, idx.wf x → memarg.wf ao → instr.wf (.LOAD t lo x ao)
  step : ∀ {z : state} {x : idx} {ao : memarg} {n : Nat} {mi : meminst} {bs : List byte}, state.wf z → n < 2^32 →
    idx.wf x → memarg.wf ao → «$mem» z x = some mi → listSlice mi.BYTES (n + uval ao.OFFSET) k = some bs →
    bs.length = k → (∀ b ∈ bs, bval b < 256) →
    Step (.«%;%» z [.CONST .I32 (uN.«%» n), .LOAD t lo x ao]) (.«%;%» z [.CONST t (f (ldv bs))])
  inv : ∀ {z z' : state} {x : idx} {ao : memarg} {V2 l'' : List instr},
    BaseOf (.LOAD t lo x ao) (.«%;%» z (V2 ++ [.LOAD t lo x ao])) (.«%;%» z' l'') →
    ∃ (at' : addrtype) (a : num_ (addrtype.to_numtype at')), V2 = [.CONST (addrtype.to_numtype at') a] ∧ z' = z ∧
      ∀ n, instr.CONST (addrtype.to_numtype at') a = .CONST .I32 (uN.«%» n) →
      ((∃ mi bs, «$mem» z x = some mi ∧ listSlice mi.BYTES (n + uval ao.OFFSET) k = some bs ∧
          l'' = [.CONST t (f (ldv bs))]) ∨
       ∃ mi, «$mem» z x = some mi ∧ mi.BYTES.length < n + uval ao.OFFSET + k)

theorem uN_wf_iff (N i : Nat) : uN.wf N (uN.«%» i) ↔ i < 2 ^ N := by
  have h1 := Nat.two_pow_pos N
  have h2 : (((2 : Nat) ^ N : Nat) : Int) - ((1 : Nat) : Int) = ((2 ^ N - 1 : Nat) : Int) := by omega
  constructor
  · intro h
    cases h with
    | «%» h =>
      simp only [h2, intToNat, Int.natCast_nonneg, if_true, Int.toNat_natCast, bind, Option.bind] at h
      simp at h; omega
  · intro h
    refine uN.wf.«%» ?_
    simp only [h2, intToNat, Int.natCast_nonneg, if_true, Int.toNat_natCast, bind, Option.bind]
    simp; omega

theorem ibytes_inj {k : Nat} {c : iN (8 * k)} (hc : iN.wf (8 * k) c) {bs : List byte}
    (h : «$ibytes_» (8 * k) c = bs) : c = uN.«%» (ldv bs) := by
  rw [ibytes_leb] at h; subst h
  cases c with
  | «%» j =>
    have hj : j < 256 ^ k := by
      have := (uN_wf_iff _ _).mp hc; rwa [Nat.pow_mul] at this
    simp only [uval, ldv_leb]; rw [Nat.mod_eq_of_lt hj]

theorem ibytes_ldv {k : Nat} {bs : List byte} (hl : bs.length = k) (hb : ∀ b ∈ bs, bval b < 256) :
    «$ibytes_» (8 * k) (uN.«%» (ldv bs)) = bs := by
  rw [ibytes_leb]; subst hl; exact leb_ldv bs hb

theorem iN_wf {k v : Nat} (h : v < 256 ^ k) : iN.wf (8 * k) (uN.«%» v) := by
  exact (uN_wf_iff _ _).mpr (by rw [Nat.pow_mul]; exact h)

theorem oob_inv {z : state} {x : idx} {n o k : Nat}
    (h : ((ratDiv (((8 * k : Nat) : Rat)) (((8 : Nat) : Nat) : Rat) >>= fun v5 => some (((n + o : Nat) : Rat) + v5)) >>=
      fun v6 => (((((«$mem» z x) >>= fun v1 => some v1.BYTES) >>= fun v2 => some (List.length v2)) >>= fun v3 =>
        some ((v3 : Nat) : Rat)) >>= fun v4 => some v4) >>= fun v7 => some (decide (v6 > v7))) = some true) :
    ∃ mi, «$mem» z x = some mi ∧ mi.BYTES.length < n + o + k := by
  rw [rat_div8] at h
  cases hm : («$mem» z x) with
  | none => simp [hm, bind, Option.bind] at h
  | some mi =>
    refine ⟨mi, rfl, ?_⟩
    simp only [hm, bind, Option.bind, Option.some.injEq, decide_eq_true_eq] at h
    rw [← Rat.natCast_add, gt_iff_lt, Rat.natCast_lt_natCast] at h
    exact h

theorem slice_inv {z : state} {x : idx} {n o k : Nat} {bs : List byte} {d : ∀ v : List byte, Decidable (bs = v)}
    (h : (((((«$mem» z x) >>= fun v2 => some v2.BYTES) >>= fun v3 =>
      (ratDiv (((8 * k : Nat) : Rat)) (((8 : Nat) : Nat) : Rat) >>= fun v1 => ratToNat v1) >>= fun v4 =>
        listSlice v3 (n + o) v4) >>= fun v5 => some v5) >>= fun v6 => some (@decide (bs = v6) (d v6))) = some true) :
    ∃ mi, «$mem» z x = some mi ∧ listSlice mi.BYTES (n + o) k = some bs := by
  rw [rat_div8] at h
  cases hm : («$mem» z x) with
  | none => simp [hm, bind, Option.bind] at h
  | some mi =>
    refine ⟨mi, rfl, ?_⟩
    simp only [hm, bind, Option.bind, rat_toNat] at h
    cases hs : listSlice mi.BYTES (n + o) k with
    | none => simp [hs] at h
    | some b => simp [hs] at h; rw [h]

theorem slice_intro {z : state} {x : idx} {n o k : Nat} {bs : List byte} {mi : meminst}
    {d : ∀ v : List byte, Decidable (bs = v)}
    (hm : «$mem» z x = some mi) (hs : listSlice mi.BYTES (n + o) k = some bs) :
    (((((«$mem» z x) >>= fun v2 => some v2.BYTES) >>= fun v3 =>
      (ratDiv (((8 * k : Nat) : Rat)) (((8 : Nat) : Nat) : Rat) >>= fun v1 => ratToNat v1) >>= fun v4 =>
        listSlice v3 (n + o) v4) >>= fun v5 => some v5) >>= fun v6 => some (@decide (bs = v6) (d v6))) = some true := by
  rw [rat_div8]; simp [hm, bind, Option.bind, rat_toNat, hs]

/-! ## 읽기 명령들 -/

set_option hygiene false in
macro "load_inv" : tactic => `(tactic| (
  intro z z' x ao V2 l'' hb
  change «Base.LOAD» _ _ at hb
  generalize hc : config.«%;%» z (V2 ++ [_]) = c at hb
  generalize hc' : config.«%;%» z' l'' = c' at hb
  cases hb
  all_goals (injection hc' with e3 e4; injection hc with e1 e2; subst e1 e3 e4
             obtain ⟨rfl, hl⟩ := snoc_inv (show V2 ++ _ = [_] ++ [_] from e2)
             cases hl)))

set_option hygiene false in
macro "load_step " r:ident : tactic => `(tactic| (
  intro z x ao n mi bs hz hn hx hao hm hs hl hb
  have hnw : num_.wf (addrtype.to_numtype .I32) (uN.«%» n : num_ .I32) := u32wf _ hn
  have hi := (iwf x ao hx hao)
  refine «Base.LOAD.sound» ($r hz hnw hx hao ?_ ?_ hz ?_ ?_)))

theorem loadwf {t : numtype} {lo : Option (loadop_ t)} {x : idx} {ao : memarg} {n : Nat} (hn : n < 2 ^ 32)
    (h : instr.wf (.LOAD t lo x ao)) :
    ∀ v ∈ [instr.CONST .I32 (uN.«%» n), .LOAD t lo x ao], instr.wf v := by
  intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl
  · exact instr.wf.CONST (u32wf _ hn)
  · exact h

theorem constwf {t : numtype} {c : num_ t} (h : num_.wf t c) : ∀ v ∈ [instr.CONST t c], instr.wf v := by
  intro v hv; simp at hv; subst hv; exact instr.wf.CONST h

theorem load_i32 : LoadSem .I32 none 4 (fun v => uN.«%» v) where
  pos := by decide
  width := rfl
  wf v h := u32wf v (by simpa using h)
  iwf x ao h1 h2 := instr.wf.LOAD (by simp) h1 h2
  step := by
    intro z x ao n mi bs hz hn hx hao hm hs hl hb
    have hv : num_.wf .I32 (uN.«%» (ldv bs) : num_ .I32) := iN_wf (k := 4) (by rw [← hl]; exact ldv_lt bs hb)
    have h1 : «$nbytes_» .I32 (uN.«%» (ldv bs) : num_ .I32) = bs := ibytes_ldv (k := 4) hl hb
    exact «Base.LOAD.sound» (.«r_load-num-val_I32_I32» hz (u32wf _ hn) hx hao hv
      (by rw [h1]; exact slice_intro (k := 4) (o := uval ao.OFFSET) hm hs) hz
      (loadwf hn (instr.wf.LOAD (by simp) hx hao)) (constwf hv))
  inv := by
    load_inv
    · refine ⟨_, _, rfl, rfl, fun n hn => .inr ?_⟩
      have hh : (_ : Option Bool) = some true := ‹_›
      cases hn; exact oob_inv (k := 4) (o := uval ao.OFFSET) hh
    · exact ⟨_, _, rfl, rfl, fun n hn => by cases hn⟩
    · refine ⟨_, _, rfl, rfl, fun n hn => .inl ?_⟩
      have hh : (_ : Option Bool) = some true := ‹_›
      cases hn
      obtain ⟨mi, hm, hs⟩ := slice_inv (k := 4) (o := uval ao.OFFSET) hh
      exact ⟨mi, _, hm, hs, congrArg (fun c => [instr.CONST numtype.I32 c]) (ibytes_inj (k := 4) (by show num_.wf .I32 _; assumption) rfl)⟩
    · exact ⟨_, _, rfl, rfl, fun n hn => by cases hn⟩

theorem load_i64 : LoadSem .I64 none 8 (fun v => uN.«%» v) where
  pos := by decide
  width := rfl
  wf v h := u64wf v (by simpa using h)
  iwf x ao h1 h2 := instr.wf.LOAD (by simp) h1 h2
  step := by
    intro z x ao n mi bs hz hn hx hao hm hs hl hb
    have hv : num_.wf .I64 (uN.«%» (ldv bs) : num_ .I64) := iN_wf (k := 8) (by rw [← hl]; exact ldv_lt bs hb)
    have h1 : «$nbytes_» .I64 (uN.«%» (ldv bs) : num_ .I64) = bs := ibytes_ldv (k := 8) hl hb
    exact «Base.LOAD.sound» (.«r_load-num-val_I32_I64» hz (u32wf _ hn) hx hao hv
      (by rw [h1]; exact slice_intro (k := 8) (o := uval ao.OFFSET) hm hs) hz
      (loadwf hn (instr.wf.LOAD (by simp) hx hao)) (constwf hv))
  inv := by
    load_inv
    · refine ⟨_, _, rfl, rfl, fun n hn => .inr ?_⟩
      have hh : (_ : Option Bool) = some true := ‹_›
      cases hn; exact oob_inv (k := 8) (o := uval ao.OFFSET) hh
    · exact ⟨_, _, rfl, rfl, fun n hn => by cases hn⟩
    · refine ⟨_, _, rfl, rfl, fun n hn => .inl ?_⟩
      have hh : (_ : Option Bool) = some true := ‹_›
      cases hn
      obtain ⟨mi, hm, hs⟩ := slice_inv (k := 8) (o := uval ao.OFFSET) hh
      exact ⟨mi, _, hm, hs, congrArg (fun c => [instr.CONST numtype.I64 c]) (ibytes_inj (k := 8) (by show num_.wf .I64 _; assumption) rfl)⟩
    · exact ⟨_, _, rfl, rfl, fun n hn => by cases hn⟩

/-- 실수의 바이트열은 비트 값의 `leb`이다 -/
theorem fbytes_leb32 (c : num_ .F32) (hc : num_.wf .F32 c) :
    «$nbytes_» .F32 c = leb 4 (fenc 32 c) := by
  show littleEndian (fbitsOf 32 c) = _
  rw [(enc32 c hc).2.1]
  have e2 := le_bitsOf (k := 4) (w := fenc 32 c)
  rw [show (8 * 4 : Nat) = 32 from rfl] at e2
  rw [e2]

theorem fbytes_leb64 (c : num_ .F64) (hc : num_.wf .F64 c) :
    «$nbytes_» .F64 c = leb 8 (fenc 64 c) := by
  show littleEndian (fbitsOf 64 c) = _
  rw [(enc64 c hc).2.1]
  have e2 := le_bitsOf (k := 8) (w := fenc 64 c)
  rw [show (8 * 8 : Nat) = 64 from rfl] at e2
  rw [e2]

theorem nenc_i32 (v : Nat) (hv : v < 2 ^ 32) : nenc .I32 (uN.«%» v : num_ .I32) = v := by
  show ofBits (bitsOf 32 v) = _
  rw [ofBits_bitsOf, Nat.mod_eq_of_lt hv]

theorem nenc_i64 (v : Nat) (hv : v < 2 ^ 64) : nenc .I64 (uN.«%» v : num_ .I64) = v := by
  show ofBits (bitsOf 64 v) = _
  rw [ofBits_bitsOf, Nat.mod_eq_of_lt hv]

/-- 비트 값에서 다시 읽으면 제자리 -/
theorem reint32_roundtrip {c : num_ .F32} (hc : num_.wf .F32 c) :
    «$reinterpret__» .I32 .F32 (uN.«%» (fenc 32 c)) = c := by
  have h1 : nenc .I32 (uN.«%» (fenc 32 c) : num_ .I32) = fenc 32 c :=
    nenc_i32 _ (enc32 c hc).1
  rw [reint_eq]
  show creint .I32 .F32 _ = c
  unfold creint
  rw [ite_eq_left (show nsz .I32 = nsz .F32 by decide), h1]
  show Jeongbon.Num.fdec 32 23 8 (fenc 32 c) = c
  have h2 : fbitsOf 32 (Jeongbon.Num.fdec 32 23 8 (fenc 32 c)) = fbitsOf 32 c := by
    rw [Jeongbon.Num.fbits_fdec .f32, (enc32 c hc).2.1]
  exact Jeongbon.Num.fbits_inj .f32 (Jeongbon.Num.fdec_wf .f32 _) hc h2

theorem reint64_roundtrip {c : num_ .F64} (hc : num_.wf .F64 c) :
    «$reinterpret__» .I64 .F64 (uN.«%» (fenc 64 c)) = c := by
  have h1 : nenc .I64 (uN.«%» (fenc 64 c) : num_ .I64) = fenc 64 c :=
    nenc_i64 _ (enc64 c hc).1
  rw [reint_eq]
  show creint .I64 .F64 _ = c
  unfold creint
  rw [ite_eq_left (show nsz .I64 = nsz .F64 by decide), h1]
  show Jeongbon.Num.fdec 64 52 11 (fenc 64 c) = c
  have h2 : fbitsOf 64 (Jeongbon.Num.fdec 64 52 11 (fenc 64 c)) = fbitsOf 64 c := by
    rw [Jeongbon.Num.fbits_fdec .f64, (enc64 c hc).2.1]
  exact Jeongbon.Num.fbits_inj .f64 (Jeongbon.Num.fdec_wf .f64 _) hc h2

/-- `f32.load`: `«$reinterpret__» .I32 .F32`로 읽는다 -/
theorem load_f32 : LoadSem .F32 none 4 (fun v => «$reinterpret__» .I32 .F32 (uN.«%» v)) where
  pos := by decide
  width := rfl
  wf v _ := by
    show num_.wf .F32 («$reinterpret__» .I32 .F32 (uN.«%» v))
    rw [reint_eq]
    show num_.wf .F32 (creint .I32 .F32 _)
    unfold creint
    rw [ite_eq_left (show nsz .I32 = nsz .F32 by decide)]
    exact ndec_wf .F32 _
  iwf x ao h1 h2 := instr.wf.LOAD (by simp) h1 h2
  step := by
    intro z x ao n mi bs hz hn hx hao hm hs hl hb
    have hv : num_.wf .F32 («$reinterpret__» .I32 .F32 (uN.«%» (ldv bs))) := by
      have hlt : ldv bs < 256 ^ 4 := by rw [← hl]; exact ldv_lt bs hb
      have h1 : nenc .I32 (uN.«%» (ldv bs) : num_ .I32) = ldv bs := nenc_i32 _ (by simpa using hlt)
      rw [reint_eq]
      show num_.wf .F32 (creint .I32 .F32 _)
      unfold creint
      rw [ite_eq_left (show nsz .I32 = nsz .F32 by decide), h1]
      exact ndec_wf .F32 _
    have h1 : «$nbytes_» .F32 («$reinterpret__» .I32 .F32 (uN.«%» (ldv bs))) = bs := by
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
    exact «Base.LOAD.sound» (.«r_load-num-val_I32_F32» hz (u32wf _ hn) hx hao hv
      (by rw [h1]; exact slice_intro (k := 4) (o := uval ao.OFFSET) hm hs) hz
      (loadwf hn (instr.wf.LOAD (by simp) hx hao)) (constwf hv))
  inv := by
    load_inv
    · refine ⟨_, _, rfl, rfl, fun n hn => .inr ?_⟩
      have hh : (_ : Option Bool) = some true := ‹_›
      cases hn; exact oob_inv (k := 4) (o := uval ao.OFFSET) hh
    · exact ⟨_, _, rfl, rfl, fun n hn => by cases hn⟩
    · refine ⟨_, _, rfl, rfl, fun n hn => .inl ?_⟩
      have hh : (_ : Option Bool) = some true := ‹_›
      cases hn
      obtain ⟨mi, hm, hs⟩ := slice_inv (k := 4) (o := uval ao.OFFSET) hh
      refine ⟨mi, _, hm, hs, ?_⟩
      have hc : num_.wf .F32 ‹num_ .F32› := ‹_›
      have e2 : ldv («$nbytes_» .F32 ‹num_ .F32›) = fenc 32 ‹num_ .F32› := by
        rw [fbytes_leb32 _ hc, ldv_leb, Nat.mod_eq_of_lt (enc32 _ hc).1]
      rw [e2]
      exact congrArg (fun c => [instr.CONST .F32 c]) (reint32_roundtrip hc).symm
    · exact ⟨_, _, rfl, rfl, fun n hn => by cases hn⟩

/-- `f64.load` -/
theorem load_f64 : LoadSem .F64 none 8 (fun v => «$reinterpret__» .I64 .F64 (uN.«%» v)) where
  pos := by decide
  width := rfl
  wf v _ := by
    show num_.wf .F64 («$reinterpret__» .I64 .F64 (uN.«%» v))
    rw [reint_eq]
    show num_.wf .F64 (creint .I64 .F64 _)
    unfold creint
    rw [ite_eq_left (show nsz .I64 = nsz .F64 by decide)]
    exact ndec_wf .F64 _
  iwf x ao h1 h2 := instr.wf.LOAD (by simp) h1 h2
  step := by
    intro z x ao n mi bs hz hn hx hao hm hs hl hb
    have hv : num_.wf .F64 («$reinterpret__» .I64 .F64 (uN.«%» (ldv bs))) := by
      have hlt : ldv bs < 256 ^ 8 := by rw [← hl]; exact ldv_lt bs hb
      have h1 : nenc .I64 (uN.«%» (ldv bs) : num_ .I64) = ldv bs := nenc_i64 _ (by simpa using hlt)
      rw [reint_eq]
      show num_.wf .F64 (creint .I64 .F64 _)
      unfold creint
      rw [ite_eq_left (show nsz .I64 = nsz .F64 by decide), h1]
      exact ndec_wf .F64 _
    have h1 : «$nbytes_» .F64 («$reinterpret__» .I64 .F64 (uN.«%» (ldv bs))) = bs := by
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
    exact «Base.LOAD.sound» (.«r_load-num-val_I32_F64» hz (u32wf _ hn) hx hao hv
      (by rw [h1]; exact slice_intro (k := 8) (o := uval ao.OFFSET) hm hs) hz
      (loadwf hn (instr.wf.LOAD (by simp) hx hao)) (constwf hv))
  inv := by
    load_inv
    · refine ⟨_, _, rfl, rfl, fun n hn => .inr ?_⟩
      have hh : (_ : Option Bool) = some true := ‹_›
      cases hn; exact oob_inv (k := 8) (o := uval ao.OFFSET) hh
    · exact ⟨_, _, rfl, rfl, fun n hn => by cases hn⟩
    · refine ⟨_, _, rfl, rfl, fun n hn => .inl ?_⟩
      have hh : (_ : Option Bool) = some true := ‹_›
      cases hn
      obtain ⟨mi, hm, hs⟩ := slice_inv (k := 8) (o := uval ao.OFFSET) hh
      refine ⟨mi, _, hm, hs, ?_⟩
      have hc : num_.wf .F64 ‹num_ .F64› := ‹_›
      have e2 : ldv («$nbytes_» .F64 ‹num_ .F64›) = fenc 64 ‹num_ .F64› := by
        rw [fbytes_leb64 _ hc, ldv_leb, Nat.mod_eq_of_lt (enc64 _ hc).1]
      rw [e2]
      exact congrArg (fun c => [instr.CONST .F64 c]) (reint64_roundtrip hc).symm
    · exact ⟨_, _, rfl, rfl, fun n hn => by cases hn⟩

/-- 부호 확장: `M`비트 수를 `N`비트로 -/
def sext (M N v : Nat) : Nat := if v < 2 ^ (M - 1) then v else v + (2 ^ N - 2 ^ M)

/-- 폭이 좁은 읽기의 값 -/
def extv (M N : Nat) : sx → Nat → Nat
  | .U, v => v
  | .S, v => sext M N v

theorem extv_lt {M N : Nat} (s : sx) {v : Nat} (h : v < 2 ^ M) (hM : M ≤ N) : extv M N s v < 2 ^ N := by
  have := Nat.pow_le_pow_right (n := 2) (by decide) hM
  cases s <;> simp only [extv, sext]
  · omega
  · split <;> omega

theorem extend_eq {M N : Nat} (s : sx) {v : Nat} (h : v < 2 ^ M) (hM : M ≤ N) (h0 : 0 < M) :
    «$extend__» M N s (uN.«%» v) = uN.«%» (extv M N s v) := by
  have h1 := Nat.pow_le_pow_right (n := 2) (by decide) hM
  have h2 := extv_lt s h hM
  have h3 : 2 ^ M = 2 * 2 ^ (M - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  cases s with
  | U => simp only [«$extend__», mkuN, uval, extv] at *; rw [Nat.mod_eq_of_lt h2]
  | S =>
    simp only [«$extend__», mkuN, uval, extv, sext, sgnN, unsgnN] at *
    congr 1
    split at h2
    · rename_i hs
      simp only [hs, if_true]
      rw [show ((v : Int) % ((2 ^ N : Nat) : Int)) = ((v % 2 ^ N : Nat) : Int) from rfl, Int.toNat_natCast,
        Nat.mod_mod, Nat.mod_eq_of_lt h2]
    · rename_i hs
      simp only [hs, if_false]
      have e : ((v : Int) - ((2 ^ M : Nat) : Int)) % ((2 ^ N : Nat) : Int) = ((v + (2 ^ N - 2 ^ M) : Nat) : Int) := by
        rw [← Int.add_emod_right, show (v : Int) - ((2 ^ M : Nat) : Int) + ((2 ^ N : Nat) : Int) =
          ((v + (2 ^ N - 2 ^ M) : Nat) : Int) by omega]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      rw [e, Int.toNat_natCast, Nat.mod_eq_of_lt h2]

theorem pack_ret {j N : Nat} {s : sx} {c : iN (8 * j)} (hcw : iN.wf (8 * j) c) (h1 : 8 * j ≤ N) (h0 : 0 < 8 * j) :
    «$extend__» (8 * j) N s c = uN.«%» (extv (8 * j) N s (ldv («$ibytes_» (8 * j) c))) := by
  have hc := ibytes_inj hcw rfl
  have hlt : ldv («$ibytes_» (8 * j) c) < 2 ^ (8 * j) := by rw [hc] at hcw; exact (uN_wf_iff _ _).mp hcw
  exact (congrArg («$extend__» (8 * j) N s) hc).trans (extend_eq s hlt h1 h0)

theorem load_p32 (j : Nat) (s : sx) (hj : j = 1 ∨ j = 2) :
    LoadSem .I32 (some (loadop_.inst0.«%_%» (.«%» (8 * j)) s)) j (fun v => uN.«%» (extv (8 * j) 32 s v)) where
  pos := by omega
  width := Nat.mul_div_cancel_left _ (by decide)
  wf v h := u32wf _ (extv_lt s (by rw [Nat.pow_mul]; exact h) (by omega))
  iwf x ao h1 h2 := instr.wf.LOAD (by
    intro v hv; cases hv
    exact .«%_%» (.«%» (by rcases hj with rfl | rfl <;> decide)) (by rcases hj with rfl | rfl <;> decide)) h1 h2
  step := by
    intro z x ao n mi bs hz hn hx hao hm hs hl hb
    have hlt : ldv bs < 256 ^ j := by rw [← hl]; exact ldv_lt bs hb
    have hv : iN.wf (8 * j) (uN.«%» (ldv bs)) := iN_wf hlt
    have hlt' : ldv bs < 2 ^ (8 * j) := by rw [Nat.pow_mul]; exact hlt
    have h1 : «$ibytes_» (8 * j) (uN.«%» (ldv bs)) = bs := ibytes_ldv hl hb
    have he : «$extend__» (8 * j) 32 s (uN.«%» (ldv bs)) = uN.«%» (extv (8 * j) 32 s (ldv bs)) :=
      extend_eq s hlt' (by omega) (by omega)
    have hw := «Base.LOAD.sound» (.«r_load-pack-val_I32_I32» (sx' := s) (by rcases hj with rfl | rfl <;> rfl)
      hz (u32wf _ hn) hx hao hv
      (by rw [h1]; exact slice_intro (o := uval ao.OFFSET) hm hs) hz
      (loadwf hn (instr.wf.LOAD (by
        intro v hv; cases hv
        exact .«%_%» (.«%» (by rcases hj with rfl | rfl <;> decide)) (by rcases hj with rfl | rfl <;> decide)) hx hao))
      (constwf (t := .I32) (by
        show num_.wf .I32 («$extend__» (8 * j) 32 s _)
        rw [he]; exact u32wf _ (extv_lt s hlt' (by omega)))))
    change Step _ (.«%;%» z [.CONST .I32 («$extend__» (8 * j) 32 s (uN.«%» (ldv bs)))]) at hw
    rw [he] at hw; exact hw
  inv := by
    load_inv
    · refine ⟨_, _, rfl, rfl, fun n hn => .inr ?_⟩
      have hh : (_ : Option Bool) = some true := ‹_›
      cases hn; exact oob_inv (o := uval ao.OFFSET) hh
    · exact ⟨_, _, rfl, rfl, fun n hn => by cases hn⟩
    · refine ⟨_, _, rfl, rfl, fun n hn => .inl ?_⟩
      have hh : (_ : Option Bool) = some true := ‹_›
      cases hn
      obtain ⟨mi, hm, hs⟩ := slice_inv (o := uval ao.OFFSET) hh
      exact ⟨mi, _, hm, hs, congrArg (fun c => [instr.CONST numtype.I32 c])
        (pack_ret (N := 32) ‹iN.wf (8 * j) _› (by omega) (by omega))⟩
    · exact ⟨_, _, rfl, rfl, fun n hn => by cases hn⟩

theorem load_p64 (j : Nat) (s : sx) (hj : j = 1 ∨ j = 2 ∨ j = 4) :
    LoadSem .I64 (some (loadop_.inst0.«%_%» (.«%» (8 * j)) s)) j (fun v => uN.«%» (extv (8 * j) 64 s v)) where
  pos := by omega
  width := Nat.mul_div_cancel_left _ (by decide)
  wf v h := u64wf _ (extv_lt s (by rw [Nat.pow_mul]; exact h) (by omega))
  iwf x ao h1 h2 := instr.wf.LOAD (by
    intro v hv; cases hv
    exact .«%_%» (.«%» (by rcases hj with rfl | rfl | rfl <;> decide)) (by rcases hj with rfl | rfl | rfl <;> decide)) h1 h2
  step := by
    intro z x ao n mi bs hz hn hx hao hm hs hl hb
    have hlt : ldv bs < 256 ^ j := by rw [← hl]; exact ldv_lt bs hb
    have hv : iN.wf (8 * j) (uN.«%» (ldv bs)) := iN_wf hlt
    have hlt' : ldv bs < 2 ^ (8 * j) := by rw [Nat.pow_mul]; exact hlt
    have h1 : «$ibytes_» (8 * j) (uN.«%» (ldv bs)) = bs := ibytes_ldv hl hb
    have he : «$extend__» (8 * j) 64 s (uN.«%» (ldv bs)) = uN.«%» (extv (8 * j) 64 s (ldv bs)) :=
      extend_eq s hlt' (by omega) (by omega)
    have hw := «Base.LOAD.sound» (.«r_load-pack-val_I32_I64» (sx' := s) (by rcases hj with rfl | rfl | rfl <;> rfl)
      hz (u32wf _ hn) hx hao hv
      (by rw [h1]; exact slice_intro (o := uval ao.OFFSET) hm hs) hz
      (loadwf hn (instr.wf.LOAD (by
        intro v hv; cases hv
        exact .«%_%» (.«%» (by rcases hj with rfl | rfl | rfl <;> decide)) (by rcases hj with rfl | rfl | rfl <;> decide)) hx hao))
      (constwf (t := .I64) (by
        show num_.wf .I64 («$extend__» (8 * j) 64 s _)
        rw [he]; exact u64wf _ (extv_lt s hlt' (by omega)))))
    change Step _ (.«%;%» z [.CONST .I64 («$extend__» (8 * j) 64 s (uN.«%» (ldv bs)))]) at hw
    rw [he] at hw; exact hw
  inv := by
    load_inv
    · refine ⟨_, _, rfl, rfl, fun n hn => .inr ?_⟩
      have hh : (_ : Option Bool) = some true := ‹_›
      cases hn; exact oob_inv (o := uval ao.OFFSET) hh
    · exact ⟨_, _, rfl, rfl, fun n hn => by cases hn⟩
    · refine ⟨_, _, rfl, rfl, fun n hn => .inl ?_⟩
      have hh : (_ : Option Bool) = some true := ‹_›
      cases hn
      obtain ⟨mi, hm, hs⟩ := slice_inv (o := uval ao.OFFSET) hh
      exact ⟨mi, _, hm, hs, congrArg (fun c => [instr.CONST numtype.I64 c])
        (pack_ret (N := 64) ‹iN.wf (8 * j) _› (by omega) (by omega))⟩
    · exact ⟨_, _, rfl, rfl, fun n hn => by cases hn⟩

/-! ## 읽기의 WP 규칙 -/

/-- `ea`부터 `k`바이트를 낮은 바이트부터 읽은 수 -/
def ldn (k : Nat) (z : state) (x : idx) (ea : Nat) : Nat := ldv (((mbytes z x).drop ea).take k)

theorem ldn_lt (k : Nat) (z : state) (x : idx) (ea : Nat) (hz : state.wf z) : ldn k z x ea < 256 ^ k := by
  have hb : ∀ b ∈ mbytes z x, bval b < 256 := by
    unfold mbytes
    cases hm : «$mem» z x with
    | none => simp
    | some mi => exact mem_bytes_lt hz hm
  have h1 := ldv_lt (((mbytes z x).drop ea).take k) (fun b h => hb b (List.mem_of_mem_drop (List.mem_of_mem_take h)))
  exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (List.length_take_le _ _))

theorem wp_loadn_e {Φ : state → List instr → Prop} {z : state} {V rest : List instr}
    {t : numtype} {lo : Option (loadop_ t)} {k : Nat} {f : Nat → num_ t} (hL : LoadSem t lo k f)
    {x : idx} {ao : memarg} {n : Nat}
    (hops : V.drop (V.length - 1) = [.CONST .I32 (uN.«%» n)])
    (hz : state.wf z) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest) (hn : n < 2 ^ 32)
    (hx : idx.wf x) (hao : memarg.wf ao) (hb : n + uval ao.OFFSET + k ≤ (mbytes z x).length)
(hA : AccOk R z x (n + uval ao.OFFSET) k false)
    (hk : WPK R Φ z (V.take (V.length - 1) ++ [.CONST t (f (ldn k z x (n + uval ao.OFFSET)))] ++ rest)) :
    WPK R Φ z (V ++ [.LOAD t lo x ao] ++ rest) := by
  have hp := hL.pos
  obtain ⟨mi, hm, hB⟩ := mem_of_mbytes (z := z) (x := x) (by omega)
  have hs := slice_some (l := mi.BYTES) (i := n + uval ao.OFFSET) (n := k) (by rw [hB]; omega)
  have hbl := mem_bytes_lt hz hm
  have hlt := ldn_lt k z x (n + uval ao.OFFSET) hz
  unfold ldn at hlt hk
  rw [← hB] at hlt hk
  refine wp_ops_e hops rfl hz hVa hV hrest rfl (by simp) (by simp) (hL.iwf x ao hx hao) ?_ ?_ rfl
    (by intro y hy; simp only [fpI, fpP, effAddr_1 hops, hL.width, List.mem_singleton] at hy; subst hy; exact hA)
  · refine ⟨z, _, hL.step hz hn hx hao hm hs (by simp; rw [hB]; omega)
      (fun b h => hbl b (List.mem_of_mem_drop (List.mem_of_mem_take h))), hz, constwf (hL.wf _ hlt)⟩
  · intro V2 z' l'' hb'
    obtain ⟨at', a, rfl, rfl, h⟩ := hL.inv hb'
    refine ⟨rfl, fun he => ?_⟩
    rcases h n (by simpa using he) with ⟨mi', bs, hm', hs', rfl⟩ | ⟨mi', hm', hlt'⟩
    · rw [hm] at hm'; cases hm'; rw [hs] at hs'; cases hs'
      exact ⟨keep_refl _, hk⟩
    · rw [hm] at hm'; cases hm'; rw [hB] at hlt'; omega

end
end Jeongbon.Rules
