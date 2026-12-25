import Jeongbon.Assemble.ReactQ

/-!
# 비동기로 부르고 비동기로 불리는 의무의 쉬운 꼴 (무신뢰, design.md 8.12.1의 2)

평탄 값 하나짜리 타입(`isOne`)의 성분을 위한 것이다. 힙을 쓰는 타입은 같은 자리에 `lift_vals`, `lower_out`을 넣는다.

- `ldOne`: 메모리의 자리에 놓인 값. `lower_one`: 결과를 부르는 쪽의 자리에 쓴다.
- `moves_ones`: 불변식 `φ`가 import의 진행을 견딘다. 시작과 끝마다 `φ` 하나씩만 남는다.
- `func_async`: 비동기로 부른 import (`[async-lower]`). 답이 바로 온 때와 번호를 받은 때만 남는다.
- `ret_one`: `task.return`. `exp_cb`: 콜백 export의 첫 호출. `cb_one`: 콜백.
-/

set_option linter.unusedSectionVars false

namespace Jeongbon.Assemble.React
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Logic.Conc Jeongbon.Wasm.ScDrf Jeongbon.Rules Jeongbon.Abi Jeongbon.Decode Jeongbon.Assemble Jeongbon.Valid Jeongbon.Lib

/-- 타입의 크기 (평탄 값 하나짜리) -/
def szOne : ValType → Nat
  | .bool | .u8 | .s8 => 1
  | .u16 | .s16 => 2
  | .u64 | .s64 => 8
  | _ => 4

/-- 메모리에 놓인 수 `n`이 값 `a`이다 -/
def AtOne (t : ValType) (a : Val) (n : Nat) : Prop := match t, a with
  | .bool, .bool b => b = decide (n ≠ 0)
  | .char, .char c => n = c.toNat
  | .s8, .int i | .s16, .int i | .s32, .int i | .s64, .int i => n % 2 ^ (8 * szOne t) = (i % 2 ^ (8 * szOne t)).toNat
  | _, .int i => n = i.toNat
  | _, _ => False

theorem size_one {cx : Opts} {t : ValType} (h : isOne t) : elemSize cx t = szOne t ∧ alignment cx t = szOne t := by
  cases t <;> simp only [isOne, Bool.false_eq_true] at h <;> exact ⟨by simp [elemSize, szOne], by simp [alignment, szOne]⟩

section
variable {E : Env0} {K : Contracts} {G : Type} {I : CW E.C (WT G) → store → Prop}
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]

theorem intAt_ld {s : store} {m : moduleinst} {p n x : Nat} : IntAt (membytes s m) p n x → p + n ≤ mlen s m ∧ sld n s m x0 p = x := by
  rintro ⟨h, rfl⟩
  rw [membytes_len] at h
  refine ⟨h, ?_⟩
  rw [membytes_txt h, txt_bytes h, fromBytes_map]; rfl

theorem holds_ld {cx : Opts} {s : store} {m : moduleinst} {t : ValType} (ht : isOne t) {a : Val} (hf : Fits AnyH t a) {p : Nat} {L : Blks}
    (h : Holds cx (membytes s m) t p a L) : AtOne t a (sld (szOne t) s m x0 p) := by
  cases t <;> simp only [isOne, Bool.false_eq_true] at ht <;> cases a <;> simp only [Fits] at hf <;> simp only [Holds] at h <;> simp only [szOne, AtOne]
  case char.char c => exact (intAt_ld h.2).2
  case bool.bool b => obtain ⟨-, x, h1, rfl⟩ := h; obtain ⟨-, rfl⟩ := intAt_ld h1; rfl
  all_goals
    obtain ⟨-, x, h1, h2⟩ := h
    rw [(intAt_ld h1).2]
    first
    | omega
    | (unfold toSigned at h2; split at h2 <;> omega)

/-- 결과 하나를 `q`에 쓴 뒤의 저장소 -/
structure Wrote (m : moduleinst) (t : ValType) (q : Nat) (a : Val) (s s' : store) : Prop where
  eff : Eff m s s' fun x => x < q ∨ q + szOne t ≤ x
  len : mlen s' m = mlen s m
  glob : ∀ x, sgval s' m x = sgval s m x
  val : AtOne t a (sld (szOne t) s' m x0 q)

/-- 결과(없거나 하나)를 `out`에 쓴다 -/
def WroteL (m : moduleinst) (ts : List ValType) (out : Iter) (rs : List Val) (s s' : store) : Prop := match ts, rs with
  | [t], [a] => ∀ q, out = [(.i32, q)] → Wrote m t q a s s'
  | _, _ => s' = s

/-- 결과의 자리가 바르다 -/
def OutOk (m : moduleinst) (ts : List ValType) (out : Iter) (s : store) : Prop := match ts with
  | [t] => ∃ q, out = [(.i32, q)] ∧ szOne t ∣ q ∧ q + szOne t ≤ mlen s m ∧ q < 2 ^ 32 ∧ MemOk s m x0
  | _ => out = []

theorem lower_one {cn : Canon} {T : Prop} {m : moduleinst} (h0 : m.MEMS[0]? = some 0) (hz : cn.cx.mem = 0) {cx : Opts} (hc : CxOk cx cn) (h64 : cx.mem64 = false) {ts : List ValType} (h1 : ts.all isOne ∧ ts.length ≤ 1)
    {rs : List Val} (hv : FitsL AnyH ts rs) {out : Iter} {s : store} (ho : OutOk m ts out s) :
    VWP K cn T (lowerFlatValues cx 0 rs ts (some out)) (fun flat s' => flat = [] ∧ WroteL m ts out rs s s') s := by
  match ts, rs, hv with
  | [], [], _ => exact ⟨rfl, rfl⟩
  | [t], [a], hv =>
    simp only [List.all_cons, List.all_nil, Bool.and_true] at h1
    obtain ⟨q, rfl, h2, h3, h4, h5⟩ := ho
    obtain ⟨e1, e2⟩ := size_one (cx := cx) h1.1
    have hp : PlainTs [t] = true ∧ ScalarTs [t] = true := by have := h1.1; cases t <;> simp only [isOne, Bool.false_eq_true] at this <;> exact ⟨rfl, rfl⟩
    have e3 : alignment cx (.tuple [t]) = szOne t := by simp only [alignment, alignmentTuple, e2]; cases t <;> rfl
    have e4 : elemSize cx (.tuple [t]) = szOne t := by
      have := h1.1
      cases t <;> simp only [isOne, Bool.false_eq_true] at this <;> simp [elemSize, elemSizeTuple, alignmentTuple, alignment, alignTo, szOne]
    have h6 := lower_scalars_out (K := K) (T := T) (cx := cx) h0 hz hc (max := 0) hp.1 hp.2 (by rw [ones_len (by simpa using h1.1)]; simp) hv h5 (vi := [(.i32, q)]) (q := q)
      (by unfold Opts.ptrType; rw [h64]; exact ⟨.i32, q, rfl, rfl, rfl⟩) (by rw [e3]; exact h2) (by rw [e4]; exact h3)
    refine vwp_mono ?_ h6
    rintro flat s' ⟨rfl, h7, h8, h9, L, h10, -, h11⟩
    refine ⟨rfl, fun q' e => ?_⟩
    cases e
    rw [e4] at h7
    rw [e3] at h10
    simp only [HoldsTuple, nm] at h11
    obtain ⟨-, L1, L2, -, h12, -⟩ := h11
    rw [e2, ← h10] at h12
    exact ⟨h7, h8, h9, holds_ld h1.1 hv.1 h12⟩
  | _ :: _ :: _, _, _ => have := h1.2; simp at this


/-! ## import의 진행 -/

theorem ones_plain : ∀ {ts : List ValType}, ts.all isOne → PlainTs ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    have := ones_plain h.2
    unfold PlainTs; rw [this, Bool.and_true]
    have := h.1
    cases t <;> simp only [isOne, Bool.false_eq_true] at this <;> rfl

theorem ones_scalar : ∀ {ts : List ValType}, ts.all isOne → ScalarTs ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    have := ones_scalar h.2
    unfold ScalarTs; rw [this, Bool.and_true]
    have := h.1
    cases t <;> simp only [isOne, Bool.false_eq_true] at this <;> rfl

/-- 평탄 값 하나짜리 타입들의 import: 인자 `args`, 결과의 자리 `out` -/
structure Ones (E : Env0) (ft : FuncType) (c : Canon) (xs : List (CoreValType × Nat)) (args : List Val) (out : Iter) (s : store) : Prop where
  cx : c.cx.mem = 0 ∧ c.cx.mem64 = false
  one : ft.params.all isOne ∧ ft.result.all isOne ∧ ft.result.length ≤ 1
  par : ft.params.length ≤ MAX_FLAT_ASYNC_PARAMS
  xs : ∃ ys, (List.zipWith Lib.one ft.params args).mapM valNat = some ys ∧ xs = ys ++ out
  args : FitsL AnyH ft.params args
  out : OutOk E.mi ft.result out s

theorem lift_ones (h0 : E.mi.MEMS[0]? = some 0) {ft : FuncType} {c : Canon} {xs : List (CoreValType × Nat)} {args : List Val} {out : Iter} {s : store} (h : Ones E ft c xs args out s) {o : Nat} {T : Prop}
    {Q : List Val × Iter → store → Prop} (hQ : Q (args, out) s) :
    VWP K c T (liftFlatValues { c.cx with direction := .lift, scope := o } MAX_FLAT_ASYNC_PARAMS ft.params xs) Q s := by
  obtain ⟨ys, h1, rfl⟩ := h.xs
  obtain ⟨zs, h2, -, h3⟩ := res_one (cx := { c.cx with direction := .lift, scope := o }) (M := membytes s E.mi) (b := false) (i := 0) h.one.1 h.args
  rw [h1] at h2; cases h2
  have hr : ResAt { c.cx with direction := .lift, scope := o } MAX_FLAT_ASYNC_PARAMS (membytes s E.mi) false ft.params ys args [] := by
    unfold ResAt; rw [if_neg (by rw [ones_len h.one.1]; exact Nat.not_lt.mpr h.par)]; exact h3
  obtain ⟨ws, h4, h5⟩ := ev_vals (cx := { c.cx with direction := .lift, scope := o }) (r := out) h.cx.1 hr (.inr (by simp [SmallB]))
  have h5 := same_one h.one.1 h.args h5
  subst h5
  rcases h4 with h4 | ⟨hT, h4⟩
  · exact vwp_eval h0 h4 (fun h => by cases h) fun a ha => by cases ha; exact hQ
  · exact vwp_eval h0 h4 (fun _ => hT) fun a ha => by cases ha

/-- 불변식 `φ`가 비동기로 부른 import들의 진행을 견딘다 -/
theorem moves_ones (hC : Closed E.C) (h0 : E.mi.MEMS[0]? = some 0) {φ : CW E.C (WT G) → store → Prop}
    (hx : ∀ W s o x, φ W s → W.V.ob o = some (.subtask x) → x.state.resolved = false → x.cancelReq = false ∧ x.site.maxParams = MAX_FLAT_ASYNC_PARAMS ∧ x.site.maxResults = 0 ∧ x.site.ft.result.all isOne ∧ x.site.ft.result.length ≤ 1)
    (hs : ∀ W s o x, φ W s → W.V.ob o = some (.subtask x) → x.state = .STARTING →
      Room E W ∧ ∃ args out, Ones E x.site.ft x.site.canon x.site.flatArgs args out s ∧ E.C.ok W.w (.importCall o x.site.name args) ∧
        φ { W with w := E.C.next W.w (.importCall o x.site.name args), V := W.V.setO o (some (.subtask { pend x with state := .STARTED, site := { x.site with flatArgs := out } })) } s)
    (hr : ∀ W s o x rs, φ W s → W.V.ob o = some (.subtask x) → x.state = .STARTED → E.C.req W.w (.importRet o rs) → FitsL AnyH x.site.ft.result rs →
      let W' : CW E.C (WT G) := { W with w := E.C.next W.w (.importRet o rs), V := W.V.setO o (some (.subtask { pend x with state := .RETURNED, flat := [] })) }
      Room E W' ∧ (x.site.canon.cx.mem = 0 ∧ x.site.canon.cx.mem64 = false) ∧ OutOk E.mi x.site.ft.result x.site.flatArgs s ∧
        ∀ s', WroteL E.mi x.site.ft.result x.site.flatArgs rs s s' → φ W' s')
    (hn : ∀ W s, φ W s → ∀ u e, W.V.ob u = some (.send e) → e.outside = false) : Moves E K φ := by
  have pe : ∀ x : SubtaskObj, (pend x).site = x.site := fun x => by unfold pend; split <;> rfl
  refine ⟨?_, ?_, fun W' s v o' _ h3 => (hC.err _ _ _ h3).elim, ?_, .no (fun W' s a b c d _ => hC.ends _ _ _ _ _) fun W s o e h => hn W s h o e⟩
  · intro W s o x h h1 h2
    obtain ⟨-, h3, -⟩ := hx W s o x h h1 (by rw [h2]; rfl)
    obtain ⟨h4, args, out, h5, h6, h7⟩ := hs W s o x h h1 h2
    refine ⟨h4, (UWP.of (V := _) (Q := fun a s' => a = (args, out) ∧ s' = s) ?_).mono ?_⟩
    · rw [h3]; exact lift_ones h0 h5 ⟨rfl, rfl⟩
    · rintro _ _ _ ⟨rfl, rfl, rfl⟩
      refine ⟨_, by simp [upd]; rfl, h6, ?_⟩
      simpa only [HV.setO, upd_upd, pe] using h7
  · intro W s o x rs h h1 h2 h3 h4
    obtain ⟨-, -, h5, h7⟩ := hx W s o x h h1 (by rw [h2]; rfl)
    obtain ⟨hs', -, h4⟩ := h4
    have hf : FitsL AnyH x.site.ft.result rs := given_fits h4 (ones_plain h7.1)
    obtain ⟨h6, h8, h9, h10⟩ := hr W s o x rs h h1 h2 h3 hf
    refine ⟨h6, (UWP.of (V := _) (Q := fun a s' => a = [] ∧ WroteL E.mi x.site.ft.result x.site.flatArgs rs s s') ?_).mono ?_⟩
    · rw [h5]; exact lower_one (cx := lowerCx x o) h0 h8.1 ⟨h8.1, rfl⟩ h8.2 h7 hf h9
    · rintro _ _ s' ⟨rfl, rfl, h11⟩
      refine ⟨_, by simp [upd]; rfl, ?_⟩
      simpa only [HV.setO, upd_upd, pe] using h10 s' h11
  · intro W s o x h h1 h2 h3 _
    rw [(hx W s o x h h1 h3).1] at h2; cases h2


/-- `x0`에서 부른 일이 바깥에 알려진 뒤의 명세 상태 -/
def called (C : RSpec) (w : C.W) (o : Nat) (x0 : SubtaskObj) (args : List Val) : C.W := if x0.state = .STARTING then C.next w (.importCall o x0.site.name args) else w

/-- 비동기로 부른 import 하나(객체 `o`)가 나아가는 동안의 세상. `Wb`: 부르기 전(또는 마지막으로 사건을 받은 때)의 세상, `x0`: 그때의 모습 -/
inductive Flight (C : RSpec) (mi : moduleinst) (Wb : CW C (WT G)) (o : Nat) (x0 : SubtaskObj) (args : List Val) (out : Iter) (s0 : store) : CW C (WT G) → store → Prop
  | same : Flight C mi Wb o x0 args out s0 { Wb with V := Wb.V.setO o (some (.subtask x0)) } s0
  | started : x0.state = .STARTING → Flight C mi Wb o x0 args out s0
      { Wb with w := C.next Wb.w (.importCall o x0.site.name args), V := Wb.V.setO o (some (.subtask { pend x0 with state := .STARTED, site := { x0.site with flatArgs := out } })) } s0
  | returned {rs s} : FitsL AnyH x0.site.ft.result rs → WroteL mi x0.site.ft.result out rs s0 s →
      C.req (called C Wb.w o x0 args) (.importRet o rs) → Flight C mi Wb o x0 args out s0
        { Wb with w := C.next (called C Wb.w o x0 args) (.importRet o rs), V := Wb.V.setO o (some (.subtask { pend x0 with state := .RETURNED, site := { x0.site with flatArgs := out }, flat := [] })) } s

/-- 나아가는 import가 견디는 것 -/
structure FlightOk (E : Env0) (Wb : CW E.C (WT G)) (o : Nat) (x0 : SubtaskObj) (args : List Val) (out : Iter) (s0 : store) : Prop where
  quiet : Quiet Wb.V
  ncan : x0.cancelReq = false
  lim : x0.site.maxParams = MAX_FLAT_ASYNC_PARAMS ∧ x0.site.maxResults = 0
  st : x0.state = .STARTING ∧ Ones E x0.site.ft x0.site.canon x0.site.flatArgs args out s0 ∧ E.C.ok Wb.w (.importCall o x0.site.name args) ∨
    x0.state = .STARTED ∧ x0.site.flatArgs = out ∧ (x0.site.canon.cx.mem = 0 ∧ x0.site.canon.cx.mem64 = false) ∧ (x0.site.ft.result.all isOne ∧ x0.site.ft.result.length ≤ 1) ∧ OutOk E.mi x0.site.ft.result out s0
  room : ∀ w, Wb.nt < TMAX ∨ E.C.ok w .trap

theorem pend_pend (x : SubtaskObj) (st : SubtaskState) (si : LowerSite) : pend { pend x with state := st, site := si } = { pend x with state := st, site := si } := by
  cases h : x.progress <;> simp [pend, h]

theorem pend_site (x : SubtaskObj) (st : SubtaskState) (f : List Nat) : ({ pend x with state := st, site := { x.site with flatArgs := x.site.flatArgs }, flat := f } : SubtaskObj) = { pend x with state := st, flat := f } := by
  cases h : x.progress <;> simp [pend, h]

theorem moves_flight (hC : Closed E.C) (h0 : E.mi.MEMS[0]? = some 0) {Wb : CW E.C (WT G)} {o : Nat} {x0 : SubtaskObj} {args : List Val} {out : Iter} {s0 : store} (h : FlightOk E Wb o x0 args out s0) :
    Moves E K (Flight E.C E.mi Wb o x0 args out s0) := by
  have hty : x0.site.ft.result.all isOne ∧ x0.site.ft.result.length ≤ 1 := by
    rcases h.st with h | h
    · exact h.2.1.one.2
    · exact h.2.2.2.1
  have hcx : x0.site.canon.cx.mem = 0 ∧ x0.site.canon.cx.mem64 = false := by
    rcases h.st with h | h
    · exact h.2.1.cx
    · exact h.2.2.1
  have hout : OutOk E.mi x0.site.ft.result out s0 := by
    rcases h.st with h | h
    · exact h.2.1.out
    · exact h.2.2.2.2
  have oth : ∀ {W s u x}, Flight E.C E.mi Wb o x0 args out s0 W s → W.V.ob u = some (.subtask x) → x.state.resolved = false → u = o := by
    intro W s u x h1 h2 h3
    refine Classical.byContradiction fun e => ?_
    have : W.V.ob u = Wb.V.ob u := by cases h1 <;> exact setO_ne e
    rw [this] at h2
    have := h.quiet.1 u x h2; rw [h3] at this; cases this
  refine moves_ones hC h0 ?_ ?_ ?_ ?_
  · intro W s u x h1 h2 h3
    obtain rfl := oth h1 h2 h3
    have pn : (pend x0).cancelReq = false := by unfold pend; split <;> exact h.ncan
    have ps : (pend x0).site = x0.site := by unfold pend; split <;> rfl
    cases h1 <;> (dsimp only at h2; rw [setO_eq] at h2; cases h2)
    · exact ⟨h.ncan, h.lim.1, h.lim.2, hty⟩
    · exact ⟨pn, h.lim.1, h.lim.2, hty⟩
    · cases h3
  · intro W s u x h1 h2 h3
    obtain rfl := oth h1 h2 (by rw [h3]; rfl)
    cases h1 with
    | same =>
      dsimp only at h2; rw [setO_eq] at h2; cases h2
      rcases h.st with ⟨-, h4, h5⟩ | ⟨h4, -⟩
      · refine ⟨h.room _, args, out, h4, h5, ?_⟩
        have := Flight.started (C := E.C) (mi := E.mi) (Wb := Wb) (o := u) (x0 := x0) (args := args) (out := out) (s0 := s0) h3
        simpa only [HV.setO, upd_upd] using this
      · rw [h3] at h4; cases h4
    | started _ => dsimp only at h2; rw [setO_eq] at h2; cases h2; cases h3
    | returned _ _ _ => dsimp only at h2; rw [setO_eq] at h2; cases h2; cases h3
  · intro W s u x rs h1 h2 h3 h4 h5
    obtain rfl := oth h1 h2 (by rw [h3]; rfl)
    cases h1 with
    | same =>
      dsimp only at h2 h4; rw [setO_eq] at h2; cases h2
      rcases h.st with ⟨h6, -⟩ | ⟨h6, h7, -⟩
      · rw [h3] at h6; cases h6
      · refine ⟨h.room _, hcx, h7 ▸ hout, fun s' h8 => ?_⟩
        have := Flight.returned (C := E.C) (mi := E.mi) (Wb := Wb) (o := u) (x0 := x0) (args := args) (out := out) (s0 := s0) h5 (h7 ▸ h8) (by unfold called; rw [if_neg (by rw [h3]; simp)]; exact h4)
        unfold called at this; rw [if_neg (by rw [h3]; simp)] at this
        rw [← h7, pend_site] at this
        simp only [HV.setO, upd_upd] at this ⊢
        rw [h7] at this
        exact this
    | started h6 =>
      dsimp only at h2 h4; rw [setO_eq] at h2; cases h2
      refine ⟨h.room _, hcx, hout, fun s' h8 => ?_⟩
      have := Flight.returned (C := E.C) (mi := E.mi) (Wb := Wb) (o := u) (x0 := x0) (args := args) (out := out) (s0 := s0) h5 h8 (by unfold called; rw [if_pos h6]; exact h4)
      unfold called at this; rw [if_pos h6] at this
      simpa only [HV.setO, upd_upd, pend_pend] using this
    | returned _ _ _ => dsimp only at h2; rw [setO_eq] at h2; cases h2; cases h3
  · intro W s h1 u e
    by_cases e1 : u = o
    · subst e1; cases h1 <;> (dsimp only; rw [setO_eq]; intro h; cases h)
    · have : W.V.ob u = Wb.V.ob u := by cases h1 <;> exact setO_ne e1
      rw [this]; exact h.quiet.2 _ _

/-- **비동기로 부른 import** (`[async-lower]`) -/
theorem func_async (hC : Closed E.C) (h0 : E.mi.MEMS[0]? = some 0) {name : String} {ft : FuncType} {c : Canon} {xs : List (CoreValType × Nat)} {r : CS} {W : CW E.C (WT G)} {s : store} {Q : AnsP E.C G}
    (args : List Val) (out : Iter) (hc : c.cx.async_ = true) (hq : Quiet W.V) (ho : Ones E ft c xs args out s) (hr : ∀ w, W.nt < TMAX ∨ E.C.ok w .trap) (hk : ∀ o, E.C.ok W.w (.importCall o name args)) (hn : W.V.n < TMAX)
    (h1 : ∀ o rs s', W.V.ob o = none → E.C.req (E.C.next W.w (.importCall o name args)) (.importRet o rs) → FitsL AnyH ft.result rs → WroteL E.mi ft.result out rs s s' →
      Q [(.i32, 2)] r { W with w := after E W.w o name args rs } s')
    (h2 : ∀ o i, W.V.ob o = none → 0 < i → i < 2 ^ 28 → W.V.hd i = none → 
      Q [(.i32, 0 ||| (i <<< 4))] r { W with V := { W.V.setO o (some (.subtask { subNew name ft c xs with progress := some i })) with hd := upd W.V.hd i (some o), n := W.V.n + 1 } } s ∧
      Q [(.i32, 1 ||| (i <<< 4))] r { W with w := E.C.next W.w (.importCall o name args), V := { W.V.setO o (some (.subtask { subNew name ft c out with state := .STARTED, progress := some i })) with hd := upd W.V.hd i (some o), n := W.V.n + 1 } } s) :
    FuncOk E K I name ft c xs r W s Q := by
  intro o hfr
  refine ⟨_, moves_flight (Wb := W) (o := o) (x0 := subNew name ft c xs) (args := args) (out := out) (s0 := s) hC h0
    ⟨hq, rfl, by unfold subNew; rw [hc]; exact ⟨rfl, rfl⟩, .inl ⟨rfl, ho, hk o⟩, hr⟩, .same, ?_⟩
  rintro W2 s2 hF
  have hgone : ∀ x y : Obj, HV.gone { W.V.setO o (some x) with ob := upd (W.V.setO o (some x)).ob o (some y) } o = W.V := by
    intro x y
    unfold HV.gone HV.setO
    dsimp only
    rw [upd_upd, upd_upd, show upd W.V.ob o none = W.V.ob by rw [← hfr]; funext i; unfold upd; split <;> simp_all]
  cases hF with
  | same =>
    refine ⟨_, setO_eq, fun _ => ?_⟩
    rw [if_neg (by rw [hc]; simp), if_neg (by simp [subNew, SubtaskState.resolved])]
    refine ⟨.inr hn, fun i a1 a2 a3 => ?_⟩
    have := (h2 o i hfr a1 a2 a3).1
    simp only [HV.setO, upd_upd] at this ⊢
    exact this
  | started _ =>
    refine ⟨_, setO_eq, fun _ => ?_⟩
    rw [if_neg (by rw [hc]; simp), if_neg (by simp [SubtaskState.resolved])]
    refine ⟨.inr hn, fun i a1 a2 a3 => ?_⟩
    have := (h2 o i hfr a1 a2 a3).2
    simp only [HV.setO, upd_upd] at this ⊢
    exact this
  | returned h3 h4 h5 =>
    refine ⟨_, setO_eq, fun _ => ?_⟩
    rw [if_neg (by rw [hc]; simp), if_pos (by simp [SubtaskState.resolved])]
    refine ⟨_, [], setO_eq, rfl, by simp, _, by simp [upd]; rfl, rfl, ?_⟩
    simp only [List.foldl_nil]
    rw [hgone]
    exact h1 o _ s2 hfr h5 h3 h4


/-! ## 비동기 export -/

/-- `task.return` (스레드가 여럿일 수 있을 때) -/
theorem ret_any (h0 : E.mi.MEMS[0]? = some 0) {cn c : Canon} {rts : List ValType} {xs : List (CoreValType × Nat)} {r : CS} {W : CW E.C (WT G)} {s : store} {Q : AnsP E.C G} (res : List Val) (hrt : ValType.beqList rts r.ex.ft.result = true)
    (h1 : r.ex.canon.cx.async_ = true ∧ c.cx.stringEncoding = r.ex.canon.cx.stringEncoding ∧ c.cx.mem = 0 ∧ r.ex.canon.cx.mem = 0) (h2 : r.ex.ft.result.all isOne ∧ r.ex.ft.result.length ≤ 16) (hr : Room E W)
    (hx : (List.zipWith Lib.one r.ex.ft.result res).mapM valNat = some xs) (hf : FitsL AnyH r.ex.ft.result res)
    (h3 : r.rt W.sh = false ∧ W.V.nb r.task = 0 ∧ E.C.ok W.w (.ret (r.task + 1) res)) (h4 : Trn E K { W with w := E.C.next W.w (.ret (r.task + 1) res) } s fun W3 s3 => Q [] { r with ret := true } (W3.rtS r) s3) :
    TaskRetOk E K cn rts c xs r W s Q := by
  refine ⟨h1.1, hrt, h1.2.1, by rw [h1.2.2.1, h1.2.2.2], hr, ?_⟩
  obtain ⟨ys, g1, -, g3⟩ := res_one (cx := { c.cx with direction := .lift, scope := r.task }) (M := membytes s E.mi) (b := false) (i := 0) h2.1 hf
  rw [hx] at g1; cases g1
  refine (UWP.of (lift_vals (cx := { c.cx with direction := .lift, scope := r.task }) (L := []) (e := false) (vs := res) h0 h1.2.2.1 ?_ (.inr (by simp [SmallB])) (Q := fun a s' => s' = s ∧ a.1 = res) fun ws h => ⟨rfl, same_one h2.1 hf h⟩)).mono ?_
  · unfold ResAt; rw [if_neg (by rw [ones_len h2.1]; exact Nat.not_lt.mpr h2.2)]; exact g3
  · rintro ⟨_, _⟩ V2 s2 ⟨rfl, rfl, rfl⟩
    exact ⟨h3.1, h3.2.1, h3.2.2, h4⟩

/-- `task.return` -/
theorem ret_one (h0 : E.mi.MEMS[0]? = some 0) {cn c : Canon} {rts : List ValType} {xs : List (CoreValType × Nat)} {r : CS} {W : CW E.C (WT G)} {s : store} {Q : AnsP E.C G} (res : List Val) (hrt : ValType.beqList rts r.ex.ft.result = true)
    (h1 : r.ex.canon.cx.async_ = true ∧ c.cx.stringEncoding = r.ex.canon.cx.stringEncoding ∧ c.cx.mem = 0 ∧ r.ex.canon.cx.mem = 0) (h2 : r.ex.ft.result.all isOne ∧ r.ex.ft.result.length ≤ 16) (hr : Room E W)
    (hx : (List.zipWith Lib.one r.ex.ft.result res).mapM valNat = some xs) (hf : FitsL AnyH r.ex.ft.result res)
    (h3 : r.ret = false ∧ W.V.nb r.task = 0 ∧ E.C.ok W.w (.ret (r.task + 1) res)) (h4 : Trn E K { W with w := E.C.next W.w (.ret (r.task + 1) res) } s fun W3 s3 => Q [] { r with ret := true } W3 s3) (hso : r.solo = true := by rfl) :
    TaskRetOk E K cn rts c xs r W s Q := by
  have h3 : r.rt W.sh = false ∧ W.V.nb r.task = 0 ∧ E.C.ok W.w (.ret (r.task + 1) res) := by rw [CS.rt_solo hso]; exact h3
  have h4 : Trn E K { W with w := E.C.next W.w (.ret (r.task + 1) res) } s fun W3 s3 => Q [] { r with ret := true } (W3.rtS r) s3 := by simpa only [CW.rtS_solo hso] using h4
  exact ret_any h0 res hrt h1 h2 hr hx hf h3 h4

/-- 콜백이나 코어 함수가 값 하나를 돌려준다 -/
def Back1 (E : Env0) (K : Contracts) (I : CW E.C (WT G) → store → Prop) (vs' : List val) (r' : CS) (W' : CW E.C (WT G)) (s' : store) : Prop := ∃ p, p < 2 ^ 32 ∧ vs' = [i32c p] ∧ After E K I r' W' s' p

theorem Back1.rs {vs' : List val} {r' : CS} {W' : CW E.C (WT G)} {s' : store} (h : Back1 E K I vs' r' W' s') : ∀ rs, coreResults vs' = some rs → ∃ p, rs = [p] ∧ After E K I r' W' s' p := by
  obtain ⟨p, -, rfl, h⟩ := h
  rintro rs hrs
  cases hrs
  exact ⟨p, rfl, h⟩

/-- **콜백 export의 첫 호출** (줄을 설 일이 없을 때) -/
theorem exp_cb (hC : Closed E.C) (h0 : E.mi.MEMS[0]? = some 0) {nm : String} {e : Export} {cb : String} (h1 : e.ft.async_ = true) (h2 : e.canon.cx.async_ = true ∧ e.canon.cx.mem = 0) (h3 : e.canon.callback = some cb)
    (h4 : e.ft.params.all isOne ∧ e.ft.params.length ≤ 16)
    (hb : ∀ W s task args, I W s → W.L (task + 2) = none → W.V.nb task = 0 → E.C.req W.w (.call (task + 1) nm args) → FitsL AnyH e.ft.params args →
      let W0 : CW E.C (WT G) := { W with w := E.C.next W.w (.call (task + 1) nm args) }
      let W1 : CW E.C (WT G) := { W0 with nt := W.nt + 1, ex := some (task + 2) }
      (W.V.bp ≤ 0 ∧ W.ex = none ∧ W.V.nw = 0) ∧ Quiet W.V ∧ Room E W0 ∧ Room E W1 ∧ CoreC E K I e.core (List.zipWith Lib.one e.ft.params args) { task := task, ex := e } W1 s (Back1 E K I)) :
    ExpOk E K I nm e := by
  refine ⟨fun h => (by rw [h1] at h; cases h), fun W s task args hI hL hnb hreq hg => ?_⟩
  obtain ⟨hs, -, hg⟩ := hg
  have hfit := given_fits hg (ones_plain h4.1)
  obtain ⟨⟨a1, a2, a3⟩, a4, a5, a6, a7⟩ := hb W s task args hI hL hnb hreq hfit
  have nb : ¬ Blk E e { W with w := E.C.next W.w (.call (task + 1) nm args) } := by
    unfold Blk; dsimp only; rintro (h | ⟨-, h⟩ | h)
    · omega
    · exact h a2
    · omega
  dsimp only
  rw [fits_ends hfit]
  refine ⟨fun _ => ⟨a5, ?_⟩, fun _ h => (nb h).elim⟩
  have he : Exc e = true := by unfold Exc; rw [h1, h3]; simp
  unfold BodyOk
  dsimp only
  rw [he]
  refine trn_quiet hC a4 ⟨a6, ?_⟩
  have e1 : (flattenFunctype { e.canon.cx with direction := .lift, scope := task } e.ft).params = flattenTypes { e.canon.cx with direction := .lower, scope := task } e.ft.params := by
    unfold flattenFunctype
    dsimp only
    rw [if_neg (by rw [h2.1]; simp)]
    exact if_neg (by rw [show Opts.reverseDirection { e.canon.cx with direction := .lift, scope := task } = { e.canon.cx with direction := .lower, scope := task } from rfl, ones_len h4.1]; exact Nat.not_lt.mpr h4.2)
  rw [e1]
  have hl : (flattenTypes { e.canon.cx with direction := .lower, scope := task } e.ft.params).length ≤ MAX_FLAT_PARAMS := by rw [ones_len h4.1]; exact h4.2
  rw [fits_ends hfit]
  refine (UWP.of (lower_scalars (cx := { e.canon.cx with direction := .lower, scope := task }) (m := E.mi) h0 h2.2 ⟨h2.2, rfl⟩ (ones_plain h4.1) (ones_scalar h4.1) hl hfit none)).mono ?_
  rintro flat V2 s2 ⟨rfl, rfl, -, h5⟩ vs hv
  rw [args_one h4.1 h5 hfit hv]
  refine a7.mono fun _ _ _ _ _ _ _ h rs hrs => ?_
  rw [if_neg (by rw [h2.1]; simp), h3]
  exact h.rs rs hrs

/-- 상태마다 그것을 품는 좁은 묶음이 바깥 일에 견디면 전체가 견딘다 -/
theorem moves_cover {φ : CW E.C (WT G) → store → Prop} (h : ∀ W s, φ W s → ∃ ψ, Moves E K ψ ∧ ψ W s ∧ ∀ W s, ψ W s → φ W s) : Moves E K φ where
  start W s sub x h1 h2 h3 := by
    obtain ⟨ψ, g1, g2, g3⟩ := h W s h1
    obtain ⟨a, b⟩ := g1.start W s sub x g2 h2 h3
    exact ⟨a, b.mono fun _ _ _ ⟨x', c1, c2, c3⟩ => ⟨x', c1, c2, g3 _ _ c3⟩⟩
  ret W s sub x rs h1 h2 h3 h4 h5 := by
    obtain ⟨ψ, g1, g2, g3⟩ := h W s h1
    obtain ⟨a, b⟩ := g1.ret W s sub x rs g2 h2 h3 h4 h5
    exact ⟨a, b.mono fun _ _ _ ⟨x', c1, c2⟩ => ⟨x', c1, g3 _ _ c2⟩⟩
  errctx W s v o h1 h2 := by obtain ⟨ψ, g1, g2, g3⟩ := h W s h1; exact g3 _ _ (g1.errctx W s v o g2 h2)
  cancelled W s sub x h1 h2 h3 h4 h5 := by obtain ⟨ψ, g1, g2, g3⟩ := h W s h1; exact g3 _ _ (g1.cancelled W s sub x g2 h2 h3 h4 h5)
  ends := {
    new := fun W s st t a h1 h2 h3 h4 => by obtain ⟨ψ, g1, g2, g3⟩ := h W s h1; exact g3 _ _ (g1.ends.new W s st t a g2 h2 h3 h4)
    copy := fun W s e x b ev h1 h2 h3 hz h4 h5 h6 => by obtain ⟨ψ, g1, g2, g3⟩ := h W s h1; exact (g1.ends.copy W s e x b ev g2 h2 h3 hz h4 h5 h6).imp id (·.mono fun _ _ _ => g3 _ _)
    cancel := fun W s e x h1 h2 h3 hz h4 h5 => by obtain ⟨ψ, g1, g2, g3⟩ := h W s h1; exact (g1.ends.cancel W s e x g2 h2 h3 hz h4 h5).imp id (·.mono fun _ _ _ => g3 _ _)
    drop := fun W s e x h1 h2 h3 hz h4 h5 h6 => by obtain ⟨ψ, g1, g2, g3⟩ := h W s h1; exact (g1.ends.drop W s e x g2 h2 h3 hz h4 h5 h6).imp id (·.mono fun _ _ _ => g3 _ _)
    take := fun W s e x h1 h2 h3 hz h4 => by obtain ⟨ψ, g1, g2, g3⟩ := h W s h1; exact (g1.ends.take W s e x g2 h2 h3 hz h4).imp id (·.mono fun _ _ _ h => ⟨h.1, g3 _ _ h.2⟩) }

theorem take_mono {V : HV} {T : Prop} {tk : Nat → Prop} {o : Nat} {Q Q' : Nat × Nat × Nat → HV → Prop} (h : ∀ ev V', Q ev V' → Q' ev V') (h1 : TakeEv V T tk o Q) : TakeEv V T tk o Q' := by
  unfold TakeEv at *
  cases h2 : V.ob o with
  | none => rw [h2] at h1; exact h1
  | some y =>
    rw [h2] at h1
    cases y with
    | subtask x =>
      dsimp only at h1 ⊢
      cases h3 : x.w.pending with
      | none => trivial
      | some p =>
        rw [h3] at h1
        cases p with
        | subtask i =>
          dsimp only at h1 ⊢
          split at h1
          · rename_i h4; rw [if_pos h4]; exact HV.op_mono (fun _ _ => h _ _) h1
          · rename_i h4; rw [if_neg h4]; exact h _ _ h1
        | _ => exact h1
    | send x =>
      dsimp only at h1 ⊢
      split at h1
      · trivial
      · split at h1
        · exact h _ _ h1
        · exact h1
    | _ => trivial

/-- 시작했다는 사건 -/
theorem take_sub {V : HV} {T : Prop} {tk : Nat → Prop} {o i : Nat} {x : SubtaskObj} {Q : Nat × Nat × Nat → HV → Prop} (h1 : V.ob o = some (.subtask x)) (h2 : x.w.pending = some (.subtask i)) (h3 : x.state.resolved = false)
    (h : Q (EventCode.SUBTASK, i, x.state.toNat) { V with ob := upd V.ob o (some (.subtask { x with w := { x.w with pending := none } })) }) : TakeEv V T tk o Q := by
  unfold TakeEv; rw [h1]; dsimp only; rw [h2]; dsimp only; rw [h3]; exact h

/-- 답이 왔다는 사건 (빌려준 것이 없을 때) -/
theorem take_ret {V : HV} {T : Prop} {tk : Nat → Prop} {o i : Nat} {x : SubtaskObj} {Q : Nat × Nat × Nat → HV → Prop} (h1 : V.ob o = some (.subtask x)) (h2 : x.w.pending = some (.subtask i)) (h3 : x.state.resolved = true) (h4 : x.lenders = some [])
    (h : Q (EventCode.SUBTASK, i, x.state.toNat) { V with ob := upd V.ob o (some (.subtask { x with w := { x.w with pending := none }, lenders := none })) }) : TakeEv V T tk o Q := by
  unfold TakeEv; rw [h1]; dsimp only; rw [h2]; dsimp only; rw [h3]
  refine ⟨{ x with w := { x.w with pending := none } }, [], by simp only [upd, if_true], h4, by simp, ?_⟩
  rw [List.foldl_nil]; dsimp only; rw [upd_upd]; exact h

variable (E K I) in
/-- 콜백 한 번: 사건 `ev`를 받아 돌고, 끝나거나 다시 기다린다 -/
def CbGo (cb : String) (s : store) (r : CS) (W : CW E.C (WT G)) (ev : Nat × Nat × Nat) : Prop := CoreC E K I cb [i32c ev.1, i32c ev.2.1, i32c ev.2.2] r W s (Back1 E K I)

theorem CbGo.all {cb : String} {ev : Nat × Nat × Nat} {r : CS} {W2 : CW E.C (WT G)} {s : store} (h7 : CbGo E K I cb s r W2 ev) : ∀ vs, CarriesAll (Ev3 ev) vs →
      CoreC E K I cb vs r W2 s fun vs' r' W' s' => ∀ rs, coreResults vs' = some rs → ∃ p, rs = [p] ∧ After E K I r' W' s' p := by
  obtain ⟨a, b, c⟩ := ev
  rintro vs ⟨h8, h9⟩
  match vs, h8 with
  | [v1, v2, v3], _ =>
    have e1 := (carries_i32 (h9 ((.i32, a), v1) (by simp [Ev3]))).2
    have e2 := (carries_i32 (h9 ((.i32, b), v2) (by simp [Ev3]))).2
    have e3 := (carries_i32 (h9 ((.i32, c), v3) (by simp [Ev3]))).2
    subst e1 e2 e3
    exact h7.mono fun _ _ _ _ _ _ _ h => h.rs

/-- 콜백의 의무 (취소까지) -/
theorem cb_all {cb : String} {e : Export}
    (h : ∀ W s g r, I W s → r.ex = e → r.me = none →
      let W0 : CW E.C (WT G) := { W with L := upd W.L (r.task + 2) none }
      let W1 : CW E.C (WT G) := { W0 with ex := some (r.task + 2) }
      let Cxl (V : HV) : Prop := CbGo E K I cb s { r with can := true } (CW.cxS { W1 with V := V } r) (EventCode.TASK_CANCELLED, 0, 0)
      (W.L (r.task + 2) = some ⟨g, r, .cxl⟩ → CbGo E K I cb s r W0 (EventCode.TASK_CANCELLED, 0, 0)) ∧
      (W.L (r.task + 2) = some ⟨g, r, .yield⟩ → W.ex = none → (Pend r W → Cxl W.V) ∧ (¬ Pend r W → CbGo E K I cb s r W1 (EventCode.NONE, 0, 0))) ∧
      ∀ ws, W.L (r.task + 2) = some ⟨g, r, .set ws⟩ → W.ex = none → ∃ es n, W.V.ob ws = some (.wset es n) ∧
        let V : HV := { W.V with ob := upd W.V.ob ws (some (.wset es (n - 1))) }
        (Pend r W → Cxl V) ∧ (¬ Pend r W → ∀ o ∈ es, TakeEv V (CanTrap E W) (· = r.task) o fun ev V => CbGo E K I cb s r { W1 with V := V } ev)) :
    CbOk E K I cb e := by
  intro W s g r k h1 h2 h3 h3'
  obtain ⟨h4, h5, h6⟩ := h W s g r h1 h3 h3'
  cases k with
  | core | enter | thr | on => trivial
  | cxl => exact (h4 h2).all
  | yield => exact fun hx => ⟨fun hp => ((h5 h2 hx).1 hp).all, fun hp => ((h5 h2 hx).2 hp).all⟩
  | set ws =>
    intro _ _ _ hx
    obtain ⟨es, n, h7, h8, h9⟩ := h6 ws h2 hx
    exact ⟨es, n, h7, fun hp => (h8 hp).all, fun hp o ho => take_mono (fun _ _ => CbGo.all) (h9 hp o ho)⟩

/-- 콜백의 의무 (바깥이 취소하지 않을 때) -/
theorem cb_ok {cb : String} {e : Export} (h0 : ∀ W s, I W s → (∀ t, W.V.cq t = false) ∧ ∀ i g r, W.L i ≠ some ⟨g, r, .cxl⟩)
    (h : ∀ W s g r, I W s → r.ex = e → r.me = none → W.ex = none →
      let W1 : CW E.C (WT G) := { W with L := upd W.L (r.task + 2) none, ex := some (r.task + 2) }
      let Go (ev : Nat × Nat × Nat) (V : HV) : Prop := CoreC E K I cb [i32c ev.1, i32c ev.2.1, i32c ev.2.2] r { W1 with V := V } s (Back1 E K I)
      (W.L (r.task + 2) = some ⟨g, r, .yield⟩ → Go (EventCode.NONE, 0, 0) W.V) ∧
      ∀ ws, W.L (r.task + 2) = some ⟨g, r, .set ws⟩ → ∃ es n, W.V.ob ws = some (.wset es n) ∧ ∀ o ∈ es, TakeEv { W.V with ob := upd W.V.ob ws (some (.wset es (n - 1))) } (CanTrap E W) (· = r.task) o Go) :
    CbOk E K I cb e := by
  refine cb_all fun W s g r h1 h3 h3' => ⟨fun h => ((h0 W s h1).2 _ _ _ h).elim, fun h2 hx => ?_, fun ws h2 hx => ?_⟩
  · exact ⟨fun hp => (by have := hp.2.2; rw [(h0 W s h1).1] at this; cases this), fun _ => (h W s g r h1 h3 h3' hx).1 h2⟩
  · obtain ⟨es, n, h7, h8⟩ := (h W s g r h1 h3 h3' hx).2 ws h2
    exact ⟨es, n, h7, fun hp => (by have := hp.2.2; rw [(h0 W s h1).1] at this; cases this), fun _ => h8⟩

/-- 줄을 서는 호출이 없으면 -/
theorem ent_none {nm : String} {e : Export} (h : ∀ W s i g r args, I W s → W.L i ≠ some ⟨g, r, .enter nm args⟩) : EntOk E K I nm e ∧ EntCxl E K I nm e :=
  ⟨fun W s g r args h1 h2 => (h W s _ g r args h1 h2).elim, fun W s g r args h1 h2 => (h W s _ g r args h1 h2).elim⟩

/-! ## 내장 함수 -/

/-- 비동기 호출의 답: 상태와 핸들 -/
theorem code_eq {a i : Nat} (h : a < 16) : a ||| i <<< 4 = i * 16 + a := by
  rw [Nat.or_comm, Nat.shiftLeft_eq, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt (i := 4) h]

theorem code_or {a i : Nat} (h : a < 16) : i * 16 ||| a = i * 16 + a := by
  rw [← code_eq h, Nat.or_comm, Nat.shiftLeft_eq]
theorem carr0 {vs : List val} (h : CarriesAll [] vs) : vs = [] := List.eq_nil_of_length_eq_zero h.1.symm
theorem carr1 {x : Nat} {vs : List val} (h : CarriesAll [(.i32, x)] vs) : vs = [i32c x] := by
  obtain ⟨h1, h2⟩ := h
  match vs, h1 with
  | [v], _ => have e : v = i32c x := (carries_i32 (h2 ((.i32, x), v) (by simp))).2; rw [e]

section
variable {r : CS} {W : CW E.C (WT G)} {s : store} {Q : AnsP E.C G}

theorem ws_new (hn : W.V.n < TMAX) (h : ∀ o i, W.V.ob o = none → 0 < i → i < 2 ^ 28 → W.V.hd i = none →
      Q [(.i32, i)] r { W with V := { W.V with hd := upd W.V.hd i (some o), n := W.V.n + 1, ob := upd W.V.ob o (some (.wset [] 0)) } } s) : WsNewOk E r W s Q :=
  fun o h1 => ⟨.inr hn, fun i h2 h3 h4 => h o i h1 h2 h3 h4⟩

theorem ctx_set0 {t : CoreValType} {v : Nat} (h : Q [] { r with sto := (v, r.sto.2) } W s) : CtxSetOk E 0 [(t, v)] r W s Q := ⟨t, v, rfl, h⟩
theorem ctx_get0 {t : CoreValType} (h : Q [(t, r.sto.1)] r W s) : CtxGetOk E t 0 r W s Q := h

/-- 묶음에 없던 하위 호출을 묶음에 넣는다 -/
theorem join_set {t t' : CoreValType} {i si o ws n : Nat} {x : SubtaskObj} {es : List Nat} (h1 : W.V.hd i = some o) (h2 : W.V.ob o = some (.subtask x)) (h3 : x.w.wset = none ∧ x.w.hasSyncWaiter = false)
    (h4 : si ≠ 0) (h5 : W.V.hd si = some ws) (h6 : W.V.ob ws = some (.wset es n))
    (h : Q [] r { W with V := { W.V with ob := upd (upd W.V.ob o (some (.subtask { x with w := { x.w with wset := some ws } }))) ws (some (.wset (es ++ [o]) n)) } } s) :
    JoinOk E [(t, i), (t', si)] r W s Q := by
  have e1 : W.V.wt o = some x.w := by unfold HV.wt; rw [h2]
  refine ⟨t, i, t', si, o, x.w, rfl, rfl, h1, e1, h3.2, ?_⟩
  rw [if_neg h4]
  refine ⟨ws, es, n, h5, h6, x.w, e1, ?_⟩
  rw [h3.1]
  refine ⟨es, n, h6, ?_⟩
  unfold HV.setW HV.setO
  rw [h2]
  exact h

/-- 끝난 하위 호출을 버린다 -/
theorem sub_drop {t : CoreValType} {i o ws n : Nat} {x : SubtaskObj} {es : List Nat} (h1 : W.V.hd i = some o) (h2 : W.V.ob o = some (.subtask x)) (h3 : x.lenders = none ∧ x.w.wset = some ws ∧ x.state.resolved = true)
    (h4 : W.V.ob ws = some (.wset es n)) (h5 : o ≠ ws)
    (h : Q [] r { W with V := { W.V with hd := upd W.V.hd i none, n := W.V.n - 1, ob := upd (upd W.V.ob ws (some (.wset (es.erase o) n))) o none } } s) :
    SubDropOk E [(t, i)] r W s Q := by
  refine ⟨t, i, o, x, rfl, h1, h2, h3.1, x.w, by unfold HV.wt; dsimp only; rw [h2], ?_⟩
  rw [h3.2.1]
  refine ⟨es, n, h4, ?_⟩
  have e1 : upd W.V.ob ws (some (.wset (es.erase o) n)) o = some (.subtask x) := by simp only [upd]; rw [if_neg h5]; exact h2
  unfold HV.join2 HV.setW HV.setO
  dsimp only
  rw [e1]
  refine .inr ⟨.subtask { x with w := { x.w with wset := none } }, by simp only [upd, if_true], h3.2.2, ?_⟩
  unfold HV.setO
  dsimp only
  rw [upd_upd]
  exact h

theorem ws_drop {t : CoreValType} {i ws : Nat} (h1 : W.V.hd i = some ws) (h2 : W.V.ob ws = some (.wset [] 0))
    (h : Q [] r { W with V := { W.V with hd := upd W.V.hd i none, n := W.V.n - 1, ob := upd W.V.ob ws none } } s) : WsDropOk E [(t, i)] r W s Q := ⟨t, i, ws, rfl, h1, h2, h⟩

end

end

theorem upd_none {α : Type} (n : Nat) (a : Option α) : upd (upd (fun _ => none) n a) n none = fun _ => none := by
  funext k; simp only [upd]; split <;> rfl

/-- 그림이 같다: `apply hv_ext` 뒤 `upd`를 펼친다 -/
theorem hv_ext {V V' : HV} (h1 : ∀ i, V.hd i = V'.hd i) (h2 : V.n = V'.n) (h3 : ∀ o, V.ob o = V'.ob o) (h4 : ∀ o, V.nb o = V'.nb o) (h5 : V.bp = V'.bp) (h6 : V.nw = V'.nw) (h7 : V.cq = V'.cq := by rfl) (h8 : V.pr = V'.pr := by rfl) : V = V' := by
  obtain ⟨a, b, c, d, e, f, g, i⟩ := V
  obtain ⟨a', b', c', d', e', f', g', i'⟩ := V'
  obtain rfl : a = a' := funext h1
  obtain rfl : c = c' := funext h3
  obtain rfl : d = d' := funext h4
  dsimp only at h2 h5 h6 h7 h8; subst h2 h5 h6 h7 h8; rfl

end Jeongbon.Assemble.React
