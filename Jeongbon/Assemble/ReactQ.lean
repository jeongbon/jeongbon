import Jeongbon.Assemble.ReactP
import Jeongbon.Lib.AbiHeap
import Jeongbon.Lib.AbiScalar

/-!
# 자주 쓰는 의무의 쉬운 꼴 (무신뢰, design.md 8.12.1의 2)

- `trn_quiet`: 기다리는 import가 없으면 바깥 차례에 아무 일도 없다.
- `func_now`: 동기로 부른 import. 값 변환의 WP 둘과, 돌아온 뒤의 일만 남는다. `func_flat`은 메모리를 쓰지 않는 값의 꼴이다.
- `exp_now`: 동기 export. 코어 함수의 계약과 결과 값만 남는다.
- `rproof_start`: `RInv`와 `KOk`에서 `RProof.start`.
-/

set_option linter.unusedSectionVars false

namespace Jeongbon.Assemble.React
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Logic.Conc Jeongbon.Wasm.ScDrf Jeongbon.Rules Jeongbon.Abi Jeongbon.Decode Jeongbon.Assemble Jeongbon.Valid Jeongbon.Lib

section
variable {E : Env0} {K : Contracts} {G : Type} {I : CW E.C (WT G) → store → Prop}

theorem CoreC.mono {nm : String} {vs : List val} {r : CS} {W : CW E.C (WT G)} {s : store} {P P' : List val → CS → CW E.C (WT G) → store → Prop}
    (h : CoreC E K I nm vs r W s P) (h1 : ∀ vs' r' W' s', r'.task = r.task → r'.ex = r.ex → r'.me = r.me → P vs' r' W' s' → P' vs' r' W' s') : CoreC E K I nm vs r W s P' := by
  intro d wd h2 h3
  refine CallF.mono (.refl _) ?_ (h d wd h2 h3)
  rintro vs' wd' s' ⟨r', W', d', a1, a2, a3, a4, a4', a5, a6⟩
  exact ⟨r', W', d', a1, a2, a3, a4, a4', a5, h1 _ _ _ _ a3 a4 a4' a6⟩

theorem moves_quiet (hC : Closed E.C) {φ : CW E.C (WT G) → store → Prop} (hq : ∀ W s, φ W s → Quiet W.V) : Moves E K φ where
  start W s sub x h h1 h2 := by have := (hq W s h).1 _ _ h1; rw [h2] at this; cases this
  ret W s sub x rs h h1 h2 := by have := (hq W s h).1 _ _ h1; rw [h2] at this; cases this
  errctx W s v o _ h := (hC.err _ _ _ h).elim
  cancelled W s sub x h h1 _ h2 := by have := (hq W s h).1 _ _ h1; rw [h2] at this; cases this
  ends := .no (fun W s a b c d _ => hC.ends _ _ _ _ _) fun W s o e h => (hq W s h).2 _ _

theorem trn_quiet (hC : Closed E.C) {W : CW E.C (WT G)} {s : store} {Q : CW E.C (WT G) → store → Prop} (hq : Quiet W.V) (h : Q W s) : Trn E K W s Q :=
  ⟨fun W' s' => W' = W ∧ s' = s, moves_quiet hC (by rintro _ _ ⟨rfl, -⟩; exact hq), ⟨rfl, rfl⟩, by rintro _ _ ⟨rfl, rfl⟩; exact h⟩

/-- import를 부르고 돌아온 뒤의 명세 상태 -/
def after (E : Env0) (w : E.C.W) (o : Nat) (name : String) (a rs : List Val) : E.C.W := E.C.next (E.C.next w (.importCall o name a)) (.importRet o rs)

/-- **동기로 부른 import** -/
theorem func_now (hC : Closed E.C) {name : String} {ft : FuncType} {c : Canon} {xs : List (CoreValType × Nat)} {r : CS} {W : CW E.C (WT G)} {s : store} {Q : AnsP E.C G}
    (hc : c.cx.async_ = false) (hf : ft.async_ = false) (hq : Quiet W.V) (R1 : Nat → List Val × Iter → store → Prop) (R2 : Nat → CallR)
    (hr1 : W.nt < TMAX ∨ E.C.ok W.w .trap) (hr2 : ∀ o a rs, W.nt < TMAX ∨ E.C.ok (after E W.w o name a rs) .trap)
    (h1 : ∀ o, VWP K c (E.C.ok W.w .trap) (liftFlatValues { c.cx with direction := .lift, scope := o } MAX_FLAT_PARAMS ft.params xs) (fun a s => E.C.ok W.w (.importCall o name a.1) ∧ R1 o a s) s)
    (h2 : ∀ o a s rs, R1 o a s → E.C.req (E.C.next W.w (.importCall o name a.1)) (.importRet o rs) → (∃ hs, Given hs ft.result rs) →
      VWP K c (E.C.ok (after E W.w o name a.1 rs) .trap) (lowerFlatValues { c.cx with direction := .lower, scope := o } MAX_FLAT_RESULTS rs ft.result (some a.2)) (fun flat s' => R2 o a.1 rs flat s') s)
    (h3 : ∀ o a rs flat s', W.V.ob o = none → R2 o a rs flat s' →
      Q (typedFlat (flattenFunctype { c.cx with direction := .lower, scope := o } ft).results flat) r { W with w := after E W.w o name a rs } s') :
    FuncOk E K I name ft c xs r W s Q := by
  have ex : subNew name ft c xs = { site := ⟨name, ft, c, xs, MAX_FLAT_PARAMS, MAX_FLAT_RESULTS⟩ } := by unfold subNew; rw [hc]; rfl
  unfold FuncOk
  rw [ex]
  intro o ho
  refine ⟨_, call_moves (o := o) (x0 := { site := ⟨name, ft, c, xs, MAX_FLAT_PARAMS, MAX_FLAT_RESULTS⟩ }) (s0 := s) (R1 := R1 o) (R2 := R2 o) hC hq rfl rfl rfl hr1 (fun a rs => hr2 o a rs) (h1 o) (h2 o),
    ⟨_, .starting⟩, ?_⟩
  rintro W2 s2 ⟨st, h⟩
  obtain ⟨x, h4, h5, -, -⟩ := h.ob rfl
  refine ⟨x, h4, fun h6 => ?_⟩
  have h6 := h6 hf
  rw [if_pos hc]
  dsimp only
  rw [if_pos h6]
  rw [h5] at h6
  cases h with
  | starting | started => cases h6
  | @returned a rs flat _ h7 =>
    rw [setO_eq] at h4; cases h4
    refine ⟨_, [], setO_eq, rfl, by simp, _, by simp [upd]; rfl, rfl, ?_⟩
    have := h3 o a.1 rs flat s2 ho h7
    have hV : ∀ x y : Obj, HV.gone { W.V.setO o (some x) with ob := upd (W.V.setO o (some x)).ob o (some y) } o = W.V := by
      intro x y
      unfold HV.gone HV.setO
      dsimp only
      rw [upd_upd, upd_upd, show upd W.V.ob o none = W.V.ob by rw [← ho]; funext i; unfold upd; split <;> simp_all]
    simp only [List.foldl_nil]
    rw [hV]
    exact this

theorem func_flat (hC : Closed E.C) (h0 : E.mi.MEMS[0]? = some 0) {name : String} {ft : FuncType} {c : Canon} {xs : List (CoreValType × Nat)} {r : CS} {W : CW E.C (WT G)} {s : store} {Q : AnsP E.C G} {args : List Val}
    (hc : c.cx.async_ = false ∧ c.cx.mem = 0) (hf : ft.async_ = false) (hq : Quiet W.V)
    (hr1 : W.nt < TMAX ∨ E.C.ok W.w .trap) (hr2 : ∀ o a rs, W.nt < TMAX ∨ E.C.ok (after E W.w o name a rs) .trap)
    (hs : PlainTs ft.result ∧ ScalarTs ft.result) (hm : ∀ o, (flattenTypes { c.cx with direction := .lower, scope := o } ft.result).length ≤ MAX_FLAT_RESULTS)
    (ha : ∀ o M, ResAt { c.cx with direction := .lift, scope := o } MAX_FLAT_PARAMS M false ft.params xs args [])
    (hk : ∀ o a, SameL args a → E.C.ok W.w (.importCall o name a))
    (h3 : ∀ o a rs flat, W.V.ob o = none → SameL args a → E.C.req (E.C.next W.w (.importCall o name a)) (.importRet o rs) → FitsL AnyH ft.result rs →
      let cx : Opts := { c.cx with direction := .lower, scope := o }
      BdL (flattenTypes cx ft.result) flat → HFTuple cx (membytes s E.mi) true ft.result ((flattenTypes cx ft.result).zip flat) 0 (nm 0 rs) [] →
      Q ((flattenTypes cx ft.result).zip flat) r { W with w := after E W.w o name a rs } s) :
    FuncOk E K I name ft c xs r W s Q := by
  useI E.I, noHost
  refine func_now hC hc.1 hf hq (fun o a s' => s' = s ∧ SameL args a.1) (fun o a rs flat s' => s' = s ∧ SameL args a ∧ E.C.req (E.C.next W.w (.importCall o name a)) (.importRet o rs) ∧ FitsL AnyH ft.result rs ∧
      BdL (flattenTypes { c.cx with direction := .lower, scope := o } ft.result) flat ∧
      HFTuple { c.cx with direction := .lower, scope := o } (membytes s E.mi) true ft.result ((flattenTypes { c.cx with direction := .lower, scope := o } ft.result).zip flat) 0 (nm 0 rs) [])
    hr1 hr2 (fun o => ?_) (fun o a s' rs h4 h5 h6 => ?_) fun o a rs flat s' h4 h5 => ?_
  · exact lift_vals (cx := { c.cx with direction := .lift, scope := o }) (L := []) (m := E.mi) h0 hc.2 (ha o (membytes s E.mi)) (.inr (by simp [SmallB])) fun ws h => ⟨hk o ws h, rfl, h⟩
  · obtain ⟨rfl, h4⟩ := h4
    obtain ⟨hs', h6⟩ := h6
    exact vwp_mono (fun flat s' ⟨e, h7, h8⟩ => ⟨e, h4, h5, given_fits h6 hs.1, h7, h8⟩) (lower_scalars (cx := { c.cx with direction := .lower, scope := o }) (m := E.mi) h0 hc.2 ⟨hc.2, rfl⟩ hs.1 hs.2 (hm o) (given_fits h6 hs.1) _)
  · obtain ⟨rfl, h6, h7, h8, h9, h10⟩ := h5
    have := h3 o a rs flat h4 h6 h7 h8 h9 h10
    rw [show (flattenFunctype { c.cx with direction := .lower, scope := o } ft).results = flattenTypes { c.cx with direction := .lower, scope := o } ft.result from ?_]
    · exact this
    unfold flattenFunctype
    dsimp only
    rw [if_pos (by rw [hc.1]; rfl), if_neg (Nat.not_lt.mpr (hm o))]

/-- 동기 export가 돌려줄 때 -/
def Done (E : Env0) (K : Contracts) (I : CW E.C (WT G) → store → Prop) (e : Export) (vs' : List val) (r' : CS) (W' : CW E.C (WT G)) (s' : store) : Prop :=
  ∀ rs, coreResults vs' = some rs → Room E W' ∧
    let cx : Opts := { e.canon.cx with direction := .lift, scope := r'.task }
    ∃ res Lr b, ResAt cx MAX_FLAT_RESULTS (membytes s' E.mi) b e.ft.result ((flatN cx MAX_FLAT_RESULTS e.ft.result).zip rs) res Lr ∧ (CanTrap E W' ∨ SmallB Lr) ∧
      r'.rt W'.sh = false ∧ W'.V.nb r'.task = 0 ∧ Quiet W'.V ∧
      ∀ ws, SameL res ws → E.C.ok W'.w (.ret (r'.task + 1) ws) ∧ I { W'.rtS r' with w := E.C.next W'.w (.ret (r'.task + 1) ws), nt := W'.nt - 1 } s'

/-- **동기 export**: 평탄하게 오는 인자 -/
theorem exp_now (hC : Closed E.C) (h0 : E.mi.MEMS[0]? = some 0) {nm : String} {e : Export} (h1 : e.ft.async_ = false) (h2 : e.canon.cx.async_ = false ∧ e.canon.cx.mem = 0) (h3 : e.canon.postReturn = none)
    (hp : PlainTs e.ft.params ∧ ScalarTs e.ft.params) (hq : ∀ W s, I W s → Quiet W.V) (hm : ∀ o, (flattenTypes { e.canon.cx with direction := .lower, scope := o } e.ft.params).length ≤ MAX_FLAT_PARAMS)
    (hb : ∀ W s task args, I W s → W.L (task + 2) = none → W.V.nb task = 0 → E.C.req W.w (.call (task + 1) nm args) → FitsL AnyH e.ft.params args →
      let W0 : CW E.C (WT G) := { W with w := E.C.next W.w (.call (task + 1) nm args) }
      let W1 : CW E.C (WT G) := { W0 with nt := W.nt + 1 }
      let cx : Opts := { e.canon.cx with direction := .lower, scope := task }
      Room E W0 ∧ Room E W1 ∧ ∀ flat vs, BdL (flattenTypes cx e.ft.params) flat → HFTuple cx (membytes s E.mi) true e.ft.params ((flattenTypes cx e.ft.params).zip flat) 0 (Lib.nm 0 args) [] →
        CarriesAll ((flattenTypes cx e.ft.params).zip flat) vs → CoreC E K I e.core vs { task := task, ex := e } W1 s (Done E K I e)) :
    ExpOk E K I nm e := by
  useI E.I, noHost
  refine ⟨fun _ => h2.1, fun W s task args hI hL hnb hreq hg => ?_⟩
  obtain ⟨hs, -, hg⟩ := hg
  have hfit := given_fits hg hp.1
  dsimp only
  rw [fits_ends hfit]
  refine ⟨fun _ => ?_, fun h => (by rw [h1] at h; cases h)⟩
  obtain ⟨r1, r2, hb⟩ := hb W s task args hI hL hnb hreq hfit
  refine ⟨r1, ?_⟩
  have he : Exc e = false := by unfold Exc; rw [h1]; rfl
  unfold BodyOk
  dsimp only
  rw [he]
  refine trn_quiet hC (hq W s hI) ⟨r2, ?_⟩
  obtain ⟨e1, e2⟩ := flatN_lift (ex := e) (tk := task) h2.1
  dsimp only at e1 e2
  rw [e1, e2]
  have e3 : flatN (Opts.reverseDirection { e.canon.cx with direction := .lift, scope := task }) MAX_FLAT_PARAMS e.ft.params = flattenTypes { e.canon.cx with direction := .lower, scope := task } e.ft.params := by
    unfold flatN; exact if_neg (Nat.not_lt.mpr (hm task))
  rw [e3]
  refine (UWP.of (lower_scalars (cx := { e.canon.cx with direction := .lower, scope := task }) (m := E.mi) h0 h2.2 ⟨h2.2, rfl⟩ hp.1 hp.2 (hm task) hfit none)).mono ?_
  rintro flat V2 s2 ⟨rfl, rfl, h4, h5⟩ vs hv
  rw [fits_ends hfit]
  refine (hb flat vs h4 h5 hv).mono fun vs' r' W' s' e4 e5 e5' h6 rs hrs => ?_
  obtain ⟨h7, res, Lr, b, h8, h9, h10, h11, h12, h13⟩ := h6 rs hrs
  rw [if_pos h2.1]
  refine ⟨h7, ?_⟩
  rw [e4] at h8
  refine (UWP.of (lift_vals (cx := { e.canon.cx with direction := .lift, scope := task }) h0 h2.2 h8 h9 (Q := fun a s => s = s' ∧ SameL res a.1) fun ws hw => ⟨rfl, hw⟩)).mono ?_
  rintro ⟨ws, it⟩ V3 s3 ⟨rfl, rfl, hw⟩
  obtain ⟨h14, h15⟩ := h13 ws hw
  refine ⟨h10, h11, h14, trn_quiet hC h12 ?_⟩
  rw [h3]
  unfold fin
  rw [he]
  exact h15

/-- 평탄 값 하나짜리 타입들의 동기 import: 코어의 값으로 바로 말한다 -/
theorem func_one (hC : Closed E.C) (h0 : E.mi.MEMS[0]? = some 0) {name : String} {ft : FuncType} {c : Canon} {xs : List (CoreValType × Nat)} {r : CS} {W : CW E.C (WT G)} {s : store} {Q : AnsP E.C G}
    (args : List Val) (hc : c.cx.async_ = false ∧ c.cx.mem = 0) (hf : ft.async_ = false) (h1 : ft.params.all isOne ∧ ft.result.all isOne ∧ ft.params.length ≤ 16 ∧ ft.result.length ≤ 1)
    (hs : PlainTs ft.result ∧ ScalarTs ft.result) (hq : Quiet W.V)
    (hr1 : W.nt < TMAX ∨ E.C.ok W.w .trap) (hr2 : ∀ o a rs, W.nt < TMAX ∨ E.C.ok (after E W.w o name a rs) .trap)
    (hx : (List.zipWith one ft.params args).mapM valNat = some xs) (ha : FitsL AnyH ft.params args)
    (hk : ∀ o, E.C.ok W.w (.importCall o name args))
    (h3 : ∀ o rs, W.V.ob o = none → E.C.req (E.C.next W.w (.importCall o name args)) (.importRet o rs) → FitsL AnyH ft.result rs →
      ∀ ys, (∀ vs, CarriesAll ys vs → vs = List.zipWith one ft.result rs) → Q ys r { W with w := after E W.w o name args rs } s) :
    FuncOk E K I name ft c xs r W s Q := by
  refine func_flat hC h0 hc hf hq hr1 hr2 hs (fun o => ?_) (fun o M => ?_) (fun o a h => by rw [same_one h1.1 ha h]; exact hk o) ?_
  · rw [ones_len h1.2.1]; exact h1.2.2.2
  · obtain ⟨ys, h4, -, h5⟩ := res_one (cx := { c.cx with direction := .lift, scope := o }) (M := M) (b := false) (i := 0) h1.1 ha
    rw [hx] at h4; cases h4
    unfold ResAt
    rw [if_neg (by rw [ones_len h1.1]; exact Nat.not_lt.mpr h1.2.2.1)]
    exact h5
  · intro o a rs flat h4 h5 h6 h7 cx h8 h9
    obtain rfl := same_one h1.1 ha h5
    exact h3 o rs h4 h6 h7 _ fun vs hv => args_one h1.2.1 h9 h7 hv

/-- 평탄 값 하나짜리 타입들의 동기 export -/
theorem exp_one (hC : Closed E.C) (h0 : E.mi.MEMS[0]? = some 0) {nm : String} {e : Export} (h1 : e.ft.async_ = false) (h2 : e.canon.cx.async_ = false ∧ e.canon.cx.mem = 0) (h3 : e.canon.postReturn = none)
    (hp : PlainTs e.ft.params ∧ ScalarTs e.ft.params) (h4 : e.ft.params.all isOne ∧ e.ft.result.all isOne ∧ e.ft.params.length ≤ 16 ∧ e.ft.result.length ≤ 1) (hq : ∀ W s, I W s → Quiet W.V)
    (hb : ∀ W s task args, I W s → W.L (task + 2) = none → W.V.nb task = 0 → E.C.req W.w (.call (task + 1) nm args) → FitsL AnyH e.ft.params args →
      let W0 : CW E.C (WT G) := { W with w := E.C.next W.w (.call (task + 1) nm args) }
      let W1 : CW E.C (WT G) := { W0 with nt := W.nt + 1 }
      Room E W0 ∧ Room E W1 ∧ CoreC E K I e.core (List.zipWith one e.ft.params args) { task := task, ex := e } W1 s fun vs' r' W' s' =>
        ∃ res, vs' = List.zipWith one e.ft.result res ∧ FitsL AnyH e.ft.result res ∧ Room E W' ∧ r'.rt W'.sh = false ∧ W'.V.nb r'.task = 0 ∧ Quiet W'.V ∧
          E.C.ok W'.w (.ret (r'.task + 1) res) ∧ I { W'.rtS r' with w := E.C.next W'.w (.ret (r'.task + 1) res), nt := W'.nt - 1 } s') :
    ExpOk E K I nm e := by
  refine exp_now hC h0 h1 h2 h3 hp hq (fun o => by rw [ones_len h4.1]; exact h4.2.2.1) fun W s task args a1 a2 a3 a4 a5 => ?_
  obtain ⟨b1, b2, b3⟩ := hb W s task args a1 a2 a3 a4 a5
  refine ⟨b1, b2, fun flat vs c1 c2 c3 => ?_⟩
  rw [args_one h4.1 c2 a5 c3]
  refine b3.mono fun vs' r' W' s' _ _ _ ⟨res, d1, d2, d3, d4, d5, d6, d7⟩ rs hrs => ⟨d3, res, [], true, ?_, .inr (by simp [SmallB]), d4, d5, d6, fun ws h => by rw [same_one h4.2.1 d2 h]; exact d7⟩
  obtain ⟨ys, g1, g2, g3⟩ := res_one (cx := { e.canon.cx with direction := .lift, scope := r'.task }) (M := membytes s' E.mi) (b := true) (i := 0) h4.2.1 d2
  subst d1
  unfold coreResults at hrs
  rw [g1] at hrs
  cases hrs
  have hl : ¬ (flattenTypes { e.canon.cx with direction := .lift, scope := r'.task } e.ft.result).length > MAX_FLAT_RESULTS := by rw [ones_len h4.2.1]; exact Nat.not_lt.mpr h4.2.2.2
  unfold ResAt flatN
  rw [if_neg hl, if_neg hl, ← g2]
  exact g3

theorem rproof_start {I' : Impl} {m : module} {C : RSpec} {tys : List (List valtype × List valtype)} {ims : List String} {G : Type} (K : (Nat → Option String) → Contracts)
    (I : (Nat → Option String) → CW C (WT G) → store → Prop) (hst : startOf m = none)
    (hK : ∀ names, NamesOk ims names → KOk.{0} (envOf I' m C tys names) (K names)) (hV : ∀ names, NamesOk ims names → RInv (envOf I' m C tys names) (K names) (I names))
    (h0 : ∀ names, NoShared («$sof» (bootZ m)) → I names { w := C.init } («$sof» (bootZ m))) :
    ∀ names, NamesOk ims names → state.wf (bootZ m) →
      WPA I' (Ft False C.depth) (BootPost fun s => NoShared s → s.FUNCS = (cS m).FUNCS ∧
        ∀ x, C.Run ⟨.up C.init, initMach C.deterministic⟩ [] x → GW (envOf I' m C tys names) x s (fun _ => [])) (bootZ m) (startInstrs (startOf m)) := by
  intro names hN hz
  rw [hst]
  useI I', noHost
  refine .done ⟨hz, rfl, fun hns => ?_⟩
  have hF : («$sof» (bootZ m)).FUNCS = (cS m).FUNCS := runItems_FUNCS _ _
  have hw : store.wf («$sof» (bootZ m)) := by revert hz; generalize bootZ m = z; intro hz; cases hz; assumption
  exact ⟨hF, fun x hx => react_gw (hK names hN) (hV names hN) ⟨hw, hns, hF⟩ (h0 names hns) hx⟩

end
end Jeongbon.Assemble.React
