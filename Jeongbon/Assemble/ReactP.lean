import Jeongbon.Assemble.ReactH
import Jeongbon.Assemble.ImpVerify

/-!
# 코어 함수의 증명에서 성분의 의무로 (무신뢰, design.md 8.12.1의 2)

- `kok_of`: 바깥을 부르지 않는 코어 함수(`realloc`, 뒷정리, 소멸자)의 계약에서 `KOk`.
- `core_of`: 바깥을 부르는 코어 함수의 계약(`HCon`)에서 `CoreC`.
- `imp_con`: import `call` 하나의 계약. 사전조건은 `ImpOk`이다.
- `InCall`, `call_trn`: import 하나가 시작하고 끝나는 동안의 세상.
-/

set_option linter.unusedSectionVars false

namespace Jeongbon.Assemble.React
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Logic.Conc Jeongbon.Wasm.ScDrf Jeongbon.Rules Jeongbon.Abi Jeongbon.Decode Jeongbon.Assemble Jeongbon.Valid

theorem args_wf {s : store} : ∀ {ts : List valtype} {args : List val}, ArgsOk s args ts → args.length = ts.length ∧ ∀ v ∈ args, val.wf v
  | [], args, h => by rw [argsOk_nil h]; simp
  | t :: ts, args, h => by
    obtain ⟨v, vs, rfl, hv, h2⟩ := argsOk_cons h
    obtain ⟨h3, h4⟩ := args_wf h2
    exact ⟨by simp [h3], by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact val_ok_wf (by assumption); exact h4 x hx⟩

theorem fn_wf {E : Env0} {s : store} (h : StOk E s) {fa : Nat} {fi : funcinst} (h1 : E.F[fa]? = some fi) : funcinst.wf fi := by
  have h2 := h.1
  cases h2 with
  | mk _ _ _ _ hf => exact hf fi (List.mem_of_getElem? (h.2.2.symm ▸ h1))

/-- 코어 export의 자리 -/
structure FnAt (E : Env0) (nm : String) (fa : Nat) (t1 t2 : List valtype) : Prop where
  ex : expB E.mi.EXPORTS nm fa = true
  fi : ∃ fi, E.F[fa]? = some fi
  ty : E.tys[fa]? = some (t1, t2)

theorem FnAt.of {E : Env0} {nm : String} {fa : Nat} {t1 t2 : List valtype} {F : List funcinst} {mi : moduleinst} (e1 : E.F = F) (e2 : E.mi = mi) (h1 : expB mi.EXPORTS nm fa = true) (h2 : (F[fa]?).isSome = true) (h3 : E.tys[fa]? = some (t1, t2)) : FnAt E nm fa t1 t2 :=
  ⟨e2 ▸ h1, e1 ▸ Option.isSome_iff_exists.mp h2, h3⟩

/-- 바깥을 부르지 않는 함수들의 계약 -/
theorem kok_of {E : Env0} {fs : List CFn} (hn : (fs.map (·.name)).Nodup)
    (h : ∀ f ∈ fs, ∃ fa t1 t2 n, FnAt E f.name fa t1 t2 ∧
      ∀ s P, s.FUNCS = E.F → store.wf s → (f.trap = true → P) → ∀ i, ContractI E.I (Ft P E.C.depth) fa t1.length n (f.pre i) (f.post i)) : KOk.{0} E (.of fs) := by
  rintro nm P s vs hs - ⟨g, hg, rfl, h2, i, h3⟩
  obtain ⟨fa, t1, t2, n, ⟨h4, ⟨fi, h5⟩, h6⟩, h7⟩ := h g hg
  refine ⟨fa, fi, t1, t2, h4, h5, h6, fun ha H w => ?_⟩
  obtain ⟨hl, hv⟩ := args_wf ha
  have hc : ContractI E.I (Ft P E.C.depth) fa t1.length n (fun s args => ∃ i, g.pre i s args) (fun s args s' vs => ∀ i, g.pre i s args → g.post i s args s' vs) := by
    useI E.I, noHost
    exact contract_forall vals_stuck (h7 s P hs.2.2 hs.1 h2)
  refine hw_run ?_
  have := hc s vs hl ⟨i, h3⟩ hs.1 hv (HW E.I H E.names (Ft P E.C.depth) (fun w' z l => w' = w ∧ state.wf z ∧ ∃ s' f vs', z = .«%;%» s' f ∧ l = vs'.map val.to_instr ∧ (coreResults vs').isSome ∧
      (StOk E s' → (Contracts.of fs).post g.name s vs s' vs')) w) ⟨[], emptyInst⟩ [] [] fi.TYPE.to_typeuse frame0_wf (typeuse_wf_of (fn_wf hs h5)) (by simp) (by simp [WfL]) ?_
  · simpa using this
  · intro s' vs' hp hs' _ _
    useI E.I, noHost
    refine .done (hw_done ⟨rfl, .«%;%» hs' frame0_wf, s', _, vs', rfl, by simp, (g.num h3 (hp i h3)).1, fun _ => ⟨(g.num h3 (hp i h3)).1, fun g' hg' h8 j hj => ?_⟩⟩)
    obtain rfl := name_inj hn hg' hg h8
    exact hp j hj

section
variable {E : Env0} {K : Contracts} {G : Type} {I : CW E.C (WT G) → store → Prop}

/-- 바깥을 부르는 코어 함수(export 이름이나 주소)의 계약에서 -/
theorem core_at {t : String ⊕ Nat} {vs : List val} {r : CS} {W : CW E.C (WT G)} {s : store} {Post : List val → CS → CW E.C (WT G) → store → Prop} {fa : Nat} {t1 t2 : List valtype} {T : Prop} {k n : Nat}
    (h4 : match t with | .inl nm => expB E.mi.EXPORTS nm fa = true | .inr f => f = fa) (hf : (∃ fi, E.F[fa]? = some fi) ∧ E.tys[fa]? = some (t1, t2)) (hT : T → CanTrap E W) (hk : k ≤ E.C.depth) {Pre' : Bool → Wd E.C (Memo E.C (WT G)) → store → List val → Prop}
    {Post' : Bool → Wd E.C (Memo E.C (WT G)) → store → List val → Wd E.C (Memo E.C (WT G)) → store → List val → Prop}
    (hc : StOk E s → ∀ d, HCon E.I (hostOf E (stdS E K I) (SX E (stdS E K I)) r.a r.ex.canon T) E.names T k fa t1.length n (Pre' d) (Post' d))
    (hp : ∀ d wd, On E K r W d wd → StOk E s → ArgsOk s vs t1 → Pre' d wd s vs)
    (hq : ∀ d wd, On E K r W d wd → ∀ wd' s' vs', Post' d wd s vs wd' s' vs' → (coreResults vs').isSome ∧
      ∃ r' W' d', (d' = true → d = true) ∧ On E K r' W' d' wd' ∧ r'.task = r.task ∧ r'.ex = r.ex ∧ r'.me = r.me ∧ Post vs' r' W' s') :
    CoreT E K I t vs r W s Post := by
  intro d wd h hs
  obtain ⟨⟨fi, h5⟩, h6⟩ := hf
  refine ⟨fa, fi, t1, t2, T, h4, h5, h6, fun ht => ?_, fun ha => ?_⟩
  · obtain ⟨hs, L, rfl⟩ := h.fr; exact hT ht
  obtain ⟨hl, hv⟩ := args_wf ha
  have := hc hs d wd s vs hl (hp d wd h hs ha) hs.1 hv E.C.depth (CPost E fun vs' wd' s' => ∃ r' W' d', (d' = true → d = true) ∧ On E K r' W' d' wd' ∧ r'.task = r.task ∧ r'.ex = r.ex ∧ r'.me = r.me ∧ StOk E s' ∧ Post vs' r' W' s') ⟨[], emptyInst⟩ [] [] fi.TYPE.to_typeuse (.inl hk) frame0_wf (typeuse_wf_of (fn_wf hs h5)) (by simp) (by simp [WfL]) ?_
  · simpa using this
  · intro w' s' vs' h1 h2 _ _
    obtain ⟨h3, r', W', d', h7, h8, h9, h10, h10', h11⟩ := hq d wd h w' s' vs' h1
    exact hw_done ⟨.«%;%» h2 frame0_wf, s', _, vs', rfl, by simp, h3, fun h12 => ⟨r', W', d', h7, h8, h9, h10, h10', h12, h11⟩⟩

/-- `jb_co` 계약의 꼴 그대로 -/
theorem con_at {t : String ⊕ Nat} {vs : List val} {r : CS} {W : CW E.C (WT G)} {s : store} {Post : List val → CS → CW E.C (WT G) → store → Prop} {fa : Nat} {t1 t2 : List valtype} {k n : Nat} {FS : List funcinst} (hFS : E.F = FS)
    (h4 : match t with | .inl nm => expB E.mi.EXPORTS nm fa = true | .inr f => f = fa) (hf : (∃ fi, E.F[fa]? = some fi) ∧ E.tys[fa]? = some (t1, t2)) (hk : k ≤ E.C.depth) {P : store → List val → Prop} {Q : store → List val → CS → CW E.C (WT G) → store → List val → Prop}
    (hc : StOk E s → ∀ d : Bool, HCon E.I (hostOf E (stdS E K I) (SX E (stdS E K I)) r.a r.ex.canon False) E.names False k fa t1.length n (fun wd s args => s.FUNCS = FS ∧ On E K r W d wd ∧ P s args)
      (fun _ s args wd s' vs => s'.FUNCS = FS ∧ ∃ (r' : CS) (W' : CW E.C (WT G)) (d' : Bool), (d' = true → d = true) ∧ On E K r' W' d' wd ∧ r'.task = r.task ∧ r'.ex = r.ex ∧ r'.me = r.me ∧ Q s args r' W' s' vs))
    (hp : StOk E s → ArgsOk s vs t1 → P s vs) (hq : ∀ r' W' s' vs', Q s vs r' W' s' vs' → r'.task = r.task → r'.ex = r.ex → r'.me = r.me → (coreResults vs').isSome ∧ Post vs' r' W' s') : CoreT E K I t vs r W s Post := by
  subst hFS
  refine core_at h4 hf False.elim hk hc (fun d wd h hs ha => ⟨hs.2.2, h, hp hs ha⟩) ?_
  rintro d wd h wd' s' vs' ⟨-, r', W', d', h1, h2, h3, h4, h4', h5⟩
  obtain ⟨h6, h7⟩ := hq _ _ _ _ h5 h3 h4 h4'
  exact ⟨h6, r', W', d', h1, h2, h3, h4, h4', h7⟩

/-- 코어 export: `jb_co` 계약의 꼴 그대로 -/
theorem core_con {nm : String} {vs : List val} {r : CS} {W : CW E.C (WT G)} {s : store} {Post : List val → CS → CW E.C (WT G) → store → Prop} {fa : Nat} {t1 t2 : List valtype} {k n : Nat} {FS : List funcinst} (hFS : E.F = FS)
    (hf : FnAt E nm fa t1 t2) (hk : k ≤ E.C.depth) {P : store → List val → Prop} {Q : store → List val → CS → CW E.C (WT G) → store → List val → Prop}
    (hc : StOk E s → ∀ d : Bool, HCon E.I (hostOf E (stdS E K I) (SX E (stdS E K I)) r.a r.ex.canon False) E.names False k fa t1.length n (fun wd s args => s.FUNCS = FS ∧ On E K r W d wd ∧ P s args)
      (fun _ s args wd s' vs => s'.FUNCS = FS ∧ ∃ (r' : CS) (W' : CW E.C (WT G)) (d' : Bool), (d' = true → d = true) ∧ On E K r' W' d' wd ∧ r'.task = r.task ∧ r'.ex = r.ex ∧ r'.me = r.me ∧ Q s args r' W' s' vs))
    (hp : StOk E s → ArgsOk s vs t1 → P s vs) (hq : ∀ r' W' s' vs', Q s vs r' W' s' vs' → r'.task = r.task → r'.ex = r.ex → r'.me = r.me → (coreResults vs').isSome ∧ Post vs' r' W' s') : CoreC E K I nm vs r W s Post :=
  con_at hFS hf.ex ⟨hf.fi, hf.ty⟩ hk hc hp hq

theorem carries_wf : ∀ {xs : List (CoreValType × Nat)} {vs : List val}, CarriesAll xs vs → ∀ v ∈ vs, val.wf v
  | xs, vs, ⟨hl, h⟩, v, hv => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    exact (h (xs[i]'(hl ▸ hi), vs[i]) (List.mem_iff_getElem.mpr ⟨i, by simp [hl, hi], by simp⟩)).1

/-- **import `call`의 계약**: `ImpOk`를 보이면 답 `Q`를 얻는다 -/
theorem imp_con (hK : KOk.{0} E K) (r0 : CS) {cn : Canon} {T : Prop} {a k n : Nat} {nm : String} {im : Import} {t1 t2 : List valtype} {fi : funcinst}
    (hnm : E.names a = some nm) (hi : E.C.iface.imports nm = some im) (hF : E.F[a]? = some fi) (hH : HostFacts fi a t1 t2)
    (hw : (∀ t ∈ t1, valtype.wf t) ∧ (∀ t ∈ t2, valtype.wf t)) (hk : t1.length = k) (hn : t2.length = n) (hkn : k < 2 ^ 32 ∧ n < 2 ^ 32)
    (r : CS) (hr : r.task = r0.task) (_ : r.ex = r0.ex) (hm : r.me = r0.me) (W : CW E.C (WT G)) (d : Bool) (Q : List val → CS → CW E.C (WT G) → store → Prop) :
    HImp E.I (hostOf E (stdS E K I) (SX E (stdS E K I)) r0.a cn T) E.names T 0 a k n
      (fun wd s args => s.FUNCS = E.F ∧ On E K r W d wd ∧ ∃ xs, args.mapM valNat = some xs ∧
        (StOk E s → ImpOk E K I im (impCanon im cn) xs r W s fun rs r' W' s' => (T → CanTrap E W') ∧ ∀ vs, CarriesAll rs vs → vs.length = n → Q vs r' W' s'))
      (fun _ _ _ wd' s' vs => s'.FUNCS = E.F ∧ ∃ r' W' d', (d' = true → d = true) ∧ On E K r' W' d' wd' ∧ r'.task = r.task ∧ r'.ex = r.ex ∧ r'.me = r.me ∧ Q vs r' W' s') := by
  subst hn
  refine himp_run (t1 := t1) (t2 := t2) hnm hH.wf hH.code hH.exp hw.1 hw.2 hk hkn.1 hkn.2 (fun _ s _ h => h.1 ▸ hF) ?_
  rintro wd s args ⟨-, h2, xs, h3, h4⟩ -
  rw [show r0.a = r.a by unfold CS.a; rw [hr, hm]]
  refine imp_run hK h2 hi h3 h4 ?_
  rintro rs r' W' s' ⟨h5, h6⟩
  exact ⟨h5, fun vs d' wd' h7 h8 h9 h10 h11 h12 h13 h14 => ⟨⟨h11.2.2, r', W', d', h9, h10, h12, h13, h14, h6 vs h7 h8.1⟩, h11.1, carries_wf h7, h8.1⟩⟩

/-! ## import 하나가 도는 동안 -/

/-- 바깥이 하는 일이 이 성분의 import뿐이다: export를 취소하지 않고, 스트림이나 오류 문맥을 건네지 않는다 -/
structure Closed (C : RSpec) : Prop where
  cancel : ∀ w c, ¬ C.req w (.cancel c)
  ends : ∀ w a b c d, ¬ C.req w (.newEnds a b c d)
  err : ∀ w v o, ¬ C.req w (.newErrorContext v o)

/-- 기다리는 import도, 바깥이 쥔 스트림도 없다 -/
def Quiet (V : HV) : Prop := (∀ u x, V.ob u = some (.subtask x) → x.state.resolved = true) ∧ ∀ u e, V.ob u = some (.send e) → e.outside = false

/-- 결과까지 온 import: 넘긴 인자 `args`, 받은 결과 `rs`, 평탄 값 `flat` -/
abbrev CallR := List Val → List Val → List Nat → store → Prop

/-- import 하나(객체 `o`, 처음 모습 `x0`)가 나아가는 동안의 세상 -/
inductive InCall (W : CW E.C (WT G)) (o : Nat) (x0 : SubtaskObj) (s0 : store) (R1 : List Val × Iter → store → Prop) (R2 : CallR) : SubtaskState → CW E.C (WT G) → store → Prop
  | starting : InCall W o x0 s0 R1 R2 .STARTING { W with V := W.V.setO o (some (.subtask x0)) } s0
  | started {a s} : R1 a s → InCall W o x0 s0 R1 R2 .STARTED
      { W with w := E.C.next W.w (.importCall o x0.site.name a.1), V := W.V.setO o (some (.subtask { x0 with state := .STARTED, site := { x0.site with flatArgs := a.2 } })) } s
  | returned {a : List Val × Iter} {rs flat s} : R2 a.1 rs flat s → InCall W o x0 s0 R1 R2 .RETURNED
      { W with w := E.C.next (E.C.next W.w (.importCall o x0.site.name a.1)) (.importRet o rs),
               V := W.V.setO o (some (.subtask { x0 with state := .RETURNED, site := { x0.site with flatArgs := a.2 }, flat := flat })) } s

theorem setO_eq {V : HV} {o : Nat} {x : Option Obj} : (V.setO o x).ob o = x := by simp [HV.setO, upd]
theorem setO_ne {V : HV} {o u : Nat} {x : Option Obj} (h : u ≠ o) : (V.setO o x).ob u = V.ob u := by simp [HV.setO, upd, h]

theorem InCall.ob {W W' : CW E.C (WT G)} {o : Nat} {x0 : SubtaskObj} {s0 s : store} {R1 : List Val × Iter → store → Prop} {R2 : CallR} {st : SubtaskState}
    (h : InCall W o x0 s0 R1 R2 st W' s) (hx : x0.state = .STARTING) : ∃ x, W'.V.ob o = some (.subtask x) ∧ x.state = st ∧ x.cancelReq = x0.cancelReq ∧ ∀ u, u ≠ o → W'.V.ob u = W.V.ob u := by
  cases h
  · exact ⟨x0, setO_eq, hx, rfl, fun u h => setO_ne h⟩
  · exact ⟨_, setO_eq, rfl, rfl, fun u h => setO_ne h⟩
  · exact ⟨_, setO_eq, rfl, rfl, fun u h => setO_ne h⟩

/-- 바깥이 import 하나를 시작하고 끝내는 동안 `InCall`가 지켜진다 -/
theorem call_moves (hC : Closed E.C) {W : CW E.C (WT G)} {o : Nat} {x0 : SubtaskObj} {s0 : store} {R1 : List Val × Iter → store → Prop} {R2 : CallR}
    (hq : Quiet W.V) (hx : x0.state = .STARTING) (hc : x0.cancelReq = false) (hp : x0.progress = none)
    (hr1 : W.nt < TMAX ∨ E.C.ok W.w .trap) (hr2 : ∀ a rs, W.nt < TMAX ∨ E.C.ok (E.C.next (E.C.next W.w (.importCall o x0.site.name a)) (.importRet o rs)) .trap)
    (h1 : VWP K x0.site.canon (E.C.ok W.w .trap) (liftFlatValues (lowerCx x0 o).reverseDirection x0.site.maxParams x0.site.ft.params x0.site.flatArgs)
      (fun a s => E.C.ok W.w (.importCall o x0.site.name a.1) ∧ R1 a s) s0)
    (h2 : ∀ a s rs, R1 a s → let w1 := E.C.next W.w (.importCall o x0.site.name a.1); E.C.req w1 (.importRet o rs) → (∃ hs, Given hs x0.site.ft.result rs) →
      VWP K x0.site.canon (E.C.ok (E.C.next w1 (.importRet o rs)) .trap) (lowerFlatValues (lowerCx x0 o) x0.site.maxResults rs x0.site.ft.result (some a.2)) (fun flat s' => R2 a.1 rs flat s') s) :
    Moves E K (fun W' s => ∃ st, InCall W o x0 s0 R1 R2 st W' s) := by
  have pe : ∀ x : SubtaskObj, x.progress = none → pend x = x := fun x h => by unfold pend; rw [h]
  have oth : ∀ {W' s st u x}, InCall W o x0 s0 R1 R2 st W' s → W'.V.ob u = some (.subtask x) → x.state.resolved = false → u = o := by
    intro W' s st u x h h3 h4
    refine Classical.byContradiction fun e => ?_
    obtain ⟨-, -, -, -, h5⟩ := h.ob hx
    rw [h5 u e] at h3
    have := hq.1 u x h3; rw [h4] at this; cases this
  refine ⟨?_, ?_, fun W' s v o' ⟨st, h⟩ h3 => (hC.err _ _ _ h3).elim, ?_, .no (fun W' s a b c d _ => hC.ends _ _ _ _ _) ?_⟩
  · rintro W' s sub x ⟨st, h⟩ h3 h4
    obtain rfl := oth h h3 (by rw [h4]; rfl)
    cases h with
    | starting =>
      dsimp only at h3
      rw [setO_eq] at h3; cases h3
      refine ⟨hr1, ?_⟩
      rw [pe _ hp]
      refine (UWP.of h1).mono ?_
      rintro a V' s' ⟨rfl, h5, h6⟩
      refine ⟨{ x0 with state := .STARTED }, by simp [upd], h5, .STARTED, ?_⟩
      have := InCall.started (E := E) (W := W) (o := sub) (x0 := x0) (s0 := s0) (R1 := R1) (R2 := R2) h6
      simpa only [HV.setO, upd_upd] using this
    | started h5 => rw [setO_eq] at h3; cases h3; cases h4
    | returned h5 => rw [setO_eq] at h3; cases h3; cases h4
  · rintro W' s sub x rs ⟨st, h⟩ h3 h4 h5 ⟨hs, -, h6⟩
    obtain rfl := oth h h3 (by rw [h4]; rfl)
    cases h with
    | starting => dsimp only at h3; rw [setO_eq] at h3; cases h3; rw [hx] at h4; cases h4
    | returned h7 => rw [setO_eq] at h3; cases h3; cases h4
    | @started a _ h7 =>
      dsimp only at h3 h5
      rw [setO_eq] at h3; cases h3
      refine ⟨hr2 a.1 rs, ?_⟩
      dsimp only
      rw [pe { x0 with state := .STARTED, site := { x0.site with flatArgs := a.2 } } hp]
      refine (UWP.of (h2 a s rs h7 h5 ⟨hs, h6⟩)).mono ?_
      rintro flat V' s' ⟨rfl, h8⟩
      refine ⟨_, by simp [upd]; rfl, .RETURNED, ?_⟩
      have := InCall.returned (E := E) (W := W) (o := sub) (x0 := x0) (s0 := s0) (R1 := R1) (R2 := R2) h8
      simpa only [HV.setO, upd_upd] using this
  · rintro W' s sub x ⟨st, h⟩ h3 h4 h5 -
    obtain rfl := oth h h3 h5
    obtain ⟨x', h6, -, h7, -⟩ := h.ob hx
    rw [h3] at h6; cases h6; rw [hc, h4] at h7; cases h7
  · rintro W' s u e ⟨st, h⟩ h3
    obtain ⟨x', h6, -, h7, h8⟩ := h.ob hx
    by_cases e1 : u = o
    · subst e1; rw [h3] at h6; cases h6
    · rw [h8 u e1] at h3; exact hq.2 _ _ h3

end
end Jeongbon.Assemble.React
