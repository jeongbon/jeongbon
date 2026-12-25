import Jeongbon.Assemble.ReactR

/-!
# 스레드를 쓰는 성분의 규칙 (무신뢰, design.md 8.12.1의 2)

증명하는 사람이 쓰는 꼴이다.
- `exp_stk`: 콜백이 없는 비동기 export (멈춰 서서 기다린다).
- `Tbl`: 함수 표의 내용. `thr_make`가 본다.
- `FnTy`, `thr_con`: 주소로 부르는 함수(스레드의 몸)의 타입과 계약.
- `Contracts.sync`: 동기 export가 자기 스레드를 기다리는 성분의 계약 (`RInv.stuck`을 함께 진다).
- `thr_idx`, `thr_make`, `thr_wake`, `thr_swap`: `thread.index`, `thread.new-indirect`, `thread.resume-later`, `thread.suspend-then-resume`.
-/

set_option linter.unusedSectionVars false

namespace Jeongbon.Assemble.React
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Logic.Conc Jeongbon.Wasm.ScDrf Jeongbon.Rules Jeongbon.Abi Jeongbon.Decode Jeongbon.Assemble Jeongbon.Valid Jeongbon.Lib

/-- 동기 export도 자기 스레드를 기다릴 수 있게 한다 -/
def _root_.Jeongbon.Assemble.Contracts.sync (K : Contracts) : Contracts := { K with syn := True }
theorem KOk.sync {E : Env0} {K : Contracts} (h : KOk.{u} E K) : KOk.{u} E K.sync := h

/-- 함수 `fa`의 타입 -/
structure FnTy (E : Env0) (fa : Nat) (t1 t2 : List valtype) : Prop where
  fi : ∃ fi, E.F[fa]? = some fi ∧ Expand fi.TYPE (.«FUNC%->%» (.«%» t1) (.«%» t2))
  ty : E.tys[fa]? = some (t1, t2)

theorem FnTy.of {E : Env0} {fa : Nat} {t1 t2 : List valtype} {m : module} (e1 : E.F = (cS m).FUNCS) (h1 : tysB m E.tys = true) (h2 : E.tys[fa]? = some (t1, t2)) : FnTy E fa t1 t2 := by
  obtain ⟨fi, hfi, hexp, -, -⟩ := tysAux_get h1 h2
  exact ⟨⟨fi, e1 ▸ hfi, hexp⟩, h2⟩

/-- 함수 표 `tb`의 칸마다의 함수 주소 -/
def Tbl (s : store) (tb : Nat) (l : List (Option Nat)) : Prop := ∃ ti, s.TABLES[tb]? = some ti ∧ ti.REFS.map refFunc = l

theorem Tbl.congr {s s' : store} {tb : Nat} {l : List (Option Nat)} (h : Tbl s tb l) (h1 : s'.TABLES = s.TABLES) : Tbl s' tb l := by unfold Tbl; rw [h1]; exact h

section
variable {E : Env0} {K : Contracts} {G : Type} {I : CW E.C (WT G) → store → Prop}

/-- 주소로 부르는 코어 함수: `jb_co` 계약의 꼴 그대로 -/
theorem thr_con {vs : List val} {r : CS} {W : CW E.C (WT G)} {s : store} {Post : List val → CS → CW E.C (WT G) → store → Prop} {fa : Nat} {t1 t2 : List valtype} {k n : Nat} {FS : List funcinst} (hFS : E.F = FS)
    (hf : FnTy E fa t1 t2) (hk : k ≤ E.C.depth) {P : store → List val → Prop} {Q : store → List val → CS → CW E.C (WT G) → store → List val → Prop}
    (hc : StOk E s → ∀ d : Bool, HCon E.I (hostOf E (stdS E K I) (SX E (stdS E K I)) r.a r.ex.canon False) E.names False k fa t1.length n (fun wd s args => s.FUNCS = FS ∧ On E K r W d wd ∧ P s args)
      (fun _ s args wd s' vs => s'.FUNCS = FS ∧ ∃ (r' : CS) (W' : CW E.C (WT G)) (d' : Bool), (d' = true → d = true) ∧ On E K r' W' d' wd ∧ r'.task = r.task ∧ r'.ex = r.ex ∧ r'.me = r.me ∧ Q s args r' W' s' vs))
    (hp : StOk E s → ArgsOk s vs t1 → P s vs) (hq : ∀ r' W' s' vs', Q s vs r' W' s' vs' → r'.task = r.task → r'.ex = r.ex → r'.me = r.me → (coreResults vs').isSome ∧ Post vs' r' W' s') : CoreT E K I (.inr fa) vs r W s Post :=
  con_at hFS rfl ⟨hf.fi.imp fun _ h => h.1, hf.ty⟩ hk hc hp hq

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]

theorem Tbl.mem {s : store} {tb : Nat} {l : List (Option Nat)} (h : Tbl s tb l) (m : moduleinst) (x : idx) (ea : Nat) (bs : List byte) : Tbl (smemSet s m x ea bs) tb l := h.congr (smemSet_fields s m x ea bs).2.1

/-- 콜백 없는 코어 함수가 끝났다 -/
def BackS (E : Env0) (K : Contracts) (I : CW E.C (WT G) → store → Prop) (e : Export) (vs' : List val) (r' : CS) (W' : CW E.C (WT G)) (s' : store) : Prop := vs' = [] ∧ Dn E K r' W' ∧ I (fin E e W') s'

/-- **콜백이 없는 비동기 export** (줄을 설 일이 없을 때) -/
theorem exp_stk (hC : Closed E.C) (h0 : E.mi.MEMS[0]? = some 0) {nm : String} {e : Export} (h1 : e.ft.async_ = true) (h2 : e.canon.cx.async_ = true ∧ e.canon.cx.mem = 0) (h3 : e.canon.callback = none)
    (h4 : e.ft.params.all isOne ∧ e.ft.params.length ≤ 16)
    (hb : ∀ W s task args, I W s → W.L (task + 2) = none → W.V.nb task = 0 → E.C.req W.w (.call (task + 1) nm args) → FitsL AnyH e.ft.params args →
      let W0 : CW E.C (WT G) := { W with w := E.C.next W.w (.call (task + 1) nm args) }
      let W1 : CW E.C (WT G) := { W0 with nt := W.nt + 1 }
      (W.V.bp ≤ 0 ∧ W.V.nw = 0) ∧ Quiet W.V ∧ Room E W0 ∧ Room E W1 ∧ CoreC E K I e.core (List.zipWith Lib.one e.ft.params args) { task := task, ex := e } W1 s (BackS E K I e)) :
    ExpOk E K I nm e := by
  refine ⟨fun h => (by rw [h1] at h; cases h), fun W s task args hI hL hnb hreq hg => ?_⟩
  obtain ⟨hs, -, hg⟩ := hg
  have hfit := given_fits hg (ones_plain h4.1)
  obtain ⟨⟨a1, a3⟩, a4, a5, a6, a7⟩ := hb W s task args hI hL hnb hreq hfit
  have nb : ¬ Blk E e { W with w := E.C.next W.w (.call (task + 1) nm args) } := by
    unfold Blk NeedEx; dsimp only; rw [h2.1, h3]; rintro (h | ⟨h, -⟩ | h)
    · omega
    · cases h
    · omega
  dsimp only
  rw [fits_ends hfit]
  refine ⟨fun _ => ⟨a5, ?_⟩, fun _ h => (nb h).elim⟩
  have he : Exc e = false := by unfold Exc; rw [h1, h3, h2.1]; rfl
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
  exact h.2

end

variable {r : CS} {W : CW E.C (WT G)} {s : store} {Q : AnsP E.C G}

/-- `thread.new-indirect`: 표의 `fi`번째 함수 `fa`를 도는 스레드를 만든다. 만들지 못하면 -1이다. -/
theorem thr_make {tb fi c fa : Nat} {t1 t2 : CoreValType} {l : List (Option Nat)} (ha : r.ex.ft.async_ = true ∨ K.syn) (hr : Room E W) (hF : s.FUNCS = E.F) (hT : Tbl s tb l) (hl : l[fi]? = some (some fa))
    (hy : FnTy E fa [.I32] []) (h0 : Q [(.i32, 0xffffffff)] r W s)
    (h1 : ∀ o, W.L o = none → r.task + 2 < o → r.a ≠ o → ∃ g, ThrOk E K I fa (.i32, c) g (r.kid o) ∧
      ∀ i, 0 < i → i < 2 ^ 28 → (∀ o, W.tb i = some o → W.L o = none ∧ o ≠ r.a) → Q [(.i32, i)] { r with solo := false } (W.born r o i g) s) :
    ThrNewOk E K I tb false [(t1, fi), (t2, c)] r W s Q := by
  obtain ⟨ti, h2, rfl⟩ := hT
  have h3 : fi < ti.REFS.length := by have := (List.getElem?_eq_some_iff.mp hl).1; simpa using this
  refine ⟨t1, fi, t2, c, fa, rfl, rfl, ha, hr, ?_, ?_, ?_, h0, h1⟩
  · rintro n ⟨-, ti', h4, rfl⟩
    rw [h2] at h4; cases h4; exact h3
  · rintro rf ⟨-, ti', h4, h5⟩
    rw [h2] at h4; cases h4
    simpa [h5] using hl
  · rintro ts rs ⟨-, fi', h4, h5⟩
    obtain ⟨f2, h6, h7⟩ := hy.fi
    rw [hF, h6] at h4; cases h4
    have := expand_det h5 h7
    simp only [comptype.«FUNC%->%».injEq, list.«%».injEq] at this
    exact this

/-- `thread.index` -/
theorem thr_idx (h : ∀ i, 0 < i → i < 2 ^ 28 → (∀ o, W.tb i = some o → W.L o = none) → Q [(.i32, i)] r { W with tb := upd W.tb i (some r.a) } s) : ThrIdxOk E r W s Q := h

/-- `thread.resume-later` -/
theorem thr_wake {t : CoreValType} {i o : Nat} (h1 : W.tb i = some o) (h2 : W.pk o = some true) (h3 : Q [] r { W with pk := upd W.pk o (some false) } s) : ResLaterOk E [(t, i)] r W s Q :=
  ⟨t, i, o, rfl, h1, h2, h3⟩

/-- `thread.suspend-then-resume`: `Wb`는 멈춰 선 세상이다. 이어서 돌 스레드 `o`는 멈춰 선 것으로도, 깨운 것으로 본다. -/
theorem thr_swap {t : CoreValType} {i o : Nat} (g : G) (h1 : W.tb i = some o) (h2 : W.pk o = some true) (h3 : o ≠ r.a) (ha : r.ex.ft.async_ = true ∨ K.syn)
    (h4 : I { W with L := upd W.L r.a (some ⟨g, r, .core⟩), pk := upd (upd W.pk r.a (some true)) o (some false) } s)
    (h5 : ∀ W' s', I W' s' → W'.L r.a = some ⟨g, r, .core⟩ → W'.pk r.a ≠ some true → Q [(.i32, 0)] r (W'.woke r.a) s') : ThenResOk E K I false [(t, i)] r W s Q := by
  refine ⟨t, i, o, rfl, h1, h2, ha, g, (fun h => by cases h), ?_, h5⟩
  · rintro _ ⟨⟩
    have e2 : upd W.pk r.a (some true) o = some true := by simp only [upd, if_neg h3]; exact h2
    show I { W with L := _, pk := upd (upd W.pk r.a (some true)) o ((upd W.pk r.a (some true) o).map fun _ => false) } s
    rw [e2]; exact h4

end
end Jeongbon.Assemble.React
