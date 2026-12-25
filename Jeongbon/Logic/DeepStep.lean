import Jeongbon.Logic.AtomStep
import Jeongbon.Assemble.Seq

/-!
# 깊이를 늘리는 스텝과 공유 메모리의 깨우기 (무신뢰, design.md 8.6)

- `step_deep`: 프레임을 늘리는 스텝의 redex는 메모리를 건드리지 않는다. 그래서 스택 고갈 판단은 저장소의 바이트와 무관하다.
- `step_notify`: 공유 메모리의 `memory.atomic.notify`에는 IL 스텝이 없다(표층 의미론이 따로 정한다).
-/

namespace Jeongbon.Logic
open Jeongbon.Wasm Relaxed Jeongbon.Wasm.ScDrf Conc Jeongbon.Assemble
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

theorem depth_app (A B : List instr) : depth (A ++ B) = max (depth A) (depth B) := by
  fun_induction depth A <;> simp_all [depth] <;> omega

theorem depth_vals (vs : List val) : depth (vs.map val.to_instr) = 0 := by
  induction vs with
  | nil => simp [depth]
  | cons v r ih => cases v <;> simpa [depth, val.to_instr] using ih

theorem depth_val (v : val) : depth [v.to_instr] = 0 := depth_vals [v]

/-- 깊이가 늘면 redex는 메모리를 건드리지 않는다 -/
def Dp (F : frame) (l l' : List instr) : Prop := depth l < depth l' → fpF F l = []

macro "dps" : tactic => `(tactic| (
  intro hd
  first
    | (simp [fpF, foc_val, foc_ref, foc, isValI, fpP]; done)
    | (simp [fpF, foc_vals (allVal_map _), foc_allVal (allVal_map _), foc, isValI, fpP]; done)
    | (simp [fpF, foc_vals (allVal_map _), foc_val, foc, isValI, fpP]; done)
    | (exfalso; simp [depth, depth_app, depth_vals, depth_val, val.to_instr] at hd; done)))

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]

set_option maxHeartbeats 4000000 in
theorem read_dp {z : state} {l l' : List instr} (h : Step_read (.«%;%» z l) l') : Dp («$fof» z) l l' := by
  cases h
  all_goals dps

set_option maxHeartbeats 4000000 in
theorem pure_dp {F : frame} {l l' : List instr} (h : Step_pure l l') : Dp F l l' := by
  cases h
  all_goals dps

macro "fps0" : tactic => `(tactic| first
    | (simp [fpF, foc_val, foc_ref, foc, isValI, fpP]; done)
    | (simp [fpF, foc_vals (allVal_map _), foc_allVal (allVal_map _), foc, isValI, fpP]; done)
    | (simp [fpF, foc_vals (allVal_map _), foc_val, foc, isValI, fpP]; done))

/-- 저장소만 바꾸는 규칙의 결과 명령 -/
theorem set_dep {X : Option state} {L : List instr} {c' : config} {s' : store} {f' : frame} {l' : List instr}
    (h : (((X >>= fun v1 => some v1) >>= fun v2 => some (config.«%;%» v2 L)) >>= fun v3 => some v3) = some c')
    (hc : c' = .«%;%» (.«%;%» s' f') l') : l' = L := by
  subst hc
  cases X with
  | none => cases h
  | some x => simp only [bind, Option.bind_some, Option.some.injEq, config.«%;%».injEq] at h; exact h.2.symm

theorem set_dep2 {X : Option state} {L : List instr} {c' : config} {s' : store} {f' : frame} {l' : List instr}
    (h : ((X >>= fun v2 => some (config.«%;%» v2 L)) >>= fun v3 => some v3) = some c')
    (hc : c' = .«%;%» (.«%;%» s' f') l') : l' = L := by
  subst hc
  cases X with
  | none => cases h
  | some x => simp only [bind, Option.bind_some, Option.some.injEq, config.«%;%».injEq] at h; exact h.2.symm

set_option maxHeartbeats 4000000 in
theorem step_deep {c c' : config} (h : Step c c') : ∀ s f l s' f' l', c = .«%;%» (.«%;%» s f) l → c' = .«%;%» (.«%;%» s' f') l' →
    Dp f l l' := by
  induction h
  all_goals (intro s f l s' f' l' hc hc'; injection hc with hz hl; subst hl)
  case pure => injection hc' with hz' hl'; subst hl'; exact pure_dp ‹_›
  case read => injection hc' with hz' hl'; subst hl'; subst hz; exact read_dp ‹_›
  case «ctxt-instrs» ih =>
    injection hc' with hz' hl'; subst hl'
    subst hz hz'; intro hd
    change depth (List.map val.to_instr _ ++ (_ ++ _)) < depth (List.map val.to_instr _ ++ (_ ++ _)) at hd
    change fpF f (List.map val.to_instr _ ++ (_ ++ _)) = []
    rw [fpF_ctx (allVal_map _) (hasNV_of_step ‹Step _ _›) (step_fps ‹Step _ _› _ _ _ rfl)]
    refine ih _ _ _ _ _ _ rfl rfl ?_
    simp only [depth_app, depth_vals] at hd; omega
  case «ctxt-label» ih =>
    injection hc' with hz' hl'; subst hl'
    subst hz hz'; intro hd; rw [fp_label]; exact ih _ _ _ _ _ _ rfl rfl (by simpa [depth] using hd)
  case «ctxt-handler» ih =>
    injection hc' with hz' hl'; subst hl'
    subst hz hz'; intro hd; rw [fp_handler]; exact ih _ _ _ _ _ _ rfl rfl (by simpa [depth] using hd)
  case «ctxt-frame» ih =>
    injection hc' with hz' hl'; subst hl'
    injection hz with h1 h2; injection hz' with h3 h4; subst h1 h2 h3 h4; intro hd; rw [fp_frame]; exact ih _ _ _ _ _ _ rfl rfl (by simpa [depth] using hd)
  all_goals try (intro _; fps0; done)
  all_goals first
    | (injection hc' with hz' hl'; subst hl'; intro hd; exfalso; simp [depth, depth_app, depth_vals, depth_val, val.to_instr] at hd; done)
    | (have e := set_dep ‹_› hc'; subst e; intro hd; exfalso; simp [depth, depth_app, depth_vals, depth_val, val.to_instr] at hd; done)
    | (have e := set_dep2 ‹_› hc'; subst e; intro hd; exfalso; simp [depth, depth_app, depth_vals, depth_val, val.to_instr] at hd; done)
    | (subst hc'
       obtain ⟨c1, h1, h2⟩ := Option.bind_eq_some_iff.1 ‹(_ >>= _) = some (config.«%;%» (state.«%;%» s' f') l')›
       cases h2
       obtain ⟨v1, h5, h3⟩ := Option.bind_eq_some_iff.1 h1
       have h0 : depth l' = 0 := by
         first
           | (injection h3 with h3; injection h3 with h3 h3'; subst h3'
              obtain ⟨v2, h6, h4⟩ := Option.bind_eq_some_iff.1 h5
              injection h4 with h4; subst h4
              obtain ⟨w, h7, h8⟩ := Option.bind_eq_some_iff.1 h6
              injection h8 with h8; subst h8
              obtain ⟨u, -, h9⟩ := Option.bind_eq_some_iff.1 h7
              injection h9 with h9; subst h9; simp [depth])
           | (obtain ⟨v2, h6, h4⟩ := Option.bind_eq_some_iff.1 h3
              injection h4 with h4; injection h4 with h4 h4'; subst h4'
              obtain ⟨w, h7, h8⟩ := Option.bind_eq_some_iff.1 h6
              injection h8 with h8; subst h8
              first
                | (obtain ⟨u, -, h9⟩ := Option.bind_eq_some_iff.1 h7
                   injection h9 with h9; subst h9; simp [depth]; done)
                | (obtain ⟨w2, h17, h18⟩ := Option.bind_eq_some_iff.1 h7
                   injection h18 with h18; subst h18
                   obtain ⟨u, -, h9⟩ := Option.bind_eq_some_iff.1 h17
                   injection h9 with h9; subst h9; simp [depth]; done))
       intro hd; rw [h0] at hd; omega)

/-- 대기 큐 명령의 메모리 -/
def qmem : instr → Option memidx
  | .«MEMORY.ATOMIC.NOTIFY» x _ => some x
  | .«MEMORY.ATOMIC.WAIT» _ x _ => some x
  | _ => none

/-- redex가 `memory.atomic.notify`나 `wait`이면 그 메모리는 공유가 아니다 -/
def Nt (M : List meminst) (F : frame) (l : List instr) : Prop :=
  ∀ g vs i x, foc F [] l = some (g, vs, i) → qmem i = some x → ∀ a, maddr g x = some a → (M[a]?).any isShared = false

macro "nts" : tactic => `(tactic| (
  intro g vs i x h hq
  first
    | (simp [foc_val, foc_ref, foc, isValI] at h; done)
    | (simp [foc_val, foc_ref, foc, isValI] at h; obtain ⟨-, -, h⟩ := h; subst h; simp [qmem] at hq; done)
    | (simp [foc_vals (allVal_map _), foc_allVal (allVal_map _), foc, isValI] at h; done)
    | (simp [foc_vals (allVal_map _), foc_allVal (allVal_map _), foc, isValI] at h; obtain ⟨-, -, h⟩ := h; subst h; simp [qmem] at hq; done)
    | (simp [foc_vals (allVal_map _), foc_val, foc, isValI] at h; done)
    | (simp [foc_vals (allVal_map _), foc_val, foc, isValI] at h; obtain ⟨-, -, h⟩ := h; subst h; simp [qmem] at hq; done)))

set_option maxHeartbeats 4000000 in
theorem pure_nt {M : List meminst} {F : frame} {l l' : List instr} (h : Step_pure l l') : Nt M F l := by
  cases h
  all_goals nts

open Classical in
theorem unsh {s : store} {f : frame} {x : memidx} {T : memtype} (hT : ∀ m : meminst, m.TYPE = T → isShared m = false)
    (h : ((«$mem» (.«%;%» s f) x >>= fun v1 => some v1.TYPE) >>= fun v2 => some (decide (v2 = T))) = some true) {a : Nat} (ha : maddr f x = some a) :
    (s.MEMS[a]?).any isShared = false := by
  cases x
  rename_i i
  rw [show «$mem» (.«%;%» s f) (.«%» i) = ((f.MODULE.MEMS[i]? >>= fun a => s.MEMS[a]?) >>= fun m => some m) from rfl] at h
  simp only [maddr, uNval] at ha
  rw [ha] at h
  cases hm : s.MEMS[a]? with
  | none => rfl
  | some m =>
    rw [show (some a >>= fun v => s.MEMS[v]?) = some m from hm] at h
    simp only [bind, Option.bind_some, Option.some.injEq] at h
    have := hT m (of_decide_eq_true h)
    simpa using this

open Classical in
set_option maxHeartbeats 4000000 in
theorem read_nt {s : store} {f : frame} {l l' : List instr} (h : Step_read (.«%;%» (.«%;%» s f) l) l') : Nt s.MEMS f l := by
  cases h
  all_goals try nts
  all_goals (
    intro g vs i x h hq a ha
    simp [foc, isValI] at h
    obtain ⟨rfl, -, rfl⟩ := h
    simp only [qmem, Option.some.injEq] at hq; subst hq
    refine unsh (fun m hm => ?_) ‹(_ >>= fun v2 => some (decide (v2 = memtype.«%%PAGE%» _ _ _))) = some true› ha
    simp [isShared, hm])

set_option maxHeartbeats 4000000 in
theorem step_nt {c c' : config} (h : Step c c') : ∀ s f l, c = .«%;%» (.«%;%» s f) l → Nt s.MEMS f l := by
  induction h
  all_goals (intro s f l hc; injection hc with hz hl; subst hl)
  case pure => exact pure_nt ‹_›
  case read => subst hz; exact read_nt ‹_›
  case «ctxt-instrs» ih =>
    subst hz; intro g vs i x h
    obtain ⟨g1, vs1, i1, h1, h2⟩ := foc_ctx (F := f) (allVal_map _) (hasNV_of_step ‹Step _ _›)
    have h' := ih _ _ _ rfl
    rcases h2 with h2 | h2
    · cases h2.symm.trans h; exact h' _ _ _ _ h1
    · cases h2.symm.trans h; exact h' _ _ _ _ h1
  case «ctxt-label» ih =>
    subst hz; intro g vs i x h hq
    refine ih _ _ _ rfl g vs i x ?_ hq
    simp only [foc, isValI, Bool.false_eq_true, ite_false] at h
    cases hc : foc f [] _ with
    | none => rw [hc] at h; simp at h; obtain ⟨-, -, h⟩ := h; subst h; cases hq
    | some y => rw [hc] at h; simpa using h
  case «ctxt-handler» ih =>
    subst hz; intro g vs i x h hq
    refine ih _ _ _ rfl g vs i x ?_ hq
    simp only [foc, isValI, Bool.false_eq_true, ite_false] at h
    cases hc : foc f [] _ with
    | none => rw [hc] at h; simp at h; obtain ⟨-, -, h⟩ := h; subst h; cases hq
    | some y => rw [hc] at h; simpa using h
  case «ctxt-frame» ih =>
    injection hz with h1 h2; subst h1 h2; intro g vs i x h hq
    refine ih _ _ _ rfl g vs i x ?_ hq
    simp only [foc, isValI, Bool.false_eq_true, ite_false] at h
    cases hc : foc _ [] _ with
    | none => rw [hc] at h; simp at h; obtain ⟨-, -, h⟩ := h; subst h; cases hq
    | some y => rw [hc] at h; simpa using h
  all_goals nts

end

namespace Conc

theorem queue_no_step {I : Impl} {s s' : store} {f f' : frame} {l l' : List instr} {g vs i x k a}
    (hf : focus f l = some (g, vs, i, k)) (hq : qmem i = some x) (ha : maddr g x = some a) (hs : Shr s a)
    (hst : IStep I noHost (mkConfig s f l) (mkConfig s' f' l')) : False := by
  obtain ⟨V, ws, h, -⟩ := foc_focus l hf []
  useI I, noHost
  have := step_nt hst _ _ _ rfl _ _ _ _ h hq a ha
  unfold Shr at hs; rw [hs] at this; cases this

theorem notify_no_step {I : Impl} {s s' : store} {f f' : frame} {l l' : List instr} {g vs x ao k a}
    (hf : focus f l = some (g, vs, .«MEMORY.ATOMIC.NOTIFY» x ao, k)) (ha : maddr g x = some a) (hs : Shr s a)
    (hst : IStep I noHost (mkConfig s f l) (mkConfig s' f' l')) : False := queue_no_step hf rfl ha hs hst

/-- 깊이를 늘리는 스텝은 가상 저장소에서도 같다 -/
theorem deep_step {I : Impl} {B S s' : store} {f f' : frame} {l l' : List instr} (hV : Virt B S) (hwS : store.wf S)
    (hst : IStep I noHost (mkConfig B f l) (mkConfig s' f' l')) (hd : depth l < depth l') :
    fpF f l = [] ∧ ∃ S', IStep I noHost (mkConfig S f l) (mkConfig S' f' l') := by
  useI I, noHost
  have h0 := step_deep hst _ _ _ _ _ _ rfl rfl hd
  refine ⟨h0, ?_⟩
  have hwz : state.wf (.«%;%» B f) := step_src_wf hst _ _ rfl
  obtain ⟨hw, hwf⟩ : store.wf B ∧ frame.wf f := by cases hwz; exact ⟨‹_›, ‹_›⟩
  obtain ⟨M', -, h⟩ := step_sloc noHost_nil hst _ _ _ _ _ _ rfl rfl S.MEMS
    ⟨hV.len, fun a m1 m2 h1 h2 => (hV.ty a m1 m2 h1 h2).1⟩ hw (hV.pm ▸ hwS) hwf
    (fun x _ a m1 m2 _ h1 h2 => (hV.ty a m1 m2 h1 h2).2.1) (fun x hx => by rw [h0] at hx; cases hx)
  exact ⟨_, by rw [hV.pm]; exact h⟩

end Conc
end Jeongbon.Logic
