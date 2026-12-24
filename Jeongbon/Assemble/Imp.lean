import Jeongbon.Assemble.HW

/-!
# 조립: 바깥 함수를 부르는 모듈 (무신뢰, design.md 8.12의 2)

`Seq.lean`의 조립에 바깥 호출을 더한 것이다. 기록의 단계(`ImpSpec.Ph`)마다 설정이 어떤 모양인지(`PhOk`)를 불변식으로 두고,
스텝마다 지켜짐을 보인다.
-/

namespace Jeongbon.Assemble
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Logic.Conc Jeongbon.Wasm.ScDrf Jeongbon.Rules

section
variable (I : Impl) (m : module) (S : ImpSpec)

/-- 도는 것에 허락된 것 (`none`은 인스턴스화 중) -/
def footOf : Option S.Call → Foot
  | none => Ft False S.depth
  | some k => Ft (S.mayTrap k.w0 k.nm k.args) S.depth

structure ImpMod where
  names : Nat → Option String
  Inv : moduleinst → S.W → store → Prop
  s1 : store
  axs : List externaddr
  /-- 바깥이 내놓은 것이 import 자리에 들어맞는다 -/
  alloc : allocExterns emptyStore (fun _ => none) (resolve m S.provided) = some (s1, names, axs)
  link : IInstantiate I s1 m axs ≠ none
  boot : ∀ s2 f is, IInstantiate I s1 m axs = some (mkConfig s2 f is) →
    store.wf s2 ∧ NoShared s2 ∧ sdepth is ≤ S.depth ∧
      HW I S names (Ft False S.depth) (fun w => BootPost (Inv f.MODULE w)) S.init (.«%;%» s2 f) is
  call : ∀ s mi w nm args e fa s' f is, Inv mi w s → store.wf s → NoShared s → nm ∈ S.names → S.req w nm args →
    e ∈ mi.EXPORTS → e.NAME = ilName nm → e.ADDR = .FUNC fa →
    «$invoke» s fa args = some (mkConfig s' f is) →
    store.wf s' ∧ NoShared s' ∧ sdepth is ≤ S.depth ∧
      HW I S names (Ft (S.mayTrap w nm args) S.depth) (fun w' => CallPost fun vs s'' => S.ok w nm args w' vs ∧ Inv mi (S.next w nm args w' vs) s'')
        w (.«%;%» s' f) is
  access : ∀ s mi w x s', Inv mi w s → store.wf s → NoShared s → S.reqAcc w x → HostAccess s x s' →
    store.wf s' ∧ NoShared s' ∧ S.okAcc w x ∧ Inv mi (S.nextAcc w x) s'
end

section
variable {I : Impl} {m : module} {S : ImpSpec} (M : ImpMod I m S)

/-- 도는 것이 끝난 모양 -/
def postOf (mi : moduleinst) : Option S.Call → S.W → state → List instr → Prop
  | none => fun w => BootPost (M.Inv mi w)
  | some k => fun w => CallPost fun vs s => S.ok k.w0 k.nm k.args w vs ∧ M.Inv mi (S.next k.w0 k.nm k.args w vs) s

theorem postOf_vals {mi : moduleinst} {k : Option S.Call} {w : S.W} : Vals (postOf M mi k w) := by
  cases k with
  | none => intro z l h; exact ⟨h.1, [], h.2.1⟩
  | some k => intro z l h; obtain ⟨h1, vs, h2, -⟩ := h; exact ⟨h1, vs, h2⟩

/-- 활성 기록 하나(스레드 `t`의 `a`)뿐이고 `k`를 도는 중 -/
structure Busy (c : Cfg) (t : Nat) (k : Option S.Call) (is : InstSt) (a : Activation) : Prop where
  insts : c.insts = [is]
  host : c.hostName = M.names
  me : c.stacks t = [a]
  others : ∀ u, u ≠ t → c.stacks u = []
  wx : a.waitx = none
  boot : a.boot = if k.isNone then some 0 else none
  phase : is.phase = if k.isNone then .booting else .ready
  dep : (footOf S k).trap ∨ sdepth a.instrs ≤ S.depth

abbrev Go (is : InstSt) (k : Option S.Call) : S.W → state → List instr → Prop := HW I S M.names (footOf S k) (postOf M is.inst k)

/-- 단계마다의 설정 -/
def PhOk (c : Cfg) : S.Ph → Prop
  | .fresh => c.insts = [] ∧ c.st = emptyStore ∧ c.hostName = (fun _ => none) ∧ ∀ t, c.stacks t = []
  | .boot w => ∃ t is a, Busy M c t none is a ∧ a.wait = none ∧ Go M is none w (.«%;%» c.st a.frame) a.instrs
  | .run t k w => ∃ is a, Busy M c t (some k) is a ∧ a.wait = none ∧ Go M is (some k) w (.«%;%» c.st a.frame) a.instrs
  | .wait t k f p => ∃ is a fa fi args K, Busy M c t k is a ∧ a.wait = some (fa, args) ∧
      AtHost a.frame a.instrs fa fi f.params f.results args K ∧ c.st.FUNCS[fa]? = some fi ∧
      HC f p c.st (fun w' s' vs => Go M is k w' (.«%;%» s' a.frame) (K (vs.map val.to_instr)))
  | .idle w => ∃ is, c.insts = [is] ∧ c.hostName = M.names ∧ is.phase = .ready ∧ (∀ t, c.stacks t = []) ∧ M.Inv is.inst w c.st
  | .over => ∃ is, c.insts = [is] ∧ is.phase ≠ .linkFailed ∧ (∀ t, c.stacks t = [])

structure GoodI (c : Cfg) (h : List Ev) : Prop where
  mdl : c.mdl = m
  ns : NoShared c.st
  wf : store.wf c.st
  ph : PhOk M c (S.phase h)
  ok : ImpOk S h
end

section
variable {I : Impl} {m : module} {S : ImpSpec} {M : ImpMod I m S}

theorem phase_snoc (h : List Ev) (e : Ev) : S.phase (h ++ [e]) = ImpSpec.Ph.step S (S.phase h) e := by
  simp [ImpSpec.phase, List.foldl_append]

theorem impOk_snoc {h : List Ev} {e : Ev} (hq : ImpOk S h) (he : ImpSpec.Ph.ok S (S.phase h) e) : ImpOk S (h ++ [e]) := by
  intro k ev hk
  rcases get_snoc hk with ⟨-, h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h2]
  · exact hq k ev h1
  · subst h1; exact he

theorem impOk_prefix {l t : List Ev} (hq : ImpOk S l) (hp : t <+: l) : ImpOk S t := by
  obtain ⟨u, rfl⟩ := hp
  intro k ev hk
  have hlt : k < t.length := (List.getElem?_eq_some_iff.mp hk).1
  have := hq k ev (by rw [List.getElem?_append_left hlt]; exact hk)
  rwa [List.take_append_of_le_length (by omega)] at this

/-- 도는 단계 -/
def goPh (t : Nat) (k : Option S.Call) (w : S.W) : S.Ph := match k with | none => .boot w | some k => .run t k w

/-- 도는 중인 스레드가 있으면 단계는 셋 중 하나다 -/
theorem busy_of {c : Cfg} {p : S.Ph} (h : PhOk M c p) {t : Nat} {a : Activation} (ht : (c.stacks t).head? = some a) :
    ∃ k is, Busy M c t k is a ∧
      ((a.wait = none ∧ ∃ w, (p = goPh t k w) ∧ Go M is k w (.«%;%» c.st a.frame) a.instrs) ∨
       (∃ f p' fa fi args K, p = .wait t k f p' ∧ a.wait = some (fa, args) ∧ AtHost a.frame a.instrs fa fi f.params f.results args K ∧
          c.st.FUNCS[fa]? = some fi ∧ HC f p' c.st (fun w' s' vs => Go M is k w' (.«%;%» s' a.frame) (K (vs.map val.to_instr))))) := by
  have key : ∀ {t' k is a'}, Busy M c t' k is a' → t' = t ∧ a' = a := by
    intro t' k is a' hb
    by_cases e : t = t'
    · subst e; rw [hb.me] at ht; simp at ht; exact ⟨rfl, ht⟩
    · rw [hb.others t e] at ht; simp at ht
  cases p with
  | fresh => rw [h.2.2.2 t] at ht; simp at ht
  | idle w => obtain ⟨is, -, -, -, h1, -⟩ := h; rw [h1 t] at ht; simp at ht
  | over => obtain ⟨is, -, -, h1⟩ := h; rw [h1 t] at ht; simp at ht
  | boot w => obtain ⟨t', is, a', h1, h2, h3⟩ := h; obtain ⟨rfl, rfl⟩ := key h1; exact ⟨none, is, h1, .inl ⟨h2, w, rfl, h3⟩⟩
  | run t' k w => obtain ⟨is, a', h1, h2, h3⟩ := h; obtain ⟨rfl, rfl⟩ := key h1; exact ⟨some k, is, h1, .inl ⟨h2, w, rfl, h3⟩⟩
  | wait t' k f p' =>
    obtain ⟨is, a', fa, fi, args, K, h1, h2, h3⟩ := h; obtain ⟨rfl, rfl⟩ := key h1
    exact ⟨k, is, h1, .inr ⟨f, p', fa, fi, args, K, rfl, h2, h3⟩⟩

theorem Busy.setTop {c : Cfg} {t : Nat} {k : Option S.Call} {is : InstSt} {a : Activation} (h : Busy M c t k is a) (s : store) {a' : Activation}
    (hx : a'.waitx = none) (hb : a'.boot = a.boot) (hd : (footOf S k).trap ∨ sdepth a'.instrs ≤ S.depth) : Busy M (c.setTop t s a') t k is a' where
  insts := h.insts
  host := h.host
  me := by simp [Cfg.setTop, upd, h.me]
  others u hu := by simp [Cfg.setTop, upd, hu, h.others u hu]
  wx := hx
  boot := hb.trans h.boot
  phase := h.phase
  dep := hd

theorem Busy.pop {c : Cfg} {t : Nat} {k : Option S.Call} {is : InstSt} {a : Activation} (h : Busy M c t k is a) (u : Nat) : (c.pop t).stacks u = [] := by
  by_cases hu : u = t
  · subst hu; simp [Cfg.pop, upd, h.me]
  · simp [Cfg.pop, upd, hu, h.others u hu]

/-- 도는 단계의 설정을 다시 만든다 -/
theorem phOk_go {c : Cfg} {t : Nat} {k : Option S.Call} {is : InstSt} {a : Activation} {w : S.W} (h : Busy M c t k is a) (hw : a.wait = none)
    (hg : Go M is k w (.«%;%» c.st a.frame) a.instrs) : PhOk M c (goPh t k w) := by
  cases k with
  | none => exact ⟨t, is, a, h, hw, hg⟩
  | some k => exact ⟨is, a, h, hw, hg⟩

theorem deep_ok {k : Option S.Call} {l l' : List instr} (hd : Deep (footOf S k) l l') (h : (footOf S k).trap ∨ sdepth l ≤ S.depth) :
    (footOf S k).trap ∨ sdepth l' ≤ S.depth := by
  have e : (footOf S k).dep = S.depth := by cases k <;> rfl
  rcases hd with hd | hd
  · exact .inl hd
  · rcases h with h | h
    · exact .inl h
    · right; rw [e] at hd; omega

theorem stk_nil {c : Cfg} {p : S.Ph} (h : PhOk M c p) (hn : ∀ t k f p', p ≠ .wait t k f p') (hi : c.idle) : ∀ u, c.stacks u = [] := by
  intro u
  cases hc : c.stacks u with
  | nil => rfl
  | cons a l =>
    exfalso
    obtain ⟨k, is, hb, h1⟩ := busy_of h (t := u) (a := a) (by simp [hc])
    rcases h1 with ⟨h1, -⟩ | ⟨f, p', _, _, _, _, h1, -⟩
    · have := hi u a (by simp [hc]); simp [h1, hb.wx] at this
    · exact hn _ _ _ _ h1

set_option maxHeartbeats 4000000 in
theorem goodI_step {e : Env (sem I)} (hw : ImpHost S e.world) (hD : S.depth < e.engine.minDepth) {c c' : Cfg} {h : List Ev} {α : Actor}
    {x : WAct} (hg : GoodI M c h) (hs : WStep I e.engine c α x c')
    (hh : ∀ hh, α = .host hh → ∃ ev, x.ev = some ev ∧ e.world.allows h ev) :
    (∀ a ∈ x.mem, Relaxed.loc? a = none) ∧ GoodI M c' (h ++ x.ev.toList) := by
  obtain ⟨hmdl, hns, hwf, hph, hq⟩ := hg
  have req : ∀ {hh' ev}, α = .host hh' → x.ev = some ev → ImpSpec.Ph.req S (S.phase h) ev := by
    intro hh' ev h1 h2
    obtain ⟨ev', h3, h4⟩ := hh _ h1
    rw [h2] at h3; cases h3; exact hw _ _ h4
  have add : ∀ {c' : Cfg} {ev : Ev}, c'.mdl = m → NoShared c'.st → store.wf c'.st → PhOk M c' (ImpSpec.Ph.step S (S.phase h) ev) →
      ImpSpec.Ph.ok S (S.phase h) ev → GoodI M c' (h ++ (some ev).toList) := by
    intro c' ev h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, by simp only [Option.toList_some, phase_snoc]; exact h4, impOk_snoc hq h5⟩
  have keep : ∀ {c' : Cfg}, c'.mdl = m → NoShared c'.st → store.wf c'.st → PhOk M c' (S.phase h) → GoodI M c' (h ++ (none : Option Ev).toList) := by
    intro c' h1 h2 h3 h4
    simp only [Option.toList_none, List.append_nil]; exact ⟨h1, h2, h3, h4, hq⟩
  cases hs
  -- 공유 메모리가 없다
  all_goals first
    | (exfalso; revert ‹sharedAddr _ _ _ = some _›; rw [sharedAddr_of hns]; simp)
    | skip
  case woken | timeout =>
    exfalso
    obtain ⟨k, is, hb, -⟩ := busy_of hph ‹(c.stacks _).head? = some _›
    have := hb.wx; simp_all
  case accessShared => exact (sharedAccess_false hns ‹_›).elim
  case terminate =>
    refine ⟨by simp, add hmdl hns hwf ?_ ?_⟩
    · cases hp : S.phase h <;> rw [hp] at hph <;> exact hph
    · cases S.phase h <;> trivial
  case tau t a ρ s' f' is' g vs i k acts hh1 hwt hwx hst hgrow hfoc hacts =>
    rw [withSnap_of hns] at hst hacts
    obtain ⟨k, is, hb, ⟨-, w, hp, hgo⟩ | ⟨_, _, _, _, _, _, _, h2, -⟩⟩ := busy_of hph hh1
    rotate_left
    · rw [hwt] at h2; cases h2
    have hns' := istep_noShared hns hst
    obtain ⟨hd, hw'⟩ := hwf_step (postOf_vals M) hgo.unfold hst
    refine ⟨by rw [hacts]; exact memActs_of hns _ _ _ _, ?_⟩
    rw [commit_of hns']
    refine keep hmdl hns' (store_wf_of (hwf_wf (postOf_vals M) hw')) ?_
    rw [hp]
    exact phOk_go (hb.setTop s' (a' := { a with frame := f', instrs := is' }) hwx rfl (deep_ok hd hb.dep)) hwt (.fold hw')
  case exhaust t a s' f' is' hh1 hwt hwx hdep hst hdd =>
    obtain ⟨k, is, hb, ⟨-, w, hp, hgo⟩ | ⟨_, _, _, _, _, _, _, h2, -⟩⟩ := busy_of hph hh1
    rotate_left
    · rw [hwt] at h2; cases h2
    obtain ⟨hd, -⟩ := hwf_step (postOf_vals M) hgo.unfold hst
    have ht : (footOf S k).trap := by
      rcases hb.dep with h1 | h1
      · exact h1
      · rcases hd with hd | hd
        · exact hd
        · have e1 : (footOf S k).dep = S.depth := by cases k <;> rfl
          rw [e1] at hd
          rw [hb.me] at hdep
          exact (no_exhaust hD h1 hd hdep hdd).elim
    refine ⟨by simp, keep hmdl hns hwf ?_⟩
    rw [hp]
    refine phOk_go (hb.setTop c.st (a' := { a with instrs := [.TRAP] }) hwx rfl (.inl ht)) hwt (.fold ?_)
    have hz := hwf_wf (postOf_vals M) hgo.unfold
    unfold HWF WPA
    useI I, noHost
    exact .trap ht hz (by simp [WfL]; exact instr.wf.TRAP) ⟨[], [], by simp, rfl⟩
  case ret t a vs hh1 hbt hwt hwx hv =>
    obtain ⟨k, is, hb, ⟨-, w, hp, hgo⟩ | ⟨_, _, _, _, _, _, _, h2, -⟩⟩ := busy_of hph hh1
    rotate_left
    · rw [hwt] at h2; cases h2
    cases k with
    | none => have := hb.boot; rw [hbt] at this; simp at this
    | some k =>
      obtain ⟨-, vs', h1, h2, h3⟩ := hwf_vals hgo.unfold hv
      rw [h1, valsOf_map] at hv; cases hv
      refine ⟨by simp, add hmdl hns hwf ?_ ?_⟩ <;> rw [hp]
      · exact ⟨is, hb.insts, hb.host, hb.phase, hb.pop, h3⟩
      · exact ⟨rfl, h2⟩
  case trap t a hh1 hbt hwt hwx hi =>
    obtain ⟨k, is, hb, ⟨-, w, hp, hgo⟩ | ⟨_, _, _, _, _, _, _, h2, -⟩⟩ := busy_of hph hh1
    rotate_left
    · rw [hwt] at h2; cases h2
    cases k with
    | none => have := hb.boot; rw [hbt] at this; simp at this
    | some k =>
      rw [hi] at hgo
      have ht := hwf_trap (postOf_vals M) hgo.unfold
      refine ⟨by simp, add hmdl hns hwf ?_ ?_⟩ <;> rw [hp]
      · exact ⟨is, hb.insts, by rw [hb.phase]; simp, hb.pop⟩
      · exact ⟨rfl, ht⟩
  case exn t a ea xx hh1 hbt hwt hwx hins hex =>
    exfalso
    obtain ⟨k, is, hb, ⟨-, w, hp, hgo⟩ | ⟨_, _, _, _, _, _, _, h2, -⟩⟩ := busy_of hph hh1
    · rw [hins] at hgo; exact hwf_not_exn (postOf_vals M) hgo.unfold
    · rw [hwt] at h2; cases h2
  case bootFailed t i f is1 hh1 his =>
    exfalso
    obtain ⟨k, is, hb, ⟨-, w, hp, hgo⟩ | ⟨_, _, _, _, _, _, _, h2, -⟩⟩ := busy_of hph hh1
    rotate_left
    · cases h2
    cases k with
    | some k => have := hb.boot; simp at this
    | none =>
      rcases his with rfl | ⟨a, rfl⟩
      · exact hwf_trap (postOf_vals M) hgo.unfold
      · exact hwf_not_exn (postOf_vals M) hgo.unfold
  case booted t i f hh1 =>
    obtain ⟨k, is, hb, ⟨-, w, hp, hgo⟩ | ⟨_, _, _, _, _, _, _, h2, -⟩⟩ := busy_of hph hh1
    rotate_left
    · cases h2
    cases k with
    | some k => have := hb.boot; simp at this
    | none =>
      have hi := hb.boot; simp at hi; subst hi
      obtain ⟨-, -, h3⟩ := hwf_vals (vs := []) hgo.unfold rfl
      refine ⟨by simp, add hmdl hns hwf ?_ ?_⟩ <;> rw [hp]
      · exact ⟨{ is with phase := .ready }, by simp [Cfg.pop, Cfg.setPhase, hb.insts], hb.host, rfl, hb.pop, h3⟩
      · trivial
  case linkFailed i is hi hpf =>
    exfalso
    have key : ∀ is0 : InstSt, c.insts = [is0] → is0.phase = .linkFailed := by
      intro is0 h1; rw [h1] at hi
      cases i with
      | zero => simp at hi; subst hi; exact hpf
      | succ j => simp at hi
    cases hp : S.phase h <;> rw [hp] at hph
    · rw [hph.1] at hi; simp at hi
    · obtain ⟨t, is0, a, hb, -⟩ := hph; have := key _ hb.insts; rw [hb.phase] at this; cases this
    · obtain ⟨is0, h1, -, h2, -⟩ := hph; have := key _ h1; rw [h2] at this; cases this
    · obtain ⟨is0, a, hb, -⟩ := hph; have := key _ hb.insts; rw [hb.phase] at this; cases this
    · obtain ⟨is0, a, _, _, _, _, hb, -⟩ := hph; have := key _ hb.insts; rw [hb.phase] at this; split at this <;> cases this
    · obtain ⟨is0, h1, h2, -⟩ := hph; exact h2 (key _ h1)
  case linkFail h0 xs hsus hfree hnone =>
    exfalso
    have hr := req rfl rfl
    cases hp : S.phase h <;> rw [hp] at hph hr <;> first | exact hr.elim | skip
    obtain ⟨h1, h2, h3, h4⟩ := hph
    have hr : xs = S.provided := hr
    subst hr
    rw [h2, h3, hmdl] at hnone
    exact M.link (hnone _ _ _ M.alloc)
  case instantiate h0 xs s1 hn as s2 f code hsus hfree halloc hins =>
    have hr := req rfl rfl
    cases hp : S.phase h <;> rw [hp] at hph hr <;> first | exact hr.elim | skip
    obtain ⟨h1, h2, h3, h4⟩ := hph
    have hr : xs = S.provided := hr
    subst hr
    rw [h2, h3, hmdl, M.alloc] at halloc
    simp only [Option.some.injEq, Prod.mk.injEq] at halloc
    obtain ⟨rfl, rfl, rfl⟩ := halloc
    rw [hmdl] at hins
    obtain ⟨hw2, hns2, hdp, hgo⟩ := M.boot _ _ _ hins
    refine ⟨by rw [initActs_of hns2]; simp, add hmdl hns2 hw2 ?_ ?_⟩ <;> rw [hp]
    · refine ⟨h0, ⟨h0, .booting, f.MODULE⟩, ⟨some c.insts.length, f, code, none, none⟩, ⟨by simp [h1], rfl, by simp [upd, h4], ?_, rfl, by simp [h1], rfl, .inr hdp⟩, rfl, hgo⟩
      intro u hu; simp [upd, hu, h4]
    · trivial
  case call h0 t i mi name args ex fa s' f code hready hsus hfree hemem hname haddr hinv =>
    have hr := req rfl rfl
    cases hp : S.phase h <;> rw [hp] at hph hr <;> first | exact hr.elim | skip
    obtain ⟨is, h1, h2, h3, h4, h5⟩ := hph
    obtain ⟨is0, hi, hph0, rfl⟩ := hready
    rw [h1] at hi
    have hi0 : i = 0 := by
      cases i with
      | zero => rfl
      | succ j => simp at hi
    subst hi0
    simp at hi; subst hi
    obtain ⟨hw2, hns2, hdp, hgo⟩ := M.call _ _ _ _ _ _ _ _ _ _ h5 hwf hns hr.1 hr.2 hemem hname haddr hinv
    refine ⟨by simp, add hmdl hns2 hw2 ?_ ?_⟩ <;> rw [hp]
    · refine ⟨is, ⟨none, f, code, none, none⟩, ⟨h1, h2, by simp [upd, h4], ?_, rfl, rfl, h3, .inr hdp⟩, rfl, hgo⟩
      intro u hu; simp [upd, hu, h4]
    · trivial
  case callRef =>
    have hr := req rfl rfl
    cases hp : S.phase h <;> rw [hp] at hr <;> exact hr.elim
  case importExn =>
    have hr := req rfl rfl
    cases hp : S.phase h <;> rw [hp] at hr <;> exact hr.elim
  case access h0 x s' hsus hidl hacc =>
    have hr := req rfl rfl
    cases hp : S.phase h <;> rw [hp] at hph hr <;> first | exact hr.elim | skip
    · obtain ⟨is, h1, h2, h3, h4, h5⟩ := hph
      obtain ⟨g1, g2, g3, g4⟩ := M.access _ _ _ _ _ h5 hwf hns hr hacc
      refine ⟨by simp, add hmdl g2 g1 ?_ ?_⟩ <;> rw [hp]
      · exact ⟨is, h1, h2, h3, h4, g4⟩
      · exact g3
    · obtain ⟨is, a, fa, fi, args, K, hb, h1, h2, h3, h4⟩ := hph
      obtain ⟨g1, g2, g3, g4⟩ := h4.acc hwf hns hr hacc
      refine ⟨by simp, add hmdl g2 g1 ?_ ?_⟩ <;> rw [hp]
      · exact ⟨is, a, fa, fi, args, K, ⟨hb.insts, hb.host, hb.me, hb.others, hb.wx, hb.boot, hb.phase, hb.dep⟩, h1, h2, by rw [hostAccess_funcs hacc]; exact h3, g4⟩
      · exact g3
  case importCall t a fa args name hh1 hwt hwx hcall hname =>
    obtain ⟨k, is, hb, ⟨-, w, hp, hgo⟩ | ⟨_, _, _, _, _, _, _, h2, -⟩⟩ := busy_of hph hh1
    rotate_left
    · rw [hwt] at h2; cases h2
    obtain ⟨s, F, fa', fi, nm, _, _, args', K, e, A, a2, a3, a4, f, a5, rfl, rfl, a6, a7⟩ := hwf_calling (postOf_vals M) hgo.unfold hcall
    injection e with e1 e2; subst e1; subst e2
    obtain ⟨rfl, rfl⟩ := A.calling I a2 a3 hcall
    have : nm = name := by rw [hb.host] at hname; exact Option.some.inj (a4.symm.trans hname)
    subst this
    have hb' := hb.setTop c.st (a' := { a with wait := some (fa, args) }) hwx rfl hb.dep
    refine ⟨by simp, add hmdl hns hwf ?_ ?_⟩ <;> rw [hp]
    · have : PhOk M ((c.setTop t c.st { a with wait := some (fa, args) }).learn args) (.wait t k f (f.start w args)) :=
        ⟨is, _, fa, fi, args, K, ⟨hb'.insts, hb'.host, hb'.me, hb'.others, hb'.wx, hb'.boot, hb'.phase, hb'.dep⟩, rfl, A, a3, a7⟩
      cases k <;> (simp only [ImpSpec.Ph.step, goPh, a5]; exact this)
    · cases k
      · exact ⟨f, a5, a6⟩
      · exact ⟨rfl, f, a5, a6⟩
  case importRet h0 t a fa args vs ts s' f' is' hsus hh1 hwt hrt hty hst =>
    have hr := req rfl rfl
    obtain ⟨k, is, hb, ⟨h2, -⟩ | ⟨f, p, fa', fi, args', K, hp, h2, A, h3, h4⟩⟩ := busy_of hph hh1
    · rw [hwt] at h2; cases h2
    rw [hwt] at h2; cases h2
    rw [hp] at hr
    obtain ⟨-, hr⟩ := hr
    have ets : ts = f.results := by
      obtain ⟨fi', ts1, h5, h6⟩ := hrt
      rw [h3] at h5; cases h5
      have := expand_det A.exp h6
      simp only [comptype.«FUNC%->%».injEq, list.«%».injEq] at this
      exact this.2.symm
    subst ets
    obtain ⟨rfl, rfl, rfl⟩ := A.ret I hwf h3 hst
    have hgo := h4.ret hwf hns hr hty
    have hd : (footOf S k).trap ∨ sdepth (K (vs.map val.to_instr)) ≤ S.depth := by
      rcases hb.dep with h | h
      · exact .inl h
      · exact .inr (Nat.le_trans (A.sdepth vs) h)
    have hb' := hb.setTop c.st (a' := { a with frame := a.frame, instrs := K (vs.map val.to_instr), wait := none }) hb.wx rfl hd
    refine ⟨by simp, add hmdl hns hwf ?_ ?_⟩ <;> rw [hp]
    · have := phOk_go hb' rfl hgo
      cases k <;> exact this
    · trivial

/-! ## 조립 -/

theorem goodI_init : GoodI M (Cfg.init m) [] := by
  refine ⟨rfl, by simp [NoShared, Cfg.init, emptyStore], ?_, ⟨rfl, rfl, rfl, fun _ => rfl⟩, fun k ev h => by simp at h⟩
  exact store.wf.mk (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp)

theorem always_imp (M : ImpMod I m S) {e : Env (sem I)} (hw : ImpHost S e.world) (hD : S.depth < e.engine.minDepth) :
    Always (S := sem I) (ImpOk S) (observe (sem I) m e) := by
  refine always_of_set (Res := Unit) (SI := fun acts cfg n _ => GoodI M (cfg n) (history acts n))
    (P := fun _ _ _ => True) (rs0 := fun _ => ()) ?_ ?_ (fun _ => trivial) ?_ ?_
  · intro u ws r _ acts cfg n rs hsi _ _ α x c' hst _ hho
    obtain ⟨hloc, hg'⟩ := goodI_step hw hD hsi hst hho
    refine ⟨noRace_noLoc hloc, fun _ _ => ⟨(), ?_, trivial⟩⟩
    show GoodI M (upd cfg (n + 1) c' (n + 1)) (history (upd acts n (some (α, x))) (n + 1))
    rw [history_upd]; simpa [upd] using hg'
  · intro cfg h0
    show GoodI M (cfg 0) (history (fun _ => none) 0)
    rw [h0]; exact goodI_init
  · intro acts cfg n rs hsi; exact hsi.ok
  · intro l t hq hp; exact impOk_prefix hq hp

/-! ## 끝남 -/

theorem quietI_step {eb : EngineBounds} {c c' : Cfg} {h : List Ev} {α : Actor} {x : WAct} (hg : GoodI M c h)
    (hs : WStep I eb c α x c') (hx : x.ev = none) :
    ∃ t a a', c.stacks t = [a] ∧ c'.stacks t = [a'] ∧ ∃ s' f' is',
      IStep I noHost (mkConfig c.st a.frame a.instrs) (mkConfig s' f' is') ∧
      ((c'.st = s' ∧ a'.frame = f' ∧ a'.instrs = is') ∨ a'.instrs = [.TRAP]) := by
  obtain ⟨hmdl, hns, hwf, hph, hq⟩ := hg
  cases hs
  all_goals first
    | (simp at hx; done)
    | skip
  all_goals first
    | (exfalso; revert ‹sharedAddr _ _ _ = some _›; rw [sharedAddr_of hns]; simp)
    | skip
  case woken | timeout =>
    exfalso
    obtain ⟨k, is, hb, -⟩ := busy_of hph ‹(c.stacks _).head? = some _›
    have := hb.wx; simp_all
  case tau t a ρ s' f' is' g vs i k acts hh1 hwt hwx hst hgrow hfoc hacts =>
    rw [withSnap_of hns] at hst hacts
    obtain ⟨_, _, hb, -⟩ := busy_of hph hh1
    have ht := hb.me
    have hns' := istep_noShared hns hst
    exact ⟨t, a, _, ht, by simp [Cfg.setTop, upd, ht]; rfl, s', f', is', hst,
      .inl ⟨by simp [Cfg.setTop, commit_of hns'], rfl, rfl⟩⟩
  case exhaust t a s' f' is' hh1 hwt hwx hdep hst hdd =>
    obtain ⟨_, _, hb, -⟩ := busy_of hph hh1
    have ht := hb.me
    exact ⟨t, a, _, ht, by simp [Cfg.setTop, upd, ht]; rfl, s', f', is', hst, .inr rfl⟩

theorem imp_quiet {eb : EngineBounds} (r : Run (sem I)) (N : Nat)
    (hstep : ∀ i α x, r.act i = some (α, x) → WStep I eb (r.cfg i) α x (r.cfg (i + 1)))
    (hgood : ∀ k, ∃ h, GoodI M (r.cfg k) h) (hall : ∀ i, (r.act i).isSome)
    (hq : ∀ i, N ≤ i → r.ext i = none) : False := by
  have key : ∀ i, N ≤ i → ∃ t a a', (r.cfg i).stacks t = [a] ∧ (r.cfg (i + 1)).stacks t = [a'] ∧ ∃ s' f' is',
      IStep I noHost (mkConfig (r.cfg i).st a.frame a.instrs) (mkConfig s' f' is') ∧
      (((r.cfg (i + 1)).st = s' ∧ a'.frame = f' ∧ a'.instrs = is') ∨ a'.instrs = [.TRAP]) := by
    intro i hi
    obtain ⟨⟨α, x⟩, hx⟩ := Option.isSome_iff_exists.mp (hall i)
    obtain ⟨h, hg⟩ := hgood i
    refine quietI_step hg (hstep i α x hx) ?_
    have := hq i hi; simpa [Run.ext, hx, sem] using this
  have uniq : ∀ i t u a b, (r.cfg i).stacks t = [a] → (r.cfg i).stacks u = [b] → t = u ∧ a = b := by
    intro i t u a b h1 h2
    obtain ⟨h, hg⟩ := hgood i
    obtain ⟨k, is, hb, -⟩ := busy_of hg.ph (t := t) (a := a) (by rw [h1]; rfl)
    by_cases e : u = t
    · subst e; rw [h1] at h2; simp at h2; exact ⟨rfl, h2⟩
    · rw [hb.others u e] at h2; cases h2
  have trapped : ∀ n i t a, N ≤ i → (r.cfg i).stacks t = [a] → Trapped a.instrs → a.instrs.length ≤ n → False := by
    intro n
    induction n with
    | zero =>
      intro i t a _ _ ⟨ws, r, _, h⟩ hl
      rw [h] at hl; simp at hl
    | succ n ih =>
      intro i t a hi ht htr hl
      obtain ⟨t', b, a', hb, ha', s', f', is', hst, hc⟩ := key i hi
      obtain ⟨rfl, rfl⟩ := uniq i _ _ _ _ ht hb
      have hlt : Trapped is' ∧ is'.length < a.instrs.length := by
        useI I, noHost
        obtain ⟨-, h1, h2, -⟩ := step_trap hst htr; exact ⟨h1, h2⟩
      have hpos : 1 ≤ is'.length := by obtain ⟨ws, r, _, h⟩ := hlt.1; rw [h]; simp only [List.length_append, List.length_cons]; omega
      rcases hc with ⟨-, -, e⟩ | e
      · exact ih (i + 1) t a' (by omega) ha' (e ▸ hlt.1) (by rw [e]; omega)
      · exact ih (i + 1) t a' (by omega) ha' (e ▸ ⟨[], [], by simp, rfl⟩) (by rw [e]; simp; omega)
  have run : ∀ (R : Foot) (Φ : state → List instr → Prop),
      (∀ z l, Φ z l → ∀ c', ¬ IStep I noHost (.«%;%» z l) c') → ∀ z l, WPA I R Φ z l →
      ∀ i t a, N ≤ i → (r.cfg i).stacks t = [a] → z = .«%;%» (r.cfg i).st a.frame → l = a.instrs → False := by
    intro R Φ hΦ z l h
    induction h with
    | done h =>
      intro i t a hi ht hz hl
      obtain ⟨t', b, a', hb, ha', s', f', is', hst, hc⟩ := key i hi
      obtain ⟨rfl, rfl⟩ := uniq i _ _ _ _ ht hb
      subst hz; subst hl
      exact hΦ _ _ h _ hst
    | trap _ _ _ h =>
      intro i t a hi ht hz hl
      exact trapped _ i t a hi ht (hl ▸ h) (Nat.le_refl _)
    | step _ _ _ _ _ _ _ ih =>
      intro i t a hi ht hz hl
      obtain ⟨t', b, a', hb, ha', s', f', is', hst, hc⟩ := key i hi
      obtain ⟨rfl, rfl⟩ := uniq i _ _ _ _ ht hb
      subst hz; subst hl
      rcases hc with ⟨e1, e2, e3⟩ | e
      · exact ih _ _ hst (i + 1) t a' (by omega) ha' (by rw [e1, e2]) e3.symm
      · exact trapped 1 (i + 1) t a' (by omega) ha' (e ▸ ⟨[], [], by simp, rfl⟩) (by rw [e]; simp)
  obtain ⟨t, a, a', ht, -, s', f', is', hst, -⟩ := key N (Nat.le_refl N)
  obtain ⟨h, hg⟩ := hgood N
  obtain ⟨k, is, hb, ⟨-, w, hp, hgo⟩ | ⟨f, p', fa, fi, args, K, -, -, A, h3, -⟩⟩ := busy_of hg.ph (t := t) (a := a) (by rw [ht]; rfl)
  · refine run _ _ ?_ _ _ hgo.unfold N t a (Nat.le_refl N) ht rfl rfl
    rintro z l (h | h) c' hs
    · cases c' with | «%;%» z' l' => exact no_step_end (.inl (postOf_vals M _ _ h).2) hs
    · exact h.stop I hs
  · exact A.nostep I hg.wf h3 hst

theorem noDiverge_imp (M : ImpMod I m S) {e : Env (sem I)} (hw : ImpHost S e.world) (hD : S.depth < e.engine.minDepth) :
    NoDiverge (S := sem I) (observe (sem I) m e) := by
  refine noDiverge_of_set (Res := Unit) (SI := fun acts cfg n _ => GoodI M (cfg n) (history acts n))
    (P := fun _ _ _ => True) (rs0 := fun _ => ()) ?_ ?_ (fun _ => trivial) ?_
  · intro u ws r _ acts cfg n rs hsi _ _ α x c' hst _ hho
    obtain ⟨hloc, hg'⟩ := goodI_step hw hD hsi hst hho
    refine ⟨noRace_noLoc hloc, fun _ _ => ⟨(), ?_, trivial⟩⟩
    show GoodI M (upd cfg (n + 1) c' (n + 1)) (history (upd acts n (some (α, x))) (n + 1))
    rw [history_upd]; simpa [upd] using hg'
  · intro cfg h0
    show GoodI M (cfg 0) (history (fun _ => none) 0)
    rw [h0]; exact goodI_init
  · intro r hst hho hsi hall ⟨N, hN⟩
    refine imp_quiet (M := M) r N hst (fun k => ?_) hall hN
    obtain ⟨acts, rs, h⟩ := hsi k
    exact ⟨_, h⟩

end

end Jeongbon.Assemble
