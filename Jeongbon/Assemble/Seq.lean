import Jeongbon.Logic.Resolve
import Jeongbon.Trusted.Wasm.Seq
import Jeongbon.Logic.Assemble
import Jeongbon.Logic.NoShared
import Jeongbon.Logic.ShareKeep
import Jeongbon.Logic.Escape
import Jeongbon.Logic.Decomp

/-!
# 일반 조립: 차례로 부르는 바깥 (무신뢰, design.md 단계 6)

`add` 예제의 조립(`examples/add/AddEx/Proof.lean`)을 모듈·함수 수·메모리와 상관없이 만든다.

- 명세의 틀은 `Trusted/Wasm/Seq.lean`의 `SeqSpec`이다: 바깥은 한 번에 하나씩 부르고, 명세는 추상 상태를 따라간다.
  공유 메모리가 없는 모듈의 export는 저장소를 바꾸므로 동시에 부르면 서로 간섭한다: 차례로 부르는 것이 표준
  모델이다(동시성은 8.6의 분리 논리가 맡는다). trap은 인스턴스를 망가뜨린 것으로 본다(러스트의 `panic = "abort"`).
- 모듈이 낼 것(`SeqMod`): 인스턴스화 결과에 대한 부팅 WP(끝나면 모듈 불변식 `Inv`), export마다 호출 WP(끝나면
  관계 `ok`와 다음 상태의 `Inv`, 또는 trap). 함수 증명(단계 5)과 계약에서 기계적으로 나온다.
- 결론 `always_seq`: 가능한 모든 기록이 `SeqOk`를 만족한다.
-/

namespace Jeongbon.Assemble

open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Logic.Conc Jeongbon.Wasm.ScDrf

/-! ## 기록 -/

theorem pending_snoc (h : List Ev) (e : Ev) : pending (h ++ [e]) = pendStep (pending h) e := by
  simp [pending, List.foldl_append]

theorem run_snoc (S : SeqSpec) (e : Ev) : ∀ (h : List Ev) (p : Nat → Option (String × List val)) (a : S.A),
    S.run p a (h ++ [e]) = S.step (h.foldl pendStep p) (S.run p a h) e
  | [], p, a => rfl
  | x :: h, p, a => by simp only [List.cons_append, SeqSpec.run, List.foldl_cons]; exact run_snoc S e h _ _

theorem after_snoc (S : SeqSpec) (h : List Ev) (e : Ev) :
    S.after (h ++ [e]) = S.step (pending h) (S.after h) e := run_snoc S e h _ _

/-- 반환도 접근도 아닌 사건은 명세 상태를 바꾸지 않는다 -/
theorem after_same (S : SeqSpec) {h : List Ev} {e : Ev} (hr : ∀ t vs, e ≠ .ret t vs) (ha : ∀ t x, e ≠ .access t x) :
    S.after (h ++ [e]) = S.after h := by
  rw [after_snoc]
  cases e <;> first | rfl | exact absurd rfl (hr _ _) | exact absurd rfl (ha _ _)

theorem get_snoc {h : List Ev} {e x : Ev} {k : Nat} (hk : (h ++ [e])[k]? = some x) :
    (k < h.length ∧ h[k]? = some x ∧ (h ++ [e]).take k = h.take k) ∨ (e = x ∧ (h ++ [e]).take k = h) := by
  rcases Nat.lt_or_ge k h.length with c | c
  · rw [List.getElem?_append_left c] at hk
    exact Or.inl ⟨c, hk, List.take_append_of_le_length (by omega)⟩
  · rw [List.getElem?_append_right c] at hk
    have : k - h.length = 0 := by
      cases hk' : k - h.length with
      | zero => rfl
      | succ j => rw [hk'] at hk; simp at hk
    rw [this] at hk; simp at hk
    have hk2 : k = h.length := by omega
    subst hk2
    exact Or.inr ⟨hk, by simp⟩

theorem seqOk_snoc' {S : SeqSpec} {h : List Ev} {e : Ev} (hq : SeqOk S h)
    (he : ∀ t vs, e = .ret t vs → ∃ nm args, pending h t = some (nm, args) ∧ S.ok (S.after h) nm args vs)
    (ha : ∀ t x, e = .access t x → S.okAcc (S.after h) x)
    (htr : ∀ t x, e = .trap t x → ∃ nm args, pending h t = some (nm, args) ∧ S.mayTrap (S.after h) nm args)
    (hex : ∀ t a x, e ≠ .exn t a x) (hif : ∀ x, e ≠ .instantiateFailed x) : SeqOk S (h ++ [e]) := by
  refine ⟨fun k t vs hk => ?_, fun k t x hk => ?_, fun k t x hk => ?_, fun t a x hm => ?_, fun x hm => ?_⟩
  · rcases get_snoc hk with ⟨-, h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h2]
    · exact hq.1 k t vs h1
    · exact he t vs h1
  · rcases get_snoc hk with ⟨-, h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h2]
    · exact hq.2.1 k t x h1
    · exact ha t x h1
  · rcases get_snoc hk with ⟨-, h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h2]
    · exact hq.2.2.1 k t x h1
    · exact htr t x h1
  · simp only [List.mem_append, List.mem_singleton] at hm
    rcases hm with hm | hm
    · exact hq.2.2.2.1 t a x hm
    · exact hex t a x hm.symm
  · simp only [List.mem_append, List.mem_singleton] at hm
    rcases hm with hm | hm
    · exact hq.2.2.2.2 x hm
    · exact hif x hm.symm

theorem seqOk_snoc {S : SeqSpec} {h : List Ev} {e : Ev} (hq : SeqOk S h)
    (he : ∀ t vs, e ≠ .ret t vs) (ha : ∀ t x, e ≠ .access t x) (htr : ∀ t x, e ≠ .trap t x)
    (hex : ∀ t a x, e ≠ .exn t a x) (hif : ∀ x, e ≠ .instantiateFailed x) : SeqOk S (h ++ [e]) :=
  seqOk_snoc' hq (fun t vs h => absurd h (he t vs)) (fun t x h => absurd h (ha t x))
    (fun t x h => absurd h (htr t x)) hex hif

theorem seqOk_prefix {S : SeqSpec} {l t : List Ev} (hq : SeqOk S l) (hp : t <+: l) : SeqOk S t := by
  obtain ⟨u, rfl⟩ := hp
  refine ⟨fun k tt vs hk => ?_, fun k tt x hk => ?_, fun k tt x hk => ?_,
    fun t a x hm => hq.2.2.2.1 t a x (by simp [hm]), fun x hm => hq.2.2.2.2 x (by simp [hm])⟩
  · have hlt : k < t.length := (List.getElem?_eq_some_iff.mp hk).1
    have := hq.1 k tt vs (by rw [List.getElem?_append_left hlt]; exact hk)
    rwa [List.take_append_of_le_length (by omega)] at this
  · have hlt : k < t.length := (List.getElem?_eq_some_iff.mp hk).1
    have := hq.2.1 k tt x (by rw [List.getElem?_append_left hlt]; exact hk)
    rwa [List.take_append_of_le_length (by omega)] at this
  · have hlt : k < t.length := (List.getElem?_eq_some_iff.mp hk).1
    have := hq.2.2.1 k tt x (by rw [List.getElem?_append_left hlt]; exact hk)
    rwa [List.take_append_of_le_length (by omega)] at this

/-! ## 모듈이 낼 것 -/

section
variable (I : Impl)

/-- 구현 매개변수 `I`, 호스트 없음의 WP -/
abbrev WPA (R : Foot) (Φ : state → List instr → Prop) (z : state) (l : List instr) : Prop :=
  @WPK I.nd I.fmadd I.fmin I.fmax I.idot I.idotAdd I.iq15mulr I.truncU I.truncS I.swizzle I.laneselect
    I.rtrunc noHost R Φ z l

/-- 호출 하나에 허락된 것: 명세가 허락한 trap, 명세가 가정한 깊이 -/
abbrev callFoot (S : SeqSpec) (a : S.A) (nm : String) (args : List val) : Foot :=
  Ft (S.mayTrap a nm args) S.depth

/-- 부팅에 허락된 것: trap 없음 -/
abbrev bootFoot (S : SeqSpec) : Foot := Ft False S.depth

/-- 호출이 끝난 모양: 값들(`Q`를 만족). trap은 발자국이 따로 허락한다. -/
def CallPost (Q : List val → store → Prop) : state → List instr → Prop :=
  fun z l => state.wf z ∧ ∃ vs, l = vs.map val.to_instr ∧ Q vs («$sof» z)

/-- 부팅이 끝난 모양: 빈 목록과 불변식 -/
def BootPost (Inv : store → Prop) : state → List instr → Prop :=
  fun z l => state.wf z ∧ l = [] ∧ Inv («$sof» z)

structure SeqMod (m : module) (S : SeqSpec) where
  /-- 준비된 인스턴스의 저장소가 명세 상태를 나타낸다 (대기 호출이 없을 때) -/
  Inv : moduleinst → S.A → store → Prop
  /-- 인스턴스화가 정의된다 -/
  link : IInstantiate I emptyStore m [] ≠ none
  /-- 인스턴스화: 결과 저장소는 적격하고 공유 메모리가 없으며, 부팅 명령이 첫 상태에 닿는다 -/
  boot : ∀ s2 f is, IInstantiate I emptyStore m [] = some (mkConfig s2 f is) →
    store.wf s2 ∧ NoShared s2 ∧ sdepth is ≤ S.depth ∧
      WPA I (bootFoot S) (BootPost (Inv f.MODULE S.init)) (.«%;%» s2 f) is
  /-- export 호출: 불변식에서 허락된 인자로 부르면 맞는 결과와 다음 상태에 닿거나 허락된 trap -/
  call : ∀ s mi a nm args e fa s' f is, Inv mi a s → store.wf s → NoShared s → nm ∈ S.names → S.req a nm args →
    e ∈ mi.EXPORTS → e.NAME = ilName nm → e.ADDR = .FUNC fa →
    «$invoke» s fa args = some (mkConfig s' f is) →
    store.wf s' ∧ NoShared s' ∧ sdepth is ≤ S.depth ∧
      WPA I (callFoot S a nm args) (CallPost fun vs s'' => S.ok a nm args vs ∧ Inv mi (S.next a nm args vs) s'')
        (.«%;%» s' f) is
  /-- 호출 사이의 바깥 접근 -/
  access : ∀ s mi a x s', Inv mi a s → store.wf s → NoShared s → S.reqAcc a x → HostAccess s x s' →
    store.wf s' ∧ NoShared s' ∧ S.okAcc a x ∧ Inv mi (S.nextAcc a x) s'

end

/-! ## 불변식 -/

section
variable {I : Impl} {m : module} {S : SeqSpec} (M : SeqMod I m S)

/-- 활성 기록: 부팅(인스턴스 0) 또는 기다리는 호출 하나 -/
def GoodAct (insts : List InstSt) (s : store) (t : Nat) (σ : S.A) (p : Option (String × List val)) (a : Activation) : Prop :=
  a.wait = none ∧ a.waitx = none ∧
  ((a.boot = some 0 ∧ p = none ∧ σ = S.init ∧ ∃ is, insts = [is] ∧ is.phase = .booting ∧ is.owner = t ∧
      sdepth a.instrs ≤ S.depth ∧ WPA I (bootFoot S) (BootPost (M.Inv is.inst S.init)) (.«%;%» s a.frame) a.instrs) ∨
   (a.boot = none ∧ ∃ nm args is, p = some (nm, args) ∧ insts = [is] ∧
      (S.mayTrap σ nm args ∨ sdepth a.instrs ≤ S.depth) ∧
      WPA I (callFoot S σ nm args) (CallPost fun vs s'' => S.ok σ nm args vs ∧ M.Inv is.inst (S.next σ nm args vs) s'')
        (.«%;%» s a.frame) a.instrs))

abbrev StkOk (c : Cfg) (h : List Ev) : Prop :=
  ∀ t, (c.stacks t = [] ∧ pending h t = none) ∨
    ∃ a, c.stacks t = [a] ∧ GoodAct M c.insts c.st t (S.after h) (pending h t) a

/-- 활성 기록이 있는 스레드는 하나뿐 -/
def Solo (c : Cfg) : Prop := ∀ t u, c.stacks t ≠ [] → c.stacks u ≠ [] → t = u

def InstOk (c : Cfg) (h : List Ev) : Prop :=
  (c.insts = [] ∧ c.st = emptyStore ∧ (∀ t, c.stacks t = []) ∧ (∀ xs, Event.instantiate xs ∉ h) ∧
    Event.instantiated ∉ h ∧ S.after h = S.init) ∨
  (∃ is, c.insts = [is] ∧ is.phase ≠ .linkFailed ∧ (∃ xs, Event.instantiate xs ∈ h) ∧ (Event.instantiated ∈ h → is.phase = .ready) ∧
     (is.phase = .ready → (∀ u, c.stacks u = []) → Clean h → M.Inv is.inst (S.after h) c.st))

def Good (c : Cfg) (h : List Ev) : Prop :=
  c.mdl = m ∧ c.hostName = (fun _ => none) ∧ NoShared c.st ∧ store.wf c.st ∧
  InstOk M c h ∧ StkOk M c h ∧ Solo c ∧ SeqOk S h

end

/-! ## 활성 기록의 스텝 -/

/-- 구현 매개변수 `I`와 호스트 응답 `h`를 인스턴스로 둔다. -/
macro "useI " I:term ", " h:term : tactic =>
  `(tactic| (
    letI := ($I).nd
    letI := ($I).fmadd
    letI := ($I).fmin
    letI := ($I).fmax
    letI := ($I).idot
    letI := ($I).idotAdd
    letI := ($I).iq15mulr
    letI := ($I).truncU
    letI := ($I).truncS
    letI := ($I).swizzle
    letI := ($I).laneselect
    letI := ($I).rtrunc
    letI : «$hostcall.Impl» := $h))

section
variable {I : Impl}

theorem instrVal_isVal {i : instr} {v : val} (h : instrVal? i = some v) : isValI i = true := by
  cases i <;> simp [instrVal?, isValI] at h ⊢

theorem valsOf_all {l : List instr} {vs : List val} (h : valsOf l = some vs) : ∀ i ∈ l, isValI i = true := by
  induction l generalizing vs with
  | nil => simp
  | cons i r ih =>
    unfold valsOf at h
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨v, hv, vs', hr, -⟩ := h
    intro j hj
    simp at hj
    rcases hj with rfl | hj
    · exact instrVal_isVal hv
    · exact ih hr j hj

theorem valsOf_map (vs : List val) : valsOf (vs.map val.to_instr) = some vs := by
  induction vs with
  | nil => rfl
  | cons v r ih =>
    simp only [List.map_cons, valsOf, List.mapM_cons] at ih ⊢
    rw [show instrVal? v.to_instr = some v by cases v <;> rfl]
    simp [ih]

theorem no_step_vals {h : «$hostcall.Impl»} {z' : state} {l l' : List instr} {vs : List val} {s : state}
    (hl : valsOf l = some vs) (hs : IStep I h (.«%;%» s l) (.«%;%» z' l')) : False := by
  useI I, h
  obtain ⟨P, i, R, rfl, -, hi⟩ := hasNV_of_step hs
  have := valsOf_all hl i (by simp)
  simp_all

theorem no_step_trap {h : «$hostcall.Impl»} {z' : state} {l' : List instr} {s : state}
    (hs : IStep I h (.«%;%» s [.TRAP]) (.«%;%» z' l')) : False := by
  useI I, h
  obtain ⟨-, ⟨ws, r, -, hl⟩, hlt⟩ := step_trap hs ⟨[], [], by simp, rfl⟩
  subst hl; simp at hlt

theorem no_step_nil {h : «$hostcall.Impl»} {z' : state} {l' : List instr} {s : state}
    (hs : IStep I h (.«%;%» s []) (.«%;%» z' l')) : False := by
  useI I, h
  obtain ⟨P, i, R, hl, -, -⟩ := hasNV_of_step hs
  simp at hl

/-- 끝난 모양(값들, 빈 목록, trap)에서는 스텝이 없다 -/
theorem no_step_end {h : «$hostcall.Impl»} {z' : state} {l l' : List instr} {s : state}
    (he : (∃ vs : List val, l = vs.map val.to_instr) ∨ l = [.TRAP]) (hs : IStep I h (.«%;%» s l) (.«%;%» z' l')) : False := by
  rcases he with ⟨vs, rfl⟩ | rfl
  · exact no_step_vals (valsOf_map vs) hs
  · exact no_step_trap hs

theorem wpa_done {R : Foot} {Φ : state → List instr → Prop} {z : state} {l : List instr} (h : Φ z l) : WPA I R Φ z l := by
  useI I, noHost; exact .done h

theorem wpa_wf {R : Foot} {Φ : state → List instr → Prop} (hΦ : ∀ z l, Φ z l → state.wf z) {z : state} {l : List instr}
    (h : WPA I R Φ z l) : state.wf z := by
  cases h with
  | done h => exact hΦ _ _ h
  | trap _ hz _ _ => exact hz
  | step _ hz _ _ _ _ _ => exact hz

theorem callPost_wf {Q : List val → store → Prop} :
    ∀ z l, CallPost Q z l → state.wf z := fun _ _ h => h.1

theorem bootPost_wf {Inv : store → Prop} : ∀ z l, BootPost Inv z l → state.wf z := fun _ _ h => h.1

/-- 값들로 끝나는 사후조건 아래에서 스텝은 WP를 남기고, 깊이는 허용 범위 안이다 -/
theorem wpa_step {R : Foot} {Φ : state → List instr → Prop}
    (hΦ : ∀ z l, Φ z l → ∃ vs : List val, l = vs.map val.to_instr)
    {s s' : store} {f f' : frame} {l l' : List instr}
    (h : WPA I R Φ (.«%;%» s f) l) (hs : IStep I noHost (mkConfig s f l) (mkConfig s' f' l')) :
    Deep R l l' ∧ WPA I R Φ (.«%;%» s' f') l' := by
  cases h with
  | done h => exact (no_step_end (Or.inl (hΦ _ _ h)) hs).elim
  | trap ht hz hl h =>
    useI I, noHost
    obtain ⟨e, h', -, -⟩ := step_trap hs h
    exact ⟨.inl ht, .trap ht (e ▸ hz) (step_trap_wf hs h) h'⟩
  | step _ _ _ _ _ hk hw => exact ⟨(hk _ _ hs).2, hw _ _ hs⟩

theorem callPost_end {Q : List val → store → Prop} :
    ∀ z l, CallPost Q z l → ∃ vs : List val, l = vs.map val.to_instr := fun _ _ ⟨_, vs, h, _⟩ => ⟨vs, h⟩

theorem bootPost_end {Inv : store → Prop} :
    ∀ z l, BootPost Inv z l → ∃ vs : List val, l = vs.map val.to_instr := fun _ _ ⟨_, h, _⟩ => ⟨[], h⟩

theorem wpa_vals {R : Foot} {Q : List val → store → Prop} {z : state}
    {l : List instr} {vs : List val} (h : WPA I R (CallPost Q) z l) (hv : valsOf l = some vs) :
    Q vs («$sof» z) := by
  cases h with
  | done h =>
    obtain ⟨-, vs', rfl, hr⟩ := h
    rw [valsOf_map] at hv; cases hv; exact hr
  | trap _ _ _ h =>
    obtain ⟨ws, r, -, rfl⟩ := h
    have := valsOf_all hv .TRAP (by simp); simp [isValI] at this
  | step ha _ _ _ _ _ _ =>
    obtain ⟨ws, j, r, rfl, -, hj, -⟩ := ha
    have := valsOf_all hv j (by simp)
    simp_all

theorem wpa_boot_done {R : Foot} {Inv : store → Prop} {z : state} (h : WPA I R (BootPost Inv) z []) : Inv («$sof» z) := by
  cases h with
  | done h => exact h.2.2
  | trap _ _ _ h => obtain ⟨ws, r, -, h⟩ := h; simp at h
  | step ha _ _ _ _ _ _ =>
    obtain ⟨ws, j, r, h, -⟩ := ha
    simp at h

/-- trap으로 끝난 활성 기록은 trap이 허락된 것이다 -/
theorem wpa_trap {R : Foot} {Φ : state → List instr → Prop}
    (hΦ : ∀ z l, Φ z l → ∃ vs : List val, l = vs.map val.to_instr)
    {z : state} (h : WPA I R Φ z [.TRAP]) : R.trap := by
  cases h with
  | done h =>
    obtain ⟨vs, hv⟩ := hΦ _ _ h
    have := valsOf_all (hv ▸ valsOf_map vs) .TRAP (by simp)
    simp [isValI] at this
  | trap ht _ _ _ => exact ht
  | step ha _ _ _ _ _ _ =>
    useI I, noHost
    exact (not_active_esc (vs := []) (r := []) (j := .TRAP) (by simp [AllVal]) (Or.inl rfl) (by simpa using ha)).elim

theorem wpa_not_exn {R : Foot} {Φ : state → List instr → Prop}
    (hΦ : ∀ z l, Φ z l → ∃ vs : List val, l = vs.map val.to_instr)
    {z : state} {l : List instr} {a : Nat} (h : WPA I R Φ z l)
    (hl : l = [.«REF.EXN_ADDR» a, .THROW_REF]) : False := by
  subst hl
  cases h with
  | done h =>
    obtain ⟨vs, hv⟩ := hΦ _ _ h
    have := valsOf_all (hv ▸ valsOf_map vs) .THROW_REF (by simp)
    simp [isValI] at this
  | trap _ _ _ h =>
    obtain ⟨ws, r, -, h⟩ := h
    have hm := congrArg (instr.TRAP ∈ ·) h; simp at hm
  | step ha _ _ _ _ _ _ =>
    useI I, noHost
    exact not_active_esc (vs := [.«REF.EXN_ADDR» a]) (r := []) (j := .THROW_REF) (by simp [AllVal, isValI])
      (Or.inr rfl) (by simpa using ha)

/-- 의미론의 깊이는 위 어림 이하다 -/
theorem depth_le_sdepth : ∀ l : List instr, depth l ≤ sdepth l := by
  intro l
  fun_induction sdepth l <;> simp_all [depth] <;> omega

/-- 깊이가 허용 범위 안이면 스택은 고갈되지 않는다 -/
theorem no_exhaust {D md : Nat} {l l' : List instr} (hD : D < md) (h : sdepth l ≤ D) (h' : sdepth l' ≤ max (sdepth l) D)
    (h1 : md ≤ depth l + 1) (h2 : depth l < depth l') : False := by
  have := depth_le_sdepth l'; omega

theorem hostNS_noHost : @HostNS noHost := by
  intro hf s args s' r hm; exact (List.not_mem_nil hm).elim

/-- 스텝 뒤 저장소에도 공유 메모리가 없다 -/
theorem istep_noShared {s s' : store} {f f' : frame} {l l' : List instr} (hn : NoShared s)
    (hs : IStep I noHost (mkConfig s f l) (mkConfig s' f' l')) : NoShared s' := by
  have := @step_nsKeep I.nd I.fmadd I.fmin I.fmax I.idot I.idotAdd I.iq15mulr I.truncU I.truncS
    I.swizzle I.laneselect I.rtrunc noHost hostNS_noHost _ _ hs
  exact this hn

end

/-! ## 스텝 보존 -/

section
variable {I : Impl} {m : module} {S : SeqSpec} {M : SeqMod I m S}

theorem history_upd (acts : Nat → Option (Actor × WAct)) (n : Nat) (y : Actor × WAct) :
    history (upd acts n (some y)) (n + 1) = history acts n ++ y.2.ev.toList := by
  unfold history
  rw [List.range_succ, List.filterMap_append]
  congr 1
  · exact filterMap_congr' fun j hj => by
      have := List.mem_range.mp hj; simp [upd, show j ≠ n by omega]
  · cases h : y.2.ev <;> simp [upd, h]

theorem clean_init {h : List Ev} {e : Ev} (hc : Clean (h ++ [e])) : Clean h :=
  ⟨fun t k hm => hc.1 t k (by simp [hm]), fun t a x hm => hc.2 t a x (by simp [hm])⟩

theorem top_of {c : Cfg} {h : List Ev} {t : Nat} {a : Activation} (hstk : StkOk M c h)
    (ht : (c.stacks t).head? = some a) : c.stacks t = [a] ∧ GoodAct M c.insts c.st t (S.after h) (pending h t) a := by
  rcases hstk t with ⟨he, -⟩ | ⟨a', he, hg⟩ <;> rw [he] at ht <;> simp at ht
  subst ht; exact ⟨he, hg⟩

theorem other_empty {c : Cfg} {t u : Nat} {a : Activation} (hsolo : Solo c) (ht : c.stacks t = [a])
    (hu : u ≠ t) : c.stacks u = [] := by
  cases hc : c.stacks u with
  | nil => rfl
  | cons b l => exact absurd (hsolo u t (by simp [hc]) (by simp [ht])) hu

theorem pend_none {c : Cfg} {h : List Ev} {t : Nat} {a : Activation} (hstk : StkOk M c h) (hsolo : Solo c)
    (ht : c.stacks t = [a]) (hp : pending h t = none) : ∀ u, pending h u = none := by
  intro u
  by_cases hu : u = t
  · subst hu; exact hp
  · rcases hstk u with ⟨_, hp'⟩ | ⟨b, hb, -⟩
    · exact hp'
    · rw [other_empty hsolo ht hu] at hb; cases hb

theorem empty_of_pop {c : Cfg} {t : Nat} {a : Activation} (hsolo : Solo c) (ht : c.stacks t = [a]) :
    ∀ u, (c.pop t).stacks u = [] := by
  intro u
  by_cases hu : u = t
  · subst hu; simp [Cfg.pop, upd, ht]
  · simp [Cfg.pop, upd, hu, other_empty hsolo ht hu]

theorem ne_of_pop {c : Cfg} {t u : Nat} (h : (c.pop t).stacks u ≠ []) : c.stacks u ≠ [] := by
  intro e; apply h
  by_cases hu : u = t
  · subst hu; simp [Cfg.pop, upd, e]
  · simp [Cfg.pop, upd, hu, e]

theorem solo_pop {c : Cfg} {t : Nat} (hsolo : Solo c) : Solo (c.pop t) :=
  fun u v hu hv => hsolo u v (ne_of_pop hu) (ne_of_pop hv)

theorem solo_setTop {c : Cfg} {t : Nat} {s : store} {a b : Activation} (hsolo : Solo c)
    (ht : c.stacks t = [b]) : Solo (c.setTop t s a) := by
  have k : ∀ u, (c.setTop t s a).stacks u ≠ [] → c.stacks u ≠ [] := by
    intro u hu
    by_cases e : u = t
    · subst e; simp [ht]
    · simpa [Cfg.setTop, upd, e] using hu
  exact fun u v hu hv => hsolo u v (k u hu) (k v hv)

theorem stk_setTop {c : Cfg} {h : List Ev} {t : Nat} {s : store} {a a' : Activation} (hstk : StkOk M c h)
    (hsolo : Solo c) (ht : c.stacks t = [a]) (hga : GoodAct M c.insts s t (S.after h) (pending h t) a') :
    StkOk M (c.setTop t s a') h := by
  intro u
  by_cases hu : u = t
  · subst hu; right; exact ⟨a', by simp [Cfg.setTop, upd, ht], hga⟩
  · left
    have he := other_empty hsolo ht hu
    refine ⟨by simp [Cfg.setTop, upd, hu, he], ?_⟩
    rcases hstk u with ⟨_, hp⟩ | ⟨b, hb, -⟩
    · exact hp
    · rw [he] at hb; cases hb

theorem stk_pop {c : Cfg} {h : List Ev} {ev : Ev} {t : Nat} {a : Activation} (hstk : StkOk M c h)
    (hsolo : Solo c) (ht : c.stacks t = [a])
    (hp : pending (h ++ [ev]) t = none) (ho : ∀ u, u ≠ t → pending (h ++ [ev]) u = pending h u) :
    StkOk M (c.pop t) (h ++ [ev]) := by
  intro u
  left
  refine ⟨empty_of_pop hsolo ht u, ?_⟩
  by_cases hu : u = t
  · subst hu; exact hp
  · rw [ho u hu]
    rcases hstk u with ⟨_, hp'⟩ | ⟨b, hb, -⟩
    · exact hp'
    · rw [other_empty hsolo ht hu] at hb; cases hb

theorem inst_of {c : Cfg} {h : List Ev} {t : Nat} {a : Activation} (hinst : InstOk M c h)
    (ht : c.stacks t = [a]) :
    ∃ is, c.insts = [is] ∧ (∃ xs, Event.instantiate xs ∈ h) ∧ (Event.instantiated ∈ h → is.phase = .ready) ∧
      (is.phase = .ready → (∀ u, c.stacks u = []) → Clean h → M.Inv is.inst (S.after h) c.st) ∧ is.phase ≠ .linkFailed := by
  rcases hinst with ⟨-, -, he, -⟩ | ⟨is, h1, h0, h2, h3, h4⟩
  · rw [he t] at ht; cases ht
  · exact ⟨is, h1, h2, h3, h4, h0⟩

theorem instOk_busy {c : Cfg} {h : List Ev} {t : Nat} {s : store} {a a' : Activation}
    (hinst : InstOk M c h) (ht : c.stacks t = [a]) : InstOk M (c.setTop t s a') h := by
  obtain ⟨is, h1, h2, h3, -, h0⟩ := inst_of hinst ht
  refine Or.inr ⟨is, h1, h0, h2, h3, fun _ he _ => ?_⟩
  have := he t; simp [Cfg.setTop, upd, ht] at this

theorem mem_snoc {h : List Ev} {e x : Ev} (hne : e ≠ x) (hm : x ∈ h ++ [e]) : x ∈ h := by
  simp only [List.mem_append, List.mem_singleton] at hm
  rcases hm with hm | hm
  · exact hm
  · exact absurd hm.symm hne

/-- 펜딩을 바꾸지 않고 인스턴스화도 반환도 접근도 아닌 사건 -/
theorem good_ext {c : Cfg} {h : List Ev} {ev : Ev} (hg : Good M c h)
    (hp : ∀ p, pendStep p ev = p) (hni : ∀ xs, ev ≠ .instantiate xs) (hnd : ev ≠ .instantiated)
    (hnr : ∀ t vs, ev ≠ .ret t vs) (hna : ∀ t x, ev ≠ .access t x) (hnt : ∀ t x, ev ≠ .trap t x)
    (hnx : ∀ t a x, ev ≠ .exn t a x) (hnf : ∀ x, ev ≠ .instantiateFailed x) :
    Good M c (h ++ [ev]) := by
  obtain ⟨hmdl, hhn, hns, hwf, hinst, hstk, hsolo, hq⟩ := hg
  have hpe : pending (h ++ [ev]) = pending h := by rw [pending_snoc, hp]
  have hae := after_same S (h := h) hnr hna
  refine ⟨hmdl, hhn, hns, hwf, ?_, ?_, hsolo, seqOk_snoc hq hnr hna hnt hnx hnf⟩
  · rcases hinst with ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨is, h1, h0, ⟨xs, h2⟩, h3, h4⟩
    · exact Or.inl ⟨h1, h2, h3, fun xs hm => h4 xs (mem_snoc (hni xs) hm), fun hm => h5 (mem_snoc hnd hm),
        hae.trans h6⟩
    · exact Or.inr ⟨is, h1, h0, ⟨xs, by simp [h2]⟩, fun hm => h3 (mem_snoc hnd hm),
        fun hph he hc => by rw [hae]; exact h4 hph he (clean_init hc)⟩
  · intro u; rw [hpe, hae]; exact hstk u

theorem store_wf_of {s : store} {f : frame} (h : state.wf (.«%;%» s f)) : store.wf s := by
  cases h; assumption

theorem sharedAccess_false {s s' : store} {x : Access} {acts : List Relaxed.Act} (hn : NoShared s)
    (h : SharedAccess s x acts s') : False := by
  have key : ∀ {a : Nat} {mi : meminst}, s.MEMS[a]? = some mi → isShared mi = true → False := by
    intro a mi h1 h2; rw [hn mi (List.mem_of_getElem? h1)] at h2; cases h2
  have key' : ∀ {a : Nat}, (s.MEMS[a]?).any isShared = true → False := by
    intro a h1
    cases hm : s.MEMS[a]? with
    | none => simp [hm] at h1
    | some mi => rw [hm] at h1; exact key hm h1
  cases x <;> simp only [SharedAccess] at h
  all_goals first
    | exact key' h.2.1
    | (obtain ⟨mi, l, h1, h2, -⟩ := h; exact key h1 h2)

/-- 바깥이 내는 사건 -/
def HostEv : Ev → Prop
  | .ret _ _ | .trap _ _ | .exn _ _ _ | .importCall _ _ _ | .instantiated | .instantiateFailed _ => False
  | _ => True

/-- 바깥이 불변식이 서는 곳에서 `SeqHost`가 허락한 사건만 낸다 (`SeqHost`보다 약한 가정) -/
def GoodHost (M : SeqMod I m S) (Q : List Ev → Prop) (w : World Ev) : Prop :=
  ∀ c h ev, Good M c h → Q h → w.allows h ev → HostEv ev →
    (ev = .instantiate [] ∧ ∀ ys, Event.instantiate ys ∉ h) ∨
    (∃ t i nm args, ev = .call t i nm args ∧ nm ∈ S.names ∧ (∀ u, pending h u = none) ∧ Clean h ∧
      S.req (S.after h) nm args) ∨
    (∃ t x, ev = .access t x ∧ Event.instantiated ∈ h ∧ (∀ u, pending h u = none) ∧ Clean h ∧
      S.reqAcc (S.after h) x) ∨
    ev = .terminate

theorem goodHost_of {w : World Ev} {Q : List Ev → Prop} (h : SeqHost S w) : GoodHost M Q w := fun _ h' ev _ _ hal _ => h h' ev hal

/-- 바깥 함수가 없으니 바깥 호출도 없다 -/
theorem no_import {eb : EngineBounds} {c c' : Cfg} {h : List Ev} {α : Actor} {x : WAct} (hg : Good M c h)
    (hs : WStep I eb c α x c') (t : Nat) (n : String) (a : List val) : x.ev ≠ some (.importCall t n a) := by
  cases hs <;> first | (simp; done) | skip
  case importCall => have := ‹c.hostName _ = some _›; rw [hg.2.1] at this; simp at this
  all_goals (try simp only [ne_eq, Option.some.injEq]); intro hh; subst hh; simp_all

theorem good_step {e : Env (sem I)} {Q : List Ev → Prop} (hw' : GoodHost M Q e.world) (hD : S.depth < e.engine.minDepth) {c c' : Cfg} {h : List Ev} {α : Actor}
    {x : WAct} (hg : Good M c h) (hQ : Q h) (hs : WStep I e.engine c α x c')
    (hh : ∀ hh, α = .host hh → ∃ ev, x.ev = some ev ∧ e.world.allows h ev) :
    (∀ a ∈ x.mem, Relaxed.loc? a = none) ∧ Good M c' (h ++ x.ev.toList) := by
  have hw : ∀ h' ev, h' = h → e.world.allows h' ev → HostEv ev → _ := fun h' ev e1 => hw' c h' ev (e1 ▸ hg) (e1 ▸ hQ)
  replace hw := fun ev => hw h ev rfl
  obtain ⟨hmdl, hhn, hns, hwf, hinst, hstk, hsolo, hq⟩ := hg
  cases hs
  -- 바깥이 내지 않는 사건
  all_goals first
    | (obtain ⟨ev, hev, hal⟩ := hh _ rfl
       simp only [Option.some.injEq] at hev
       subst hev
       rcases hw _ hal trivial with ⟨h1, -⟩ | ⟨_, _, _, _, h1, -⟩ | ⟨_, _, h1, -⟩ | h1 <;> simp at h1
       done)
    | skip
  -- 공유 메모리가 없다
  all_goals first
    | (exfalso; revert ‹sharedAddr _ _ _ = some _›; rw [sharedAddr_of hns]; simp)
    | skip
  case woken | timeout =>
    exfalso
    obtain ⟨-, hga⟩ := top_of hstk ‹(c.stacks _).head? = some _›
    have := hga.2.1; simp_all
  case importCall =>
    exfalso
    have := ‹c.hostName _ = some _›; rw [hhn] at this; simp at this
  case exn t a ea xx hh1 hb hwt hwx hins hex =>
    exfalso
    obtain ⟨-, hga⟩ := top_of hstk hh1
    obtain ⟨-, -, ⟨h1, -⟩ | ⟨-, nm, args, is0, -, -, -, hw'⟩⟩ := hga
    · rw [hb] at h1; simp at h1
    · exact wpa_not_exn callPost_end hw' hins
  case terminate =>
    exact ⟨by simp, good_ext ⟨hmdl, hhn, hns, hwf, hinst, hstk, hsolo, hq⟩ (fun _ => rfl) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)⟩
  case tau t a ρ s' f' is' g vs i k acts hh1 hwt hwx hst hgrow hfoc hacts =>
    rw [withSnap_of hns] at hst hacts
    obtain ⟨ht, hga⟩ := top_of hstk hh1
    have hns' := istep_noShared hns hst
    refine ⟨by rw [hacts]; exact memActs_of hns _ _ _ _, ?_⟩
    rw [commit_of hns']
    simp only [Option.toList_none, List.append_nil]
    obtain ⟨-, -, ⟨hb0, hp0, hab, is0, h1, hph, hown, hdp, hwp⟩ | ⟨hb, nm, args, is0, hp, h1, hdp, hwp⟩⟩ := hga
    · obtain ⟨hdd, hw'⟩ := wpa_step bootPost_end hwp hst
      have hdp' : sdepth is' ≤ S.depth := by
        rcases hdd with h | h
        · exact h.elim
        · exact Nat.le_trans h (Nat.max_le.mpr ⟨hdp, Nat.le_refl _⟩)
      exact ⟨hmdl, hhn, hns', store_wf_of (wpa_wf bootPost_wf hw'), instOk_busy hinst ht,
        stk_setTop hstk hsolo ht ⟨hwt, hwx, Or.inl ⟨hb0, hp0, hab, is0, h1, hph, hown, hdp', hw'⟩⟩, solo_setTop hsolo ht, hq⟩
    · obtain ⟨hdd, hw'⟩ := wpa_step callPost_end hwp hst
      have hdp' : S.mayTrap (S.after h) nm args ∨ sdepth is' ≤ S.depth := by
        rcases hdd with h | h
        · exact .inl h
        · rcases hdp with hdp | hdp
          · exact .inl hdp
          · exact .inr (Nat.le_trans h (Nat.max_le.mpr ⟨hdp, Nat.le_refl _⟩))
      exact ⟨hmdl, hhn, hns', store_wf_of (wpa_wf callPost_wf hw'), instOk_busy hinst ht,
        stk_setTop hstk hsolo ht ⟨hwt, hwx, Or.inr ⟨hb, nm, args, is0, hp, h1, hdp', hw'⟩⟩, solo_setTop hsolo ht, hq⟩
  case exhaust t a s' f' is' hh1 hwt hwx hdep hst hdd =>
    obtain ⟨ht, hga⟩ := top_of hstk hh1
    refine ⟨by simp, ?_⟩
    simp only [Option.toList_none, List.append_nil]
    refine ⟨hmdl, hhn, hns, hwf, instOk_busy hinst ht, stk_setTop hstk hsolo ht ?_, solo_setTop hsolo ht, hq⟩
    rw [ht] at hdep
    obtain ⟨-, -, ⟨hb0, hp0, hab, is0, h1, hph, hown, hdp, hwp⟩ | ⟨hb, nm, args, is0, hp, h1, hdp, hwp⟩⟩ := hga
    · obtain ⟨h, -⟩ := wpa_step bootPost_end hwp hst
      rcases h with h | h
      · exact h.elim
      · exact (no_exhaust hD hdp h hdep hdd).elim
    · obtain ⟨hdl, -⟩ := wpa_step callPost_end hwp hst
      have hmt : S.mayTrap (S.after h) nm args := by
        rcases hdl with hdl | hdl
        · exact hdl
        · rcases hdp with hdp | hdp
          · exact hdp
          · exact (no_exhaust hD hdp hdl hdep hdd).elim
      refine ⟨hwt, hwx, Or.inr ⟨hb, nm, args, is0, hp, h1, .inl hmt, ?_⟩⟩
      have hz := wpa_wf callPost_wf hwp
      useI I, noHost
      exact .trap hmt hz (by simp [WfL]; exact instr.wf.TRAP) ⟨[], [], by simp, rfl⟩
  case ret t a vs hh1 hb hwt hwx hv =>
    obtain ⟨ht, hga⟩ := top_of hstk hh1
    obtain ⟨-, -, ⟨hb', -⟩ | ⟨-, nm, args, is0, hp, h1, -, hwp⟩⟩ := hga
    · rw [hb] at hb'; cases hb'
    · obtain ⟨hr, hinv⟩ := wpa_vals hwp hv
      refine ⟨by simp, ?_⟩
      simp only [Option.toList_some]
      obtain ⟨is1, h1', ⟨xs, h2⟩, hrd, -, h0⟩ := inst_of hinst ht
      rw [h1] at h1'; simp only [List.cons.injEq, and_true] at h1'; subst h1'
      refine ⟨hmdl, hhn, hns, hwf, Or.inr ⟨is0, h1, h0, ⟨xs, by simp [h2]⟩, fun hm => hrd (mem_snoc (by simp) hm),
        fun _ _ _ => ?_⟩, ?_, solo_pop hsolo,
        seqOk_snoc' hq (fun t' vs' he => by cases he; exact ⟨nm, args, hp, hr⟩) (fun _ _ he => by cases he)
          (fun _ _ he => by cases he) (by simp) (by simp)⟩
      · rw [after_snoc]; simp only [SeqSpec.step, hp]; exact hinv
      exact stk_pop hstk hsolo ht (by simp [pending_snoc, pendStep, upd])
        (fun u hu => by simp [pending_snoc, pendStep, upd, hu])
  case trap t a hh1 hb hwt hwx hi =>
    obtain ⟨ht, hga⟩ := top_of hstk hh1
    obtain ⟨-, -, ⟨hb', -⟩ | ⟨-, nm, args, is0, hp, h1', -, hwp⟩⟩ := hga
    · rw [hb] at hb'; cases hb'
    rw [hi] at hwp
    have hmt := wpa_trap callPost_end hwp
    refine ⟨by simp, ?_⟩
    simp only [Option.toList_some]
    obtain ⟨is, h1, ⟨xs, h2⟩, hrd, -, h0⟩ := inst_of hinst ht
    refine ⟨hmdl, hhn, hns, hwf, Or.inr ⟨is, h1, h0, ⟨xs, by simp [h2]⟩, fun hm => hrd (mem_snoc (by simp) hm), fun _ _ hc => (hc.1 t () (by simp)).elim⟩,
      ?_, solo_pop hsolo, seqOk_snoc' hq (by simp) (by simp) (fun t' x he => by cases he; exact ⟨nm, args, hp, hmt⟩) (by simp) (by simp)⟩
    exact stk_pop hstk hsolo ht (by simp [pending_snoc, pendStep, upd])
      (fun u hu => by simp [pending_snoc, pendStep, upd, hu])
  case bootFailed t i f is hh1 his =>
    exfalso
    obtain ⟨ht, hga⟩ := top_of hstk hh1
    obtain ⟨-, -, ⟨hb0, hp0, hab, is0, h1, hph, hown, -, hwp⟩ | ⟨hb, -⟩⟩ := hga
    · rcases his with rfl | ⟨a, rfl⟩
      · exact wpa_trap bootPost_end hwp
      · exact wpa_not_exn bootPost_end hwp rfl
    · simp at hb
  case booted t i f hh1 =>
    obtain ⟨ht, hga⟩ := top_of hstk hh1
    obtain ⟨-, -, ⟨hb0, hp0, hab, is0, h1, hph, hown, -, hwp⟩ | ⟨hb, -⟩⟩ := hga
    rotate_left
    · simp at hb
    simp at hb0; subst hb0
    have hpe : pending (h ++ [.instantiated]) = pending h := by simp [pending_snoc, pendStep]
    obtain ⟨-, -, ⟨xs, h2⟩, -⟩ := inst_of hinst ht
    refine ⟨by simp, ?_⟩
    simp only [Option.toList_some]
    refine ⟨hmdl, hhn, hns, hwf, Or.inr ⟨{ is0 with phase := .ready }, by simp [Cfg.pop, Cfg.setPhase, h1], by simp,
      ⟨xs, by simp [h2]⟩, fun _ => rfl,
      fun _ _ _ => by rw [after_same S (by simp) (by simp), hab]; exact wpa_boot_done hwp⟩,
      fun u => Or.inl ⟨empty_of_pop hsolo ht u, by rw [hpe]; exact pend_none hstk hsolo ht hp0 u⟩,
      solo_pop hsolo, seqOk_snoc hq (by simp) (by simp) (by simp) (by simp) (by simp)⟩
  case linkFailed i is hi hph =>
    exfalso
    rcases hinst with ⟨h1, -⟩ | ⟨is0, h1, h0, -⟩
    · rw [h1] at hi; simp at hi
    rw [h1] at hi
    cases i with
    | zero => simp at hi; subst hi; exact h0 hph
    | succ j => simp at hi
  case linkFail h0 xs hsus hfree hnone =>
    exfalso
    obtain ⟨ev, hev, hal⟩ := hh _ rfl
    simp only [Option.some.injEq] at hev; subst hev
    obtain ⟨hxs, hni⟩ : xs = [] ∧ ∀ ys, Event.instantiate ys ∉ h := by
      rcases hw _ hal trivial with ⟨h1, h2⟩ | ⟨_, _, _, _, h1, -⟩ | ⟨_, _, h1, -⟩ | h1
      · cases h1; exact ⟨rfl, h2⟩
      all_goals cases h1
    subst hxs
    rcases hinst with ⟨h1, h2, h3, -⟩ | ⟨is', -, -, ⟨xs', h2⟩, -⟩
    · have := hnone c.st c.hostName [] (by rw [resolve_nil]; rfl)
      rw [h2, hmdl] at this
      exact M.link this
    · exact hni xs' h2
  case instantiate h0 xs s1 hn as s2 f code hsus hfree halloc hins =>
    obtain ⟨ev, hev, hal⟩ := hh _ rfl
    simp only [Option.some.injEq] at hev; subst hev
    obtain ⟨hxs, hni⟩ : xs = [] ∧ ∀ ys, Event.instantiate ys ∉ h := by
      rcases hw _ hal trivial with ⟨h1, h2⟩ | ⟨_, _, _, _, h1, -⟩ | ⟨_, _, h1, -⟩ | h1
      · cases h1; exact ⟨rfl, h2⟩
      all_goals cases h1
    subst hxs
    rcases hinst with ⟨h1, h2, h3, -, hnd, hab⟩ | ⟨is', -, -, ⟨xs', h2⟩, -⟩
    rotate_left
    · exact absurd h2 (hni xs')
    simp only [resolve_nil, allocExterns, Option.some.injEq, Prod.mk.injEq] at halloc
    obtain ⟨rfl, rfl, rfl⟩ := halloc
    rw [h2, hmdl] at hins
    obtain ⟨hw2, hns2, hdp, hwp⟩ := M.boot _ _ _ hins
    refine ⟨by rw [initActs_of hns2]; simp, ?_⟩
    simp only [Option.toList_some]
    have hpe : pending (h ++ [.instantiate []]) = pending h := by simp [pending_snoc, pendStep]
    have hpu : ∀ u, pending h u = none := fun u => by
      rcases hstk u with ⟨-, hp⟩ | ⟨a, he, -⟩
      · exact hp
      · rw [h3 u] at he; cases he
    refine ⟨hmdl, hhn, hns2, hw2, Or.inr ⟨⟨h0, .booting, f.MODULE⟩, by simp [h1], by simp, ⟨[], by simp⟩,
      fun hm => absurd (mem_snoc (by simp) hm) hnd, fun hph => by simp at hph⟩, ?_, ?_, seqOk_snoc hq (by simp) (by simp) (by simp) (by simp) (by simp)⟩
    · intro u
      rw [hpe, after_same S (by simp) (by simp)]
      by_cases hu : u = h0
      · subst hu
        right
        exact ⟨⟨some c.insts.length, f, code, none, none⟩, by simp [upd, h3], rfl, rfl,
          Or.inl ⟨by simp [h1], hpu u, hab, ⟨u, .booting, f.MODULE⟩, by simp [h1], rfl, rfl, hdp, hwp⟩⟩
      · left
        exact ⟨by simp [upd, hu, h3], hpu u⟩
    · intro u v hu hv
      have e1 : u = h0 := by
        exact Classical.byContradiction fun e => hu (by simp [upd, e, h3])
      have e2 : v = h0 := by
        exact Classical.byContradiction fun e => hv (by simp [upd, e, h3])
      rw [e1, e2]
  case call h0 t i mi name args ex fa s' f code hready hsus hfree hemem hname haddr hinv =>
    obtain ⟨ev, hev, hal⟩ := hh _ rfl
    simp only [Option.some.injEq] at hev; subst hev
    obtain ⟨hn, hpn, hcl, hrq⟩ : name ∈ S.names ∧ (∀ u, pending h u = none) ∧ Clean h ∧
        S.req (S.after h) name args := by
      rcases hw _ hal trivial with ⟨h1, -⟩ | ⟨_, _, _, _, h1, h2, h3, h4⟩ | ⟨_, _, h1, -⟩ | h1
      · cases h1
      · cases h1; exact ⟨h2, h3, h4⟩
      all_goals cases h1
    obtain ⟨is0, hi, hph, rfl⟩ := hready
    obtain ⟨is, h1, h0, ⟨xs, h2⟩, hrd, h3⟩ : ∃ is, c.insts = [is] ∧ is.phase ≠ .linkFailed ∧ (∃ xs, Event.instantiate xs ∈ h) ∧
        (Event.instantiated ∈ h → is.phase = .ready) ∧
        (is.phase = .ready → (∀ u, c.stacks u = []) → Clean h → M.Inv is.inst (S.after h) c.st) := by
      rcases hinst with ⟨h1, -⟩ | h2
      · rw [h1] at hi; simp at hi
      · exact h2
    rw [h1] at hi
    have hi0 : i = 0 := by
      cases i with
      | zero => rfl
      | succ j => simp at hi
    subst hi0
    simp at hi; subst hi
    have hidle : ∀ u, c.stacks u = [] := by
      intro u
      rcases hstk u with ⟨he, -⟩ | ⟨a, he, hga⟩
      · exact he
      · exfalso
        obtain ⟨-, -, ⟨-, -, -, is', hi', hph', -⟩ | ⟨-, nm, args', is', hp, -⟩⟩ := hga
        · rw [h1] at hi'; simp at hi'; subst hi'; rw [hph] at hph'; cases hph'
        · rw [hpn u] at hp; cases hp
    obtain ⟨hw2, hns2, hdp, hwp⟩ := M.call _ _ _ _ _ _ _ _ _ _ (h3 hph hidle hcl) hwf hns hn hrq hemem hname haddr hinv
    refine ⟨by simp, ?_⟩
    simp only [Option.toList_some]
    refine ⟨hmdl, hhn, hns2, hw2, Or.inr ⟨is, h1, h0, ⟨xs, by simp [h2]⟩, fun hm => hrd (mem_snoc (by simp) hm), fun _ he _ => ?_⟩, ?_, ?_,
      seqOk_snoc hq (by simp) (by simp) (by simp) (by simp) (by simp)⟩
    · have := he t; simp [upd] at this
    · intro u
      rw [after_same S (by simp) (by simp)]
      by_cases hu : u = t
      · subst hu
        right
        exact ⟨⟨none, f, code, none, none⟩, by simp [upd, hidle], rfl, rfl,
          Or.inr ⟨rfl, name, args, is, by simp [pending_snoc, pendStep, upd], h1, .inr hdp, hwp⟩⟩
      · left
        exact ⟨by simp [upd, hu, hidle], by simp [pending_snoc, pendStep, upd, hu, hpn]⟩
    · intro u v hu hv
      have e1 : u = t := by
        exact Classical.byContradiction fun e => hu (by simp [upd, e, hidle])
      have e2 : v = t := by
        exact Classical.byContradiction fun e => hv (by simp [upd, e, hidle])
      rw [e1, e2]

  case accessShared => exact (sharedAccess_false hns ‹_›).elim
  case access h0 x s' hsus hidl hacc =>
    obtain ⟨ev, hev, hal⟩ := hh _ rfl
    simp only [Option.some.injEq] at hev; subst hev
    obtain ⟨hid, hpn, hcl, hrq⟩ : Event.instantiated ∈ h ∧ (∀ u, pending h u = none) ∧ Clean h ∧
        S.reqAcc (S.after h) x := by
      rcases hw _ hal trivial with ⟨h1, -⟩ | ⟨_, _, _, _, h1, -⟩ | ⟨_, _, h1, h2, h3, h4, h5⟩ | h1
      · cases h1
      · cases h1
      · cases h1; exact ⟨h2, h3, h4, h5⟩
      · cases h1
    have hidle : ∀ u, c.stacks u = [] := by
      intro u
      rcases hstk u with ⟨he, -⟩ | ⟨a, he, hwt, hwx, -⟩
      · exact he
      · have := hidl u a (by simp [he]); simp [hwt, hwx] at this
    rcases hinst with ⟨-, -, -, -, hnd, -⟩ | ⟨is, h1, h0, ⟨xs, h2⟩, hrd, h3⟩
    · exact absurd hid hnd
    obtain ⟨hw2, hns2, hok, hinv⟩ := M.access _ _ _ _ _ (h3 (hrd hid) hidle hcl) hwf hns hrq hacc
    refine ⟨by simp, ?_⟩
    simp only [Option.toList_some]
    refine ⟨hmdl, hhn, hns2, hw2, Or.inr ⟨is, h1, h0, ⟨xs, by simp [h2]⟩, fun _ => hrd hid, fun _ _ _ => ?_⟩, ?_, ?_,
      seqOk_snoc' hq (fun _ _ he => by cases he) (fun _ _ he => by cases he; exact hok)
        (fun _ _ he => by cases he) (by simp) (by simp)⟩
    · rw [after_snoc]; exact hinv
    · intro u; left; exact ⟨hidle u, by rw [pending_snoc]; exact hpn u⟩
    · intro u v hu; exact absurd (hidle u) hu

/-! ## 조립 -/

theorem good_init : Good M (Cfg.init m) [] := by
  refine ⟨rfl, rfl, by simp [NoShared, Cfg.init, emptyStore], ?_, Or.inl ⟨rfl, rfl, fun _ => rfl, by simp, by simp, rfl⟩,
    fun t => Or.inl ⟨rfl, rfl⟩, fun u v hu => absurd rfl hu, ⟨fun k t vs h => by simp at h, fun k t x h => by simp at h, fun k t x h => by simp at h, by simp, by simp⟩⟩
  exact store.wf.mk (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp)

/-- 기록의 성질 `Q`가 불변식을 따라 사건마다 보존된다 -/
structure Along (M : SeqMod I m S) (Q : List Ev → Prop) : Prop where
  init : Q []
  step : ∀ c c' h ev, Good M c h → Q h → Good M c' (h ++ [ev]) → (∀ t n a, ev ≠ .importCall t n a) → Q (h ++ [ev])

theorem along_seq : Along M (SeqOk S) := ⟨(good_init (M := M)).2.2.2.2.2.2.2, fun _ _ _ _ _ _ hg _ => hg.2.2.2.2.2.2.2⟩

/-- 상태 해석: 불변식과, 기록의 모든 앞부분에서 서는 `Q` -/
def SIof (M : SeqMod I m S) (Q : List Ev → Prop) (c : Cfg) (h : List Ev) : Prop := Good M c h ∧ ∀ t, t <+: h → Q t

theorem si_init {Q : List Ev → Prop} (hA : Along M Q) : SIof M Q (Cfg.init m) [] :=
  ⟨good_init, fun t ht => by obtain rfl : t = [] := by simpa using ht
                             exact hA.init⟩

theorem si_step {e : Env (sem I)} {Q : List Ev → Prop} (hA : Along M Q) (hw : GoodHost M Q e.world) (hD : S.depth < e.engine.minDepth)
    {c c' : Cfg} {h : List Ev} {α : Actor} {x : WAct} (hs : SIof M Q c h) (hst : WStep I e.engine c α x c')
    (hh : ∀ hh, α = .host hh → ∃ ev, x.ev = some ev ∧ e.world.allows h ev) :
    (∀ a ∈ x.mem, Relaxed.loc? a = none) ∧ SIof M Q c' (h ++ x.ev.toList) := by
  have hq := hs.2 h (List.prefix_refl h)
  obtain ⟨hloc, hg'⟩ := good_step hw hD hs.1 hq hst hh
  refine ⟨hloc, hg', fun t ht => ?_⟩
  have hni := no_import hs.1 hst
  cases hx : x.ev with
  | none => rw [hx] at ht; exact hs.2 t (by simpa using ht)
  | some ev =>
    rw [hx] at ht hg' hni
    rcases List.prefix_concat_iff.mp ht with rfl | h
    · exact hA.step _ _ _ _ hs.1 hq hg' (fun t n a e => hni t n a (by rw [e]))
    · exact hs.2 t h

/-- 불변식을 따라 보존되는 성질은 기록의 모든 앞부분에서 선다 -/
theorem always_good (M : SeqMod I m S) {Q : List Ev → Prop} (hA : Along M Q) {e : Env (sem I)} (hw : GoodHost M Q e.world)
    (hD : S.depth < e.engine.minDepth) : Always (S := sem I) Q (observe (sem I) m e) := by
  suffices h : Always (S := sem I) (fun h => ∀ t, t <+: h → Q t) (observe (sem I) m e) from
    fun o ho t ht => h o ho t ht t (List.prefix_refl t)
  refine always_of_set (Res := Unit) (SI := fun acts cfg n _ => SIof M Q (cfg n) (history acts n))
    (P := fun _ _ _ => True) (rs0 := fun _ => ()) ?_ ?_ (fun _ => trivial) ?_ ?_
  · intro u ws r _ acts cfg n rs hsi _ _ α x c' hst _ hho
    obtain ⟨hloc, hg'⟩ := si_step hA hw hD hsi hst hho
    refine ⟨noRace_noLoc hloc, fun _ _ => ⟨(), ?_, trivial⟩⟩
    show SIof M Q (upd cfg (n + 1) c' (n + 1)) (history (upd acts n (some (α, x))) (n + 1))
    rw [history_upd]; simpa [upd] using hg'
  · intro cfg h0
    show SIof M Q (cfg 0) (history (fun _ => none) 0)
    rw [h0]; exact si_init hA
  · intro acts cfg n rs hsi; exact hsi.2
  · intro l t hq hp u hu; exact hq u (hu.trans hp)

/-- **일반 조립**: 차례로 부르는 바깥 아래에서 모든 반환은 그 export의 관계를 만족한다. -/
theorem always_seq (M : SeqMod I m S) {e : Env (sem I)} (hw : SeqHost S e.world) (hD : S.depth < e.engine.minDepth) :
    Always (S := sem I) (SeqOk S) (observe (sem I) m e) := always_good M along_seq (goodHost_of hw) hD

/-! ## 끝남 -/

/-- 외부 사건 없는 스텝: 하나뿐인 활성 기록의 IL 스텝이거나, IL 스텝 대신 스택 고갈 trap이다 -/
theorem quiet_step {eb : EngineBounds} {c c' : Cfg} {h : List Ev} {α : Actor} {x : WAct} (hg : Good M c h)
    (hs : WStep I eb c α x c') (hx : x.ev = none) :
    ∃ t a a', c.stacks t = [a] ∧ c'.stacks t = [a'] ∧ ∃ s' f' is',
      IStep I noHost (mkConfig c.st a.frame a.instrs) (mkConfig s' f' is') ∧
      ((c'.st = s' ∧ a'.frame = f' ∧ a'.instrs = is') ∨ a'.instrs = [.TRAP]) := by
  obtain ⟨hmdl, hhn, hns, hwf, hinst, hstk, hsolo, hq⟩ := hg
  cases hs
  all_goals first
    | (simp at hx; done)
    | skip
  all_goals first
    | (exfalso; revert ‹sharedAddr _ _ _ = some _›; rw [sharedAddr_of hns]; simp)
    | skip
  case woken | timeout =>
    exfalso
    obtain ⟨-, hga⟩ := top_of hstk ‹(c.stacks _).head? = some _›
    have := hga.2.1; simp_all
  case tau t a ρ s' f' is' g vs i k acts hh1 hwt hwx hst hgrow hfoc hacts =>
    rw [withSnap_of hns] at hst hacts
    obtain ⟨ht, -⟩ := top_of hstk hh1
    have hns' := istep_noShared hns hst
    exact ⟨t, a, _, ht, by simp [Cfg.setTop, upd, ht]; rfl, s', f', is', hst,
      .inl ⟨by simp [Cfg.setTop, commit_of hns'], rfl, rfl⟩⟩
  case exhaust t a s' f' is' hh1 hwt hwx hdep hst hdd =>
    obtain ⟨ht, -⟩ := top_of hstk hh1
    exact ⟨t, a, _, ht, by simp [Cfg.setTop, upd, ht]; rfl, s', f', is', hst, .inr rfl⟩

theorem seq_quiet {eb : EngineBounds} (r : Run (sem I)) (N : Nat)
    (hstep : ∀ i α x, r.act i = some (α, x) → WStep I eb (r.cfg i) α x (r.cfg (i + 1)))
    (hgood : ∀ k, ∃ h, Good M (r.cfg k) h) (hall : ∀ i, (r.act i).isSome)
    (hq : ∀ i, N ≤ i → r.ext i = none) : False := by
  -- 시각 `i`의 스텝
  have key : ∀ i, N ≤ i → ∃ t a a', (r.cfg i).stacks t = [a] ∧ (r.cfg (i + 1)).stacks t = [a'] ∧ ∃ s' f' is',
      IStep I noHost (mkConfig (r.cfg i).st a.frame a.instrs) (mkConfig s' f' is') ∧
      (((r.cfg (i + 1)).st = s' ∧ a'.frame = f' ∧ a'.instrs = is') ∨ a'.instrs = [.TRAP]) := by
    intro i hi
    obtain ⟨⟨α, x⟩, hx⟩ := Option.isSome_iff_exists.mp (hall i)
    obtain ⟨h, hg⟩ := hgood i
    refine quiet_step hg (hstep i α x hx) ?_
    have := hq i hi; simpa [Run.ext, hx, sem] using this
  have uniq : ∀ i t u a b, (r.cfg i).stacks t = [a] → (r.cfg i).stacks u = [b] → t = u ∧ a = b := by
    intro i t u a b h1 h2
    obtain ⟨h, hg⟩ := hgood i
    have e := hg.2.2.2.2.2.2.1 t u (by simp [h1]) (by simp [h2])
    subst e; rw [h1] at h2; simp at h2; exact ⟨rfl, h2⟩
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
      (∀ z l, Φ z l → ∃ vs : List val, l = vs.map val.to_instr) → ∀ z l, WPA I R Φ z l →
      ∀ i t a, N ≤ i → (r.cfg i).stacks t = [a] → z = .«%;%» (r.cfg i).st a.frame → l = a.instrs → False := by
    intro R Φ hΦ z l h
    induction h with
    | done h =>
      intro i t a hi ht hz hl
      obtain ⟨t', b, a', hb, ha', s', f', is', hst, hc⟩ := key i hi
      obtain ⟨rfl, rfl⟩ := uniq i _ _ _ _ ht hb
      obtain ⟨vs, hv⟩ := hΦ _ _ h
      exact no_step_end (Or.inl ⟨vs, hl ▸ hv⟩) hst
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
  obtain ⟨t, a, -, ht, -⟩ := key N (Nat.le_refl N)
  obtain ⟨h, hg⟩ := hgood N
  obtain ⟨-, hga⟩ := top_of hg.2.2.2.2.2.1 (by rw [ht]; rfl)
  obtain ⟨-, -, ⟨-, -, -, is, -, -, -, -, hw⟩ | ⟨-, nm, args, is, -, -, -, hw⟩⟩ := hga
  · exact run _ _ bootPost_end _ _ hw N t a (Nat.le_refl N) ht rfl rfl
  · exact run _ _ callPost_end _ _ hw N t a (Nat.le_refl N) ht rfl rfl

/-- **일반 조립(끝남)**: 차례로 부르는 바깥 아래에서 모듈은 혼자 영원히 돌지 않는다. -/
theorem noDiverge_good (M : SeqMod I m S) {Q : List Ev → Prop} (hA : Along M Q) {e : Env (sem I)} (hw : GoodHost M Q e.world)
    (hD : S.depth < e.engine.minDepth) : NoDiverge (S := sem I) (observe (sem I) m e) := by
  refine noDiverge_of_set (Res := Unit) (SI := fun acts cfg n _ => SIof M Q (cfg n) (history acts n))
    (P := fun _ _ _ => True) (rs0 := fun _ => ()) ?_ ?_ (fun _ => trivial) ?_
  · intro u ws r _ acts cfg n rs hsi _ _ α x c' hst _ hho
    obtain ⟨hloc, hg'⟩ := si_step hA hw hD hsi hst hho
    refine ⟨noRace_noLoc hloc, fun _ _ => ⟨(), ?_, trivial⟩⟩
    show SIof M Q (upd cfg (n + 1) c' (n + 1)) (history (upd acts n (some (α, x))) (n + 1))
    rw [history_upd]; simpa [upd] using hg'
  · intro cfg h0
    show SIof M Q (cfg 0) (history (fun _ => none) 0)
    rw [h0]; exact si_init hA
  · intro r hst hho hsi hall ⟨N, hN⟩
    refine seq_quiet (M := M) r N hst (fun k => ?_) hall hN
    obtain ⟨acts, rs, h⟩ := hsi k
    exact ⟨_, h.1⟩

theorem noDiverge_seq (M : SeqMod I m S) {e : Env (sem I)} (hw : SeqHost S e.world) (hD : S.depth < e.engine.minDepth) :
    NoDiverge (S := sem I) (observe (sem I) m e) := noDiverge_good M along_seq (goodHost_of hw) hD

end

end Jeongbon.Assemble
