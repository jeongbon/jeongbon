import Jeongbon.Assemble.ReactR

/-!
# 바깥이 주는 스트림 하나 (무신뢰, design.md 8.12.1의 2)

바깥이 쓰는 끝(`e`)을 쥐고 성분이 읽는 끝(`o`)을 받아 읽는다. 두 끝이 어떤 모습일 수 있는지를 여기서 한 번만 정하고, 바깥이 할 수 있는 모든 일
(쓰기, 쓰기 취소, 닫기, 사건 받기)이 그것을 지킴을 증명한다. 성분마다 남는 것은 명세가 바깥의 일을 어떻게 적는가(`Src`)와 값이 놓이는 자리(`Dst`)뿐이다.

- `Led`: 명세가 아는 것. 쓰기가 끝났다고 확인된 값 `done`, 지금 쓰는 값 `cur`, 닫혔는가 `closed`.
- `Pipe`: 두 끝의 모습과 지금까지 건너온 값 `rcv`.
- `pipe_moves`: 바깥 차례 동안 `Pipe`가 지켜진다.
- `pipe_read`: 동기 `stream.read`. `pipe_drop`: `stream.drop-readable`. `pipe_lower`: 인자로 받기.
-/

set_option linter.unusedSectionVars false

namespace Jeongbon.Assemble.React
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Logic.Conc Jeongbon.Wasm.ScDrf Jeongbon.Rules Jeongbon.Abi Jeongbon.Decode Jeongbon.Assemble Jeongbon.Valid Jeongbon.Lib

/-- 스트림 하나를 두고 명세가 아는 것 -/
structure Led where
  /-- 쓰기가 끝났다고 바깥이 확인한 값 -/
  done : List Val := []
  /-- 바깥이 지금 쓰는 값 -/
  cur : Option (List Val) := none
  /-- 바깥이 쓰는 끝을 닫았다 -/
  closed : Bool := false
  /-- 성분에 건네기 전에 바깥이 스스로 읽는 끝에서 닫힘을 보았다 -/
  seen : Bool := false

/-- 명세가 스트림 (`o`, `e`)의 일을 적는 방식: 스트림이 살아 있는 동안 명세의 상태는 `st`에 `Led`를 넣은 것이다 -/
structure Src (C : RSpec) (o e : Nat) (st : Led → C.W) : Prop where
  write : ∀ d b vs, C.next (st ⟨d, none, false, b⟩) (.write e vs) = st ⟨d, some vs, false, b⟩
  copied : ∀ d vs b c p, p / 16 ≤ vs.length → C.ok (st ⟨d, some vs, false, b⟩) (.copied e c p []) ∧ C.next (st ⟨d, some vs, false, b⟩) (.copied e c p []) = st ⟨d ++ vs.take (p / 16), none, false, b⟩
  cancel : ∀ d vs b, C.next (st ⟨d, some vs, false, b⟩) (.cancelCopy e) = st ⟨d, some vs, false, b⟩
  drop : ∀ d b, C.next (st ⟨d, none, false, b⟩) (.dropEnd e) = st ⟨d, none, true, b⟩
  seen : ∀ d c p, C.ok (st ⟨d, none, true, false⟩) (.copied o c p []) ∧ C.next (st ⟨d, none, true, false⟩) (.copied o c p []) = st ⟨d, none, true, true⟩
  /-- 바깥은 이 스트림이 살아 있는 동안 새 끝이나 오류 문맥을 만들지 않고, 읽는 끝은 건네기만 한다 -/
  noNew : ∀ l a b c d, ¬ C.req (st l) (.newEnds a b c d)
  noErr : ∀ l v u, ¬ C.req (st l) (.newErrorContext v u)
  noRead : ∀ l n, ¬ C.req (st l) (.read o n)
  noDrop : ∀ l, ¬ C.req (st l) (.dropEnd o)

/-- 읽는 끝의 바뀌지 않는 부분 -/
structure Rd where
  /-- 성분의 것인가 (아직 건네받지 않았으면 바깥의 것이다) -/
  own : Bool := true
  /-- 핸들 -/
  ix : Option Nat := none
  /-- 들어 있는 `waitable-set` -/
  ws : Option Nat := none
  sw : Bool := false
  /-- 성분이 닫힘을 보았는가 -/
  fin : Bool := false
  /-- 성분이 이번 읽기를 취소했는가 -/
  cc : Bool := false
  /-- 바깥이 건네기로 했고 아직 내리지 않았는가 (그동안 바깥은 만지지 못한다) -/
  pm : Bool := false

/-- 읽는 쪽이 닫힘을 보았는가: 성분의 것이면 성분이, 아직 바깥의 것이면 바깥이 -/
def Rd.sn (R : Rd) (l : Led) : Bool := if R.own || R.pm then R.fin else l.seen
/-- 읽는 중인 끝의 상태 -/
def Rd.st (R : Rd) : EndState := if R.cc then .CANCELLING_COPY else .COPYING

/-- 읽는 끝 -/
def rdE (t : ValType) (R : Rd) (oth : Option Nat) (st : EndState) (b : Option Buffer) (pd : Option Pending) : End :=
  { t := some t, stream := true, readable := true, state := st, other := oth, buffer := b, owned := R.own, index := R.ix, w := { pending := pd, wset := R.ws, hasSyncWaiter := R.sw } }

/-- 쓰는 끝 -/
def wrE (t : ValType) (oth : Option Nat) (st : EndState) (b : Option Buffer) (pd : Option Pending) (dr : Bool) : End :=
  { t := some t, stream := true, readable := false, state := st, other := oth, buffer := b, dropped := dr, w := { pending := pd } }

/-- 복사 중인 상태 -/
def Cp (st : EndState) : Prop := st = .COPYING ∨ st = .CANCELLING_COPY

/-- 쓰는 끝의 모습: 명세가 아는 것과, 건너온 값 -/
inductive WrS (t : ValType) (o : Nat) : End → Led → List Val → Prop
  | idle {d b} : WrS t o (wrE t (some o) .IDLE none none false) ⟨d, none, false, b⟩ d
  /-- 쓰기를 시작했고 아직 아무것도 건너가지 않았다 -/
  | wait {d b vs st} : Cp st → (∀ v ∈ vs, Fits AnyH t v) → WrS t o (wrE t (some o) st (some (.host vs 0 vs.length)) none false) ⟨d, some vs, false, b⟩ d
  /-- `p`개가 건너갔고 바깥이 아직 그 사건을 받지 않았다 -/
  | told {d b vs st bf p} : Cp st → (∀ v ∈ vs, Fits AnyH t v) → p ≤ vs.length → (bf = none ∨ (bf = some (.host (vs.drop p) p vs.length) ∧ (p = 0 ∨ p < vs.length))) →
      WrS t o (wrE t (some o) st bf (some (.stream p)) false) ⟨d, some vs, false, b⟩ (d ++ vs.take p)
  | shut {d b} : WrS t o (wrE t none .IDLE none none true) ⟨d, none, true, b⟩ d

/-- 성분의 버퍼 -/
structure Buf where
  c : Canon
  cx : Opts
  ptr : Nat
  n : Nat

/-- 앞에서부터 `k`개를 채운 버퍼 -/
def Buf.at (f : Buf) (t : ValType) (k : Nat) : Buffer := .guest (some t) f.c f.cx (f.ptr + k * elemSize f.cx t) k f.n

/-- 읽는 끝의 모습: 읽는 중이면 그 버퍼 `bf`, 이번 읽기로 받은 값 `got` -/
inductive RdS (t : ValType) (R : Rd) (e : Nat) : Option Buf → End → Led → List Val → Prop
  | idle {l} : l.closed = false → R.sn l = false → RdS t R e none (rdE t R (some e) .IDLE none none) l []
  /-- 쉬는 동안 바깥이 닫았다 -/
  | shut {l} : l.closed = true → R.sn l = false → RdS t R e none (rdE t R none .IDLE none (some (.stream 0))) l []
  /-- 닫힌 것을 알았다 -/
  | done {l} : l.closed = true → R.sn l = true → RdS t R e none (rdE t R none .DONE none none) l []
  | wait {l f} : l.closed = false → R.own = true → R.sn l = false → RdS t R e (some f) (rdE t R (some e) R.st (some (f.at t 0)) none) l []
  | told {l f b got} : R.own = true → R.sn l = false → got.length ≤ f.n → (b = none ∨ (b = some (f.at t got.length) ∧ (got = [] ∨ got.length < f.n))) →
      RdS t R e (some f) (rdE t R (if l.closed then none else some e) R.st b (some (.stream got.length))) l got

/-! ## 두 끝이 든 그림 -/

def two (V : HV) (o e : Nat) (rd wr : End) : HV := { V with ob := upd (upd V.ob o (some (.send rd))) e (some (.send wr)) }

section
variable {V : HV} {o e : Nat} {rd wr : End}

theorem two_o (h : o ≠ e) : (two V o e rd wr).ob o = some (.send rd) := by simp [two, upd, h]
theorem two_e : (two V o e rd wr).ob e = some (.send wr) := by simp [two, upd]
theorem two_ne {u : Nat} (h : u ≠ o) (h1 : u ≠ e) : (two V o e rd wr).ob u = V.ob u := by simp [two, upd, h, h1]
theorem two_so (h : o ≠ e) {x : End} : ({ two V o e rd wr with ob := upd (two V o e rd wr).ob o (some (.send x)) } : HV) = two V o e x wr := by
  refine hv_ext (fun _ => rfl) rfl (fun j => ?_) (fun _ => rfl) rfl rfl
  simp only [two, upd]
  by_cases h1 : j = o
  · subst h1; simp [h]
  · simp [h1]
theorem two_se {x : End} : ({ two V o e rd wr with ob := upd (two V o e rd wr).ob e (some (.send x)) } : HV) = two V o e rd x := by
  refine hv_ext (fun _ => rfl) rfl (fun j => ?_) (fun _ => rfl) rfl rfl
  simp only [two, upd]; split <;> rfl
end

/-- 값이 놓이는 자리: `got`까지 놓인 저장소에 다음 값을 적으면 하나 더 놓인다 -/
def Dst (K : Contracts) (t : ValType) (f : Buf) (Mm : List Val → store → Prop) : Prop :=
  ∀ (T : Prop) got v s, Mm got s → got.length < f.n → Fits AnyH t v → VWP K f.c T (Abi.store f.cx (f.ptr + got.length * elemSize f.cx t) t v) (fun _ s' => Mm (got ++ [v]) s') s

section
variable {K : Contracts} {cn : Canon} {T : Prop} {tk : Nat → Prop} {α β : Type} {Q : β → HV → store → Prop} {V : HV} {o e : Nat} {rd wr : End} {s : store}

theorem t_endO (h : o ≠ e) {k : End → Prog β} (h1 : UWP K cn T tk Q (k rd) (two V o e rd wr) s) : UWP K cn T tk Q ((getEnd o).bind k) (two V o e rd wr) s := u_end (two_o h) h1
theorem t_endE {k : End → Prog β} (h1 : UWP K cn T tk Q (k wr) (two V o e rd wr) s) : UWP K cn T tk Q ((getEnd e).bind k) (two V o e rd wr) s := u_end two_e h1
theorem t_modO (h : o ≠ e) {f : End → End} {k : Unit → Prog β} (h1 : UWP K cn T tk Q (k ()) (two V o e (f rd) wr) s) : UWP K cn T tk Q ((modEnd o f).bind k) (two V o e rd wr) s :=
  u_modEnd (two_o h) (by rw [two_so h]; exact h1)
theorem t_modE {f : End → End} {k : Unit → Prog β} (h1 : UWP K cn T tk Q (k ()) (two V o e rd (f wr)) s) : UWP K cn T tk Q ((modEnd e f).bind k) (two V o e rd wr) s :=
  u_modEnd two_e (by rw [two_se]; exact h1)
theorem t_notO (h : o ≠ e) {n : Nat} {k : Unit → Prog β} (h1 : UWP K cn T tk Q (k ()) (two V o e (End.told rd n) wr) s) : UWP K cn T tk Q ((notify o n).bind k) (two V o e rd wr) s :=
  u_notify (two_o h) (by rw [two_so h]; exact h1)
theorem t_notE {n : Nat} {k : Unit → Prog β} (h1 : UWP K cn T tk Q (k ()) (two V o e rd (End.told wr n)) s) : UWP K cn T tk Q ((notify e n).bind k) (two V o e rd wr) s :=
  u_notify two_e (by rw [two_se]; exact h1)

/-- 끝에 붙은 `pure ()`를 붙여 준다 -/
theorem u_tail {p : Prog Unit} {Q : Unit → HV → store → Prop} (h : UWP K cn T tk Q (p.bind fun _ => .ret ()) V s) : UWP K cn T tk Q p V s := by
  rwa [show (p.bind fun _ => .ret ()) = p from bind_ret p] at h

/-- 버퍼에 값들을 적는다 -/
theorem t_fill {t : ValType} {f : Buf} {Mm : List Val → store → Prop} (hD : Dst K t f Mm) : ∀ (vs got : List Val) (s : store), Mm got s → got.length + vs.length ≤ f.n → (∀ v ∈ vs, Fits AnyH t v) →
    UWP K cn T tk (fun b V' s' => V' = V ∧ b = f.at t (got.length + vs.length) ∧ Mm (got ++ vs) s') (bufferWrite (f.at t got.length) vs) V s := by
  intro vs got s hM hn hf
  have go : ∀ (ys xs : List Val) (s : store), vs = xs ++ ys → Mm (got ++ xs) s → UWP K cn T tk (fun _ V' s' => V' = V ∧ Mm (got ++ vs) s')
      (forIn (List.range' xs.length ys.length) PUnit.unit fun i _ => ((Abi.store f.cx (f.ptr + got.length * elemSize f.cx t + i * elemSize f.cx t) t (vs[i]?.getD unitVal)).via f.c).bind fun _ => Prog.ret (ForInStep.yield PUnit.unit)) V s := by
    intro ys
    induction ys with
    | nil => intro xs s h1 h2; rw [List.append_nil] at h1; subst h1; exact .ret ⟨rfl, h2⟩
    | cons y ys ih =>
      intro xs s h1 h2
      rw [List.length_cons, List.range'_succ, List.forIn_cons]
      have e1 : vs[xs.length]?.getD unitVal = y := by rw [h1]; simp
      have hl : vs.length = xs.length + (ys.length + 1) := by rw [h1]; simp
      rw [e1, show f.ptr + got.length * elemSize f.cx t + xs.length * elemSize f.cx t = f.ptr + (got ++ xs).length * elemSize f.cx t by rw [List.length_append, Nat.add_mul]; omega]
      rw [bind_eq', prog_assoc]
      refine UWP.bind (.via (.mono ?_ (.of (hD T (got ++ xs) y s h2 (by rw [List.length_append]; omega) (hf y (by rw [h1]; simp))))))
      rintro _ _ s1 ⟨rfl, h3⟩
      have := ih (xs ++ [y]) s1 (by rw [h1]; simp) (by rw [← List.append_assoc]; exact h3)
      rw [List.length_append, List.length_singleton] at this
      exact this
  unfold bufferWrite Buf.at
  dsimp only
  have := go vs [] s rfl (by rw [List.append_nil]; exact hM)
  rw [List.length_nil, ← List.range_eq_range'] at this
  refine UWP.bind (this.mono ?_)
  rintro _ _ s' ⟨rfl, h3⟩
  refine .ret ⟨rfl, ?_, h3⟩
  rw [Nat.add_mul, Nat.add_assoc]
end


theorem sn_led {R : Rd} {l l' : Led} (h : l'.seen = l.seen) : R.sn l' = R.sn l := by unfold Rd.sn; rw [h]

theorem RdS.led {t R e bf rd l l' got} (h : RdS t R e bf rd l got) (h1 : l'.closed = l.closed) (h2 : l'.seen = l.seen) : RdS t R e bf rd l' got := by
  cases h with
  | idle a b => exact .idle (h1.trans a) ((sn_led h2).trans b)
  | shut a b => exact .shut (h1.trans a) ((sn_led h2).trans b)
  | done a b => exact .done (h1.trans a) ((sn_led h2).trans b)
  | wait a b c => exact .wait (h1.trans a) b ((sn_led h2).trans c)
  | told a b c d => rw [← h1]; exact .told a ((sn_led h2).trans b) c d

theorem RdS.rd {t R e bf rd l got} (h : RdS t R e bf rd l got) : ∃ a b c d, rd = rdE t R a b c d := by cases h <;> exact ⟨_, _, _, _, rfl⟩
theorem WrS.wr {t o wr l got} (h : WrS t o wr l got) : ∃ a b c d, wr = wrE t a b c d l.closed := by cases h <;> exact ⟨_, _, _, _, rfl⟩

section
variable {K : Contracts} {cn : Canon} {T : Prop} {tk : Nat → Prop} {V : HV} {o e : Nat} {rd wr : End} {s : store} {t : ValType} {R : Rd} {bf : Option Buf} {Mm : List Val → store → Prop} {rcv : List Val}

/-- 두 끝의 모습과 놓인 값 -/
def PipeV (t : ValType) (R : Rd) (V : HV) (o e : Nat) (bf : Option Buf) (rcv : List Val) (Mm : List Val → store → Prop) (l : Led) (V' : HV) (s : store) : Prop :=
  ∃ rd wr got, WrS t o wr l (rcv ++ got) ∧ RdS t R e bf rd l got ∧ V' = two V o e rd wr ∧ Mm got s

theorem buf_rem {f : Buf} {k : Nat} : (f.at t k).remain = f.n - k := rfl
theorem buf_prog {f : Buf} {k : Nat} : (f.at t k).progress = k := rfl

/-- 바깥이 쓰기를 시작한다 -/
theorem copy_wr (hne : o ≠ e) (hD : ∀ f, bf = some f → Dst K t f Mm) {l : Led} {d got vs : List Val} (hr : RdS t R e bf rd l got) (hc : l.closed = false) (hM : Mm got s) (hd : d = rcv ++ got) (hf : ∀ v ∈ vs, Fits AnyH t v) :
    UWP K cn T tk (fun _ V' s' => PipeV t R V o e bf rcv Mm ⟨d, some vs, false, l.seen⟩ V' s') (endCopy e (.host vs 0 vs.length)) (two V o e rd (wrE t (some o) .IDLE none none false)) s := by
  have hr' : RdS t R e bf rd ⟨d, some vs, false, l.seen⟩ got := hr.led hc.symm rfl
  -- 읽는 쪽에 버퍼가 없으면 값을 두고 기다린다
  have nob : rd.buffer = none → UWP K cn T tk (fun _ V' s' => PipeV t R V o e bf rcv Mm ⟨d, some vs, false, l.seen⟩ V' s') (endCopy e (.host vs 0 vs.length)) (two V o e rd (wrE t (some o) .IDLE none none false)) s := by
    intro hb
    unfold endCopy
    refine t_endE (t_modE (t_endO hne ?_))
    rw [hb]
    refine u_tail (t_modE (.ret ⟨rd, _, got, ?_, hr', rfl, hM⟩))
    rw [← hd]
    exact .wait (.inl rfl) hf
  -- 버퍼가 있으면 바로 건넨다
  have go : ∀ (f : Buf) (pd : Option Pending) (st : EndState), bf = some f → rd = rdE t R (some e) st (some (f.at t got.length)) pd → R.own = true → R.sn l = false → st = R.st → got.length ≤ f.n → (got = [] ∨ got.length < f.n) →
      UWP K cn T tk (fun _ V' s' => PipeV t R V o e bf rcv Mm ⟨d, some vs, false, l.seen⟩ V' s') (endCopy e (.host vs 0 vs.length)) (two V o e rd (wrE t (some o) .IDLE none none false)) s := by
    intro f pd st hbf hrd ho hsn hs hn hn'
    subst hs
    subst hrd
    subst hbf
    unfold endCopy
    refine t_endE (t_modE (t_endO hne ?_))
    show UWP K cn T tk _ (Prog.bind (trapIf _) _) _ s
    refine u_trapIf (by simp [wrE]) ?_
    show UWP K cn T tk _ (if (decide (vs.length - 0 > 0) && decide (f.n - got.length > 0)) = true then _ else _) _ s
    split
    · rename_i h1
      have h1 : vs.length > 0 ∧ f.n - got.length > 0 := by simpa using h1
      show UWP K cn T tk _ (Prog.bind (bufferWrite (f.at t got.length) (vs.take (min (vs.length - 0) (f.n - got.length)))) _) _ s
      have hm : (vs.take (min (vs.length - 0) (f.n - got.length))).length = min (vs.length - 0) (f.n - got.length) := by rw [List.length_take]; omega
      generalize hq : min (vs.length - 0) (f.n - got.length) = m at hm ⊢
      refine UWP.bind (UWP.mono ?_ (t_fill (hD f rfl) (vs.take m) got s hM (by omega) (fun v hv => hf v (List.mem_of_mem_take hv))))
      rintro _ _ s1 ⟨rfl, rfl, h2⟩
      rw [hm]
      have hl : (got ++ vs.take m).length = got.length + m := by rw [List.length_append, hm]
      refine t_modO hne (t_notE (t_notO hne ?_))
      have wr1 : WrS t o (wrE t (some o) .COPYING none (some (.stream m)) false) ⟨d, some vs, false, l.seen⟩ (rcv ++ (got ++ vs.take m)) := by
        rw [← List.append_assoc, ← hd]; exact .told (.inl rfl) hf (by omega) (.inl rfl)
      have rd1 : ∀ b, (b = none ∨ (b = some (f.at t (got.length + m)) ∧ (got ++ vs.take m = [] ∨ got.length + m < f.n))) →
          RdS t R e (some f) (rdE t R (some e) R.st b (some (.stream (got.length + m)))) ⟨d, some vs, false, l.seen⟩ (got ++ vs.take m) := by
        intro b hb
        have := RdS.told (t := t) (e := e) (l := ⟨d, some vs, false, l.seen⟩) (got := got ++ vs.take m) (f := f) (b := b) ho ((sn_led rfl).trans hsn) (by omega) (by rw [hl]; exact hb)
        rw [hl] at this; exact this
      show UWP K cn T tk _ (if f.n - (got.length + m) = 0 then _ else _) _ s1
      split
      · refine u_tail (t_modO hne (.ret ⟨_, _, got ++ vs.take m, wr1, rd1 none (.inl rfl), ?_, h2⟩))
        simp only [buf_prog, Nat.zero_add]; subst hq; rfl
      · refine .ret ⟨_, _, got ++ vs.take m, wr1, rd1 (some (f.at t (got.length + m))) (.inr ⟨rfl, .inr (by omega)⟩), ?_, h2⟩
        simp only [buf_prog, Nat.zero_add]; subst hq; rfl
    · rename_i h1
      show UWP K cn T tk _ (if (decide (vs.length - 0 > 0) || (false && _)) = true then _ else _) _ s
      split
      · rename_i h2
        have h3 : 0 < vs.length := by simpa using h2
        have h1 : ¬ (vs.length > 0 ∧ f.n - got.length > 0) := by simpa using h1
        have h4 : got = [] := by
          rcases hn' with h | h
          · exact h
          · exact (h1 ⟨h3, by omega⟩).elim
        subst h4
        refine t_notO hne (t_modO hne (u_tail (t_modE (.ret ⟨_, _, [], ?_, .told (b := none) ho ((sn_led rfl).trans hsn) (Nat.zero_le _) (.inl rfl), rfl, hM⟩))))
        rw [← hd]
        exact .wait (.inl rfl) hf
      · rename_i h2
        have h3 : vs = [] := by
          cases vs with
          | nil => rfl
          | cons => simp at h2
        subst h3
        refine u_tail (t_notE (.ret ⟨_, _, got, ?_, hr', rfl, hM⟩))
        rw [← hd]
        have := WrS.told (t := t) (o := o) (d := d) (b := l.seen) (vs := []) (st := .COPYING) (bf := none) (p := 0) (.inl rfl) hf (Nat.zero_le _) (.inl rfl)
        rw [List.take_nil, List.append_nil] at this; exact this
  cases hr with
  | idle a _ => exact nob rfl
  | shut a _ => rw [hc] at a; cases a
  | done a _ => rw [hc] at a; cases a
  | wait a b c => exact go _ _ _ rfl rfl b c rfl (Nat.zero_le _) (.inl rfl)
  | @told _ f b got h1 h2 h3 h4 =>
    rw [hc] at hr' go nob ⊢
    rcases h4 with rfl | ⟨rfl, h4⟩
    · exact nob rfl
    · exact go f _ _ rfl rfl h1 h2 rfl h3 h4

/-- 성분이 읽기를 시작한다 -/
theorem copy_rd (hne : o ≠ e) {f : Buf} (ho : R.own = true) (hcc : R.cc = false) (hD : Dst K t f Mm) {l : Led} (hw : WrS t o wr l rcv) (hr : RdS t R e none rd l []) (hi : rd.state = .IDLE) (hM : Mm [] s) :
    UWP K cn T tk (fun _ V' s' => PipeV t R V o e (some f) rcv Mm l V' s') (endCopy o (f.at t 0)) (two V o e rd wr) s := by
  have hw' : WrS t o wr l (rcv ++ []) := by rw [List.append_nil]; exact hw
  have hst : R.st = .COPYING := by unfold Rd.st; rw [hcc]; rfl
  cases hr with
  | done => cases hi
  | shut a hsn =>
    unfold endCopy
    refine t_endO hne (t_modO hne (.ret ⟨_, wr, [], hw', ?_, rfl, hM⟩))
    have := RdS.told (t := t) (e := e) (l := l) (got := []) (f := f) (b := none) ho hsn (Nat.zero_le _) (.inl rfl)
    rw [a, hst] at this; exact this
  | idle a hsn =>
    have nob : wr.buffer = none → UWP K cn T tk (fun _ V' s' => PipeV t R V o e (some f) rcv Mm l V' s') (endCopy o (f.at t 0)) (two V o e (rdE t R (some e) .IDLE none none) wr) s := by
      intro hb
      unfold endCopy
      refine t_endO hne (t_modO hne (t_endE ?_))
      rw [hb]
      exact u_tail (t_modO hne (.ret ⟨_, wr, [], hw', by rw [← hst]; exact .wait a ho hsn, rfl, hM⟩))
    -- 쓰는 쪽에 `p`개를 건넨 버퍼가 있다
    have go : ∀ (d vs : List Val) (b : Bool) (pd : Option Pending) (st : EndState) (p : Nat), l = ⟨d, some vs, false, b⟩ → wr = wrE t (some o) st (some (.host (vs.drop p) p vs.length)) pd false → Cp st → (∀ v ∈ vs, Fits AnyH t v) → rcv = d ++ vs.take p → p ≤ vs.length → (p = 0 ∨ p < vs.length) →
        UWP K cn T tk (fun _ V' s' => PipeV t R V o e (some f) rcv Mm l V' s') (endCopy o (f.at t 0)) (two V o e (rdE t R (some e) .IDLE none none) wr) s := by
      intro d vs b pd st p hl hwr hs hfit hrc hp hp'
      subst hl hwr
      unfold endCopy
      refine t_endO hne (t_modO hne (t_endE ?_))
      show UWP K cn T tk _ (Prog.bind (trapIf _) _) _ s
      refine u_trapIf (by simp [wrE]) ?_
      show UWP K cn T tk _ (if (decide (f.n - 0 > 0) && decide (vs.length - p > 0)) = true then _ else _) _ s
      split
      · rename_i h1
        have h1 : f.n > 0 ∧ vs.length - p > 0 := by simpa using h1
        show UWP K cn T tk _ (Prog.bind (bufferWrite (f.at t 0) ((vs.drop p).take (min (f.n - 0) (vs.length - p)))) _) _ s
        have hm : ((vs.drop p).take (min (f.n - 0) (vs.length - p))).length = min (f.n - 0) (vs.length - p) := by rw [List.length_take, List.length_drop]; omega
        generalize hq : min (f.n - 0) (vs.length - p) = m at hm ⊢
        refine UWP.bind (UWP.mono ?_ (t_fill (got := []) hD ((vs.drop p).take m) s hM (by simp only [List.length_nil]; omega) (fun v hv => hfit v (List.mem_of_mem_drop (List.mem_of_mem_take hv)))))
        rintro _ _ s1 ⟨rfl, rfl, h2⟩
        rw [List.nil_append] at h2
        rw [hm, List.length_nil, Nat.zero_add]
        refine t_modE (t_notO hne (t_notE ?_))
        have wr1 : ∀ bf, (bf = none ∨ (bf = some (.host (vs.drop (p + m)) (p + m) vs.length) ∧ (p + m = 0 ∨ p + m < vs.length))) →
            WrS t o (wrE t (some o) st bf (some (.stream (p + m))) false) ⟨d, some vs, false, b⟩ (rcv ++ (vs.drop p).take m) := by
          intro bf hb
          rw [hrc, List.append_assoc, ← List.take_add]; exact .told hs hfit (by omega) hb
        have rd1 : RdS t R e (some f) (rdE t R (some e) .COPYING none (some (.stream m))) ⟨d, some vs, false, b⟩ ((vs.drop p).take m) := by
          have := RdS.told (t := t) (e := e) (l := ⟨d, some vs, false, b⟩) (got := (vs.drop p).take m) (f := f) (b := none) ho hsn (by omega) (.inl rfl)
          rw [hm, hst] at this; exact this
        subst hq
        show UWP K cn T tk _ (if vs.length - (p + min (f.n - 0) (vs.length - p)) = 0 then _ else _) _ s1
        split
        · refine u_tail (t_modE (.ret ⟨_, _, _, wr1 none (.inl rfl), rd1, ?_, h2⟩))
          rfl
        · refine .ret ⟨_, _, _, wr1 _ (.inr ⟨rfl, .inr (by omega)⟩), rd1, ?_, h2⟩
          rw [← List.drop_drop]; rfl
      · rename_i h1
        show UWP K cn T tk _ (if (decide (f.n - 0 > 0) || (true && decide (vs.length - p = 0))) = true then _ else _) _ s
        split
        · rename_i h2
          have h3 : vs.length - p = 0 := by
            simp at h1 h2; omega
          have h4 : p = 0 := by omega
          subst h4
          refine t_notE (t_modE (u_tail (t_modO hne (.ret ⟨_, _, [], ?_, by rw [← hst]; exact .wait rfl ho hsn, rfl, hM⟩))))
          rw [List.append_nil, hrc]
          exact .told (bf := none) hs hfit (Nat.zero_le _) (.inl rfl)
        · refine u_tail (t_notO hne (.ret ⟨_, _, [], hw', ?_, rfl, hM⟩))
          rw [← hst]; exact .told (l := ⟨d, some vs, false, b⟩) (got := []) (b := none) ho hsn (Nat.zero_le _) (.inl rfl)
    cases hw with
    | idle => exact nob rfl
    | shut => cases a
    | @wait d b vs st hs hf => exact go _ vs b _ st 0 rfl rfl hs hf (by simp) (Nat.zero_le _) (.inl rfl)
    | @told d b vs st bf p hs hf hp hb =>
      rcases hb with rfl | ⟨rfl, hb⟩
      · exact nob rfl
      · exact go d vs b _ st p rfl rfl hs hf rfl hp hb

/-- 바깥이 쓰기를 취소한다 -/
theorem cancel_wr (hne : o ≠ e) {l : Led} (hw : WrS t o wr l (rcv ++ got)) (hs : wr.state = .COPYING) (hr : RdS t R e bf rd l got) (hM : Mm got s) :
    (∃ d vs b, l = ⟨d, some vs, false, b⟩) ∧ UWP K cn T tk (fun _ V' s' => PipeV t R V o e bf rcv Mm l V' s') (endCancel e) (two V o e rd wr) s := by
  generalize hc : rcv ++ got = c at hw
  cases hw with
  | idle => cases hs
  | shut => cases hs
  | @wait d b vs st h1 hf =>
    refine ⟨⟨_, _, _, rfl⟩, ?_⟩
    unfold endCancel
    refine t_modE (u_state fun hs0 hr0 => ?_)
    rw [hs_pend hr0 two_e]
    show UWP K cn T tk _ (Prog.bind (getEnd e) _) _ s
    refine t_endE ?_
    show UWP K cn T tk _ (Prog.bind (getEnd o) _) _ s
    refine t_endO hne ?_
    have fin : ∀ g : Bool, UWP K cn T tk (fun _ V' s' => PipeV t R V o e bf rcv Mm ⟨c, some vs, false, b⟩ V' s') (if g = true then notify e 0 else pure ())
        (two V o e rd (wrE t (some o) .CANCELLING_COPY (some (.host vs 0 vs.length)) none false)) s := by
      intro g
      cases g
      · exact .ret ⟨rd, _, got, by rw [hc]; exact .wait (.inr rfl) hf, hr, rfl, hM⟩
      · refine u_tail (t_notE (.ret ⟨rd, _, got, ?_, hr, rfl, hM⟩))
        have := WrS.told (t := t) (o := o) (d := c) (b := b) (vs := vs) (st := .CANCELLING_COPY) (bf := some (.host vs 0 vs.length)) (p := 0) (.inr rfl) hf (Nat.zero_le _) (.inr ⟨rfl, .inl rfl⟩)
        rw [List.take_zero, List.append_nil] at this
        rw [hc]; exact this
    show UWP K cn T tk _ (if (rd.owned || hs0.deterministic) = true then _ else _) _ s
    split
    · exact fin true
    · exact .pick fun n _ => fin (decide (n = 1))
  | @told d b vs st bf' p h1 hf h2 h3 =>
    refine ⟨⟨_, _, _, rfl⟩, ?_⟩
    unfold endCancel
    refine t_modE (u_state fun hs0 hr0 => ?_)
    rw [hs_pend hr0 two_e]
    exact .ret ⟨rd, _, got, by rw [hc]; exact .told (.inr rfl) hf h2 h3, hr, rfl, hM⟩

/-- 바깥이 쓰는 끝을 닫는다 -/
theorem drop_wr (hne : o ≠ e) {d : List Val} {b : Bool} {got : List Val} (hr : RdS t R e bf rd ⟨d, none, false, b⟩ got) (hd : d = rcv ++ got) (hM : Mm got s) :
    UWP K cn T tk (fun _ V' s' => PipeV t R V o e bf rcv Mm ⟨d, none, true, b⟩ V' s') (do endDrop e; modEnd e fun x => { x with dropped := true }) (two V o e rd (wrE t (some o) .IDLE none none false)) s := by
  show UWP K cn T tk _ (Prog.bind (endDrop e) _) _ s
  -- 읽는 끝이 어떻게 되는가
  have fin : ∀ rd', RdS t R e bf rd' ⟨d, none, true, b⟩ got → UWP K cn T tk (fun _ V' s' => PipeV t R V o e bf rcv Mm ⟨d, none, true, b⟩ V' s')
      ((modEnd e fun x => { x with other := none }).bind fun _ => (waitableJoin e none).bind fun _ => modEnd e fun x => { x with dropped := true }) (two V o e rd' (wrE t (some o) .IDLE none none false)) s := by
    intro rd' h
    refine t_modE (u_unjoin two_e rfl (u_tail (t_modE (.ret ⟨rd', _, got, ?_, h, rfl, hM⟩))))
    rw [← hd]; exact .shut
  -- 읽는 끝에 닫힘을 알리는 갈래와 그냥 지나는 갈래
  unfold endDrop
  show UWP K cn T tk _ (Prog.bind (Prog.bind (getEnd e) _) _) _ s
  rw [prog_assoc]
  refine t_endE ?_
  show UWP K cn T tk _ (Prog.bind (Prog.bind (modEnd o _) _) _) _ s
  rw [prog_assoc]
  refine t_modO hne ?_
  show UWP K cn T tk _ (Prog.bind (Prog.bind (getEnd o) _) _) _ s
  rw [prog_assoc]
  refine t_endO hne ?_
  show UWP K cn T tk _ (Prog.bind (Prog.bind getState _) _) _ s
  rw [prog_assoc]
  refine u_state fun hs0 hr0 => ?_
  rw [hs_pend hr0 (two_o hne)]
  have tell : ∀ rd1, RdS t R e bf (End.told rd1 0) ⟨d, none, true, b⟩ got → UWP K cn T tk (fun _ V' s' => PipeV t R V o e bf rcv Mm ⟨d, none, true, b⟩ V' s')
      (((notify o 0).bind fun _ => (modEnd e fun x => { x with other := none }).bind fun _ => waitableJoin e none).bind fun _ => modEnd e fun x => { x with dropped := true }) (two V o e rd1 (wrE t (some o) .IDLE none none false)) s := by
    intro rd1 h
    rw [prog_assoc]; refine t_notO hne ?_
    rw [prog_assoc]; exact fin _ h
  cases hr with
  | shut a => cases a
  | done a => cases a
  | idle _ h => exact tell _ (.shut rfl h)
  | @wait _ f _ h h' =>
    show UWP K cn T tk _ (Prog.bind (if (decide (R.st ≠ .DONE) && !false) = true then _ else _) _) _ s
    rw [if_pos (by unfold Rd.st; split <;> rfl)]
    exact tell (rdE t R none R.st (some (f.at t 0)) none) (RdS.told (l := ⟨d, none, true, b⟩) (got := []) h h' (Nat.zero_le _) (.inr ⟨rfl, .inl rfl⟩))
  | told h1 h2 h3 h4 =>
    show UWP K cn T tk _ (Prog.bind (if (_ && false) = true then _ else _) _) _ s
    rw [Bool.and_false, if_neg (by decide)]
    show UWP K cn T tk _ (Prog.bind (Prog.bind (modEnd e _) _) _) _ s
    rw [prog_assoc]
    exact fin _ (RdS.told (l := ⟨d, none, true, b⟩) h1 h2 h3 h4)

/-- 답에서 옮긴 개수 -/
theorem pay_n {a i : Nat} (h : a < 16) : (a ||| i <<< 4) / 16 = i := by
  rw [Nat.or_comm, Nat.shiftLeft_eq, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt (i := 4) h]; omega

/-- 바깥이 쓰는 끝의 사건을 받는다 -/
theorem take_wr {l : Led} {got : List Val} (hw : WrS t o wr l (rcv ++ got)) (hp : wr.w.pending.isSome = true) (hr : RdS t R e bf rd l got) (hM : Mm got s) :
    ∃ d vs b, l = ⟨d, some vs, false, b⟩ ∧ UWP K cn T tk (fun r V' s' => r.2.2 = [] ∧ r.2.1 / 16 ≤ vs.length ∧ PipeV t R V o e bf rcv Mm ⟨d ++ vs.take (r.2.1 / 16), none, false, b⟩ V' s') (outTake e) (two V o e rd wr) s := by
  generalize hc : rcv ++ got = c at hw
  cases hw with
  | idle => cases hp
  | shut => cases hp
  | wait => cases hp
  | @told d b vs st bf' p h1 hf h2 h3 =>
    refine ⟨_, _, _, rfl, ?_⟩
    unfold outTake
    refine t_endE (t_modE ?_)
    refine u_takeEnd two_e (by unfold End.taken; rfl) ?_
    rw [two_se]
    have hp2 : ∀ a < 16, (a ||| p <<< 4) / 16 ≤ vs.length := fun a h => by rw [pay_n h]; exact h2
    refine .ret ⟨rfl, ?_, rd, _, got, ?_, hr.led rfl rfl, rfl, hM⟩
    · rcases h1 with rfl | rfl
      · exact hp2 0 (by decide)
      · exact hp2 2 (by decide)
    rcases h1 with rfl | rfl
    · show WrS t o _ ⟨d ++ vs.take ((0 ||| p <<< 4) / 16), _, _, _⟩ _
      rw [pay_n (a := 0) (by decide), hc]; exact .idle
    · show WrS t o _ ⟨d ++ vs.take ((2 ||| p <<< 4) / 16), _, _, _⟩ _
      rw [pay_n (a := 2) (by decide), hc]; exact .idle

/-- 바깥이 아직 제가 쥔 읽는 끝에서 닫힘을 본다 -/
theorem take_rd (hne : o ≠ e) {l : Led} {got : List Val} (hw : WrS t o wr l (rcv ++ got)) (hp : rd.w.pending.isSome = true) (hr : RdS t R e bf rd l got) (ho : R.own = false) (hpm : R.pm = false) (hM : Mm got s) :
    ∃ d, l = ⟨d, none, true, false⟩ ∧ UWP K cn T tk (fun r V' s' => r.2.2 = [] ∧ PipeV t R V o e bf rcv Mm ⟨d, none, true, true⟩ V' s') (outTake o) (two V o e rd wr) s := by
  cases hr with
  | idle => cases hp
  | done => cases hp
  | wait => cases hp
  | told h => rw [ho] at h; cases h
  | shut a b =>
    generalize hc : rcv ++ [] = c at hw
    cases hw with
    | idle => cases a
    | wait => cases a
    | told => cases a
    | @shut d b' =>
      have hb : b' = false := by unfold Rd.sn at b; rw [ho, hpm] at b; exact b
      subst hb
      refine ⟨_, rfl, ?_⟩
      unfold outTake
      refine t_endO hne (t_modO hne ?_)
      refine u_takeEnd (two_o hne) (by unfold End.taken; rfl) ?_
      rw [two_so hne]
      refine .ret ⟨rfl, _, wrE t none .IDLE none none true, [], ?_, .done rfl (by unfold Rd.sn; rw [ho, hpm]; rfl), rfl, hM⟩
      rw [hc]; exact .shut

end

theorem fits_rep {P : StringHint → Prop} {t : ValType} : ∀ {vs : List Val}, FitsL P (List.replicate vs.length t) vs → ∀ v ∈ vs, Fits P t v
  | [], _ => fun _ h => by cases h
  | x :: xs, h => fun v hv => by
    rcases List.mem_cons.mp hv with rfl | hv
    · exact h.1
    · exact fits_rep (vs := xs) h.2 v hv

/-- 스트림 하나가 살아 있는 세상: 기준 세상 `Wb`에 두 끝을 얹은 것 -/
def Pipe {C : RSpec} {G : Type} [Sy G] (st : Led → C.W) (t : ValType) (R : Rd) (Wb : CW C G) (o e : Nat) (bf : Option Buf) (rcv : List Val) (Mm : List Val → store → Prop) (W : CW C G) (s : store) : Prop :=
  ∃ l V', PipeV t R Wb.V o e bf rcv Mm l V' s ∧ W = { Wb with w := st l, V := V' }

theorem rdE_out {t R a b c d} : (rdE t R a b c d).outside = !R.own := by simp [rdE, End.outside]

/-- 바깥이 스트림으로 할 수 있는 모든 일이 `Pipe`를 지킨다 -/
theorem pipe_ends {E : Env0} {K : Contracts} {G : Type} [Sy G] {st : Led → E.C.W} {t : ValType} {R : Rd} {Wb : CW E.C G} {o e : Nat} {bf : Option Buf} {rcv : List Val} {Mm : List Val → store → Prop}
    (hne : o ≠ e) (hpm : R.pm = true → ∃ u, o ∈ Wb.V.pr u) (hS : Src E.C o e st) (hD : ∀ f, bf = some f → Dst K t f Mm) (ht : ∀ n, PlainTs (List.replicate n t) = true) (hrm : ∀ l, Wb.nt < TMAX ∨ E.C.ok (st l) .trap)
    (hq : ∀ u x, u ≠ o → u ≠ e → Wb.V.ob u = some (.send x) → x.outside = false) : EMoves E K (Pipe st t R Wb o e bf rcv Mm) where
  new W s a b c h h1 := by obtain ⟨l, V', -, rfl⟩ := h; exact (hS.noNew _ _ _ _ _ h1).elim
  copy W s u x b ev h h1 h2 hz h3 h4 h5 := by
    obtain ⟨l, V', ⟨rd, wr, got, hw, hr, rfl, hM⟩, rfl⟩ := h
    dsimp only at h1 h4 h5
    by_cases hu : u = o
    · subst hu
      rw [two_o hne] at h1; cases h1
      obtain ⟨_, _, _, _, rfl⟩ := hr.rd
      rcases h4 with ⟨h, -⟩ | ⟨-, k, -, -, rfl⟩
      · cases h
      · exact (hS.noRead _ _ h5).elim
    by_cases hu' : u = e
    · subst hu'
      rw [two_e] at h1; cases h1
      rcases h4 with ⟨-, vs, -, hv, rfl, rfl⟩ | ⟨h, -⟩
      · have hfit : ∀ v ∈ vs, Fits AnyH t v := by
          obtain ⟨_, _, _, _, rfl⟩ := hw.wr
          obtain ⟨hs, -, hv⟩ := hv
          exact fits_rep (given_fits hv (ht _))
        generalize hd : rcv ++ got = d at hw
        cases hw with
        | @idle d b =>
          refine ⟨by dsimp only; rw [hS.write]; exact hrm _, ?_⟩
          dsimp only
          rw [hS.write]
          exact (copy_wr hne hD hr rfl hM hd.symm hfit).mono fun _ V' s' h => ⟨_, V', h, rfl⟩
        | shut => cases h2
        | wait h => cases h3; rcases h with h | h <;> cases h
        | told h => cases h3; rcases h with h | h <;> cases h
      · obtain ⟨_, _, _, _, rfl⟩ := hw.wr; cases h
    · rw [two_ne hu hu'] at h1; rw [hq _ _ hu hu' h1] at h2; cases h2
  cancel W s u x h h1 h2 hz h3 h5 := by
    obtain ⟨l, V', ⟨rd, wr, got, hw, hr, rfl, hM⟩, rfl⟩ := h
    dsimp only at h1 h5
    by_cases hu : u = o
    · subst hu
      rw [two_o hne] at h1; cases h1
      cases hr with
      | idle => cases h3
      | shut => cases h3
      | done => cases h3
      | wait _ h _ => rw [rdE_out, h] at h2; cases h2
      | told h => rw [rdE_out, h] at h2; cases h2
    by_cases hu' : u = e
    · subst hu'
      rw [two_e] at h1; cases h1
      obtain ⟨⟨d, vs, b, rfl⟩, h⟩ := cancel_wr (K := K) (cn := defaultCanon) (T := E.C.ok (E.C.next (st l) (.cancelCopy u)) .trap) (tk := fun _ => False) (V := Wb.V) hne hw h3 hr hM
      refine ⟨by dsimp only; rw [hS.cancel]; exact hrm _, ?_⟩
      refine h.mono fun _ V' s' h => ⟨_, V', h, ?_⟩
      dsimp only; rw [hS.cancel]
    · rw [two_ne hu hu'] at h1; rw [hq _ _ hu hu' h1] at h2; cases h2
  drop W s u x h h1 h2 hz h3 h4 h5 := by
    obtain ⟨l, V', ⟨rd, wr, got, hw, hr, rfl, hM⟩, rfl⟩ := h
    dsimp only at h1 h5
    by_cases hu : u = o
    · subst hu; exact (hS.noDrop _ h5).elim
    by_cases hu' : u = e
    · subst hu'
      rw [two_e] at h1; cases h1
      generalize hd : rcv ++ got = d at hw
      cases hw with
      | @idle d b =>
        refine ⟨by dsimp only; rw [hS.drop]; exact hrm _, ?_⟩
        dsimp only
        rw [hS.drop]
        exact (drop_wr hne hr hd.symm hM).mono fun _ V' s' h => ⟨_, V', h, rfl⟩
      | shut => cases h2
      | wait h => exact h.elim (fun h => (h3 h).elim) fun h => (h4 h).elim
      | told h => exact h.elim (fun h => (h3 h).elim) fun h => (h4 h).elim
    · rw [two_ne hu hu'] at h1; rw [hq _ _ hu hu' h1] at h2; cases h2
  take W s u x h h1 h2 hz h3 := by
    obtain ⟨l, V', ⟨rd, wr, got, hw, hr, rfl, hM⟩, rfl⟩ := h
    dsimp only at h1 ⊢
    refine ⟨hrm _, ?_⟩
    by_cases hu : u = o
    · subst hu
      rw [two_o hne] at h1; cases h1
      obtain ⟨_, _, _, _, he⟩ := hr.rd
      have ho : R.own = false := by rw [he, rdE_out] at h2; simpa using h2
      obtain ⟨d, rfl, h⟩ := take_rd (K := K) (cn := defaultCanon) (T := E.C.ok (st l) .trap) (tk := fun _ => False) (V := Wb.V) hne hw h3 hr ho (by cases hq : R.pm <;> first | rfl | (obtain ⟨u', hu'⟩ := hpm hq; exact (hz u' hu').elim)) hM
      refine h.mono ?_
      rintro ⟨c, p, g⟩ V' s' ⟨rfl, h⟩
      exact ⟨(hS.seen _ _ _).1, _, V', h, by dsimp only; rw [(hS.seen _ _ _).2]⟩
    by_cases hu' : u = e
    · subst hu'
      rw [two_e] at h1; cases h1
      obtain ⟨d, vs, b, rfl, h⟩ := take_wr (K := K) (cn := defaultCanon) (T := E.C.ok (st l) .trap) (tk := fun _ => False) (V := Wb.V) hw h3 hr hM
      refine h.mono ?_
      rintro ⟨c, p, g⟩ V' s' ⟨rfl, hl, h⟩
      exact ⟨(hS.copied _ _ _ _ _ hl).1, _, V', h, by dsimp only; rw [(hS.copied _ _ _ _ _ hl).2]⟩
    · rw [two_ne hu hu'] at h1; rw [hq _ _ hu hu' h1] at h2; cases h2

/-- 진행 중인 import가 없으면 바깥 차례 전체가 `Pipe`를 지킨다 -/
theorem pipe_moves {E : Env0} {K : Contracts} {G : Type} [Sy G] {st : Led → E.C.W} {t : ValType} {R : Rd} {Wb : CW E.C G} {o e : Nat} {bf : Option Buf} {rcv : List Val} {Mm : List Val → store → Prop}
    (hne : o ≠ e) (hpm : R.pm = true → ∃ u, o ∈ Wb.V.pr u) (hS : Src E.C o e st) (hD : ∀ f, bf = some f → Dst K t f Mm) (ht : ∀ n, PlainTs (List.replicate n t) = true) (hrm : ∀ l, Wb.nt < TMAX ∨ E.C.ok (st l) .trap)
    (hq : ∀ u x, u ≠ o → u ≠ e → Wb.V.ob u = some (.send x) → x.outside = false) (hq1 : ∀ u x, Wb.V.ob u = some (.subtask x) → x.state.resolved = true) : Moves E K (Pipe st t R Wb o e bf rcv Mm) := by
  have sub : ∀ W s, Pipe st t R Wb o e bf rcv Mm W s → ∀ u x, W.V.ob u = some (.subtask x) → x.state.resolved = true := by
    rintro W s ⟨l, V', ⟨rd, wr, got, -, -, rfl, -⟩, rfl⟩ u x h
    by_cases hu : u = o
    · subst hu; rw [show (two Wb.V u e rd wr).ob u = _ from two_o hne] at h; cases h
    by_cases hu' : u = e
    · subst hu'; rw [show (two Wb.V o u rd wr).ob u = _ from two_e] at h; cases h
    · exact hq1 u x (by rw [← h]; exact (two_ne hu hu').symm)
  refine ⟨fun W s u x h h1 h2 => ?_, fun W s u x rs h h1 h2 => ?_, fun W s v u h h1 => ?_, fun W s u x h h1 h2 h3 => ?_, pipe_ends hne hpm hS hD ht hrm hq⟩
  · have := sub W s h u x h1; rw [h2] at this; cases this
  · have := sub W s h u x h1; rw [h2] at this; cases this
  · obtain ⟨l, V', -, rfl⟩ := h; exact (hS.noErr _ _ _ h1).elim
  · rw [sub W s h u x h1] at h3; cases h3

/-! ## 성분이 스트림을 쓴다 -/

/-- 읽기 하나가 끝난 뒤의 읽는 끝 -/
def Rd.next (R : Rd) (l : Led) : Rd := { R with fin := l.closed, cc := false }
/-- 읽기의 답에 붙는 까닭: 0은 마침, 1은 닫힘, 2는 취소 -/
def Rd.code (R : Rd) (l : Led) : Nat := if l.closed then 1 else if R.cc then 2 else 0

section
variable {K : Contracts} {cn : Canon} {T : Prop} {tk : Nat → Prop} {β : Type} {V : HV} {s : store}

theorem u_size {m : moduleinst} (hm : m.MEMS[0]? = some 0) {Q : β → HV → store → Prop} {k : Nat → Prog β} (h : UWP K cn T tk Q (k (mlen s m)) V s) : UWP K cn T tk Q (.size 0 k) V s := by
  refine .size ?_
  rintro n ⟨-, mi, h1, -, h2⟩
  rw [mem0_bytes hm h1, h2] at h; exact h

theorem u_guest {m : moduleinst} (hm : m.MEMS[0]? = some 0) {t : ValType} {c : Canon} {cx : Opts} {ptr n : Nat} (hz : cx.mem = 0) (h1 : n ≤ TABLE_MAX_LENGTH) (h2 : ptr = alignTo ptr (alignment cx t))
    (h3 : ptr + n * elemSize cx t ≤ mlen s m) {Q : β → HV → store → Prop} {k : Buffer → Prog β} (h : UWP K cn T tk Q (k (Buf.at ⟨c, cx, ptr, n⟩ t 0)) V s) :
    UWP K cn T tk Q ((guestBuffer (some t) c cx ptr n).bind k) V s := by
  unfold guestBuffer
  show UWP K cn T tk Q (Prog.bind (Prog.bind (trapIf _) _) k) V s
  rw [prog_assoc]
  refine u_trapIf (Nat.not_lt.mpr h1) ?_
  show UWP K cn T tk Q (Prog.bind (Prog.bind (trapIf _) _) k) V s
  rw [prog_assoc]
  refine u_trapIf (by simpa using h2) ?_
  unfold memLen
  rw [hz]
  refine u_size hm ?_
  show UWP K cn T tk Q (Prog.bind (Prog.bind (trapIf _) _) k) V s
  rw [prog_assoc]
  refine u_trapIf (Nat.not_lt.mpr h3) ?_
  unfold Buf.at at h
  simp only [Nat.zero_mul, Nat.add_zero] at h
  exact h
end

section
variable {t : ValType} {o e : Nat} {R : Rd} {rcv : List Val} {Mm : List Val → store → Prop} {l : Led} {V : HV} {s : store}

/-- 읽는 쪽의 뜻만 바꾼다: 끝이 닫힘을 보았는가가 그대로면 된다 -/
theorem RdS.recast {R' : Rd} {rd : End} {got : List Val} (h : RdS t R e none rd l got) (h1 : R'.sn l = R.sn l) : got = [] ∧ ∃ a b c d, rd = rdE t R a b c d ∧ RdS t R' e none (rdE t R' a b c d) l [] := by
  cases h with
  | idle a b => exact ⟨rfl, _, _, _, _, rfl, .idle a (h1.trans b)⟩
  | shut a b => exact ⟨rfl, _, _, _, _, rfl, .shut a (h1.trans b)⟩
  | done a b => exact ⟨rfl, _, _, _, _, rfl, .done a (h1.trans b)⟩

/-- 스트림이나 퓨처의 끝에서 사건을 받는다 -/
theorem take_end {T : Prop} {tk : Nat → Prop} {x y : End} {ev : Nat × Nat × Nat} {Q : Nat × Nat × Nat → HV → Prop} (h : V.ob o = some (.send x)) (hp : x.w.pending.isSome = true) (ht : x.taken = some (ev, y))
    (h1 : Q ev { V with ob := upd V.ob o (some (.send y)) }) : TakeEv V T tk o Q := by
  unfold TakeEv
  rw [h]
  dsimp only
  cases hq : x.w.pending with
  | none => trivial
  | some p => dsimp only; rw [ht]; exact h1

/-- 읽는 끝의 사건을 성분이 받는다 -/
theorem take_told (hne : o ≠ e) {T : Prop} {tk : Nat → Prop} {n : Nat} {wr : End} {b : Option Buffer} {got : List Val} (hw : WrS t o wr l (rcv ++ got)) (ho : R.own = true) (hn : got.length ≤ n) (hM : Mm got s) {Q : Nat × Nat × Nat → HV → Prop}
    (hk : ∀ V', PipeV t (R.next l) V o e none (rcv ++ got) (fun _ s => Mm got s) l V' s → got.length ≤ n → Q (EventCode.STREAM_READ, R.ix.getD 0, R.code l ||| got.length <<< 4) V') :
    TakeEv (two V o e (rdE t R (if l.closed then none else some e) R.st b (some (.stream got.length))) wr) T tk o Q := by
  have hs : (R.next l).sn l = l.closed := by unfold Rd.sn Rd.next; dsimp only; rw [ho]; rfl
  have fin : ∀ (oth : Option Nat) (st : EndState), RdS t (R.next l) e none (rdE t (R.next l) oth st none none) l [] →
      Q (EventCode.STREAM_READ, R.ix.getD 0, R.code l ||| got.length <<< 4) (two V o e (rdE t (R.next l) oth st none none) wr) := fun oth st h =>
    hk _ ⟨_, wr, [], by rw [List.append_nil]; exact hw, h, rfl, hM⟩ hn
  cases hc : l.closed with
  | true =>
    have h := fin none .DONE (.done hc (hs.trans hc))
    unfold Rd.code at h
    rw [hc, if_pos rfl] at h
    refine take_end (two_o hne) rfl (by unfold End.taken; rfl) ?_
    rw [two_so hne]
    exact h
  | false =>
    have h := fin (some e) .IDLE (.idle hc (hs.trans hc))
    unfold Rd.code at h
    rw [hc, if_neg (by decide)] at h
    cases hcc : R.cc with
    | true =>
      rw [hcc, if_pos rfl] at h
      have hst : R.st = .CANCELLING_COPY := by unfold Rd.st; rw [hcc]; rfl
      rw [hst]
      refine take_end (two_o hne) rfl (by unfold End.taken; rfl) ?_
      rw [two_so hne]
      exact h
    | false =>
      rw [hcc, if_neg (by decide)] at h
      have hst : R.st = .COPYING := by unfold Rd.st; rw [hcc]; rfl
      rw [hst]
      refine take_end (two_o hne) rfl (by unfold End.taken; rfl) ?_
      rw [two_so hne]
      exact h
end

section
variable {E : Env0} {K : Contracts} {G : Type} {I : CW E.C (WT G) → store → Prop} {st : Led → E.C.W} {t : ValType} {R : Rd} {Wb : CW E.C (WT G)} {o e : Nat} {rcv : List Val} {Mm : List Val → store → Prop}
variable {r : CS} {s : store} {Q : AnsP E.C G} {cn : Canon} {f : Buf}

/-- 읽기를 시작하는 앞부분 -/
theorem read_prog {T : Prop} {tk : Nat → Prop} {V0 : HV} (h0 : E.mi.MEMS[0]? = some 0) (hne : o ≠ e) (hbq : ValType.beqOpt (some t) (some t) = true) (ho : R.own = true) (hfin : R.fin = false) (hcc : R.cc = false)
    {c : Canon} (hws : R.ws = none ∨ c.cx.async_ = true) {i ptr n : Nat} {a b d : CoreValType} (hh : V0.hd i = some o)
    (hz : c.cx.mem = 0) (h1 : n ≤ TABLE_MAX_LENGTH) (h2 : ptr = alignTo ptr (alignment { c.cx with direction := .lower } t)) (h3 : ptr + n * elemSize { c.cx with direction := .lower } t ≤ mlen s E.mi)
    {M0 : List Val → store → Prop} {l : Led} {V : HV} (hP : PipeV t R V0 o e none rcv M0 l V s) (hM : Mm [] s) (hD : Dst K t ⟨c, { c.cx with direction := .lower }, ptr, n⟩ Mm) :
    UWP K cn T tk (fun u V' s' => u = o ∧ PipeV t R V0 o e (some ⟨c, { c.cx with direction := .lower }, ptr, n⟩) rcv Mm l V' s') (copyP true true (some t) c [(a, i), (b, ptr), (d, n)]) V s := by
  obtain ⟨rd, wr, got, g1, g2, rfl, -⟩ := hP
  obtain ⟨rfl, oth, st0, bb, pd, rfl, -⟩ := g2.recast (R' := R) rfl
  rw [List.append_nil] at g1
  have hsn : R.sn l = false := by unfold Rd.sn; rw [ho, hfin]; rfl
  have hidle : st0 = .IDLE := by
    generalize hx : rdE t R oth st0 bb pd = x at g2
    cases g2 with
    | idle => exact (congrArg End.state hx)
    | shut => exact (congrArg End.state hx)
    | done _ h => rw [hsn] at h; cases h
  subst hidle
  unfold copyP
  refine u_arg (t := a) (v := i) rfl (u_hget (V := two V0 o e (rdE t R oth .IDLE bb pd) wr) (o := o) hh (t_endO hne ?_))
  unfold checkEnd
  refine u_trapIf (by simp [rdE, hbq]) (u_trapIf (by simp [rdE]) (u_trapIf ?_ ?_))
  · rcases hws with h | h <;> simp [rdE, h]
  refine u_arg (t := b) (v := ptr) rfl ?_
  refine UWP.bind (?_ : UWP K cn T tk _ (arg [(a, i), (b, ptr), (d, n)] 2) _ s)
  unfold arg
  refine .ret ?_
  show UWP K cn T tk _ (Prog.bind (guestBuffer (some t) c { c.cx with direction := .lower } ptr n) fun b => (endCopy o b).bind fun _ => .ret o) _ s
  refine u_guest (cx := { c.cx with direction := .lower }) (hz := (show ({ c.cx with direction := .lower } : Opts).mem = 0 from hz)) h0 h1 h2 h3 ?_
  refine UWP.bind (UWP.mono ?_ (copy_rd (f := ⟨c, { c.cx with direction := .lower }, ptr, n⟩) hne ho hcc hD g1 g2 rfl hM))
  exact fun _ V' s' h => .ret ⟨rfl, h⟩

/-- 읽기를 마치고 이어 갈 것 -/
def Cont (Q : AnsP E.C G) (st : Led → E.C.W) (t : ValType) (R : Rd) (o e : Nat) (n : Nat) (rcv : List Val) (Mm : List Val → store → Prop) (r : CS) (Wb : CW E.C (WT G)) : Prop :=
  ∀ l got V' s', PipeV t (R.next l) Wb.V o e none (rcv ++ got) (fun _ s => Mm got s) l V' s' → got.length ≤ n → Q [(.i32, R.code l ||| got.length <<< 4)] r { Wb with w := st l, V := V' } s'

/-- 읽기를 시작한 뒤: 사건이 있으면 받고, 없으면 비동기는 `BLOCKED`, 동기는 기다린다 -/
theorem pipe_fin (hne : o ≠ e) (ho : R.own = true) (hsw : R.sw = false) {as : Bool} {W : CW E.C (WT G)} (h : Pipe st t R Wb o e (some f) rcv Mm W s) (hk : Cont Q st t R o e f.n rcv Mm r Wb)
    (hw : if as = true then ∀ W s, Pipe st t R Wb o e (some f) rcv Mm W s → Q [(.i32, BLOCKED)] r W s
      else (r.ex.ft.async_ = true ∨ K.syn) ∧ ∃ g, (∀ W s, Pipe st t { R with sw := true } { Wb with L := upd Wb.L r.a (some ⟨g, r, .on (.waitable o)⟩) } o e (some f) rcv Mm W s → I W s) ∧
        ∀ W s, I W s → W.L r.a = some ⟨g, r, .on (.waitable o)⟩ → ∃ Wb', Pipe st t { R with sw := true } Wb' o e (some f) rcv Mm W s ∧ Cont Q st t R o e f.n rcv Mm r { Wb' with L := upd Wb'.L r.a none }) :
    EndFin E K I as o r W s Q := by
  have h0 := h
  obtain ⟨l, V', ⟨rd, wr, got, h1, h2, rfl, h4⟩, rfl⟩ := h
  refine ⟨rd, two_o hne, ?_⟩
  cases h2 with
  | told a b c d =>
    show if true = true then _ else _
    rw [if_pos rfl]
    exact take_told hne h1 a c h4 fun V' h5 h6 => hk _ _ _ _ h5 h6
  | wait a b c =>
    rw [if_neg (by simp [rdE])]
    cases as with
    | true => exact hw _ _ h0
    | false =>
      obtain ⟨a1, g, a2, a3⟩ := hw
      rw [if_neg (by decide)]
      refine ⟨a1, g, a2 _ _ ⟨l, _, ⟨_, wr, [], h1, .wait a b c, rfl, h4⟩, ?_⟩, fun W' s' b1 b2 => ?_⟩
      · dsimp only [HV.setO]; rw [two_so hne]; rfl
      · obtain ⟨Wb', ⟨l', V', ⟨rd', wr', got', c1, c2, rfl, c4⟩, rfl⟩, b4⟩ := a3 _ _ b1 b2
        refine ⟨rd', two_o hne, fun hp => ?_⟩
        cases c2 with
        | wait => cases hp
        | told d1 d2 d3 d4 =>
          unfold EndTake
          dsimp only [HV.setO]
          rw [two_so hne]
          have hR : ({ ({ R with sw := true } : Rd) with sw := false } : Rd) = R := by cases R; dsimp only at hsw; subst hsw; rfl
          rw [show ∀ bb : Option Buffer, ({ rdE t { R with sw := true } (if l'.closed = true then none else some e) (Rd.st { R with sw := true }) bb (some (.stream got'.length)) with
            w := { (rdE t { R with sw := true } (if l'.closed = true then none else some e) (Rd.st { R with sw := true }) bb (some (.stream got'.length))).w with hasSyncWaiter := false } } : End) =
              rdE t { ({ R with sw := true } : Rd) with sw := false } (if l'.closed = true then none else some e) R.st bb (some (.stream got'.length)) from fun _ => rfl, hR]
          exact take_told (R := R) (V := Wb'.V) hne c1 ho d3 c4 fun V' h5 h6 => b4 _ _ _ _ h5 h6

/-- **`stream.read`** -/
theorem pipe_read (h0 : E.mi.MEMS[0]? = some 0) (hne : o ≠ e) (hS : Src E.C o e st) (ht : ∀ n, PlainTs (List.replicate n t) = true) (hbq : ValType.beqOpt (some t) (some t) = true) (hrm : ∀ l, Wb.nt < TMAX ∨ E.C.ok (st l) .trap)
    (hq : ∀ u x, u ≠ o → u ≠ e → Wb.V.ob u = some (.send x) → x.outside = false) (hq1 : ∀ u x, Wb.V.ob u = some (.subtask x) → x.state.resolved = true)
    (ho : R.own = true) (hfin : R.fin = false) (hcc : R.cc = false) (hsw : R.sw = false) (hpm : R.pm = false) {c : Canon} (hws : R.ws = none ∨ c.cx.async_ = true) {i ptr n : Nat} {a b d : CoreValType} (hh : Wb.V.hd i = some o)
    (hz : c.cx.mem = 0) (h1 : n ≤ TABLE_MAX_LENGTH) (h2 : ptr = alignTo ptr (alignment { c.cx with direction := .lower } t)) (h3 : ptr + n * elemSize { c.cx with direction := .lower } t ≤ mlen s E.mi)
    {M0 : List Val → store → Prop} {l : Led} {V : HV} (hP : PipeV t R Wb.V o e none rcv M0 l V s) (hM : Mm [] s) (hD : Dst K t ⟨c, { c.cx with direction := .lower }, ptr, n⟩ Mm)
    (hk : Cont Q st t R o e n rcv Mm r Wb)
    (hw : let f : Buf := ⟨c, { c.cx with direction := .lower }, ptr, n⟩
      if c.cx.async_ = true then ∀ W s, Pipe st t R Wb o e (some f) rcv Mm W s → Q [(.i32, BLOCKED)] r W s
      else (r.ex.ft.async_ = true ∨ K.syn) ∧ ∃ g, (∀ W s, Pipe st t { R with sw := true } { Wb with L := upd Wb.L r.a (some ⟨g, r, .on (.waitable o)⟩) } o e (some f) rcv Mm W s → I W s) ∧
        ∀ W s, I W s → W.L r.a = some ⟨g, r, .on (.waitable o)⟩ → ∃ Wb', Pipe st t { R with sw := true } Wb' o e (some f) rcv Mm W s ∧ Cont Q st t R o e n rcv Mm r { Wb' with L := upd Wb'.L r.a none }) :
    CopyOk E K I cn true true (some t) c [(a, i), (b, ptr), (d, n)] r { Wb with w := st l, V := V } s Q := by
  refine ⟨hrm _, (read_prog h0 hne hbq ho hfin hcc hws hh hz h1 h2 h3 hP hM hD).mono ?_⟩
  rintro _ V' s' ⟨rfl, h⟩
  exact ⟨_, pipe_moves (Wb := Wb) (st := st) (rcv := rcv) hne (by rw [hpm]; rintro ⟨⟩) hS (by rintro _ ⟨⟩; exact hD) ht hrm hq hq1, ⟨l, V', h, rfl⟩, fun W2 s2 h => pipe_fin hne ho hsw h hk hw⟩

/-- **동기로 부른 `stream.read`**: 기다리는 동안의 불변식 `I`를 세울 수 있고(`hin`), 깨어나면 같은 그림을 되찾는다(`hout`) -/
theorem pipe_read_wait (h0 : E.mi.MEMS[0]? = some 0) (hne : o ≠ e) (hS : Src E.C o e st) (ht : ∀ n, PlainTs (List.replicate n t) = true) (hbq : ValType.beqOpt (some t) (some t) = true) (hrm : ∀ l, Wb.nt < TMAX ∨ E.C.ok (st l) .trap)
    (hq : ∀ u x, u ≠ o → u ≠ e → Wb.V.ob u = some (.send x) → x.outside = false) (hq1 : ∀ u x, Wb.V.ob u = some (.subtask x) → x.state.resolved = true)
    (ho : R.own = true) (hfin : R.fin = false) (hcc : R.cc = false) (hsw : R.sw = false) (hpm : R.pm = false) {c : Canon} (has : c.cx.async_ = false) (hws : R.ws = none) {i ptr n : Nat} {a b d : CoreValType} (hh : Wb.V.hd i = some o)
    (hz : c.cx.mem = 0) (h1 : n ≤ TABLE_MAX_LENGTH) (h2 : ptr = alignTo ptr (alignment { c.cx with direction := .lower } t)) (h3 : ptr + n * elemSize { c.cx with direction := .lower } t ≤ mlen s E.mi)
    {M0 : List Val → store → Prop} {l : Led} {V : HV} (hP : PipeV t R Wb.V o e none rcv M0 l V s) (hM : Mm [] s) (hD : Dst K t ⟨c, { c.cx with direction := .lower }, ptr, n⟩ Mm)
    (hea : r.ex.ft.async_ = true ∨ K.syn) (hL : Wb.L r.a = none) (g : G)
    (hin : ∀ W s, Pipe st t { R with sw := true } { Wb with L := upd Wb.L r.a (some ⟨g, r, .on (.waitable o)⟩) } o e (some ⟨c, { c.cx with direction := .lower }, ptr, n⟩) rcv Mm W s → I W s)
    (hout : ∀ W s, I W s → W.L r.a = some ⟨g, r, .on (.waitable o)⟩ → Pipe st t { R with sw := true } { Wb with L := upd Wb.L r.a (some ⟨g, r, .on (.waitable o)⟩) } o e (some ⟨c, { c.cx with direction := .lower }, ptr, n⟩) rcv Mm W s)
    (hk : Cont Q st t R o e n rcv Mm r Wb) :
    CopyOk E K I cn true true (some t) c [(a, i), (b, ptr), (d, n)] r { Wb with w := st l, V := V } s Q := by
  refine pipe_read h0 hne hS ht hbq hrm hq hq1 ho hfin hcc hsw hpm (.inl hws) hh hz h1 h2 h3 hP hM hD hk ?_
  dsimp only
  rw [if_neg (by rw [has]; decide)]
  refine ⟨hea, g, hin, fun W s h4 h5 => ⟨_, hout W s h4 h5, ?_⟩⟩
  have e1 : upd (upd Wb.L r.a (some ⟨g, r, .on (.waitable o)⟩)) r.a none = Wb.L := by
    funext j; simp only [upd]; split
    · rename_i h; rw [h, hL]
    · rfl
  dsimp only
  rw [e1]
  exact hk

/-- **`stream.drop-readable`**: 닫힘을 본 뒤 -/
theorem pipe_drop (hne : o ≠ e) (hS : Src E.C o e st) (ht : ∀ n, PlainTs (List.replicate n t) = true) (hbq : ValType.beqOpt (some t) (some t) = true) (hrm : ∀ l, Wb.nt < TMAX ∨ E.C.ok (st l) .trap)
    (hq : ∀ u x, u ≠ o → u ≠ e → Wb.V.ob u = some (.send x) → x.outside = false) (hq1 : ∀ u x, Wb.V.ob u = some (.subtask x) → x.state.resolved = true)
    (ho : R.own = true) (hfin : R.fin = true) (hpm : R.pm = false) (hws : R.ws = none) {i : Nat} {a : CoreValType} (hh : Wb.V.hd i = some o) {l : Led} {V : HV} (hP : PipeV t R Wb.V o e none rcv Mm l V s)
    (hk : ∀ W s, Pipe st t R { Wb with V := { Wb.V with hd := upd Wb.V.hd i none, n := Wb.V.n - 1 } } o e none rcv Mm W s → Q [] r W s) :
    DropEndOk E K cn true true (some t) [(a, i)] r { Wb with w := st l, V := V } s Q := by
  obtain ⟨rd, wr, got, g1, g2, rfl, g4⟩ := hP
  have hsn : R.sn l = true := by unfold Rd.sn; rw [ho, hfin]; rfl
  refine ⟨hrm _, ?_⟩
  unfold dropEndP
  refine u_arg (t := a) (v := i) rfl (u_hrem (V := two Wb.V o e rd wr) (o := o) hh ?_)
  show UWP K cn _ _ _ _ (two { Wb.V with hd := upd Wb.V.hd i none, n := Wb.V.n - 1 } o e rd wr) _
  cases g2 with
  | idle _ h => rw [hsn] at h; cases h
  | shut _ h => rw [hsn] at h; cases h
  | done g5 g6 =>
    refine t_endO hne ?_
    unfold checkEnd
    refine u_trapIf (by simp [rdE, hbq]) (u_trapIf (by simp [rdE]) (u_trapIf (by simp) ?_))
    unfold endDrop
    refine t_endO hne (u_tail (u_unjoin (two_o hne) hws ?_))
    refine .ret ⟨_, pipe_moves (Wb := { Wb with V := { Wb.V with hd := upd Wb.V.hd i none, n := Wb.V.n - 1 } }) (st := st) (rcv := rcv) (Mm := Mm) (R := R) (bf := none) hne (by rw [hpm]; rintro ⟨⟩) hS (by rintro _ ⟨⟩) ht hrm hq hq1,
      ⟨l, _, ⟨_, wr, [], g1, .done g5 g6, rfl, g4⟩, rfl⟩, hk⟩
end

end Jeongbon.Assemble.React
