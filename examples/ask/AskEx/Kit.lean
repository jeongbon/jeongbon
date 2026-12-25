import AskEx.Spec
import Jeongbon.Tool.Co
import Jeongbon.Assemble.ReactNA

/-! # ask의 불변식

자는 호출마다 자리 하나를 쓴다. 공유 상태 `D`는 기다리는 채널(바깥 쪽 끝의 번호)마다 그 자리에 무엇이 적혀 있는지를 말한다. -/

namespace AskEx
open Jeongbon Jeongbon.Assemble.React.Multi Jeongbon.Wasm Jeongbon.Logic Jeongbon.Rules Jeongbon.Assemble Jeongbon.Assemble.React Jeongbon.Lib Jeongbon.Abi

abbrev Kt (_ : List funcinst) (_ : moduleinst) : Contracts := .of []

/-! ## 명세의 장부 -/

/-- 장부: 바깥이 만든 퓨처이거나, 돌려준 퓨처 -/
inductive Lg
  | i (x : In)
  | o (y : Out)
def gi : Option Lg → Option In
  | some (.i x) => some x
  | _ => none
def go : Option Lg → Option Out
  | some (.o y) => some y
  | _ => none

/-- 읽는 끝이 `o`인, 바깥이 만든 퓨처의 장부 -/
def mki (o : Nat) (l : FLed) : Lg := .i { rd := o, done := l.done, cur := l.cur, closed := l.closed }
def mko (h : HF Nat) : Lg := .o { q := h.p, took := h.took, want := h.want }
abbrev Call := Nat × Bool
def sts (calls : Nat → Option Call) (f : Nat → Option Lg) : prog.W := ({ calls := calls, ins := fun e => gi (f e), outs := fun e => go (f e) } : St)

section
variable {f : Nat → Option Lg} {e : Nat} {calls : Nat → Option Call}
theorem in_upd (l : Option Lg) : (fun j => gi (upd f e l j)) = fun j => if j = e then gi l else gi (f j) := by funext j; simp only [upd]; split <;> rfl
theorem out_upd (l : Option Lg) : (fun j => go (upd f e l j)) = fun j => if j = e then go l else go (f j) := by funext j; simp only [upd]; split <;> rfl
theorem same {α : Type} {g : Nat → α} {a : α} (h : g e = a) : (fun j => if j = e then a else g j) = g := by
  funext j; split
  · subst_vars; rfl
  · rfl
theorem sts_in (x : In) (h : go (f e) = none) : sts calls (upd f e (some (.i x))) = ({ calls := calls, ins := set (fun j => gi (f j)) e (some x), outs := fun j => go (f j) } : St) := by
  unfold sts; rw [in_upd, out_upd]; exact congrArg (St.mk calls _) (same (g := fun j => go (f j)) h)
theorem sts_out (y : Option Out) (h : gi (f e) = none) : sts calls (upd f e (y.map .o)) = ({ calls := calls, ins := fun j => gi (f j), outs := set (fun j => go (f j)) e y } : St) := by
  unfold sts; rw [in_upd, out_upd]
  have e1 : gi (y.map Lg.o) = none := by cases y <;> rfl
  have e2 : go (y.map Lg.o) = y := by cases y <;> rfl
  rw [e1, e2, same (g := fun j => gi (f j)) h]; rfl

/-- 바깥이 만든 퓨처의 사건 -/
theorem in_copied {x : In} (h : f e = some (.i x)) (c p : Nat) : prog.ok (sts calls f) (.copied e c p []) ∧
    prog.next (sts calls f) (.copied e c p []) = sts calls (upd f e (some (.i (if p = 0 then { x with done := x.cur, cur := none } else { x with cur := none })))) := by
  refine ⟨fun y hy => ?_, ?_⟩
  · have hy : go (f e) = some y := hy
    rw [h] at hy; cases hy
  · refine Eq.trans ?_ (sts_in _ (by rw [h]; rfl)).symm
    show (match gi (f e), go (f e) with | some x, _ => _ | none, some y => _ | none, none => _) = _
    rw [h]; rfl

/-- 건네받은 퓨처를 읽는 일 -/
theorem fil (calls : Nat → Option Call) (o e : Nat) : FiL prog (sts calls) (mki o) o e where
  write f b v h := by
    refine Eq.trans ?_ (sts_in _ (by rw [h]; rfl)).symm
    show (match gi (f e) with | some x => _ | none => _) = _
    rw [h]; rfl
  sent f b v c h := in_copied h c 0
  unsent f b v c h := in_copied h c 2
  cancel _ _ _ _ := rfl
  drop f d b h := by
    refine Eq.trans ?_ (sts_in _ (by rw [h]; rfl)).symm
    show (match gi (f e) with | some x => _ | none => _) = _
    rw [h]; rfl
  seen f c h0 h := by
    refine ⟨fun y hy => ?_, ?_⟩
    · have hy : go (f o) = some y := hy
      rw [h0] at hy; cases hy
    · show (match gi (f o), go (f o) with | some x, _ => _ | none, some y => _ | none, none => _) = _
      rw [h0]
      exact congrArg (sts calls) (upd_self h).symm
  noRead f l n h0 _ h := by
    have h : (go (f o)).isSome := h
    rw [h0] at h; cases h
  noDrop f l h0 _ h := by
    have h : (gi (f o)).isSome ∨ (go (f o)).isSome := h
    rw [h0] at h; rcases h with h | h <;> cases h

theorem fig (calls : Nat → Option Call) (o e : Nat) : FiG prog (sts calls) (mki o) e := fun _ _ _ c h => in_copied h c 1

/-- 받은 것이 `rcv`일 때 (`cl`: 값 없이 닫힌 것을 보았다) `v`로 답해도 된다 -/
def al (o : Nat) (rcv : Option Val) (cl : Prop) (p : Nat) (v : Val) : Prop := p = o ∧ ((∃ u, rcv = some u ∧ v = ans u) ∨ (cl ∧ v = .int 0))
/-- 돌려준 퓨처가 건네받은 퓨처 `e`에 대해 기대는 것 -/
def Nd (o e : Nat) (rcv : Option Val) (cl : Prop) : List (Nat × (Option Lg → Prop)) := [(e, fInK (mki o) rcv cl)]
theorem hJ {o e : Nat} {rcv : Option Val} {cl : Prop} : ∀ f : Nat → Option Lg, (∀ p ∈ Nd o e rcv cl, p.2 (f p.1)) → fInK (mki o) rcv cl (f e) := fun _ h => h _ (List.mem_singleton.mpr rfl)

/-- 돌려준 퓨처에 쓰는 일 -/
theorem fol (calls : Nat → Option Call) (o e : Nat) (rcv : Option Val) (cl : Prop) : FoL prog (al o rcv cl) (sts calls) mko (fun f => fInK (mki o) rcv cl (f e)) where
  read f h p hf := by
    refine Eq.trans ?_ (sts_out (some { q := p, took := none, want := true }) (by rw [hf]; rfl)).symm
    show (match go (f h) with | some y => _ | none => _) = _
    rw [hf]; rfl
  took f h p v c hj hf hv := by
    refine ⟨fun y hy => ?_, ?_⟩
    · have hy : go (f h) = some y := hy
      rw [hf] at hy; cases hy
      obtain ⟨l0, e1, e2, e3⟩ := hj
      obtain ⟨rfl, hv⟩ := hv
      refine .inr ⟨rfl, rfl, v, e, _, rfl, (by show gi (f e) = _; rw [e1]; rfl), rfl, ?_⟩
      rcases hv with ⟨u, hu, hv⟩ | ⟨hc, hv⟩
      · exact .inl ⟨u, e2 u hu, hv⟩
      · exact .inr ⟨(e3 hc).1, (e3 hc).2.1, hv⟩
    · refine Eq.trans ?_ (sts_out (some { q := p, took := some v, want := false }) (by rw [hf]; rfl)).symm
      show (match gi (f h), go (f h) with | some x, _ => _ | none, some y => _ | none, none => _) = _
      rw [hf]; rfl
  unread f h p c hf := by
    refine ⟨fun _ _ => .inl ⟨rfl, rfl⟩, ?_⟩
    refine Eq.trans ?_ (sts_out (some { q := p, took := none, want := false }) (by rw [hf]; rfl)).symm
    show (match gi (f h), go (f h) with | some x, _ => _ | none, some y => _ | none, none => _) = _
    rw [hf]; rfl
  cancel _ _ _ _ := rfl
  drop f h p d hf := by
    refine Eq.trans ?_ (sts_out none (by rw [hf]; rfl)).symm
    show (match gi (f h) with | some x => _ | none => _) = _
    rw [hf]; rfl
end

theorem plain : ∀ t', some ValType.u32 = some t' → PlainTs [t'] = true := by rintro _ ⟨⟩; rfl

/-! ## 자리와 메모리 -/

abbrev tB : Nat := 1048576
abbrev bB : Nat := 1048832
abbrev sB : Nat := 1049092

/-- 자리 하나에 적힌 것. `set`: 그 호출이 자면 기다리는 `waitable-set`. `w`: 버퍼의 값, 없으면 지금 읽는 중이다 -/
structure Rec where
  k : Nat
  tx : Nat
  set : Option Nat := none
  w : Option (List Val) := none
abbrev D := Nat → Option Rec

def At (m : moduleinst) (r : Rec) (s : store) : Prop := r.k < 64 ∧ 0 < r.tx ∧ r.tx < 2 ^ 28 ∧ sld32 s m x0 (tB + 4 * r.k) = r.tx ∧ ∀ w, r.set = some w → sld32 s m x0 (sB + 4 * r.k) = w
/-- 주소 `p`의 값이 `l`이다 -/
def Cell (m : moduleinst) (p : Nat) (l : List Val) (s : store) : Prop := l.length ≤ 1 ∧ Words m p l s
/-- 두 채널이 한 자리를 쓰지 않는다 -/
def Inj (d : D) : Prop := ∀ b b' r r', d b = some r → d b' = some r' → r.k = r'.k → b = b'

/-- 메모리의 사실. `xs`: 마지막 버퍼에 놓인 것 -/
def Mx (m : moduleinst) (d : D) (xs : List Val) : Mp := fun got s =>
  (MemOk s m x0 ∧ 1114112 ≤ mlen s m ∧ mlen s m ≤ capB) ∧ Cell m (bB + 256) xs s ∧ Inj d ∧ ∀ b r, d b = some r → At m r s ∧ Cell m (bB + 4 * r.k) (r.w.getD (got b)) s

section
variable {m : moduleinst} {d d' : D} {xs : List Val} {got : Nat → List Val} {s s' : store} {b : Nat} {r : Rec}

theorem cell_nil {p : Nat} : Cell m p [] s := ⟨Nat.zero_le _, rfl⟩
theorem Cell.eff [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
    [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»] [«$R_swizzle.Impl»] [«$R_laneselect.Impl»]
    [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»] {p : Nat} {l : List Val} {P : Nat → Prop} (h : Cell m p l s) (he : Eff m s s' P) (hl : p + 4 ≤ mlen s m) (hp : ∀ a, p ≤ a → a < p + 4 → P a) : Cell m p l s' := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨h1, ?_⟩
  unfold Words at h2 ⊢
  have := he.wds (p := p) (n := l.length) (by omega) fun i hi => hp _ (by omega) (by omega)
  rw [this]; exact h2
theorem At.eff [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
    [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»] [«$R_swizzle.Impl»] [«$R_laneselect.Impl»]
    [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»] {P : Nat → Prop} (h : At m r s) (he : Eff m s s' P) (hl : 1114112 ≤ mlen s m) (h1 : ∀ a, tB + 4 * r.k ≤ a → a < tB + 4 * r.k + 4 → P a) (h2 : ∀ a, sB + 4 * r.k ≤ a → a < sB + 4 * r.k + 4 → P a) : At m r s' := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := h
  unfold tB sB at *
  exact ⟨a1, a2, a3, (he.ldg _ (by omega) h1).trans a4, fun w hw => (he.ldg _ (by omega) h2).trans (a5 w hw)⟩

/-- 버퍼 하나에 `l`이 놓인다 -/
theorem dst_cell [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
    [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»] [«$R_swizzle.Impl»] [«$R_laneselect.Impl»]
    [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»] {K : Contracts} (h0 : m.MEMS[0]? = some 0) {c : Canon} (hc : c.cx.mem = 0 ∧ CxOk { c.cx with direction := .lower } c) {j : Nat} (hj : j < 65) {Mm : List Val → store → Prop} (R : store → Prop)
    (h1 : ∀ l s, l.length ≤ 1 → (Mm l s ↔ R s ∧ Words m (bB + 4 * j) l s)) (h2 : ∀ s, R s → (MemOk s m x0 ∧ 1114112 ≤ mlen s m ∧ mlen s m ≤ capB))
    (h3 : ∀ s s', R s → Eff m s s' (fun x => x < bB + 4 * j ∨ bB + 4 * j + 4 ≤ x) → mlen s' m = mlen s m → R s') {v : Val} (hv : FitO (some .u32) v) :
    Xf K (.host [v] 0 1) (.guest (some .u32) c { c.cx with direction := .lower } (bB + 4 * j) 0 1) v (Mm []) (Mm [v]) := by
  rw [show Mm [] = fun s => R s ∧ Words m (bB + 4 * j) [] s from funext fun s => propext (h1 [] s (by decide)), show Mm [v] = fun s => R s ∧ Words m (bB + 4 * j) [v] s from funext fun s => propext (h1 [v] s (by simp))]
  exact xf_in (Mm := fun l s => R s ∧ Words m (bB + 4 * j) l s) (dst_words (f := ⟨c, { c.cx with direction := .lower }, bB + 4 * j, 1⟩) h0 hc.1 hc.2 (by show 4 ∣ 1048832 + 4 * j; omega)
    (fun s h => ⟨(h2 s h).1, by have := (h2 s h).2.1; show 1048832 + 4 * j + 4 * 1 ≤ _; omega⟩) fun s s' h he hl _ => h3 s s' h he hl) hv
end

/-! ## 채널 -/

abbrev Fi (o e : Nat) (R : Rd) (pa : Ph) (rcv : Option Val) : Chan Lg := fIn (mki o) (some .u32) R pa rcv o e
abbrev Fo (o e tx : Nat) (ws mi : Option Nat) (rcv : Option Val) (cl : Prop) (pa : Ph) (snt : Option Val) (g h : Nat) : Chan Lg := fOut mko (some .u32) { ix := some tx, ws := ws } o mi pa snt g h (Nd o e rcv cl)
def rbuf (c : Canon) (k : Nat) : Buffer := .guest (some .u32) c { c.cx with direction := .lower } (bB + 4 * k) 0 1
def wbuf (c : Canon) (k : Nat) : Buffer := .guest (some .u32) c { c.cx with direction := .lift } (bB + 4 * k) 0 1

/-- 자는 호출이 기다리는 것: 읽기의 끝이거나, 쓰기의 끝 -/
inductive Pd
  | rd (o e i g h : Nat)
  | wr (o e g h : Nat) (rcv : Option Val) (cl : Prop) (v : Val)
/-- 기다리는 끝, 그 핸들, 그 채널의 바깥 쪽 끝 -/
def Pd.a : Pd → Nat
  | .rd o .. => o
  | .wr _ _ g .. => g
def Pd.ix (tx : Nat) : Pd → Nat
  | .rd _ _ i .. => i
  | .wr .. => tx
def Pd.b : Pd → Nat
  | .rd _ e .. => e
  | .wr _ _ _ h .. => h
def Pd.w : Pd → Option (List Val)
  | .rd .. => none
  | .wr _ _ _ _ _ _ v => some [v]
def Pd.hs (tx : Nat) : Pd → List (Nat × Nat)
  | .rd o _ i g _ => [(i, o), (tx, g)]
  | .wr _ _ g .. => [(tx, g)]
def Pd.cs (tx k : Nat) (ws : Option Nat) : Pd → List (Chan Lg)
  | .rd o e i g h => [Fi o e { ix := some i, ws := ws } (.busy (rbuf reads k) false) none, Fo o e tx none none none False .idle none g h]
  | .wr o e g h rcv cl v => [Fo o e tx ws none rcv cl (.busy (wbuf writes k) false) (some v) g h]
def Pd.Ok : Pd → Prop
  | .rd _ _ i .. => i < 2 ^ 28
  | .wr o _ _ _ rcv cl v => al o rcv cl o v

/-- 바깥이 두 끝을 쥐었거나, 다 읽고 버렸거나. 돌려준 퓨처는 쓰는 끝을 버렸다 -/
def Os (c : Chan Lg) : Prop :=
  (∃ o e, c = fIn (mki o) (some .u32) hR .idle none o e) ∨ (∃ o e rcv cl, c = fInD (mki o) (some .u32) o e rcv cl) ∨
  ∃ o e rcv cl g h, c = fOutD mko (al o rcv cl) (some .u32) g h (Nd o e rcv cl)

abbrev Gh := Multi.Gh Lg Call D Unit

/-- 자는 호출의 모습 -/
def Fk (d : D) (f : WT Gh) : Prop :=
  ∃ (p : Pd) (k tx si S : Nat) (x : Call), d p.b = some ⟨k, tx, some si, p.w⟩ ∧ k < 64 ∧ p.Ok ∧ si < 2 ^ 28 ∧ f.k = .set S ∧ f.r.sto.1 = k ∧ f.r.ret = true ∧
    f.g.rs = { hs := (si, S) :: p.hs tx, cs := p.cs tx k (some S), ws := [(S, [p.a], 1)], x := some x }

def cf (I : Impl) (F tys names) (m : moduleinst) : Cf (Env0.mk I prog F tys names m) Lg Call D Unit where
  sts _ calls f := sts calls f
  Os := Os
  Own l := ∃ y, l = some (.o y)
  Ag st t a := st = false ∧ t = some .u32 ∧ ∃ o e, a = fInArg (mki o) (some .u32) o e
  M d := Mx m d []
  par := true
  hm := 3
  Fk := Fk
  En nm args cl x := nm = "ask" ∧ ∃ o e, args = [.future o] ∧ x = (o, false) ∧ cl = [fInArg (mki o) (some .u32) o e]

section
variable {I : Impl} {F tys} {names : Nat → Option String} {m : moduleinst} {K : Contracts}

theorem only {nm : String} {e : Export} (h : prog.iface.exports nm = some e) : nm = "ask" ∧ e = ask := by
  have h : (if nm = "ask" then some ask else none) = some e := h
  split at h <;> cases h
  exact ⟨‹_›, rfl⟩
theorem beq_u32 {t : Option ValType} (h : ValType.beqOpt (some .u32) t = true) : t = some .u32 := by
  rcases t with _ | t
  · simp [ValType.beqOpt] at h
  · cases t <;> simp [ValType.beqOpt, ValType.beq] at h; rfl

/-- 읽는 중인 자리에 바깥이 값을 놓는다 -/
theorem xf_rd (I : Impl) (h0 : m.MEMS[0]? = some 0) {dd : D} {b : Nat} {r : Rec} {xs : List Val} (hr : dd b = some r) (hw : r.w = none) (hk : r.k < 64) (got : Nat → List Val) (v : Val) (hv : FitO (some .u32) v) :
    Xf K (.host [v] 0 1) (rbuf reads r.k) v (fun s => Mx m dd xs (upd got b []) s) (fun s => Mx m dd xs (upd got b [v]) s) := by
  useI I, noHost
  refine dst_cell (Mm := fun l s => Mx m dd xs (upd got b l) s) h0 ⟨rfl, rfl, rfl⟩ (j := r.k) (by omega)
    (fun s => (MemOk s m x0 ∧ 1114112 ≤ mlen s m ∧ mlen s m ≤ capB) ∧ Cell m (bB + 256) xs s ∧ Inj dd ∧ ∀ b' r', dd b' = some r' → At m r' s ∧ (b' ≠ b → Cell m (bB + 4 * r'.k) (r'.w.getD (got b')) s)) ?_ (fun s h => h.1) ?_ hv
  · intro l s hl
    refine ⟨fun ⟨a1, a2, a3, a4⟩ => ⟨⟨a1, a2, a3, fun b' r' h => ⟨(a4 b' r' h).1, fun hb => ?_⟩⟩, ?_⟩, fun ⟨⟨a1, a2, a3, a4⟩, a5⟩ => ⟨a1, a2, a3, fun b' r' h => ⟨(a4 b' r' h).1, ?_⟩⟩⟩
    · have := (a4 b' r' h).2; simpa [upd, hb] using this
    · have := (a4 b r hr).2.2; simpa [upd, hw] using this
    · by_cases hb : b' = b
      · subst hb
        obtain rfl : r' = r := by rw [hr] at h; cases h; rfl
        have h' : Cell m (bB + 4 * r'.k) l s := ⟨hl, a5⟩
        rw [hw]; simp only [upd, if_true, Option.getD_none]; exact h'
      · have := (a4 b' r' h).2 hb; simpa [upd, hb] using this
  · rintro s s' ⟨a1, a2, a3, a4⟩ he hl
    refine ⟨⟨he.mem, by rw [hl]; exact a1.2⟩, a2.eff he (by unfold bB; omega) (by unfold bB; omega), a3, fun b' r' h => ?_⟩
    obtain ⟨b1, b2⟩ := a4 b' r' h
    have hk' := b1.1
    refine ⟨b1.eff he a1.2.1 (by unfold tB bB; omega) (by unfold sB bB; omega), fun hb => ?_⟩
    have hne : r'.k ≠ r.k := fun e => hb (a3 _ _ _ _ h hr e)
    exact (b2 hb).eff he (by unfold bB; omega) (by unfold bB; omega)

/-- 마지막 버퍼에 바깥이 값을 놓는다 -/
theorem xf_last (I : Impl) (h0 : m.MEMS[0]? = some 0) {dd : D} (got : Nat → List Val) (v : Val) (hv : FitO (some .u32) v) : Xf K (.host [v] 0 1) (rbuf readsW 64) v (Mx m dd [] got) (Mx m dd [v] got) := by
  useI I, noHost
  refine dst_cell (Mm := fun l s => Mx m dd l got s) h0 ⟨rfl, rfl, rfl⟩ (j := 64) (by omega)
    (fun s => (MemOk s m x0 ∧ 1114112 ≤ mlen s m ∧ mlen s m ≤ capB) ∧ Inj dd ∧ ∀ b' r', dd b' = some r' → At m r' s ∧ Cell m (bB + 4 * r'.k) (r'.w.getD (got b')) s) ?_ (fun s h => h.1) ?_ hv
  · intro l s hl
    exact ⟨fun ⟨a1, a2, a3⟩ => ⟨⟨a1, a3⟩, a2.2⟩, fun ⟨⟨a1, a3⟩, a2⟩ => ⟨a1, ⟨hl, a2⟩, a3⟩⟩
  · rintro s s' ⟨a1, a3, a4⟩ he hl
    refine ⟨⟨he.mem, by rw [hl]; exact a1.2⟩, a3, fun b' r' h => ?_⟩
    obtain ⟨b1, b2⟩ := a4 b' r' h
    have hk' := b1.1
    exact ⟨b1.eff he a1.2.1 (by unfold tB bB; omega) (by unfold sB bB; omega), b2.eff he (by unfold bB; omega) (by unfold bB; omega)⟩

/-- 버퍼의 값을 바깥이 가져간다 -/
theorem xf_wr (I : Impl) (h0 : m.MEMS[0]? = some 0) {c : Canon} (hc : c.cx.mem = 0) {j : Nat} {v : Val} {Mm : store → Prop} (h : ∀ s, Mm s → Cell m (bB + 4 * j) [v] s) : Xf K (wbuf c j) (.host [] 0 1) v Mm Mm := by
  useI I, noHost
  exact xf_out (lds_words h0 hc rfl fun s hs => (h s hs).2)

theorem good_in {d : D} {mm : Mp} {rs : Rs Lg Call} {o e i ws rcv} : Multi.Good K (cf I F tys names m) d mm rs (Fi o e { ix := some i, ws := ws } .fin rcv) :=
  good_fIn (fun calls => fil calls o e) plain (.inl ⟨rfl, rfl⟩) (by rintro _ _ ⟨⟩)
theorem good_inD {d : D} {mm : Mp} {rs : Rs Lg Call} {o e rcv cl} : Multi.Good K (cf I F tys names m) d mm rs (fInD (mki o) (some .u32) o e rcv cl) :=
  good_fInD (fun calls => fil calls o e) fun calls => fig calls o e
theorem good_out {d : D} {mm : Mp} {rs : Rs Lg Call} {o e tx ws mi rcv cl pa snt g h} (hp : pa = .idle ∧ snt = none ∨ pa = .fin ∧ ∀ v, snt = some v → al o rcv cl o v) : Multi.Good K (cf I F tys names m) d mm rs (Fo o e tx ws mi rcv cl pa snt g h) := by
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, hv⟩
  · exact good_fOut hJ (fun calls => fol calls o e rcv cl) (fun _ => ⟨_, rfl⟩) rfl (by rintro _ ⟨⟩) (by rintro _ _ ⟨⟩)
  · exact good_fOut hJ (fun calls => fol calls o e rcv cl) (fun _ => ⟨_, rfl⟩) rfl hv (by rintro _ _ ⟨⟩)
theorem good_outD {d : D} {mm : Mp} {rs : Rs Lg Call} {o e rcv cl g h} : Multi.Good K (cf I F tys names m) d mm rs (fOutD mko (al o rcv cl) (some .u32) g h (Nd o e rcv cl)) :=
  good_fOutD hJ (fun calls => fol calls o e rcv cl) (fun _ => ⟨_, rfl⟩)

/-- 기다리는 채널들은 제 자리가 지켜지는 한 지켜진다 -/
theorem good_pd (I : Impl) (h0 : m.MEMS[0]? = some 0) {d dd : D} {xs : List Val} {rs : Rs Lg Call} {p : Pd} {k tx : Nat} {ws set : Option Nat} (hk : k < 64) (hd : dd p.b = some ⟨k, tx, set, p.w⟩) (hp : p.Ok) :
    ∀ c ∈ p.cs tx k ws, Multi.Good K (cf I F tys names m) d (Mx m dd xs) rs c := by
  cases p with
  | rd o e i g h =>
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact good_fIn (fun calls => fil calls o e) plain (.inl ⟨rfl, rfl⟩) (by rintro _ _ ⟨⟩; exact xf_rd I h0 (r := ⟨k, tx, set, none⟩) hd rfl hk)
    · obtain rfl := List.mem_singleton.mp hc
      exact good_out (.inl ⟨rfl, rfl⟩)
  | wr o e g h rcv cl v =>
    intro c hc
    obtain rfl := List.mem_singleton.mp hc
    refine good_fOut hJ (fun calls => fol calls o e rcv cl) (fun _ => ⟨_, rfl⟩) rfl (by rintro _ ⟨⟩; exact hp) ?_
    rintro _ _ ⟨⟩
    exact ⟨v, rfl, fun got => xf_wr I h0 rfl fun s hs => (hs.2.2.2 _ _ hd).2⟩

/-- 자는 호출들의 자리가 `dd`에도 그대로 있으면 -/
theorem fitG (I : Impl) (h0 : m.MEMS[0]? = some 0) {d dd : D} {xs : List Val} (h : ∀ b r si, d b = some r → r.set = some si → dd b = some r) : Fit K (cf I F tys names m) d (Mx m dd xs) := by
  rintro f ⟨p, k, tx, si, S, x, h1, hk, h2, -, -, -, -, h6⟩ c hc
  have hd := h _ _ si h1 rfl
  rw [h6] at hc
  exact good_pd I h0 hk hd h2 c hc

theorem cfok (I : Impl) (h0 : m.MEMS[0]? = some 0) : CfOk K (cf I F tys names m) where
  nw _ calls f := by
    refine ⟨fun _ _ h => h, fun st t a h0 h => ?_⟩
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨fIn (mki a) (some .u32) hR .idle none a (a + 1), mki a {}, .inl ⟨_, _, rfl⟩, rfl, rfl, rfl, (sts_in (calls := calls) (f := f) (e := a + 1) { rd := a } (by rw [h0]; rfl)).symm, {}, none, rfl, (fun h => by cases h), .inl ⟨rfl, rfl⟩, (fun v h => by simp at h), .idle, .inr ⟨rfl, .idle, .idle, rfl, .inr ⟨rfl, rfl⟩⟩⟩
  os _ calls pr := by
    rintro _ (⟨o, e, rfl⟩ | ⟨o, e, rcv, cl, rfl⟩ | ⟨o, e, rcv, cl, g, h, rfl⟩)
    · refine ⟨?_, fun N => fIn_ok (fil calls o e) plain (fun h => by cases h) (by rintro _ _ ⟨⟩)⟩
      rintro l g ⟨x, y, l0, z, -, h0', h2, -, h4, -⟩
      have hz : z = none := by
        have hp : phI hR .idle l0 = if l0.seen then .fin else .idle := rfl
        cases hs : l0.seen with
        | true => rw [hs, if_pos rfl] at hp; exact (h0' hp).symm
        | false => rw [hp, hs, if_neg (by decide)] at h4; exact (FS.idle_e h4).2.2.2.2.2
      subst hz
      rcases h2 with ⟨-, h⟩ | ⟨-, h⟩ <;> exact h
    · exact ⟨Chan.sgS fun _ _ _ _ h => h.1, fun N => fInD_ok (fil calls o e) (fig calls o e) N⟩
    · exact ⟨Chan.sgS fun _ _ _ _ h => h.1, fun N => fOutD_ok hJ (fol calls o e rcv cl) N⟩
  trap _ d calls f := by
    rintro ⟨l, h1, h2, h3⟩
    refine ⟨l.map (· + 1), List.pairwise_map.mpr (h1.imp fun h e => h (Nat.succ.inj e)), fun c hc => ?_, ?_⟩
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
      exact h2 t ht
    · have h3 : 2 ^ 28 - 1 ≤ l.length * 4 + 3 + 17 := h3
      rw [List.length_map]; omega
  fk _ f h := by
    obtain ⟨p, k, tx, si, S, x, -, -, -, -, -, -, -, h6⟩ := h
    rw [h6]
    exact ⟨rfl, by cases p <;> simp [Pd.hs, cf]⟩
  cxl _ _ _ _ h := h
  exps nm e h := by obtain ⟨-, rfl⟩ := only h; exact ⟨rfl, rfl, ⟨_, rfl⟩, by decide, by intro t ht; obtain rfl := List.mem_singleton.mp ht; exact .inr ⟨_, .inr rfl⟩⟩
  argA := by
    rintro _ l x y t (⟨o, e, rfl⟩ | ⟨o, e, rcv, cl, rfl⟩ | ⟨o, e, rcv, cl, g, h', rfl⟩) h h1 h2 h3 h4
    · have hx : x.t = some .u32 ∧ x.stream = false := by obtain ⟨_, _, -, -, -, -, h, -⟩ := h; obtain ⟨_, _, _, _, _, rfl⟩ := h.fe; exact ⟨rfl, rfl⟩
      rw [hx.1] at h2
      exact ⟨fInArg (mki o) (some .u32) o e, rfl, fIn_cb (by simp) (by simp), fun _ _ _ h => fIn_pm h3 h, ⟨hx.2, beq_u32 h2, _, _, rfl⟩, fInArg_ok, fun _ _ _ h => good_fIn (fun calls => fil calls o e) plain (.inr h) (by rintro _ _ ⟨⟩),
        fun _ _ _ _ => good_fIn (fun calls => fil calls o e) plain (.inl ⟨rfl, rfl⟩) (by rintro _ _ ⟨⟩)⟩
    · rw [h.2.1] at h4; cases h4
    · rw [h.2.1] at h4; cases h4
  argB := by
    rintro _ l x y (⟨o, e, rfl⟩ | ⟨o, e, rcv, cl, rfl⟩ | ⟨o, e, rcv, cl, g, h', rfl⟩) h h1 h2
    · obtain ⟨_, _, -, -, -, -, -, ⟨-, h, -⟩ | ⟨-, _, h, -⟩⟩ := h
      · rw [h] at h1; cases h1
      · obtain ⟨_, _, _, _, _, rfl⟩ := h.fe; cases h2
    · obtain ⟨-, -, _, _, -, -, ⟨-, h, -⟩ | ⟨-, _, h, -⟩⟩ := h
      · rw [h] at h1; cases h1
      · obtain ⟨_, _, _, _, _, rfl⟩ := h.fe; cases h2
    · rcases h with ⟨-, -, h | ⟨l0, _, _, rfl, -⟩⟩
      · rw [h] at h1; cases h1
      · exact ⟨_, rfl⟩
  call nm e h _ calls f t args hr _ := by
    obtain ⟨rfl, rfl⟩ := only h
    refine ⟨fun o ho hc => ?_, fun cl hA hc => ?_⟩
    · obtain ⟨y, hc⟩ := hc
      match args, hr with
      | [.future o'], hr =>
        have hr : go (f o') = none := hr.2
        obtain rfl : o = o' := by simpa [Val.endsList, Val.ends] using ho
        rw [hc] at hr; cases hr
    · cases hA with
      | future hA =>
        cases hA
        obtain ⟨⟨-, -, o, e, rfl⟩, -⟩ := hc
        exact ⟨(o, false), rfl, rfl, o, e, rfl, rfl, rfl⟩
      | one h => cases h
  fit d := fitG I h0 fun _ _ _ h _ => h


/-! ## 메모리의 사실을 바꾸기 -/

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
    [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»] [«$R_swizzle.Impl»] [«$R_laneselect.Impl»]
    [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]
variable {d d' : D} {xs : List Val} {got got' : Nat → List Val} {s s' : store} {b e h : Nat} {rc rc' : Rec}

theorem Cell.ld {p : Nat} {l : List Val} (hc : Cell m p l s) (he : sld32 s' m x0 p = sld32 s m x0 p) : Cell m p l s' := by
  obtain ⟨h1, h2⟩ := hc
  refine ⟨h1, ?_⟩
  unfold Words at h2 ⊢
  have e : wds s' m p l.length = wds s m p l.length := wds_congr fun i hi => by
    obtain rfl : i = 0 := by omega
    exact he
  rw [e]
  exact h2
theorem cell_one {p n : Nat} (he : sld32 s m x0 p = n) : Cell m p [.int n] s := ⟨Nat.le_refl _, by simp [Words, wds, he]⟩
theorem cell_inv {p : Nat} {v : Val} (hc : Cell m p [v] s) : v = .int (sld32 s m x0 p : Nat) := by
  have := hc.2; simpa [Words, wds] using this

/-- 자리의 단어들이 그대로이면 -/
theorem Mx.frame (hx : Mx m d xs got s) (hm : MemOk s' m x0 ∧ 1114112 ≤ mlen s' m ∧ mlen s' m ≤ capB) (hl : sld32 s' m x0 (bB + 256) = sld32 s m x0 (bB + 256))
    (hs : ∀ k a, k < 64 → (∃ b r, d b = some r ∧ r.k = k) → a = tB + 4 * k ∨ a = bB + 4 * k ∨ a = sB + 4 * k → sld32 s' m x0 a = sld32 s m x0 a) : Mx m d xs got s' := by
  obtain ⟨-, h2, h3, h4⟩ := hx
  refine ⟨hm, h2.ld hl, h3, fun b r hb => ?_⟩
  obtain ⟨⟨a1, a2, a3, a4, a5⟩, h5⟩ := h4 b r hb
  have := fun a => hs r.k a a1 ⟨b, r, hb, rfl⟩
  exact ⟨⟨a1, a2, a3, (this _ (.inl rfl)).trans a4, fun w hw => (this _ (.inr (.inr rfl))).trans (a5 w hw)⟩, h5.ld (this _ (.inr (.inl rfl)))⟩

theorem Mx.del (hx : Mx m d xs got s) (e : Nat) : Mx m (upd d e none) xs got s := by
  obtain ⟨h1, h2, h3, h4⟩ := hx
  have hu : ∀ {b r}, upd d e none b = some r → d b = some r := by
    intro b r h; simp only [upd] at h; split at h
    · cases h
    · exact h
  exact ⟨h1, h2, fun _ _ _ _ a b => h3 _ _ _ _ (hu a) (hu b), fun b r h => h4 b r (hu h)⟩

/-- 아무도 쓰지 않는 자리를 채널 `e`가 쓴다 -/
theorem Mx.new (hx : Mx m d xs got s) (hf : ∀ b r, b ≠ e → d b = some r → r.k ≠ rc.k) (ha : At m rc s) (hc : Cell m (bB + 4 * rc.k) (rc.w.getD (got' e)) s) (hg : ∀ b, b ≠ e → got' b = got b) :
    Mx m (upd d e (some rc)) xs got' s := by
  obtain ⟨h1, h2, h3, h4⟩ := hx
  refine ⟨h1, h2, fun b b' r r' hb hb' hk => ?_, fun b r hb => ?_⟩
  · simp only [upd] at hb hb'
    split at hb <;> split at hb'
    · subst_vars; rfl
    · cases hb; exact (hf _ _ ‹_› hb' hk.symm).elim
    · cases hb'; exact (hf _ _ ‹_› hb hk).elim
    · exact h3 _ _ _ _ hb hb' hk
  · simp only [upd] at hb
    split at hb
    · cases hb; subst_vars; exact ⟨ha, hc⟩
    · rename_i hne; rw [hg b hne]; exact h4 b r hb

theorem Mx.free (hx : Mx m d xs got s) (hr : d e = some rc) : ∀ b r, b ≠ e → d b = some r → r.k ≠ rc.k := fun _ _ hne hb hk => hne (hx.2.2.1 _ _ _ _ hb hr hk)

/-- 채널 `e`의 자리에 적힌 것을 바꾸어 말한다 -/
theorem Mx.put (hx : Mx m d xs got s) (hr : d e = some rc) (hk : rc'.k = rc.k ∧ rc'.tx = rc.tx ∧ ∀ w, rc'.set = some w → rc.set = some w) (hc : Cell m (bB + 4 * rc.k) (rc'.w.getD (got' e)) s) (hg : ∀ b, b ≠ e → got' b = got b) :
    Mx m (upd d e (some rc')) xs got' s := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := (hx.2.2.2 _ _ hr).1
  refine hx.new (fun b r h1 h2 => by rw [hk.1]; exact hx.free hr b r h1 h2) ⟨by rw [hk.1]; exact a1, by rw [hk.2.1]; exact a2, by rw [hk.2.1]; exact a3, by rw [hk.1, hk.2.1]; exact a4, fun w hw => by rw [hk.1]; exact a5 w (hk.2.2 w hw)⟩ (by rw [hk.1]; exact hc) hg

/-- 지금 읽는 중이 아닌 채널에 온 값에는 매이지 않는다 -/
theorem Mx.ind (hw : ∀ r, d e = some r → r.w ≠ none) : Ind (Mx m d xs) e := by
  have key : ∀ (g g' : Nat → List Val) s, (∀ b, b ≠ e → g' b = g b) → Mx m d xs g s → Mx m d xs g' s := by
    rintro g g' s hg ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, h3, fun b r hb => ⟨(h4 b r hb).1, ?_⟩⟩
    by_cases hbe : b = e
    · subst hbe
      have := (h4 b r hb).2
      cases hc : r.w with
      | none => exact (hw r hb hc).elim
      | some l => rw [hc] at this; exact this
    · rw [hg b hbe]; exact (h4 b r hb).2
  intro g ys s
  exact ⟨key _ _ s fun b hb => by simp [upd, hb], key _ _ s fun b hb => by simp [upd, hb]⟩

/-- 제 자리의 버퍼에 답을 적었다: 이제 채널 `h`가 그 자리를 쓴다 -/
theorem Mx.turn (hx : Mx m d xs got s) {k tx ea n : Nat} {st : Option Nat} {w : Option (List Val)} (hr : d e = some ⟨k, tx, st, w⟩) (he : ea = bB + 4 * k) (hn : n < 2 ^ 32) :
    Mx m (upd (upd d e none) h (some ⟨k, tx, none, some [.int n]⟩)) xs got (smemSet s m x0 ea (leb 4 n)) := by
  subst he
  obtain ⟨h1, h2, h3⟩ := hx.1
  obtain ⟨a1, a2, a3, a4, -⟩ := (hx.2.2.2 _ _ hr).1
  dsimp only at a1 a2 a3 a4
  have hb : bB + 4 * k + 4 ≤ mlen s m := by unfold bB; omega
  have hm : mlen (smemSet s m x0 (bB + 4 * k) (leb 4 n)) m = mlen s m := by simp
  have h0 : ∀ a, a + 4 ≤ bB + 4 * k ∨ bB + 4 * k + 4 ≤ a → sld32 (smemSet s m x0 (bB + 4 * k) (leb 4 n)) m x0 a = sld32 s m x0 a := fun a ha => sld32_set_disj (by rw [leb_length]; exact hb) (by rw [leb_length]; omega)
  have hf := hx.free hr
  refine ((hx.del e).frame ⟨(memOk_smemSet _ _ h1).mpr trivial, by rw [hm]; exact ⟨h2, h3⟩⟩ (h0 _ (by unfold bB; omega)) ?_).new (fun b r _ hb => ?_) ⟨a1, a2, a3, (h0 _ (by dsimp only; unfold tB bB; omega)).trans a4, by rintro _ ⟨⟩⟩ (cell_one (sld32_set_same hn hb)) fun _ _ => rfl
  · rintro j a hj ⟨b, r, hb, rfl⟩ ha
    refine h0 a ?_
    simp only [upd] at hb
    split at hb
    · cases hb
    · have := hf b r ‹_› hb
      dsimp only at this
      unfold tB bB sB at *; omega
  · simp only [upd] at hb
    split at hb
    · cases hb
    · exact hf b r ‹_› hb

/-- 제 자리를 비운다 -/
theorem Mx.drop (hx : Mx m d xs got s) {k tx ea : Nat} {st : Option Nat} {w : Option (List Val)} (hr : d e = some ⟨k, tx, st, w⟩) (he : ea = tB + 4 * k) {bs : List byte} (hbs : bs.length = 4) : Mx m (upd d e none) xs got (smemSet s m x0 ea bs) := by
  subst he
  obtain ⟨h1, h2, h3⟩ := hx.1
  obtain ⟨a1, -⟩ := (hx.2.2.2 _ _ hr).1
  dsimp only at a1
  have hb : tB + 4 * k + 4 ≤ mlen s m := by unfold tB; omega
  have hm : mlen (smemSet s m x0 (tB + 4 * k) bs) m = mlen s m := by simp
  have h0 : ∀ a, a + 4 ≤ tB + 4 * k ∨ tB + 4 * k + 4 ≤ a → sld32 (smemSet s m x0 (tB + 4 * k) bs) m x0 a = sld32 s m x0 a := fun a ha => sld32_set_disj (by omega) (by omega)
  refine (hx.del e).frame ⟨(memOk_smemSet _ _ h1).mpr trivial, by rw [hm]; exact ⟨h2, h3⟩⟩ (h0 _ (by unfold tB bB; omega)) ?_
  rintro j a hj ⟨b, r, hb, rfl⟩ ha
  refine h0 a ?_
  simp only [upd] at hb
  split at hb
  · cases hb
  · have := hx.free hr b r ‹_› hb
    dsimp only at this
    unfold tB bB sB at *; omega

/-- 제 자리에 `waitable-set`을 적는다 -/
theorem Mx.wset (hx : Mx m d xs got s) {k tx ea si : Nat} {w : Option (List Val)} (hr : d e = some ⟨k, tx, none, w⟩) (he : ea = sB + 4 * k) (hn : si < 2 ^ 32) : Mx m (upd d e (some ⟨k, tx, some si, w⟩)) xs got (smemSet s m x0 ea (leb 4 si)) := by
  subst he
  obtain ⟨h1, h2, h3⟩ := hx.1
  obtain ⟨⟨a1, a2, a3, a4, -⟩, a5⟩ := hx.2.2.2 _ _ hr
  dsimp only at a1 a2 a3 a4 a5
  have hb : sB + 4 * k + 4 ≤ mlen s m := by unfold sB; omega
  have hm : mlen (smemSet s m x0 (sB + 4 * k) (leb 4 si)) m = mlen s m := by simp
  have h0 : ∀ a, a + 4 ≤ sB + 4 * k ∨ sB + 4 * k + 4 ≤ a → sld32 (smemSet s m x0 (sB + 4 * k) (leb 4 si)) m x0 a = sld32 s m x0 a := fun a ha => sld32_set_disj (by rw [leb_length]; exact hb) (by rw [leb_length]; omega)
  have hu : upd (upd d e none) e (some ⟨k, tx, some si, w⟩) = upd d e (some ⟨k, tx, some si, w⟩) := by funext j; simp only [upd]; split <;> rfl
  rw [← hu]
  refine ((hx.del e).frame ⟨(memOk_smemSet _ _ h1).mpr trivial, by rw [hm]; exact ⟨h2, h3⟩⟩ (h0 _ (by unfold bB sB; omega)) ?_).new (fun b r hne hb => ?_) ⟨a1, a2, a3, (h0 _ (by dsimp only; unfold tB sB; omega)).trans a4, by rintro _ ⟨⟩; exact sld32_set_same hn hb⟩ (a5.ld (h0 _ (by unfold bB sB; omega))) fun _ _ => rfl
  · rintro j a hj ⟨b, r, hb, rfl⟩ ha
    refine h0 a ?_
    simp only [upd] at hb
    split at hb
    · cases hb
    · have := hx.free hr b r ‹_› hb
      dsimp only at this
      unfold tB bB sB at *; omega
  · rw [show upd d e none b = d b by simp [upd, hne]] at hb
    exact hx.free hr b r hne hb

/-- `take`가 빈 자리 `k`를 찾아 `tx`를 적었다 -/
theorem Mx.take (hx : Mx m d xs got s) {k tx : Nat} (hk : k < 64) (hz : sld32 s m x0 (tB + 4 * k) = 0) (htx : 0 < tx ∧ tx < 2 ^ 28) (hm : MemOk s' m x0 ∧ 1114112 ≤ mlen s' m ∧ mlen s' m ≤ capB)
    (h1 : wds s' m tB 64 = (wds s m tB 64).set k tx) (h2 : wds s' m bB 129 = wds s m bB 129) (e : Nat) : Mx m (upd d e (some ⟨k, tx, none, some []⟩)) xs got s' := by
  have ht : ∀ j, j < 64 → sld32 s' m x0 (tB + 4 * j) = if j = k then tx else sld32 s m x0 (tB + 4 * j) := by
    intro j hj
    have := congrArg (·[j]?) h1
    simp only [wds_get hj, List.getElem?_set, wds_length] at this
    by_cases hjk : j = k
    · subst hjk; simpa [hj] using this
    · rw [if_neg (Ne.symm hjk)] at this; rw [if_neg hjk]; simpa using this
  have hw : ∀ a j, j < 129 → a = bB + 4 * j → sld32 s' m x0 a = sld32 s m x0 a := by
    rintro _ j hj rfl
    have := congrArg (·[j]?) h2
    simpa [wds_get hj] using this
  have hf : ∀ b r, d b = some r → r.k ≠ k := by
    rintro b r hb rfl
    have := (hx.2.2.2 b r hb).1
    have a2 := this.2.1
    rw [this.2.2.2.1.symm, hz] at a2; exact Nat.lt_irrefl _ a2
  refine (hx.frame hm (hw _ 64 (by decide) rfl) ?_).new (fun b r _ hb => hf b r hb) ⟨hk, htx.1, htx.2, (ht k hk).trans (if_pos rfl), by rintro _ ⟨⟩⟩ cell_nil fun _ _ => rfl
  rintro j a hj ⟨b, r, hb, rfl⟩ (rfl | rfl | rfl)
  · rw [ht _ hj, if_neg (hf b r hb)]
  · exact hw _ r.k (by omega) rfl
  · exact hw _ (65 + r.k) (by omega) (by unfold sB bB; omega)
end

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
    [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»] [«$R_swizzle.Impl»] [«$R_laneselect.Impl»]
    [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]
variable {d : D} {xs ys : List Val} {got : Nat → List Val} {s s' : store}

/-- 자리가 모두 찼다: `take`가 아무것도 바꾸지 않았다 -/
theorem Mx.same (hx : Mx m d xs got s) (hm : MemOk s' m x0 ∧ 1114112 ≤ mlen s' m ∧ mlen s' m ≤ capB) (h1 : wds s' m tB 64 = wds s m tB 64) (h2 : wds s' m bB 129 = wds s m bB 129) : Mx m d xs got s' := by
  have ht : ∀ a j, j < 64 → a = tB + 4 * j → sld32 s' m x0 a = sld32 s m x0 a := by
    rintro _ j hj rfl
    have := congrArg (·[j]?) h1
    simpa [wds_get hj] using this
  have hw : ∀ a j, j < 129 → a = bB + 4 * j → sld32 s' m x0 a = sld32 s m x0 a := by
    rintro _ j hj rfl
    have := congrArg (·[j]?) h2
    simpa [wds_get hj] using this
  refine hx.frame hm (hw _ 64 (by decide) rfl) ?_
  rintro j a hj - (rfl | rfl | rfl)
  · exact ht _ j hj rfl
  · exact hw _ j (by omega) rfl
  · exact hw _ (65 + j) (by omega) (by unfold sB bB; omega)

/-- 마지막 버퍼에 답을 적는다 -/
theorem Mx.last (hx : Mx m d xs got s) {ea n : Nat} (he : ea = bB + 256) (hn : n < 2 ^ 32) : Mx m d [.int n] got (smemSet s m x0 ea (leb 4 n)) := by
  subst he
  obtain ⟨⟨h1, h2, h3⟩, -, h4, h5⟩ := hx
  have hb : bB + 256 + 4 ≤ mlen s m := by unfold bB; omega
  have hm : mlen (smemSet s m x0 (bB + 256) (leb 4 n)) m = mlen s m := by simp
  have h0 : ∀ a, a + 4 ≤ bB + 256 ∨ bB + 256 + 4 ≤ a → sld32 (smemSet s m x0 (bB + 256) (leb 4 n)) m x0 a = sld32 s m x0 a := fun a ha => sld32_set_disj (by rw [leb_length]; exact hb) (by rw [leb_length]; omega)
  refine ⟨⟨(memOk_smemSet _ _ h1).mpr trivial, by rw [hm]; exact ⟨h2, h3⟩⟩, cell_one (sld32_set_same hn hb), h4, fun b r hr => ?_⟩
  obtain ⟨⟨a1, a2, a3, a4, a5⟩, a6⟩ := h5 b r hr
  exact ⟨⟨a1, a2, a3, (h0 _ (by unfold tB bB; omega)).trans a4, fun w hw => (h0 _ (by unfold sB bB; omega)).trans (a5 w hw)⟩, a6.ld (h0 _ (by unfold bB; omega))⟩
theorem Mx.nil (hx : Mx m d xs got s) : Mx m d [] got s := ⟨hx.1, cell_nil, hx.2.2⟩
end

/-- 받은 것에서 셈한 답 `n`은 옳다. `c`: 읽기의 코드, `x`: 버퍼의 값 -/
theorem al_of {o c x n : Nat} {rcv : Option Val} {P : Prop} (hc : c = 0 ∧ rcv = some (.int x) ∨ c = 1 ∧ rcv = none ∧ P) (h0 : c = 0 → n = (x * 2 + 1) % 2 ^ 32) (h1 : c ≠ 0 → n = 0) : al o rcv P o (.int n) := by
  refine ⟨rfl, ?_⟩
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl, h⟩
  · exact .inl ⟨_, rfl, by rw [h0 rfl]; simp [ans]⟩
  · exact .inr ⟨h, by rw [h1 (by decide)]; rfl⟩

/-! ## 도는 호출 -/

theorem Pd.mem_b {tx k ws} : ∀ p : Pd, ∃ c ∈ p.cs tx k ws, c.b = p.b
  | .rd .. => ⟨_, List.mem_cons_self .., rfl⟩
  | .wr .. => ⟨_, List.mem_cons_self .., rfl⟩

/-- 제 채널의 자리만 바꾸면 다른 자는 호출은 그대로이다 -/
theorem fk_upd {d d' : D} {t : Nat} {cs : List (Chan Lg)} (h : ∀ b, d' b = d b ∨ ∃ c ∈ cs, c.b = b) :
    ∀ f : WT Gh, f.r.task ≠ t → (∀ c ∈ cs, ∀ c' ∈ f.g.rs.cs, c.b ≠ c'.b) → Fk d f → Fk d' f := by
  rintro f - hne ⟨p, k, tx, si, S, x, h1, h2⟩
  refine ⟨p, k, tx, si, S, x, ?_, h2⟩
  rcases h p.b with hb | ⟨c, hc, hb⟩
  · rw [hb]; exact h1
  · obtain ⟨c', hc', hb'⟩ := p.mem_b (tx := tx) (k := k) (ws := some S)
    exact (hne c hc c' (by rw [h2.2.2.2.2.2.2]; exact hc') (hb.trans hb'.symm)).elim

abbrev Rn (I : Impl) (F : List funcinst) (tys : List (List valtype × List valtype)) (names : Nat → Option String) (m : moduleinst) (d dd : D) (xs : List Val) (t : Nat) (rs : Rs Lg Call) (W : CW prog (WT Gh)) (s : store) : Prop := Run (Kt F m) (cf I F tys names m) d (Mx m dd xs) t rs W s

variable {d d' dd : D} {xs : List Val} {t : Nat} {rs : Rs Lg Call} {W : CW prog (WT Gh)} {s s' : store}

/-- 공유 상태를 바꾼다. 자는 호출의 자리는 `dd`에 그대로 있어야 한다 -/
theorem to_d (h : Rn I F tys names m d dd xs t rs W s) (h1 : ∀ b, d' b = d b ∨ ∃ c ∈ rs.cs, c.b = b) (hg : Gds (Kt F m) (cf I F tys names m) d' (Mx m dd xs) rs.pr rs.cs) : Rn I F tys names m d' dd xs t rs W s :=
  Run.dat h (fun _ _ => rfl) (fk_upd h1) hg

theorem gds0 (I : Impl) (h0 : m.MEMS[0]? = some 0) {pr : List Nat} (h : ∀ b r si, d b = some r → r.set = some si → dd b = some r) : Gds (Kt F m) (cf I F tys names m) d (Mx m dd xs) pr [] := ⟨(fun _ h => by cases h), fitG I h0 h⟩
theorem gds_pd (I : Impl) (h0 : m.MEMS[0]? = some 0) {pr : List Nat} (h : ∀ b r si, d b = some r → r.set = some si → dd b = some r) {p : Pd} {k tx : Nat} {ws set : Option Nat} (hk : k < 64) (hd : dd p.b = some ⟨k, tx, set, p.w⟩) (hp : p.Ok) :
    Gds (Kt F m) (cf I F tys names m) d (Mx m dd xs) pr (p.cs tx k ws) := ⟨fun c hc => good_pd I h0 hk hd hp c hc, fitG I h0 h⟩

/-- 함수가 끝난 모습: 나가거나, 채널 하나를 기다리며 잔다 -/
def Fin (I : Impl) (F : List funcinst) (tys : List (List valtype × List valtype)) (names : Nat → Option String) (m : moduleinst) (t : Nat) (vs : List val) (r : CS) (W : CW prog (WT Gh)) (s : store) : Prop :=
  r.ret = true ∧ r.solo = true ∧ ((vs = [i32c 0] ∧ ∃ d x, Rn I F tys names m d d [] t { x := some x } W s) ∨
    ∃ (d : D) (p : Pd) (k tx si S : Nat) (x : Call), vs = [i32c (si * 16 + 2)] ∧ si < 2 ^ 28 ∧ d p.b = some ⟨k, tx, some si, p.w⟩ ∧ k < 64 ∧ p.Ok ∧ r.sto.1 = k ∧
      Rn I F tys names m d d [] t { hs := (si, S) :: p.hs tx, cs := p.cs tx k (some S), ws := [(S, [p.a], 0)], x := some x } W s)

theorem Fin.out {I : Impl} {F tys} {names : Nat → Option String} {m : moduleinst} {t : Nat} {vs : List val} {r : CS} {W : CW prog (WT Gh)} {s : store} (h : Fin I F tys names m t vs r W s) : ∃ v, vs = [i32c v] ∧ v < 2 ^ 32 := by
  obtain ⟨-, -, ⟨h, -⟩ | ⟨_, _, _, _, _, _, _, h, h1, -⟩⟩ := h
  · exact ⟨_, h, by decide⟩
  · exact ⟨_, h, by omega⟩

/-- 기다리는 끝을 묶음에 넣는다 -/
theorem pd_join (I : Impl) (h0 : m.MEMS[0]? = some 0) {p : Pd} {k tx si S : Nat} {x : Call} (hk : k < 64) (hd : dd p.b = some ⟨k, tx, none, p.w⟩) (hp : p.Ok) (hsi : si ≠ 0) (hW : Rn I F tys names m d dd [] t { hs := (si, S) :: p.hs tx, cs := p.cs tx k none, ws := [(S, [], 0)], x := some x } W s)
    {r : CS} {Q0 : AnsP prog Gh} {ty ty' : CoreValType} (hq : ∀ W, Rn I F tys names m d dd [] t { hs := (si, S) :: p.hs tx, cs := p.cs tx k (some S), ws := [(S, [p.a], 0)], x := some x } W s → Q0 [] r W s) :
    JoinOk (Env0.mk I prog F tys names m) [(ty, p.ix tx), (ty', si)] r W s Q0 := by
  have hg := good_pd (K := Kt F m) (F := F) (tys := tys) (names := names) I h0 (d := d) (dd := dd) (xs := []) (rs := { hs := (si, S) :: p.hs tx, x := some x }) (ws := some S) hk hd hp
  cases p with
  | rd o e i g h =>
    exact run_join (c1 := Fi o e { ix := some i, ws := some S } (.busy (rbuf reads k) false) none) (rs := { hs := (si, S) :: [(i, o), (tx, g)], x := some x }) (es := []) (ws := []) hW (by simp [Pd.ix, fIn]) (List.mem_cons_self ..) hsi rfl .id (fun l g x y hS => fIn_ws (w := some S) hS) (hg _ (List.mem_cons_self ..)) hq
  | wr o e g h rcv cl v =>
    exact run_join (c1 := Fo o e tx (some S) none rcv cl (.busy (wbuf writes k) false) (some v) g h) (rs := { hs := (si, S) :: [(tx, g)], x := some x }) (es := []) (ws := []) hW (by simp [Pd.ix, fOut]) (List.mem_cons_self ..) hsi rfl .id (fun l g x y hS => fOut_ws (w := some S) hS) (hg _ (List.mem_cons_self ..)) hq

/-- 다 읽은 `q`를 버리고 답을 버퍼에 적었다: 이제 답을 쓸 차례이다 -/
theorem run_turn (I : Impl) (h0 : m.MEMS[0]? = some 0) {k tx ea n o e g h : Nat} {x : Call} {hs : List (Nat × Nat)} {rcv : Option Val} {cl : Prop} (hr : d e = some ⟨k, tx, none, some rcv.toList⟩)
    (hW : Rn I F tys names m d d [] t { hs := hs, cs := [fInD (mki o) (some .u32) o e rcv cl, Fo o e tx none none none False .idle none g h], x := some x } W s) (he : ea = bB + 4 * k) (hn : n < 2 ^ 32) :
    Rn I F tys names m (upd (upd d e none) h (some ⟨k, tx, none, some [.int n]⟩)) (upd (upd d e none) h (some ⟨k, tx, none, some [.int n]⟩)) [] t { hs := hs, cs := [Fo o e tx none none rcv cl .idle none g h], x := some x } W (smemSet s m x0 ea (leb 4 n)) := by
  useI I, noHost
  have hW := Run.link (rs := { hs := hs, x := some x }) (c' := Fo o e tx none none rcv cl .idle none g h) (hW.perm (List.Perm.swap ..)) (good_out (.inl ⟨rfl, rfl⟩)) rfl rfl (fun _ h => h) (fun p hp => by
    obtain rfl := List.mem_singleton.mp hp
    exact ⟨_, List.mem_singleton.mpr rfl, rfl, fun _ h => h⟩) (fun _ _ _ _ h => h)
  have hf : ∀ b r si, upd (upd d e none) h (some ⟨k, tx, none, some [.int n]⟩) b = some r → r.set = some si → d b = some r := by
    intro b r si hb hs
    simp only [upd] at hb
    split at hb
    · cases hb; cases hs
    · split at hb
      · cases hb
      · exact hb
  have hW := to_d (d' := upd (upd d e none) h (some ⟨k, tx, none, some [.int n]⟩)) hW (fun b => ?_) (.cons (fun _ _ => good_out (.inl ⟨rfl, rfl⟩)) (.cons (fun _ _ => good_inD) (gds0 I h0 hf)))
  · have hW := Run.leave (rs := { hs := hs, x := some x }) (cfok I h0) (hW.perm (List.Perm.swap ..)) (c' := fInD (mki o) (some .u32) o e rcv cl) (.inr (.inl ⟨_, _, _, _, rfl⟩)) rfl .id fun _ _ _ _ h => h
    exact hW.mem (fun got hx => hx.turn hr he hn) (.cons (fun _ _ => good_out (.inl ⟨rfl, rfl⟩)) (gds0 I h0 fun _ _ _ h _ => h))
  · by_cases h1 : b = h
    · exact .inr ⟨_, List.mem_cons_self .., h1.symm⟩
    by_cases h2 : b = e
    · exact .inr ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), h2.symm⟩
    · exact .inl (by simp [upd, h1, h2])

/-- `d`의 자는 자리는 모두 `dd`에도 있다 -/
def Sub (d dd : D) : Prop := ∀ b r si, d b = some r → r.set = some si → dd b = some r
theorem Sub.rfl' : Sub d d := fun _ _ _ h _ => h
theorem Sub.new {b : Nat} {rc : Rec} (h : rc.set = none) (h0 : Sub d dd) (hb : ∀ r, d b = some r → r.set = none) : Sub d (upd dd b (some rc)) := by
  intro b' r si h1 h2
  by_cases e : b' = b
  · subst e; rw [hb r h1] at h2; cases h2
  · simpa [upd, e] using h0 b' r si h1 h2
theorem Sub.clr {b : Nat} : Sub (upd d b none) d := by
  intro b' r si h1 h2
  simp only [upd] at h1
  split at h1
  · cases h1
  · exact h1
theorem Sub.clr' {b : Nat} (h0 : Sub d dd) (hb : ∀ r, d b = some r → r.set = none) : Sub d (upd dd b none) := by
  intro b' r si h1 h2
  by_cases e : b' = b
  · subst e; rw [hb r h1] at h2; cases h2
  · simpa [upd, e] using h0 b' r si h1 h2

/-- 읽은 퓨처를 버리고 나면: 돌려준 퓨처가 그 결과에 기댄다 -/
theorem run_link (I : Impl) (h0 : m.MEMS[0]? = some 0) (hs0 : Sub d dd) {tx o e g h : Nat} {x : Call} {hs : List (Nat × Nat)} {rcv : Option Val} {cl : Prop}
    (hW : Rn I F tys names m d dd xs t { hs := hs, cs := [fInD (mki o) (some .u32) o e rcv cl, Fo o e tx none none none False .idle none g h], x := some x } W s) :
    Rn I F tys names m d dd xs t { hs := hs, cs := [Fo o e tx none none rcv cl .idle none g h], x := some x } W s := by
  have hW := Run.link (rs := { hs := hs, x := some x }) (c' := Fo o e tx none none rcv cl .idle none g h) (hW.perm (List.Perm.swap ..)) (good_out (.inl ⟨rfl, rfl⟩)) rfl rfl (fun _ h => h) (fun p hp => by
    obtain rfl := List.mem_singleton.mp hp
    exact ⟨_, List.mem_singleton.mpr rfl, rfl, fun _ h => h⟩) (fun _ _ _ _ h => h)
  exact Run.leave (rs := { hs := hs, x := some x }) (cfok I h0) (hW.perm (List.Perm.swap ..)) (c' := fInD (mki o) (some .u32) o e rcv cl) (.inr (.inl ⟨_, _, _, _, rfl⟩)) rfl .id fun _ _ _ _ h => h

/-- 함수의 끝에서 할 일을 마친다 -/
theorem Fin.back (I : Impl) (h0 : m.MEMS[0]? = some 0) {vs : List val} {r : CS} (h : Fin I F tys names m t vs r W s) (ht : r.task = t) (hme : r.me = none) (hcb : IsCb r.ex) : Back1 (Env0.mk I prog F tys names m) (Kt F m) (Inv (Kt F m) (cf I F tys names m)) vs r W s := by
  obtain ⟨h1, h2, ⟨rfl, d, x, hW⟩ | ⟨d, p, k, tx, si, S, x, rfl, hsi, hd, hk, hp, hst, hW⟩⟩ := h
  · exact run_exit (rs := { x := some x }) (cfok I h0) hW ht h2 h1 hcb fun _ h => h
  · exact run_wait (rs := { hs := (si, S) :: p.hs tx, cs := p.cs tx k (some S), x := some x }) (ws := []) (k := 0) hW ht h2 hme hsi (List.mem_cons_self ..) rfl ()
      ⟨p, k, tx, si, S, x, hd, hk, hp, hsi, rfl, hst, h1, rfl⟩ (fitG I h0 Sub.rfl') fun _ h => h

/-- 묶음의 핸들을 적고 잠든다 -/
theorem sleep_fin (I : Impl) (h0 : m.MEMS[0]? = some 0) {r : CS} {p : Pd} {k tx si S ea : Nat} {x : Call} (hrt : r.ret = true) (hso : r.solo = true) (hst : r.sto.1 = k) (hsi : si < 2 ^ 28) (hd : d p.b = some ⟨k, tx, none, p.w⟩) (hk : k < 64) (hp : p.Ok)
    (hW : Rn I F tys names m d d [] t { hs := (si, S) :: p.hs tx, cs := p.cs tx k (some S), ws := [(S, [p.a], 0)], x := some x } W s) (he : ea = sB + 4 * k) : Fin I F tys names m t [i32c ((si * 16 ||| 2) % 2 ^ 32)] r W (smemSet s m x0 ea (leb 4 si)) := by
  useI I, noHost
  have hn : ∀ r, d p.b = some r → r.set = none := fun r h => by rw [hd] at h; cases h; rfl
  have hd' : upd d p.b (some ⟨k, tx, some si, p.w⟩) p.b = some ⟨k, tx, some si, p.w⟩ := by simp [upd]
  have hW := Run.mem hW (m' := Mx m (upd d p.b (some ⟨k, tx, some si, p.w⟩)) []) (fun got hx => hx.wset hd he (by omega)) (gds_pd I h0 (fun b r si h1 h2 => by
    by_cases e : b = p.b
    · subst e; rw [hn r h1] at h2; cases h2
    · simpa [upd, e] using h1) hk hd' hp)
  have hW := to_d (d' := upd d p.b (some ⟨k, tx, some si, p.w⟩)) hW (fun b => by
    by_cases h : b = p.b
    · obtain ⟨c, hc, hb⟩ := p.mem_b (tx := tx) (k := k) (ws := some S)
      exact .inr ⟨c, hc, hb.trans h.symm⟩
    · exact .inl (by simp [upd, h])) (gds_pd I h0 (fun _ _ _ h _ => h) hk hd' hp)
  refine ⟨hrt, hso, .inr ⟨_, p, k, tx, si, S, x, ?_, hsi, hd', hk, hp, hst, hW⟩⟩
  rw [show (si * 16 ||| 2) % 2 ^ 32 = si * 16 + 2 by rw [show si * 16 = 2 ^ 4 * si by omega, ← Nat.two_pow_add_eq_or_of_lt (by decide)]; omega]

/-- 버퍼에 놓인 값이 받은 값이다 -/
theorem rcv_val (I : Impl) {c q : Nat} {rcv : Option Val} (hc : c = 0 ∧ rcv.isSome = true ∨ c = 1 ∧ rcv = none) (h : Cell m q rcv.toList s) : c = 0 ∧ rcv = some (.int (sld32 s m x0 q : Nat)) ∨ c = 1 ∧ rcv = none := by
  useI I, noHost
  rcases hc with ⟨h1, h2⟩ | h1
  · cases rcv with
    | none => cases h2
    | some v => exact .inl ⟨h1, by rw [cell_inv h]⟩
  · exact .inr h1

/-- 답을 보내고 나면 자리를 비울 차례이다: 그 자리에 아무도 기대지 않는다 -/
theorem run_free (I : Impl) (h0 : m.MEMS[0]? = some 0) {tx o e g h : Nat} {ws : Option Nat} {x : Call} {rcv snt : Option Val} {cl : Prop} {hs : List (Nat × Nat)} (hs0 : Sub d dd) (hal : ∀ v, snt = some v → al o rcv cl o v)
    (hW : Rn I F tys names m d dd xs t { hs := hs, cs := [Fo o e tx ws none rcv cl .fin snt g h], x := some x } W s) : Rn I F tys names m (upd d h none) dd xs t { hs := hs, cs := [Fo o e tx ws none rcv cl .fin snt g h], x := some x } W s :=
  to_d hW (fun b => by
    by_cases e : b = h
    · exact .inr ⟨_, List.mem_singleton.mpr rfl, e.symm⟩
    · exact .inl (by simp [upd, e])) (.cons (fun _ _ => good_out (.inr ⟨rfl, hal⟩)) (gds0 I h0 fun b r si h1 h2 => hs0 b r si (Sub.clr b r si h1 h2) h2))

/-- 답의 셈 -/
theorem ans_eq {v : Nat} : (v * 2 % 2 ^ 32 ||| 1) % 2 ^ 32 = (v * 2 + 1) % 2 ^ 32 := by
  rw [show v * 2 % 2 ^ 32 = 2 ^ 1 * (v % 2 ^ 31) by omega, ← Nat.two_pow_add_eq_or_of_lt (by decide)]; omega

theorem upd_upd {b : Nat} {u v : Option Rec} : upd (upd d b u) b v = upd d b v := by funext j; simp only [upd]; split <;> rfl

/-- 깨어난 뒤 제 자리의 묶음을 잊는다: 다시 `d`와 메모리가 말하는 것이 같다 -/
theorem run_awake (I : Impl) (h0 : m.MEMS[0]? = some 0) {b k tx : Nat} {st : Option Nat} {w : List Val} (hd : dd b = some ⟨k, tx, st, some w⟩) (hb : ∃ c ∈ rs.cs, c.b = b)
    (hg : ∀ d (mm : Mp) (rs' : Rs Lg Call), ∀ c ∈ rs.cs, Multi.Good (Kt F m) (cf I F tys names m) d mm rs' c) (hW : Rn I F tys names m (upd dd b none) dd xs t rs W s) :
    Rn I F tys names m (upd dd b (some ⟨k, tx, none, some w⟩)) (upd dd b (some ⟨k, tx, none, some w⟩)) xs t rs W s := by
  useI I, noHost
  have hW := hW.mem (m' := Mx m (upd dd b (some ⟨k, tx, none, some w⟩)) xs) (fun got hx => hx.put hd ⟨rfl, rfl, by rintro _ ⟨⟩⟩ (hx.2.2.2 _ _ hd).2 fun _ _ => rfl)
    ⟨fun c hc => hg _ _ _ c hc, fitG I h0 fun b' r si h1 h2 => by
      simp only [upd] at h1 ⊢
      split at h1
      · cases h1
      · rw [if_neg ‹_›]; exact h1⟩
  refine to_d hW (fun b' => ?_) ⟨fun c hc => hg _ _ _ c hc, fitG I h0 Sub.rfl'⟩
  by_cases e : b' = b
  · exact .inr (e ▸ hb)
  · exact .inl (by simp [upd, e])

/-- 사건을 받고 깨어난 모습. `ev i c`: 사건 -/
def Woke (I : Impl) (F : List funcinst) (tys : List (List valtype × List valtype)) (names : Nat → Option String) (m : moduleinst) (t ev i c : Nat) (r : CS) (W : CW prog (WT Gh)) (s : store) : Prop :=
  r.task = t ∧ r.ret = true ∧ r.solo = true ∧ r.me = none ∧ r.ex = ask ∧ i < 2 ^ 28 ∧ c ≤ 1 ∧ ∃ (dd : D) (k tx si S : Nat) (x : Call), k < 64 ∧ tx < 2 ^ 28 ∧ si < 2 ^ 32 ∧ r.sto.1 = k ∧
    ((ev = 4 ∧ ∃ (o e g h : Nat) (rcv : Option Val), (c = 0 ∧ rcv.isSome ∨ c = 1 ∧ rcv = none) ∧ dd e = some ⟨k, tx, some si, some rcv.toList⟩ ∧
        Rn I F tys names m (upd dd e none) dd [] t { hs := [(si, S), (i, o), (tx, g)], cs := [Fi o e { ix := some i, ws := some S } .fin rcv, Fo o e tx none none none False .idle none g h], ws := [(S, [o], 0)], x := some x } W s) ∨
     (ev = 5 ∧ i = tx ∧ ∃ (o e g h : Nat) (rcv snt : Option Val) (cl : Prop) (w : List Val), (∀ v, snt = some v → al o rcv cl o v) ∧ dd h = some ⟨k, tx, some si, some w⟩ ∧
        Rn I F tys names m (upd dd h none) dd [] t { hs := [(si, S), (tx, g)], cs := [Fo o e tx (some S) none rcv cl .fin snt g h], ws := [(S, [g], 0)], x := some x } W s))

/-- 기다리던 사건이 왔다 -/
theorem wake (I : Impl) (h0 : m.MEMS[0]? = some 0) {g : Gh} {r : CS} {w n : Nat} {es : List Nat} {ws : List (Nat × List Nat × Nat)} (hF : Fk d ⟨g, r, .set w⟩) (he : r.ex = ask) (hme : r.me = none) (hso : r.solo = true) (hws : g.rs.ws = (w, es, n) :: ws)
    (hW : Rn I F tys names m d d [] r.task { g.rs with ws := (w, es, n - 1) :: ws } W s) {Q : Nat × Nat × Nat → HV → Prop} {T : Prop}
    (hq : ∀ ev i c V, Woke I F tys names m r.task ev i c r { W with V := V } s → Q (ev, i, c) V) : ∀ o ∈ es, TakeEv W.V T (· = r.task) o Q := by
  useI I, noHost
  obtain ⟨p, k, tx, si, S, x, hd, hk, hp, hsi, hkS, hst, hrt, hrs⟩ := hF
  dsimp only at hrs hrt hst hkS
  cases hkS
  rw [hrs] at hws hW
  cases hws
  have hat := (hW.fact.choose_spec.2.2.2 _ _ hd).1
  obtain ⟨-, -, htx, -, -⟩ := hat
  have hsi : si < 2 ^ 32 := by omega
  -- 이제 자지 않는다: 제 자리에 아무도 기대지 않는다
  have hsub : Sub (upd d p.b none) d := Sub.clr
  have hW := to_d (d' := upd d p.b none) hW (fun b => by
    by_cases h : b = p.b
    · obtain ⟨c, hc, hb⟩ := p.mem_b (tx := tx) (k := k) (ws := some w)
      exact .inr ⟨c, hc, hb.trans h.symm⟩
    · exact .inl (by simp [upd, h])) (gds_pd I h0 hsub hk hd hp)
  intro o ho
  cases p with
  | rd o1 e i g h =>
    obtain rfl := List.mem_singleton.mp ho
    have hg2 : ∀ ys : List Val, Gds (Kt F m) (cf I F tys names m) (upd d e none) (Mx m (upd d e (some ⟨k, tx, some si, some ys⟩)) []) [] [Fo o e tx none none none False .idle none g h] := fun ys => by
      refine .cons (fun _ _ => good_out (.inl ⟨rfl, rfl⟩)) (gds0 I h0 fun b r si h1 h2 => ?_)
      simp only [upd] at h1 ⊢
      split at h1
      · cases h1
      · rw [if_neg ‹_›]; exact h1
    refine fut_takeR (rs := { hs := [(si, w), (i, o), (tx, g)], ws := [(w, [o], 0)], x := some x }) (rest := [Fo o e tx none none none False .idle none g h]) (m2 := fun ys => Mx m (upd d e (some ⟨k, tx, some si, some ys⟩)) []) hW ⟨rfl, rfl⟩ (fun calls => fil calls o e) plain
      (fun ys g' s' hx => ?_) hg2 (fun v V hv hW => hq _ _ _ _ ?_) (fun V hW => hq _ _ _ _ ?_) (fun h => by cases h)
    · have := hx.2.2.2 _ _ hd
      refine hx.put hd ⟨rfl, rfl, fun _ h => h⟩ ?_ fun b hb => by simp [upd, hb]
      have := this.2; simpa [upd, Pd.w, Pd.b] using this
    · exact ⟨rfl, hrt, hso, hme, he, hp, by decide, upd d e (some ⟨k, tx, some si, some [v]⟩), k, tx, si, w, x, hk, htx, hsi, hst, .inl ⟨rfl, o, e, g, h, some v, .inl ⟨rfl, rfl⟩, by simp [upd], by rw [upd_upd]; exact hW⟩⟩
    · exact ⟨rfl, hrt, hso, hme, he, hp, by decide, upd d e (some ⟨k, tx, some si, some []⟩), k, tx, si, w, x, hk, htx, hsi, hst, .inl ⟨rfl, o, e, g, h, none, .inr ⟨rfl, rfl⟩, by simp [upd], by rw [upd_upd]; exact hW⟩⟩
  | wr o1 e g h rcv cl v =>
    obtain rfl := List.mem_singleton.mp ho
    refine fut_takeW (rs := { hs := [(si, w), (tx, o)], ws := [(w, [o], 0)], x := some x }) (rest := []) hJ hW rfl (fun calls => fol calls o1 e rcv cl) (fun _ => ⟨_, rfl⟩) hp
      (Mx.ind fun r hr => by rw [show d h = _ from hd] at hr; cases hr; simp [Pd.w]) (gds0 I h0 hsub) (fun gone V hW => hq _ _ _ _ ?_) (fun h => by cases h)
    exact ⟨rfl, hrt, hso, hme, he, htx, by cases gone <;> decide, _, k, tx, si, w, x, hk, htx, hsi, hst, .inr ⟨rfl, rfl, o1, e, o, h, rcv, _, cl, _, by cases gone <;> rintro _ ⟨⟩; exact hp, hd, hW⟩⟩

/-! ## 읽기와 쓰기 -/

theorem hbq : ValType.beqOpt (some .u32) (some .u32) = true := by simp [ValType.beqOpt, ValType.beq]
theorem gb_ok {c : Canon} {p : Nat} {dir : Direction} (hc : c.cx.mem = 0) (h1 : 4 ∣ p) (h2 : p + 4 ≤ mlen s m) : GbOk m (some .u32) { c.cx with direction := dir } p s :=
  ⟨hc, by show p = alignTo p 4; unfold alignTo; omega, h2⟩

/-- 마지막 버퍼로 읽는 동안에도, 자는 호출의 자리는 그대로이다 -/
theorem fitX (I : Impl) (h0 : m.MEMS[0]? = some 0) {e : Nat} (hd : d e = none) : Fit (Kt F m) (cf I F tys names m) d (fun g => Mx m d (g e) g) := by
  rintro f ⟨p, k, tx, si, S, x, h1, hk, h2, -, -, -, -, h6⟩ c hc
  rw [h6] at hc
  have hne : e ≠ p.b := fun h => by rw [← h, hd] at h1; cases h1
  cases p with
  | rd o e1 i g h =>
    rcases List.mem_cons.mp hc with rfl | hc
    · refine good_fIn (fun calls => fil calls o e1) plain (.inl ⟨rfl, rfl⟩) ?_
      rintro _ _ ⟨⟩ got v hv
      have := xf_rd (K := Kt F m) I h0 (xs := got e) (r := ⟨k, tx, some si, none⟩) h1 rfl hk got v hv
      have hu : ∀ ys : List Val, upd got e1 ys e = got e := fun ys => by simp only [upd]; exact if_neg hne
      simpa only [Pd.b, hu] using this
    · obtain rfl := List.mem_singleton.mp hc
      exact good_out (.inl ⟨rfl, rfl⟩)
  | wr o e1 g h rcv cl v =>
    obtain rfl := List.mem_singleton.mp hc
    refine good_fOut hJ (fun calls => fol calls o e1 rcv cl) (fun _ => ⟨_, rfl⟩) rfl (by rintro _ ⟨⟩; exact h2) ?_
    rintro _ _ ⟨⟩
    exact ⟨v, rfl, fun got => xf_wr I h0 rfl fun s hs => (hs.2.2.2 _ _ h1).2⟩

section
variable {r : CS} {Q0 : AnsP prog Gh} {cn : Canon} {a1 a2 : CoreValType} {i o e tx g h ptr k : Nat} {x : Call}

/-- 자리의 버퍼로 읽기를 시작한다 -/
theorem run_readS (I : Impl) (h0 : m.MEMS[0]? = some 0) (ht : r.task = t) (hk : k < 64) (hd : d e = some ⟨k, tx, none, some []⟩) (hp : ptr = bB + 4 * k)
    (hW : Rn I F tys names m d d [] t { hs := [(i, o), (tx, g)], cs := [Fi o e { ix := some i } .idle none, Fo o e tx none none none False .idle none g h], x := some x } W s)
    (hbl : ∀ d', d' e = some ⟨k, tx, none, none⟩ → ∀ W s, Rn I F tys names m d' d' [] t { hs := [(i, o), (tx, g)], cs := [Fi o e { ix := some i } (.busy (rbuf reads k) false) none, Fo o e tx none none none False .idle none g h], x := some x } W s → Q0 [(.i32, BLOCKED)] r W s)
    (hq : ∀ d' c rcv, (c = 0 ∧ rcv.isSome = true ∨ c = 1 ∧ rcv = none) → d' e = some ⟨k, tx, none, some rcv.toList⟩ → ∀ W s, Rn I F tys names m d' d' [] t { hs := [(i, o), (tx, g)], cs := [Fi o e { ix := some i } .fin rcv, Fo o e tx none none none False .idle none g h], x := some x } W s → Q0 [(.i32, c)] r W s) :
    CopyOk (Env0.mk I prog F tys names m) (Kt F m) (Inv (Kt F m) (cf I F tys names m)) cn false true (some .u32) reads [(a1, i), (a2, ptr)] r W s Q0 := by
  useI I, noHost
  subst hp
  obtain ⟨_, hx⟩ := hW.fact
  have hl := hx.1.2.1
  have hn : ∀ r, d e = some r → r.set = none := fun r h => by rw [hd] at h; cases h; rfl
  have hsub : ∀ w, Sub d (upd d e (some ⟨k, tx, none, w⟩)) := fun w => Sub.new rfl Sub.rfl' hn
  have he : ∀ w : Option (List Val), upd d e (some ⟨k, tx, none, w⟩) e = some ⟨k, tx, none, w⟩ := fun w => by simp [upd]
  have hch : ∀ w : Option (List Val), ∀ b, upd d e (some ⟨k, tx, none, w⟩) b = d b ∨ b = e := fun w b => by
    by_cases h : b = e
    · exact .inr h
    · exact .inl (by simp [upd, h])
  have hg : ∀ {d : D} {mm : Mp}, Fit (Kt F m) (cf I F tys names m) d mm → Gds (Kt F m) (cf I F tys names m) d mm [] [Fo o e tx none none none False .idle none g h] := fun hf => .cons (fun _ _ => good_out (.inl ⟨rfl, rfl⟩)) ⟨(fun _ h => by cases h), hf⟩
  have hD : ∀ got v, FitO (some .u32) v → Xf (Kt F m) (.host [v] 0 1) (rbuf reads k) v (fun s => Mx m (upd d e (some ⟨k, tx, none, none⟩)) [] (upd got e []) s) (fun s => Mx m (upd d e (some ⟨k, tx, none, none⟩)) [] (upd got e [v]) s) :=
    xf_rd I h0 (r := ⟨k, tx, none, none⟩) (he _) rfl hk
  refine fut_readA (rs := { hs := [(i, o), (tx, g)], x := some x }) (rest := [Fo o e tx none none none False .idle none g h]) (m1 := Mx m (upd d e (some ⟨k, tx, none, none⟩)) []) (m2 := fun ys => Mx m (upd d e (some ⟨k, tx, none, some ys⟩)) [])
    (cfok I h0) hW ht ⟨rfl, rfl⟩ (fun calls => fil calls o e) plain h0 hbq rfl (List.mem_cons_self ..) (gb_ok (m := m) rfl (by unfold bB; omega) (by unfold bB; omega)) (fun got hx => hx.put hd ⟨rfl, rfl, fun _ h => h⟩ (by simpa [upd] using cell_nil) fun b hb => by simp [upd, hb]) hD
    (fun ys g' s' hx => ?_) (hg (fitG I h0 (hsub _))) (fun _ => hg (fitG I h0 (hsub _))) (fun W s hW => ?_) (fun v W s hv hW => ?_) (fun W s hW => ?_)
  · have h1 := hx.put (got' := g') (rc' := ⟨k, tx, none, some ys⟩) (he _) ⟨rfl, rfl, fun _ h => h⟩ (by have := (hx.2.2.2 _ _ (he _)).2; simpa [upd] using this) fun b hb => by simp [upd, hb]
    rwa [upd_upd] at h1
  · refine hbl _ (he _) W s (to_d hW (fun b => ?_) ⟨fun c hc => ?_, fitG I h0 Sub.rfl'⟩)
    · exact (hch _ b).imp id fun h => ⟨_, List.mem_cons_self .., h.symm⟩
    · rcases List.mem_cons.mp hc with rfl | hc
      · exact good_fIn (fun calls => fil calls o e) plain (.inl ⟨rfl, rfl⟩) (by rintro _ _ ⟨⟩; exact hD)
      · exact (hg (fitG I h0 (hsub _))).1 c hc
  · refine hq _ 0 (some v) (.inl ⟨rfl, rfl⟩) (he _) W s (to_d hW (fun b => ?_) (.cons (fun _ _ => good_in) (hg (fitG I h0 Sub.rfl'))))
    exact (hch _ b).imp id fun h => ⟨_, List.mem_cons_self .., h.symm⟩
  · refine hq _ 1 none (.inr ⟨rfl, rfl⟩) (he _) W s (to_d hW (fun b => ?_) (.cons (fun _ _ => good_in) (hg (fitG I h0 Sub.rfl'))))
    exact (hch _ b).imp id fun h => ⟨_, List.mem_cons_self .., h.symm⟩

/-- 마지막 버퍼로 읽고 기다린다 -/
theorem run_readW (I : Impl) (h0 : m.MEMS[0]? = some 0) (ht : r.task = t) (hr : r.me = none) (hso : r.solo = true) (hex : r.ex = ask) (hd : d e = none) (hp : ptr = bB + 256)
    (hW : Rn I F tys names m d d [] t { hs := [(i, o), (tx, g)], cs := [Fi o e { ix := some i } .idle none, Fo o e tx none none none False .idle none g h], x := some x } W s)
    (hq : ∀ c rcv, (c = 0 ∧ rcv.isSome = true ∨ c = 1 ∧ rcv = none) → ∀ W s, Rn I F tys names m d d rcv.toList t { hs := [(i, o), (tx, g)], cs := [Fi o e { ix := some i } .fin rcv, Fo o e tx none none none False .idle none g h], x := some x } W s → Q0 [(.i32, c)] r W s) :
    CopyOk (Env0.mk I prog F tys names m) (Kt F m) (Inv (Kt F m) (cf I F tys names m)) cn false true (some .u32) readsW [(a1, i), (a2, ptr)] r W s Q0 := by
  useI I, noHost
  subst hp
  obtain ⟨_, hx⟩ := hW.fact
  have hl := hx.1.2.1
  have hg : ∀ {mm : Mp}, Fit (Kt F m) (cf I F tys names m) d mm → Gds (Kt F m) (cf I F tys names m) d mm [] [Fo o e tx none none none False .idle none g h] := fun hf => .cons (fun _ _ => good_out (.inl ⟨rfl, rfl⟩)) ⟨(fun _ h => by cases h), hf⟩
  exact fut_read (rs := { hs := [(i, o), (tx, g)], x := some x }) (rest := [Fo o e tx none none none False .idle none g h]) (m2 := fun ys => Mx m d ys)
    (cfok I h0) hW ht hr hso (by rw [hex]; rfl) (fun calls => fil calls o e) plain h0 hbq rfl (List.mem_cons_self ..) (gb_ok (m := m) rfl (by decide) (by unfold bB; omega)) (fun _ h => h) (fun ys => Mx.ind fun r h => by rw [hd] at h; cases h) (fun got v hv => xf_last I h0 got v hv)
    (hg (fitX I h0 hd)) (fun _ => hg (fitG I h0 Sub.rfl')) (fun v W s _ hW => hq 0 (some v) (.inl ⟨rfl, rfl⟩) W s hW) (fun W s hW => hq 1 none (.inr ⟨rfl, rfl⟩) W s hW)

/-- 마지막 버퍼의 답을 보내고 기다린다 -/
theorem run_writeW (I : Impl) (h0 : m.MEMS[0]? = some 0) (ht : r.task = t) (hr : r.me = none) (hso : r.solo = true) (hex : r.ex = ask) (hd : d h = none) (hp : ptr = bB + 256) {rcv : Option Val} {cl : Prop} {v : Val} (hal : al o rcv cl o v)
    (hW : Rn I F tys names m d d [v] t { hs := [(tx, g)], cs := [Fo o e tx none none rcv cl .idle none g h], x := some x } W s)
    (hq : ∀ c snt, c ≤ 1 → (∀ v, snt = some v → al o rcv cl o v) → ∀ W s, Rn I F tys names m d d [v] t { hs := [(tx, g)], cs := [Fo o e tx none none rcv cl .fin snt g h], x := some x } W s → Q0 [(.i32, c)] r W s) :
    CopyOk (Env0.mk I prog F tys names m) (Kt F m) (Inv (Kt F m) (cf I F tys names m)) cn false false (some .u32) writesW [(a1, tx), (a2, ptr)] r W s Q0 := by
  useI I, noHost
  subst hp
  obtain ⟨_, hx⟩ := hW.fact
  have hl := hx.1.2.1
  exact fut_write (rs := { hs := [(tx, g)], x := some x }) (rest := []) (m1 := Mx m d [v])
    (cfok I h0) hJ hW ht hr hso (by rw [hex]; rfl) (fun calls => fol calls o e rcv cl) (fun _ => ⟨_, rfl⟩) h0 hbq rfl (List.mem_cons_self ..) (gb_ok (m := m) rfl (by decide) (by unfold bB; omega)) (fun _ h => h) (Mx.ind fun r h => by rw [hd] at h; cases h)
    (fun got => xf_wr I h0 (c := writesW) (j := 64) rfl fun s hs => hs.2.1) hal (gds0 I h0 Sub.rfl')
    (fun gone W s hW => hq _ _ (by cases gone <;> decide) (by cases gone <;> rintro _ ⟨⟩; exact hal) W s hW)
end

theorem first_zero {l : List Nat} {k : Nat} (h : l.findIdx (fun x => x == 0) = k) (hk : k < l.length) : l[k]? = some 0 := by
  subst h
  rw [List.getElem?_eq_getElem hk]
  have := List.findIdx_getElem (w := hk)
  simpa using this

/-- 자리를 얻었다: 제 채널 앞으로 적는다 -/
theorem run_take (I : Impl) (h0 : m.MEMS[0]? = some 0) {i o e tx g h k : Nat} {x : Call} (hk : k < 64) (hd : d e = none)
    (hz : (wds s m tB 64).findIdx (fun x => x == 0) = k) (htx : 0 < tx ∧ tx < 2 ^ 28) (hm : MemOk s' m x0 ∧ 1114112 ≤ mlen s' m ∧ mlen s' m ≤ capB)
    (h1 : wds s' m tB 64 = (wds s m tB 64).set k tx) (h2 : wds s' m bB 129 = wds s m bB 129)
    (hW : Rn I F tys names m d d [] t { hs := [(i, o), (tx, g)], cs := [Fi o e { ix := some i } .idle none, Fo o e tx none none none False .idle none g h], x := some x } W s) :
    Rn I F tys names m (upd d e (some ⟨k, tx, none, some []⟩)) (upd d e (some ⟨k, tx, none, some []⟩)) [] t { hs := [(i, o), (tx, g)], cs := [Fi o e { ix := some i } .idle none, Fo o e tx none none none False .idle none g h], x := some x } W s' := by
  useI I, noHost
  have hz : sld32 s m x0 (tB + 4 * k) = 0 := by
    have := first_zero hz (by rw [wds_length]; exact hk)
    simpa [wds_get hk] using this
  have hg : ∀ {d : D} {mm : Mp}, Fit (Kt F m) (cf I F tys names m) d mm → Gds (Kt F m) (cf I F tys names m) d mm [] [Fi o e { ix := some i } .idle none, Fo o e tx none none none False .idle none g h] := fun hf =>
    .cons (fun _ _ => good_fIn (fun calls => fil calls o e) plain (.inl ⟨rfl, rfl⟩) (by rintro _ _ ⟨⟩)) (.cons (fun _ _ => good_out (.inl ⟨rfl, rfl⟩)) ⟨(fun _ h => by cases h), hf⟩)
  have hW := hW.mem (fun got hx => hx.take hk hz htx hm h1 h2 e) (hg (fitG I h0 (Sub.new rfl Sub.rfl' fun r h => by rw [hd] at h; cases h)))
  refine to_d hW (fun b => ?_) (hg (fitG I h0 Sub.rfl'))
  by_cases hb : b = e
  · exact .inr ⟨_, List.mem_cons_self .., hb.symm⟩
  · exact .inl (by simp [upd, hb])

end
end AskEx
