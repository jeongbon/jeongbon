import DoubleEx.Spec
import Jeongbon.Tool.Co
import Jeongbon.Assemble.ReactNK

/-! # double의 불변식 -/

namespace DoubleEx
open Jeongbon Jeongbon.Assemble.React.Multi Jeongbon.Wasm Jeongbon.Logic Jeongbon.Rules Jeongbon.Assemble Jeongbon.Assemble.React Jeongbon.Lib Jeongbon.Abi

abbrev Kt (_ : List funcinst) (_ : moduleinst) : Contracts := .of []

def Mem (m : moduleinst) (s : store) : Prop := MemOk s m x0 ∧ 1114112 ≤ mlen s m ∧ mlen s m ≤ capB
/-- `got`이 버퍼에 놓여 있다 -/
def Got (m : moduleinst) (got : List Val) (s : store) : Prop := Mem m s ∧ Words m 1048576 got s
abbrev Low : Opts := { reads.cx with direction := .lower }
abbrev Up : Opts := { writes.cx with direction := .lift }
def rbuf : Buf := ⟨reads, Low, 1048576, 64⟩
/-- 버퍼의 `i`번 칸부터 `k`칸 -/
def wbuf (i k : Nat) : Buf := ⟨writes, Up, 1048576 + 4 * i, k⟩

/-- 장부: 바깥이 만든 스트림이거나, 돌려준 스트림 -/
inductive Lg
  | i (x : In)
  | o (y : Out)
def gi : Option Lg → Option In
  | some (.i x) => some x
  | _ => none
def go : Option Lg → Option Out
  | some (.o y) => some y
  | _ => none

/-- 읽는 끝이 `o`인, 바깥이 만든 스트림의 장부 -/
def mki (o : Nat) (l : Led) : Lg := .i { rd := o, done := l.done, cur := l.cur, closed := l.closed }
def mko (h : Hst Nat) : Lg := .o { xs := h.p, took := h.took, want := h.want, seen := h.seen }
def sts (calls : Nat → Option Nat) (f : Nat → Option Lg) : prog.W := ({ calls := calls, ins := fun e => gi (f e), outs := fun e => go (f e) } : St)

section
variable {f : Nat → Option Lg} {e : Nat}
theorem in_upd (l : Option Lg) : (fun j => gi (upd f e l j)) = fun j => if j = e then gi l else gi (f j) := by funext j; simp only [upd]; split <;> rfl
theorem out_upd (l : Option Lg) : (fun j => go (upd f e l j)) = fun j => if j = e then go l else go (f j) := by funext j; simp only [upd]; split <;> rfl
theorem same {α : Type} {g : Nat → α} {a : α} (h : g e = a) : (fun j => if j = e then a else g j) = g := by
  funext j; split
  · subst_vars; rfl
  · rfl
/-- 바깥이 만든 스트림의 장부만 바뀐다 -/
theorem sts_in {calls} (x : In) (h : go (f e) = none) : sts calls (upd f e (some (.i x))) = ({ calls := calls, ins := set (fun j => gi (f j)) e (some x), outs := fun j => go (f j) } : St) := by
  unfold sts; rw [in_upd, out_upd]; exact congrArg (St.mk calls _) (same (g := fun j => go (f j)) h)
/-- 돌려준 스트림의 장부만 바뀐다 -/
theorem sts_out {calls} (y : Option Out) (h : gi (f e) = none) : sts calls (upd f e (y.map .o)) = ({ calls := calls, ins := fun j => gi (f j), outs := set (fun j => go (f j)) e y } : St) := by
  unfold sts; rw [in_upd, out_upd]
  have e1 : gi (y.map Lg.o) = none := by cases y <;> rfl
  have e2 : go (y.map Lg.o) = y := by cases y <;> rfl
  rw [e1, e2, same (g := fun j => gi (f j)) h]; rfl
end

/-- 건네받은 스트림을 읽는 일 -/
theorem sil (calls : Nat → Option Nat) (o e : Nat) : SiL prog (sts calls) (mki o) o e where
  write f d b vs h := by
    refine Eq.trans ?_ (sts_in _ (by rw [h]; rfl)).symm
    show (match gi (f e) with | some x => _ | none => _) = _
    rw [h]; rfl
  copied f d vs b c p h h1 := by
    refine ⟨⟨fun x hx => ?_, fun y hy => ?_⟩, ?_⟩
    · have hx : gi (f e) = some x := hx
      rw [h] at hx; cases hx; exact h1
    · have hy : go (f e) = some y := hy
      rw [h] at hy; cases hy
    · refine Eq.trans ?_ (sts_in _ (by rw [h]; rfl)).symm
      show (match gi (f e), go (f e) with | some x, _ => _ | none, some y => _ | none, none => _) = _
      rw [h]; rfl
  cancel _ _ _ _ _ := rfl
  drop f d b h := by
    refine Eq.trans ?_ (sts_in _ (by rw [h]; rfl)).symm
    show (match gi (f e) with | some x => _ | none => _) = _
    rw [h]; rfl
  seen f d c p h0 h := by
    refine ⟨⟨fun x hx => ?_, fun y hy => ?_⟩, ?_⟩
    · have hx : gi (f o) = some x := hx
      rw [h0] at hx; cases hx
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

/-- 성분이 읽는 끝을 먼저 버리면 바깥은 한 값도 안 건너갔다고 듣는다 -/
theorem sig (calls : Nat → Option Nat) (o e : Nat) : SiG prog (sts calls) (mki o) e := by
  intro f d b c h
  refine ⟨⟨fun x hx => ?_, fun y hy => ?_⟩, ?_⟩
  · exact Nat.zero_le _
  · have hy : go (f e) = some y := hy
    rw [h] at hy; cases hy
  · have := (sts_in (calls := calls) (f := f) (e := e) { rd := o, done := d, cur := none, closed := false } (by rw [h]; rfl)).symm
    refine Eq.trans ?_ (this.trans (congrArg (sts calls) (upd_self h)))
    show (match gi (f e), go (f e) with | some x, _ => _ | none, some y => _ | none, none => _) = _
    rw [h]
    show ({ calls := calls, ins := set _ e (some { rd := o, done := d ++ ([] : List Val).take (1 / 16), cur := none, closed := false }), outs := _ } : St) = _
    rw [List.take_nil, List.append_nil]; rfl

/-- `rcv`까지 받았을 때 보내도 되는 값, 닫아도 되는 값 -/
def al (o : Nat) (rcv : List Val) (p : Nat) (vs : List Val) : Prop := p = o ∧ vs <+: rcv.map dbl
def dn (rcv : List Val) (fin : Bool) (_ : Nat) (vs : List Val) : Prop := fin = true ∧ vs = rcv.map dbl
/-- 돌려준 스트림이 건네받은 스트림 `o`에 대해 기대는 것: 바깥이 `rcv`까지 썼다 (`fin`: 그리고 닫았다) -/
def Kn (o : Nat) (rcv : List Val) (fin : Bool) (l : Option Lg) : Prop := ∃ l0, l = some (mki o l0) ∧ Rk rcv (fin = true) l0
def Nd (o e : Nat) (rcv : List Val) (fin : Bool) : List (Nat × (Option Lg → Prop)) := [(e, Kn o rcv fin)]
theorem hJ {o e : Nat} {rcv : List Val} {fin : Bool} : ∀ f : Nat → Option Lg, (∀ p ∈ Nd o e rcv fin, p.2 (f p.1)) → Kn o rcv fin (f e) := fun _ h => h _ (List.mem_singleton.mpr rfl)

/-- 돌려준 스트림에 쓰는 일 -/
theorem sol (calls : Nat → Option Nat) (o e : Nat) (rcv : List Val) (fin : Bool) : SoL prog (al o rcv) (dn rcv fin) (sts calls) mko (fun f => Kn o rcv fin (f e)) where
  read f h p d n hf := by
    refine Eq.trans ?_ (sts_out (calls := calls) (f := f) (e := h) (some { xs := p, took := d, want := some n, seen := false }) (by rw [hf]; rfl)).symm
    show (match go (f h) with | some y => _ | none => _) = _
    rw [hf]; rfl
  copied f h p d n c q vs hj hf h1 h2 h3 h4 := by
    refine ⟨⟨fun x hx => ?_, fun y hy => ?_⟩, ?_⟩
    · have hx : gi (f h) = some x := hx
      rw [hf] at hx; cases hx
    · have hy : go (f h) = some y := hy
      rw [hf] at hy; cases hy
      obtain ⟨l0, e1, e2, e3⟩ := hj
      obtain ⟨rfl, h3⟩ := h3
      refine ⟨h1, h2, e, _, (by show gi (f e) = _; rw [e1]; rfl), rfl, h3.trans (e2.map dbl), fun hq => ?_⟩
      obtain ⟨hc, h5⟩ := h4 hq
      obtain ⟨g1, g2, g3⟩ := e3 hc
      exact ⟨g1, by rw [h5]; show _ = l0.done.map dbl; rw [g2]⟩
    · refine Eq.trans ?_ (sts_out (calls := calls) (f := f) (e := h) (some { xs := p, took := d ++ vs, want := none, seen := decide (q % 16 = 1) }) (by rw [hf]; rfl)).symm
      show (match gi (f h), go (f h) with | some x, _ => _ | none, some y => _ | none, none => _) = _
      rw [hf]; rfl
  cancel _ _ _ _ _ _ := rfl
  drop f h p d b hf := by
    refine Eq.trans ?_ (sts_out (calls := calls) (f := f) (e := h) none (by rw [hf]; rfl)).symm
    show (match gi (f h) with | some x => _ | none => _) = _
    rw [hf]; rfl

theorem plain (n : Nat) : PlainTs (List.replicate n .u32) = true := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ]; exact ih

theorem dst (I : Impl) {K : Contracts} {m : moduleinst} (h0 : m.MEMS[0]? = some 0) : Dst K .u32 rbuf (Got m) := by
  useI I, noHost
  refine dst_words h0 rfl ⟨rfl, rfl⟩ (by decide) (fun s h => ⟨h.1, ?_⟩) fun s s' h h1 h2 _ => ⟨h1.mem, by rw [h2]; exact h.2⟩
  exact Nat.le_trans (by decide) h.2.1
theorem lds (I : Impl) {K : Contracts} {m : moduleinst} (h0 : m.MEMS[0]? = some 0) {ds : List Val} {i n : Nat} (hi : i ≤ ds.length) (hn : n = ds.length - i) : Lds K .u32 (wbuf i n) (ds.drop i) (Got m ds) := by
  useI I, noHost
  exact lds_words h0 rfl (by simp [wbuf, hn]) fun s h => Words.drop h.2 hi

/-- 읽은 값을 두 배로 만든 것이 버퍼에 놓였다 -/
theorem words_dbl [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
    [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»] [«$R_swizzle.Impl»] [«$R_laneselect.Impl»]
    [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»] {m : moduleinst} {got : List Val} {s s' : store} (h : Words m 1048576 got s) (h' : wds s' m 1048576 got.length = (wds s m 1048576 got.length).map fun x => x * 2 % 2 ^ 32) :
    Words m 1048576 (got.map dbl) s' := by
  unfold Words at h ⊢
  rw [List.length_map, h', List.map_map]
  conv => lhs; rw [h]
  rw [List.map_map]
  exact List.map_congr_left fun x _ => by simp [dbl]

theorem sent_add {A ds : List Val} {k q : Nat} : A ++ ds.take k ++ (ds.drop k).take q = A ++ ds.take (k + q) := by
  rw [List.append_assoc, List.take_add]
theorem sent_all {rcv got : List Val} {n : Nat} (h : n = got.length) : rcv.map dbl ++ (got.map dbl).take n = (rcv ++ got).map dbl := by
  rw [List.take_of_length_le (by rw [List.length_map]; omega), List.map_append]
theorem al_seg {o k : Nat} {rcv got : List Val} : ∀ q ≤ ((got.map dbl).drop k).length, al o (rcv ++ got) o (rcv.map dbl ++ (got.map dbl).take k ++ ((got.map dbl).drop k).take q) := by
  intro q _
  rw [sent_add, al, List.map_append]
  exact ⟨rfl, (List.prefix_append_right_inj _).mpr (List.take_prefix ..)⟩

def cs (t : Nat) : CS := { task := t, ex := double }
def csr (t : Nat) : CS := (cs t).returned

/-- 건네받은 스트림: 바깥이 두 끝을 쥐었거나, 받다가 버렸거나, 다 읽고 닫았다. 돌려준 스트림: 쓰는 끝을 버렸다 -/
def Os (c : Chan Lg) : Prop :=
  (∃ o e, c = sIn (mki o) .u32 hR none [] o e) ∨ (∃ o e rcv, c = sInD (mki o) .u32 o e rcv) ∨ (∃ o e φ, c = cGone o e φ) ∨
  ∃ o e rcv fin g h, c = sOutD mko (al o rcv) (dn rcv fin) g h (Nd o e rcv fin)

abbrev Gh := Multi.Gh Lg Nat Unit Unit

/-- 호출의 기록은 건네받은 읽는 끝이다 -/
def cf (I : Impl) (F tys names) (m : moduleinst) : Cf (Env0.mk I prog F tys names m) Lg Nat Unit Unit where
  sts _ calls f := sts calls f
  Os := Os
  Own l := ∃ y, l = some (.o y)
  Ag st t a := st = true ∧ t = some .u32 ∧ ∃ o e, a = sInArg (mki o) .u32 o e
  M _ _ s := Mem m s
  En nm args cl o := nm = "double" ∧ args = [.stream o] ∧ ∃ e, cl = [sInArg (mki o) .u32 o e]

section
variable {I : Impl} {F tys} {names : Nat → Option String} {m : moduleinst} {K : Contracts}

theorem only {nm : String} {e : Export} (h : prog.iface.exports nm = some e) : nm = "double" ∧ e = double := by
  have h : (if nm = "double" then some double else none) = some e := h
  split at h <;> cases h
  exact ⟨‹_›, rfl⟩

theorem beq_u32 {t : Option ValType} (h : ValType.beqOpt (some .u32) t = true) : t = some .u32 := by
  rcases t with _ | t
  · simp [ValType.beqOpt] at h
  · cases t <;> simp [ValType.beqOpt, ValType.beq] at h; rfl

theorem good_in {mm : Mp} {rs : Rs Lg Nat} {o e i fin rcv} : Good K (cf I F tys names m) () mm rs (sIn (mki o) .u32 { ix := some i, fin := fin } none rcv o e) :=
  good_sIn (fun calls => sil calls o e) plain (.inl ⟨rfl, rfl⟩) (by rintro _ ⟨⟩)
theorem good_inD {mm : Mp} {rs : Rs Lg Nat} {o e rcv} : Good K (cf I F tys names m) () mm rs (sInD (mki o) .u32 o e rcv) :=
  good_sInD (fun calls => sil calls o e) fun calls => sig calls o e

theorem cfok : CfOk K (cf I F tys names m) where
  nw _ calls f := by
    refine ⟨fun _ _ h => h, fun st t a h0 h => ?_⟩
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨sIn (mki a) .u32 hR none [] a (a + 1), mki a {}, .inl ⟨_, _, rfl⟩, rfl, rfl, rfl, (sts_in (calls := calls) (f := f) (e := a + 1) { rd := a } (by rw [h0]; rfl)).symm, {}, rfl, .idle, .idle rfl rfl⟩
  os _ calls pr := by
    rintro _ (⟨o, e, rfl⟩ | ⟨o, e, rcv, rfl⟩ | ⟨o, e, φ, rfl⟩ | ⟨o, e, rcv, fin, g, h, rfl⟩)
    · refine ⟨?_, fun N => sIn_ok (sil calls o e) plain (fun h => by cases h) (by rintro _ ⟨⟩)⟩
      rintro l g ⟨x, y, l0, -, -, h⟩; cases h <;> rfl
    · exact ⟨Chan.sgS fun _ _ _ _ h => h.1, fun N => sInD_ok (sil calls o e) (sig calls o e) N⟩
    · exact ⟨Chan.sgS fun _ _ _ _ h => h.1, fun N => cGone_ok⟩
    · exact ⟨Chan.sgS fun _ _ _ _ h => h.1, fun N => sOutD_ok hJ (sol calls o e rcv fin) N⟩
  trap h := by cases h
  fk _ _ h := h.elim
  cxl _ _ _ _ h := h
  exps nm e h := by obtain ⟨-, rfl⟩ := only h; exact ⟨rfl, rfl, ⟨_, rfl⟩, by decide, by intro t ht; obtain rfl := List.mem_singleton.mp ht; exact .inr ⟨_, .inl rfl⟩⟩
  argA := by
    rintro _ l x y t (⟨o, e, rfl⟩ | ⟨o, e, rcv, rfl⟩ | ⟨o, e, φ, rfl⟩ | ⟨o, e, rcv, fin, g, h', rfl⟩) h h1 h2 h3 h4
    · have hx : x.t = some .u32 ∧ x.stream = true := by obtain ⟨_, -, -, h⟩ := h; cases h <;> exact ⟨rfl, rfl⟩
      rw [hx.1] at h2
      exact ⟨sInArg (mki o) .u32 o e, rfl, .id, fun _ _ _ h => sIn_pm h3 h, ⟨hx.2, beq_u32 h2, _, _, rfl⟩, sInArg_ok, fun _ _ _ h => good_sIn (fun calls => sil calls o e) plain (.inr h) (by rintro _ ⟨⟩),
        fun _ _ _ _ => good_in⟩
    · rw [h.2.1] at h4; cases h4
    · rw [h.2.1] at h4; cases h4
    · rw [h.2.1] at h4; cases h4
  argB := by
    rintro _ l x y (⟨o, e, rfl⟩ | ⟨o, e, rcv, rfl⟩ | ⟨o, e, φ, rfl⟩ | ⟨o, e, rcv, fin, g, h', rfl⟩) h h1 h2
    · obtain ⟨_, -, h, -⟩ := h
      generalize ([] ++ [] : List Val) = q at h
      cases h <;> cases h2
    · obtain ⟨-, -, _, -, h⟩ := h; cases h <;> cases h2
    · rw [h.2.2.1] at h1; cases h1
    · rcases h with ⟨-, -, h | ⟨l0, rfl, -⟩⟩
      · rw [h] at h1; cases h1
      · exact ⟨_, rfl⟩
  call nm e h _ calls f t args hr _ := by
    obtain ⟨rfl, rfl⟩ := only h
    refine ⟨fun o ho hc => ?_, fun cl hA hc => ?_⟩
    · obtain ⟨y, hc⟩ := hc
      match args, hr with
      | [.stream o'], hr =>
        have hr : go (f o') = none := hr.2
        obtain rfl : o = o' := by simpa [Val.endsList, Val.ends] using ho
        rw [hc] at hr; cases hr
    · cases hA with
      | stream hA =>
        cases hA
        obtain ⟨⟨-, -, o, e, rfl⟩, -⟩ := hc
        exact ⟨o, rfl, rfl, rfl, e, rfl⟩
      | one h => cases h
  fit _ _ h := h.elim

theorem gds0 {mm : Mp} {pr : List Nat} : Gds K (cf I F tys names m) () mm pr [] := ⟨(fun _ h => by cases h), fun _ h => h.elim⟩

/-- 읽고 있는 스트림: 핸들 `i`, 지금까지 받은 값 `rcv` -/
abbrev ChI (o e i : Nat) (fin : Bool) (rcv : List Val) : Chan Lg := sIn (mki o) .u32 { ix := some i, fin := fin } none rcv o e
/-- 쓰고 있는 스트림: 핸들 `j`, 지금까지 보낸 값 `sent`. `rcv`까지 받은 것에 기댄다 -/
abbrev ChO (o e j : Nat) (mi : Option Nat) (fin gone : Bool) (rcv sent : List Val) (g h : Nat) : Chan Lg := sOut mko (al o rcv) .u32 { ix := some j, fin := gone } o mi none sent g h (Nd o e rcv fin)

theorem good_out {mm : Mp} {rs : Rs Lg Nat} {o e j mi fin gone rcv sent g h} : Good K (cf I F tys names m) () mm rs (ChO o e j mi fin gone rcv sent g h) :=
  good_sOut hJ (fun calls => sol calls o e rcv fin) (fun _ => ⟨_, rfl⟩) (by rintro _ _ ⟨⟩) (by rintro _ _ ⟨⟩)
theorem good_outD {mm : Mp} {rs : Rs Lg Nat} {o e fin rcv g h} : Good K (cf I F tys names m) () mm rs (sOutD mko (al o rcv) (dn rcv fin) g h (Nd o e rcv fin)) :=
  good_sOutD hJ (fun calls => sol calls o e rcv fin) (fun _ => ⟨_, rfl⟩)

/-- 읽은 만큼 더 보내도 된다 -/
theorem more {d : Unit} {mm : Mp} {t : Nat} {rs : Rs Lg Nat} {W : CW prog (WT Gh)} {s : store} {o e i j g h fin gone cl rcv got sent} (hW : Run K (cf I F tys names m) d mm t { rs with cs := [ChI o e i cl (rcv ++ got), ChO o e j none fin gone rcv sent g h] } W s) :
    Run K (cf I F tys names m) d mm t { rs with cs := [ChO o e j none cl gone (rcv ++ got) sent g h, ChI o e i cl (rcv ++ got)] } W s := by
  refine Run.link (rs := rs) (hW.perm (List.Perm.swap ..)) good_out rfl rfl (fun _ h => h) ?_ ?_
  · intro p hp
    obtain rfl := List.mem_singleton.mp hp
    refine ⟨_, List.mem_singleton.mpr rfl, rfl, ?_⟩
    rintro l ⟨l0, h1, h2, h3⟩
    exact ⟨l0, h1, h2, fun hc => h3 ⟨rfl, hc⟩⟩
  · rintro l got' x y ⟨h1, gone', arr, l0, h2, h3, h4, h5⟩
    refine ⟨h1, gone', arr, l0, h2, h3, h4, fun hg => ⟨(h5 hg).1, (h5 hg).2.trans ?_⟩⟩
    rw [List.map_append]; exact List.prefix_append ..
end

end DoubleEx
