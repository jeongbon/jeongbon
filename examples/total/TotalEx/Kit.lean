import TotalEx.Spec
import Jeongbon.Tool.Co
import Jeongbon.Assemble.ReactNK

/-! # total의 불변식 -/

namespace TotalEx
open Jeongbon Jeongbon.Assemble.React.Multi Jeongbon.Wasm Jeongbon.Logic Jeongbon.Rules Jeongbon.Assemble Jeongbon.Assemble.React Jeongbon.Lib Jeongbon.Abi

abbrev Kt (_ : List funcinst) (_ : moduleinst) : Contracts := .of []

def Mem (m : moduleinst) (s : store) : Prop := MemOk s m x0 ∧ mlen s m = 1114112
/-- `got`이 버퍼에 놓여 있다 -/
def Got (m : moduleinst) (got : List Val) (s : store) : Prop := Mem m s ∧ Words m 1048576 got s
abbrev Low : Opts := { reads.cx with direction := .lower }
def buf : Buf := ⟨reads, Low, 1048576, 64⟩

def sts (calls : Nat → Option Nat) (f : Nat → Option Str) : prog.W := ({ calls := calls, strs := f } : St)
/-- 읽는 끝이 `o`인 스트림의 장부 -/
def mk (o : Nat) (l : Led) : Str := { rd := o, done := l.done, cur := l.cur, closed := l.closed }

theorem sil (calls : Nat → Option Nat) (o e : Nat) : SiL prog (sts calls) (mk o) o e where
  write f d b vs h := by
    show (match f e with | some x => _ | none => _) = _
    rw [h]; rfl
  copied f d vs b c p h h1 := by
    refine ⟨fun x hx => ?_, ?_⟩
    · obtain rfl := Option.some.inj (h.symm.trans hx); exact h1
    · show (match f e with | some x => _ | none => _) = _
      rw [h]; rfl
  cancel _ _ _ _ _ := rfl
  drop f d b h := by
    show (match f e with | some x => _ | none => _) = _
    rw [h]; rfl
  seen f d c p h0 h := by
    refine ⟨fun x hx => ?_, ?_⟩
    · cases h0.symm.trans hx
    · show (match f o with | some x => _ | none => _) = _
      rw [h0]
      exact congrArg (St.mk calls) (upd_self h).symm
  noRead _ _ _ _ _ := id
  noDrop f l h0 _ h := by
    have h : (f o).isSome := h
    rw [h0] at h; cases h

theorem plain (n : Nat) : PlainTs (List.replicate n .u32) = true := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ]; exact ih

theorem dst (I : Impl) {K : Contracts} {m : moduleinst} (h0 : m.MEMS[0]? = some 0) : Dst K .u32 buf (Got m) := by
  useI I, noHost
  refine dst_words h0 rfl ⟨rfl, rfl⟩ (by decide) (fun s h => ⟨h.1, ?_⟩) fun s s' h h1 h2 _ => ⟨h1.mem, h2.trans h.2⟩
  rw [h.2]; decide

def cs (t : Nat) : CS := { task := t, ex := total }
def csr (t : Nat) : CS := (cs t).returned

/-- 바깥이 두 끝을 다 쥔 스트림이거나, 다 읽고 닫힌 스트림 -/
def Os (c : Chan Str) : Prop := (∃ o e, c = sIn (mk o) .u32 hR none [] o e) ∨ ∃ o e φ, c = cGone o e φ

abbrev Gh := Multi.Gh Str Nat Unit Unit

/-- 호출의 기록은 건네받은 읽는 끝이다 -/
def cf (I : Impl) (F tys names) (m : moduleinst) : Cf (Env0.mk I prog F tys names m) Str Nat Unit Unit where
  sts _ calls f := sts calls f
  Os := Os
  Own _ := False
  Ag st t a := st = true ∧ t = some .u32 ∧ ∃ o e, a = sInArg (mk o) .u32 o e
  M _ _ s := Mem m s
  En nm args cl o := nm = "total" ∧ args = [.stream o] ∧ ∃ e, cl = [sInArg (mk o) .u32 o e]

section
variable {I : Impl} {F tys} {names : Nat → Option String} {m : moduleinst} {K : Contracts}

theorem only {nm : String} {e : Export} (h : prog.iface.exports nm = some e) : nm = "total" ∧ e = total := by
  have h : (if nm = "total" then some total else none) = some e := h
  split at h <;> cases h
  exact ⟨‹_›, rfl⟩

theorem beq_u32 {t : Option ValType} (h : ValType.beqOpt (some .u32) t = true) : t = some .u32 := by
  rcases t with _ | t
  · simp [ValType.beqOpt] at h
  · cases t <;> simp [ValType.beqOpt, ValType.beq] at h; rfl

theorem cfok : CfOk K (cf I F tys names m) where
  nw _ calls f := by
    refine ⟨fun _ _ h => h, fun st t a _ h => ?_⟩
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨sIn (mk a) .u32 hR none [] a (a + 1), mk a {}, .inl ⟨_, _, rfl⟩, rfl, rfl, rfl, rfl, {}, rfl, .idle, .idle rfl rfl⟩
  os _ calls pr := by
    rintro _ (⟨o, e, rfl⟩ | ⟨o, e, φ, rfl⟩)
    · refine ⟨?_, fun N => sIn_ok (sil calls o e) plain (fun h => by cases h) (by rintro _ ⟨⟩)⟩
      rintro l g ⟨x, y, l0, -, -, h⟩; cases h <;> rfl
    · exact ⟨Chan.sgS fun _ _ _ _ h => h.1, fun N => cGone_ok⟩
  trap h := by cases h
  fk _ _ h := h.elim
  cxl _ _ _ _ h := h
  exps nm e h := by obtain ⟨-, rfl⟩ := only h; exact ⟨rfl, rfl, ⟨_, rfl⟩, by decide, by intro t ht; obtain rfl := List.mem_singleton.mp ht; exact .inr ⟨_, .inl rfl⟩⟩
  argA := by
    rintro _ l x y t (⟨o, e, rfl⟩ | ⟨o, e, φ, rfl⟩) h h1 h2 h3 h4
    · have hx : x.t = some .u32 ∧ x.stream = true := by obtain ⟨_, -, -, h⟩ := h; cases h <;> exact ⟨rfl, rfl⟩
      rw [hx.1] at h2
      exact ⟨sInArg (mk o) .u32 o e, rfl, .id, fun _ _ _ h => sIn_pm h3 h, ⟨hx.2, beq_u32 h2, _, _, rfl⟩, sInArg_ok, fun _ _ _ h => good_sIn (fun calls => sil calls o e) plain (.inr h) (by rintro _ ⟨⟩),
        fun _ _ _ _ => good_sIn (fun calls => sil calls o e) plain (.inl ⟨rfl, rfl⟩) (by rintro _ ⟨⟩)⟩
    · rw [h.2.1] at h4; cases h4
  argB := by
    rintro _ l x y (⟨o, e, rfl⟩ | ⟨o, e, φ, rfl⟩) h h1 h2
    · obtain ⟨_, -, h, -⟩ := h
      generalize ([] ++ [] : List Val) = q at h
      cases h <;> cases h2
    · rw [h.2.2.1] at h1; cases h1
  call nm e h _ calls f t args _ _ := by
    obtain ⟨rfl, rfl⟩ := only h
    refine ⟨fun _ _ => id, fun cl hA hc => ?_⟩
    cases hA with
    | stream hA =>
      cases hA
      obtain ⟨⟨-, -, o, e, rfl⟩, -⟩ := hc
      exact ⟨o, rfl, rfl, rfl, e, rfl⟩
    | one h => cases h
  fit _ _ h := h.elim

theorem gds0 {mm : Mp} {pr : List Nat} : Gds K (cf I F tys names m) () mm pr [] := ⟨(fun _ h => by cases h), fun _ h => h.elim⟩
theorem gds1 {mm : Mp} {pr : List Nat} {c : Chan Str} (h : ∀ rs, Good K (cf I F tys names m) () mm rs c) : Gds K (cf I F tys names m) () mm pr [c] :=
  ⟨fun c' hc => by obtain rfl := List.mem_singleton.mp hc; exact h _, fun _ h => h.elim⟩

/-- 읽고 있는 스트림: 핸들 `i`, 지금까지 받은 값 `rcv` -/
abbrev Ch (o e i : Nat) (fin : Bool) (rcv : List Val) : Chan Str := sIn (mk o) .u32 { ix := some i, fin := fin } none rcv o e

theorem ch_ok {mm : Mp} {rs : Rs Str Nat} {o e i fin rcv} : Good K (cf I F tys names m) () mm rs (Ch o e i fin rcv) :=
  good_sIn (fun calls => sil calls o e) plain (.inl ⟨rfl, rfl⟩) (by rintro _ ⟨⟩)
end

/-- 받은 값의 합 -/
theorem sum_app {a b : List Val} : sum (a ++ b) = sum a + sum b := by simp [sum]
theorem sum_words [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
    [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»] [«$R_swizzle.Impl»] [«$R_laneselect.Impl»]
    [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»] {m : moduleinst} {got : List Val} {s : store} (h : Words m 1048576 got s) : sum got = (wds s m 1048576 got.length).sum := by
  unfold sum
  conv => lhs; rw [h]
  rw [List.map_map]
  exact congrArg _ ((List.map_congr_left fun x _ => by simp [int]).trans (List.map_id _))

end TotalEx
