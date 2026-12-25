import TotalEx.Spec
import Jeongbon.Tool.Co
import Jeongbon.Assemble.ReactU

/-! # total의 불변식 -/

namespace TotalEx
open Jeongbon Jeongbon.Wasm Jeongbon.Logic Jeongbon.Rules Jeongbon.Assemble Jeongbon.Assemble.React Jeongbon.Lib Jeongbon.Abi

/-- 읽기를 기다리는 호출의 메모: 스트림의 두 끝, 핸들, 지난 객체들, 지난 읽기까지 받은 값 -/
structure Gh where
  o : Nat
  e : Nat
  i : Nat
  f : Nat → Option Obj
  rcv : List Val

abbrev Kt (_ : List funcinst) (_ : moduleinst) : Contracts := .of []
abbrev World := CW prog (WT Gh)

def Mem (m : moduleinst) (s : store) : Prop := MemOk s m x0 ∧ mlen s m = 1114112
/-- `got`이 버퍼에 놓여 있다 -/
def Got (m : moduleinst) (got : List Val) (s : store) : Prop := Mem m s ∧ Words m 1048576 got s
abbrev Low : Opts := { reads.cx with direction := .lower }
def buf : Buf := ⟨reads, Low, 1048576, 64⟩

/-- 스트림 하나가 살아 있는 명세의 상태 -/
def st (o e : Nat) (c : Option Nat) (l : Led) : prog.W := some { rd := o, wr := e, call := c, done := l.done, cur := l.cur, closed := l.closed, seen := l.seen }

/-- 스트림이 없는 세상. `f`는 지난 객체들이다. -/
def rest (f : Nat → Option Obj) (nt : Nat) (ex : Option Nat) : World := { w := none, V := { ob := f }, nt := nt, ex := ex }
/-- 핸들 `i`가 읽는 끝 `o`인 그림 -/
def pic (f : Nat → Option Obj) (i o : Nat) : HV := { hd := upd (fun _ => none) i (some o), n := 1, ob := f }
/-- `total`이 돌고 있다 (태스크 `t`). 명세의 상태와 두 끝은 `Pipe`가 얹는다. -/
def busy (t : Nat) (f : Nat → Option Obj) (i o : Nat) : World := { w := none, V := pic f i o, nt := 1, ex := some (t + 2) }
def cs (t : Nat) : CS := { task := t, ex := total }
/-- 읽기 안에서 기다린다 -/
def asleep (t : Nat) (g : Gh) : World := { busy t g.f g.i g.o with L := upd (fun _ => none) (t + 2) (some ⟨g, cs t, .on (.waitable g.o)⟩) }

def Idle (m : moduleinst) (nt : Nat) (ex : Option Nat) (W : World) (s : store) : Prop := ∃ f, W = rest f nt ex ∧ Quiet { ob := f } ∧ Mem m s
/-- 바깥이 스트림을 만들었고 아직 부르지 않았다 -/
def Full (m : moduleinst) (nt : Nat) (ex : Option Nat) (W : World) (s : store) : Prop :=
  ∃ o e f, o ≠ e ∧ Quiet { ob := f } ∧ Pipe (st o e none) .u32 { own := false } (rest f nt ex) o e none [] (fun _ s => Mem m s) W s
def Rest (m : moduleinst) (nt : Nat) (ex : Option Nat) (W : World) (s : store) : Prop := Idle m nt ex W s ∨ Full m nt ex W s

def Sleep (m : moduleinst) (t : Nat) (g : Gh) (W : World) (s : store) : Prop :=
  Pipe (st g.o g.e (some (t + 1))) .u32 { ix := some g.i, sw := true } (asleep t g) g.o g.e (some buf) g.rcv (Got m) W s

def Inv (m : moduleinst) (W : World) (s : store) : Prop :=
  Rest m 0 none W s ∨ ∃ t g, g.o ≠ g.e ∧ Quiet { ob := g.f } ∧ Sleep m t g W s

theorem src {o e : Nat} {c : Option Nat} (h : o ≠ e) : Src prog o e (st o e c) where
  write _ _ _ := rfl
  copied _ _ _ _ _ h1 := ⟨fun _ => h1, if_pos rfl⟩
  cancel _ _ _ := rfl
  drop _ _ := rfl
  seen _ _ _ := ⟨fun h1 => (h h1).elim, if_neg h⟩
  noNew _ _ _ _ _ := id
  noErr _ _ _ := id
  noRead _ _ := id
  noDrop _ h1 := h h1

theorem plain (n : Nat) : PlainTs (List.replicate n .u32) = true := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ]; exact ih

theorem quiet_ne {V : HV} (h : Quiet V) {o e : Nat} : ∀ u x, u ≠ o → u ≠ e → V.ob u = some (.send x) → x.outside = false := fun u x _ _ => h.2 u x

section
variable {E : Env0} {K : Contracts}

theorem dst (I : Impl) {m : moduleinst} (h0 : m.MEMS[0]? = some 0) : Dst K .u32 buf (Got m) := by
  useI I, noHost
  refine dst_words h0 rfl ⟨rfl, rfl⟩ (by decide) (fun s h => ⟨h.1, ?_⟩) fun s s' h h1 h2 _ => ⟨h1.mem, h2.trans h.2⟩
  rw [h.2]; decide
end

/-- 돌려준 뒤에도 바깥은 다음 스트림을 만들 수 있다 -/
theorem rest_moves {I : Impl} {F tys names} {m : moduleinst} {K : Contracts} {nt : Nat} {ex : Option Nat} (hn : nt < TMAX) : Moves (Env0.mk I prog F tys names m) K (Rest m nt ex) := by
  useI I, noHost
  have h : Moves (Env0.mk I prog F tys names m) K (Full m nt ex) := by
    refine moves_cover ?_
    rintro W s ⟨o, e, f, h1, h2, h3⟩
    exact ⟨_, pipe_moves h1 (by rintro ⟨⟩) (src h1) (by rintro _ ⟨⟩) plain (fun _ => .inl hn) (quiet_ne h2) h2.1, h3, fun _ _ h => ⟨o, e, f, h1, h2, h⟩⟩
  refine moves_or (φ := Idle m nt ex) h (hq := ?a) (he := ?b) (hn := ?c)
  case a => rintro W s ⟨f, rfl, h, -⟩; exact h
  case b => rintro W s v u ⟨f, rfl, -, -⟩ h; exact h
  case c =>
    rintro W s a b c ⟨f, rfl, h1, h2⟩ ⟨rfl, rfl⟩ - -
    exact ⟨c, c + 1, f, by omega, h1, {}, _, pipe_born (V := { ob := f }) h2, rfl⟩

theorem moves {I : Impl} {F tys names} {m : moduleinst} (h0 : m.MEMS[0]? = some 0) {K : Contracts} : Moves (Env0.mk I prog F tys names m) K (Inv m) := by
  useI I, noHost
  refine moves_cover ?_
  rintro W s (h | ⟨t, g, h1, h2, h3⟩)
  · exact ⟨_, rest_moves (by decide), h, fun _ _ h => .inl h⟩
  · exact ⟨_, pipe_moves h1 (by rintro ⟨⟩) (src h1) (by rintro _ ⟨⟩; exact dst I h0) plain (fun _ => .inl (show 1 < TMAX by decide)) (quiet_ne h2) h2.1, h3, fun _ _ h => .inr ⟨t, g, h1, h2, h⟩⟩

/-- 바깥은 취소하지 않고, 기다리는 자리는 읽기 안뿐이다 -/
theorem inv_no {m : moduleinst} {W : World} {s : store} (h : Inv m W s) : (∀ t, W.V.cq t = false) ∧ ∀ i g r k, (∀ o, k ≠ .on o) → W.L i ≠ some ⟨g, r, k⟩ := by
  rcases h with ((⟨f, rfl, -, -⟩ | ⟨o, e, f, -, -, l, V', ⟨rd, wr, got, -, -, rfl, -⟩, rfl⟩) | ⟨t, g, -, -, l, V', ⟨rd, wr, got, -, -, rfl, -⟩, rfl⟩)
  · exact ⟨fun _ => rfl, fun _ _ _ _ _ h => by cases h⟩
  · exact ⟨fun _ => rfl, fun _ _ _ _ _ h => by cases h⟩
  · refine ⟨fun _ => rfl, fun k' g r k hk h6 => ?_⟩
    simp only [asleep, upd] at h6
    split at h6 <;> cases h6
    exact hk _ rfl

theorem inv_core {m : moduleinst} {t : Nat} {g : Gh} {W : World} {s : store} (h : Inv m W s) (h1 : W.L (t + 2) = some ⟨g, cs t, .on (.waitable g.o)⟩) : Sleep m t g W s := by
  rcases h with ((⟨f, rfl, -, -⟩ | ⟨o, e, f, -, -, l, V', -, rfl⟩) | ⟨t', g', -, -, h⟩)
  · cases h1
  · cases h1
  · have h2 := h
    obtain ⟨l, V', -, rfl⟩ := h2
    simp only [asleep, upd] at h1
    split at h1 <;> cases h1
    exact h

theorem fin_rest {I : Impl} {F tys names} {m : moduleinst} {t : Nat} {W : World} {s : store} (h : Rest m 1 (some (t + 2)) W s) : Rest m 0 none (fin (Env0.mk I prog F tys names m) total W) s := by
  rcases h with (⟨f, rfl, h⟩ | ⟨o, e, f, h1, h2, l, V', h3, rfl⟩)
  · exact .inl ⟨f, rfl, h⟩
  · exact .inr ⟨o, e, f, h1, h2, l, V', h3, rfl⟩

/-- 닫힌 스트림을 버리고 나면: 받은 것이 건너온 전부이고, 바깥이 쓸 수 있는 끝은 남지 않는다 -/
theorem done_pipe {m : moduleinst} {o e i : Nat} {f : Nat → Option Obj} (h1 : o ≠ e) (h2 : Quiet { ob := f }) {rcv : List Val} {l : Led} {V : HV} {s : store}
    (h : PipeV .u32 { ix := some i, fin := true } { pic f i o with hd := upd (pic f i o).hd i none, n := (pic f i o).n - 1 } o e none rcv (fun _ s => Mem m s) l V s) :
    l.closed = true ∧ l.done = rcv ∧ Mem m s ∧ ∃ f', V = { ob := f' } ∧ Quiet { ob := f' } := by
  obtain ⟨rd, wr, got, g1, g2, rfl, g4⟩ := h
  cases g2 with
  | idle _ h => cases h
  | shut _ h => cases h
  | done g5 g6 =>
    rw [List.append_nil] at g1
    cases g1 with
    | shut =>
      refine ⟨rfl, rfl, g4, _, hv_ext (fun k => ?_) rfl (fun _ => rfl) (fun _ => rfl) rfl rfl, ?_⟩
      · simp only [two, pic, upd]; split <;> rfl
      · constructor
        · intro u x h
          simp only [two, pic, upd] at h
          split at h
          · cases h
          · split at h
            · cases h
            · exact h2.1 u x h
        · intro u x h
          simp only [two, pic, upd] at h
          split at h
          · cases h; rfl
          · split at h
            · cases h; rfl
            · exact h2.2 u x h
    | _ => cases g5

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
