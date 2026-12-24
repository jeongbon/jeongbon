import Jeongbon.Lib.Abi

/-!
# 성분 값 들어올리기: 모든 타입을 한 번에 (무신뢰, design.md 8.12.1의 1)

`load`와 `liftFlat`은 메모리를 읽기만 한다. `evalR M p`는 그런 프로그램 `p`를 바이트열 `M` 위에서 계산한다.
`vwp_eval` 하나가 `VWP`를 이 계산으로 바꾸므로 값 타입마다의 규칙이 없다. `Keeps`는 읽은 자리가 그대로이고
메모리가 줄지 않으면 같은 값을 읽는다는 틀 정리이고, `load`는 모든 타입에서 이것을 지킨다.
-/

namespace Jeongbon.Lib
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Rules Jeongbon.Elab Jeongbon.Abi Jeongbon.Assemble
set_option linter.unusedSectionVars false

/-- 읽기만 하는 프로그램의 계산. `none`: 다른 효과가 있다, `some none`: trap, `some (some a)`: 값 -/
def evalR (M : List Nat) {α : Type} : Prog α → Option (Option α)
  | .ret a => some (some a)
  | .trap => some none
  | .read 0 p n k => if p + n ≤ M.length then evalR M (k ((M.drop p).take n)) else some none
  | .size 0 k => evalR M (k M.length)
  | _ => none

/-- 저장소의 메모리를 수의 목록으로 -/
def membytes (s : store) (m : moduleinst) : List Nat := (smbytes s m x0).map byteNat

@[simp] theorem membytes_len {s : store} {m : moduleinst} : (membytes s m).length = mlen s m := by simp [membytes]

theorem membytes_txt {s : store} {m : moduleinst} {p n : Nat} (h : p + n ≤ mlen s m) :
    ((membytes s m).drop p).take n = txt s m p n := by
  rw [txt_bytes h, membytes, List.map_take, List.map_drop]

section
variable {K : Contracts} {cn : Canon} {T : Prop} {α β : Type} {s : store} {m : moduleinst} {M M' : List Nat}

/-- **읽기만 하는 프로그램의 `VWP`는 계산이다** -/
theorem vwp_eval (hm : m.MEMS[0]? = some 0) {p : Prog α} : ∀ {Q : α → store → Prop} {r : Option α},
    evalR (membytes s m) p = some r → (r = none → T) → (∀ a, r = some a → Q a s) → VWP K cn T p Q s := by
  induction p with
  | ret a => intro Q r h _ h2; exact h2 a (Option.some.inj h).symm
  | trap => intro Q r h h1 _; exact h1 (Option.some.inj h).symm
  | read a p n k ih =>
    intro Q r h h1 h2
    cases a with
    | succ a => simp [evalR] at h
    | zero =>
      refine vwp_read hm fun hb => ?_
      simp only [evalR, membytes_len, if_pos hb, membytes_txt hb] at h
      exact ih _ h h1 h2
  | size a k ih =>
    intro Q r h h1 h2
    cases a with
    | succ a => simp [evalR] at h
    | zero =>
      simp only [evalR, membytes_len] at h
      exact vwp_size hm (ih _ h h1 h2)
  | _ => intro Q r h; simp [evalR] at h

theorem evalR_bind {p : Prog α} {f : α → Prog β} : evalR M (p.bind f) = match evalR M p with
    | none => none | some none => some none | some (some a) => evalR M (f a) := by
  induction p with
  | read a p n k ih => cases a with
    | zero =>
      simp only [Prog.bind, evalR]; split
      · exact ih _
      · rfl
    | succ a => rfl
  | size a k ih => cases a with
    | zero => exact ih _
    | succ a => rfl
  | _ => rfl

/-! ## 틀 -/

/-- 읽는 자리 -/
def foot (M : List Nat) {α : Type} : Prog α → Nat → Prop
  | .read _ p n k, a => (p ≤ a ∧ a < p + n) ∨ foot M (k ((M.drop p).take n)) a
  | .size _ k, a => foot M (k M.length) a
  | _, _ => False

/-- 읽은 자리가 그대로이고 메모리가 줄지 않으면 값도 읽는 자리도 그대로다 -/
def Keeps (p : Prog α) : Prop := ∀ M M' v, evalR M p = some (some v) → M.length ≤ M'.length → (∀ a, foot M p a → M'[a]? = M[a]?) →
  evalR M' p = some (some v) ∧ ∀ a, foot M' p a ↔ foot M p a

theorem foot_bind {p : Prog α} {f : α → Prog β} {v : α} (h : evalR M p = some (some v)) (a : Nat) :
    foot M (p.bind f) a ↔ foot M p a ∨ foot M (f v) a := by
  induction p with
  | ret b => obtain rfl : b = v := by simpa [evalR] using h
             simp [Prog.bind, foot]
  | read c p n k ih => cases c with
    | zero =>
      simp only [evalR] at h; split at h
      · simp only [Prog.bind, foot, ih _ h, or_assoc]
      · simp at h
    | succ c => simp [evalR] at h
  | size c k ih => cases c with
    | zero => exact ih _ h
    | succ c => simp [evalR] at h
  | _ => simp [evalR] at h

theorem Keeps.ret (a : α) : Keeps (.ret a) := fun _ _ _ h _ _ => ⟨h, fun _ => .rfl⟩
theorem Keeps.trap : Keeps (.trap : Prog α) := fun _ _ _ h _ _ => by simp [evalR] at h

theorem Keeps.bind {p : Prog α} {f : α → Prog β} (hp : Keeps p) (hf : ∀ a, Keeps (f a)) : Keeps (p.bind f) := by
  intro M M' v h hl ha
  rw [evalR_bind] at h
  split at h <;> try simp at h
  rename_i x hx
  have h1 := hp M M' x hx hl fun a h' => ha a ((foot_bind hx a).mpr (.inl h'))
  have h2 := hf x M M' v h hl fun a h' => ha a ((foot_bind hx a).mpr (.inr h'))
  refine ⟨by rw [evalR_bind, h1.1]; exact h2.1, fun a => ?_⟩
  rw [foot_bind h1.1, foot_bind hx, h1.2, h2.2]

theorem Keeps.map {p : Prog α} {f : α → β} (hp : Keeps p) : Keeps (f <$> p) := hp.bind fun a => .ret (f a)

theorem Keeps.read {p n : Nat} : Keeps (readMem 0 p n) := by
  intro M M' v h hl ha
  simp only [readMem, evalR] at h ⊢
  split at h
  · rename_i hb
    have e : (M'.drop p).take n = (M.drop p).take n := by
      apply List.ext_getElem?; intro i
      by_cases hi : i < n
      · rw [List.getElem?_take_of_lt hi, List.getElem?_take_of_lt hi, List.getElem?_drop, List.getElem?_drop]
        exact ha _ (.inl ⟨by omega, by omega⟩)
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
    rw [if_pos (by omega), e]
    exact ⟨h, fun _ => .rfl⟩
  · simp at h

/-- 끝이 메모리 안인지 보고 이어 가기: 메모리가 늘어도 그대로다 -/
theorem Keeps.fits {n : Nat} {f : Prog β} (hf : Keeps f) :
    Keeps ((memLen 0).bind fun l => (trapIf (n > l)).bind fun _ => f) := by
  intro M M' v h hl ha
  have step : ∀ M : List Nat, evalR M ((memLen 0).bind fun l => (trapIf (n > l)).bind fun _ => f) = if n > M.length then some none else evalR M f := by
    intro M; simp only [memLen, Prog.bind, evalR, trapIf]; split <;> rfl
  have fstep : ∀ M : List Nat, ¬ n > M.length → ∀ a, foot M ((memLen 0).bind fun l => (trapIf (n > l)).bind fun _ => f) a ↔ foot M f a := by
    intro M hM a; simp only [memLen, Prog.bind, foot, trapIf, if_neg hM]
  rw [step] at h ⊢
  split at h
  · simp at h
  · rename_i hn
    have := hf M M' v h hl fun a h' => ha a ((fstep M hn a).mpr h')
    have hn' : ¬ n > M'.length := by omega
    rw [if_neg hn']
    exact ⟨this.1, fun a => by rw [fstep M hn, fstep M' hn', this.2]⟩

theorem Keeps.trapIf {p : Prop} [Decidable p] : Keeps (trapIf p) := by
  unfold Abi.trapIf; split
  · exact .trap
  · exact .ret _

theorem Keeps.loadInt {p n : Nat} {sg : Bool} : Keeps (loadInt 0 p n sg) := Keeps.read.bind fun _ => .ret _

theorem Keeps.mapM {f : β → Prog α} {l : List β} (h : ∀ b ∈ l, Keeps (f b)) : Keeps (l.mapM f) := by
  induction l with
  | nil => rw [List.mapM_nil]; exact .ret _
  | cons b l ih =>
    rw [List.mapM_cons]
    exact (h b (by simp)).bind fun a => (ih fun c hc => h c (by simp [hc])).bind fun _ => .ret _

theorem Keeps.char {i : Nat} : Keeps (convertI32ToChar i) := by
  unfold convertI32ToChar; split
  · exact .ret _
  · exact .trap

/-- 핸들 표를 쓰는 프로그램은 계산하지 않는다 -/
theorem Keeps.handle {o : HandleOp} {f : Nat → α} : Keeps (f <$> handleOp o) := fun _ _ _ h _ _ => by
  change evalR _ (Prog.bind (handleOp o) _) = _ at h
  simp [handleOp, Prog.bind, evalR] at h

end

/-! ## 모든 타입의 `load` -/

section
variable {cx : Opts} (h0 : cx.mem = 0)
include h0

theorem Keeps.strRange {p n : Nat} : Keeps (loadStringFromRange cx p n) := by
  unfold loadStringFromRange
  rw [h0]
  dsimp only
  have fin : ∀ (a b c : Nat) (d : List Nat → Option (List Char)) (g : StringHint) (q : Prop) [Decidable q],
      Keeps ((Abi.trapIf (b > MAX_STRING_BYTE_LENGTH)).bind fun _ => (Abi.trapIf q).bind fun _ => (memLen 0).bind fun len =>
        (Abi.trapIf (p + b > len)).bind fun _ => (readMem 0 p b).bind fun bs =>
          match d bs with | some cs => Prog.ret (Val.string (String.ofList cs) g a) | none => Prog.trap) := by
    intro a b c d g q _
    refine Keeps.trapIf.bind fun _ => Keeps.trapIf.bind fun _ => Keeps.fits (Keeps.read.bind fun _ => ?_)
    split
    · exact .ret _
    · exact .trap
  split
  · exact fin _ _ 0 _ _ _
  · exact fin _ _ 0 _ _ _
  · split <;> exact fin _ _ 0 _ _ _

theorem Keeps.str {p : Nat} : Keeps (loadString cx p) := by
  unfold loadString; rw [h0]
  exact Keeps.loadInt.bind fun _ => Keeps.loadInt.bind fun _ => .strRange h0

mutual
theorem load_keeps (t : ValType) (p : Nat) : Keeps (load cx p t) := by
  cases t with
  | bool | f32 | f64 => rw [load, h0]; exact Keeps.loadInt.bind fun _ => .ret _
  | u8 | u16 | u32 | u64 | s8 | s16 | s32 | s64 => rw [load, h0]; exact Keeps.loadInt.map
  | char => rw [load, h0]; exact Keeps.loadInt.bind fun _ => Keeps.char.map
  | string => rw [load]; exact .str h0
  | errorContext | own | borrow | stream | future => rw [load, h0]; exact Keeps.loadInt.bind fun _ => .handle
  | list t l => cases l with
    | some n => rw [load]; exact (Keeps.mapM fun _ _ => load_keeps t _).map
    | none =>
      rw [load, h0]
      exact Keeps.loadInt.bind fun _ => Keeps.loadInt.bind fun _ => Keeps.trapIf.bind fun _ => Keeps.trapIf.bind fun _ =>
        Keeps.fits (Keeps.mapM fun _ _ => load_keeps t _).map
  | record fs => rw [load]; exact (fields_keeps fs p).map
  | tuple ts => rw [load]; exact (tuple_keeps ts p 0).map
  | variant cs => rw [load, h0]; exact Keeps.loadInt.bind fun _ => case_keeps cs _ _
  | enum ls =>
    rw [load, h0]; refine Keeps.loadInt.bind fun _ => ?_
    split
    · exact .ret _
    · exact .trap
  | option t =>
    rw [load, h0]; refine Keeps.loadInt.bind fun _ => ?_
    dsimp only; split
    · exact .ret _
    · exact (load_keeps t _).bind fun _ => .ret _
    · exact .trap
  | result a b =>
    rw [load, h0]; refine Keeps.loadInt.bind fun _ => ?_
    dsimp only; split
    · exact (opt_keeps a _).map
    · exact (opt_keeps b _).map
    · exact .trap
  | map k v =>
    rw [load, h0]
    exact Keeps.loadInt.bind fun _ => Keeps.loadInt.bind fun _ => Keeps.trapIf.bind fun _ => Keeps.trapIf.bind fun _ =>
      Keeps.fits (Keeps.mapM fun _ _ => (load_keeps k _).bind fun _ => (load_keeps v _).bind fun _ => .ret _).map
  | flags ls => rw [load, h0]; exact Keeps.loadInt.bind fun _ => .ret _
theorem fields_keeps (fs : List (String × ValType)) (p : Nat) : Keeps (loadFields cx p fs) := by
  match fs with
  | [] => rw [loadFields]; exact .ret _
  | (l, t) :: fs => rw [loadFields]; exact (load_keeps t _).bind fun _ => (fields_keeps fs _).bind fun _ => .ret _
theorem tuple_keeps (ts : List ValType) (p i : Nat) : Keeps (loadTuple cx p i ts) := by
  match ts with
  | [] => rw [loadTuple]; exact .ret _
  | t :: ts => rw [loadTuple]; exact (load_keeps t _).bind fun _ => (tuple_keeps ts _ _).bind fun _ => .ret _
theorem case_keeps (cs : List (String × Option ValType)) (p k : Nat) : Keeps (loadCase cx p cs k) := by
  match cs, k with
  | [], _ => rw [loadCase]; exact .trap
  | (l, t) :: _, 0 => rw [loadCase]; exact (opt_keeps t _).map
  | _ :: cs, k + 1 => rw [loadCase]; exact case_keeps cs _ _
theorem opt_keeps (t : Option ValType) (p : Nat) : Keeps (loadOpt cx p t) := by
  match t with
  | none => rw [loadOpt]; exact .ret _
  | some t => rw [loadOpt]; exact (load_keeps t _).map
end
end

end Jeongbon.Lib
