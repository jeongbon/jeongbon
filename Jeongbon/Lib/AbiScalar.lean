import Jeongbon.Lib.AbiVals

/-!
# 새 자리가 필요 없는 값 (무신뢰, design.md 8.12.1의 1)

수, 참거짓, 글자, 레코드, 갈래, 깃발, 길이가 정해진 목록은 내릴 때 `realloc`을 부르지 않는다(`Scalar`, `NoRe`).
그래서 `realloc`이 없는 성분에서도 `lower_vals`·`lower_out`이 선다: `realloc`이 있다고 치고 얻은 WP를 옮긴다.

- `lower_scalars`: 평탄한 인자와 결과. 저장소는 그대로이다.
- `lower_scalars_out`: 정해진 자리 `[q, q+n)`에 적기. 그 밖은 그대로이다(`Eff`).
-/

namespace Jeongbon.Lib
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Rules Jeongbon.Elab Jeongbon.Abi Jeongbon.Assemble
set_option linter.unusedSectionVars false

/-- `realloc`과 핸들을 쓰지 않는 프로그램 -/
def NoRe {α : Type} : Prog α → Prop
  | .ret _ | .trap => True
  | .read _ _ _ k => ∀ bs, NoRe (k bs)
  | .write _ _ _ k => NoRe k
  | .size _ k => ∀ n, NoRe (k n)
  | .pick _ k => ∀ n, NoRe (k n)
  | _ => False

theorem NoRe.vwp {α : Type} {K K' : Contracts} {cn cn' : Canon} {T : Prop} {Q : α → store → Prop} : ∀ {p : Prog α}, NoRe p → ∀ {s}, VWP K cn T p Q s → VWP K' cn' T p Q s := by
  intro p
  induction p with
  | ret | trap => exact fun _ _ h => h
  | read a p n k ih => exact fun h _ h1 bs h2 h3 => ih _ (h _) (h1 bs h2 h3)
  | write a p bs k ih => exact fun h _ h1 s' h2 => ih h (h1 s' h2)
  | size a k ih => exact fun h _ h1 n h2 => ih _ (h n) (h1 n h2)
  | pick P k ih => exact fun h _ h1 n h2 => ih _ (h n) (h1 n h2)
  | _ => exact fun h => h.elim

theorem NoRe.bind {α β : Type} {p : Prog α} {f : α → Prog β} (h : NoRe p) (h1 : ∀ a, NoRe (f a)) : NoRe (p.bind f) := by
  induction p with
  | ret a => exact h1 a
  | trap => trivial
  | read a p n k ih => exact fun bs => ih _ (h bs)
  | write a p bs k ih => exact ih h
  | size a k ih => exact fun n => ih _ (h n)
  | pick P k ih => exact fun n => ih _ (h n)
  | _ => exact h.elim

theorem NoRe.mbind {α β : Type} {p : Prog α} {f : α → Prog β} (h : NoRe p) (h1 : ∀ a, NoRe (f a)) : NoRe (p >>= f) := h.bind h1

theorem nr_int {mem : Nat} {v : Int} {p n : Nat} : NoRe (storeInt mem v p n) := trivial
theorem nr_scr {cx : Opts} {a b c d : Nat} : NoRe (maybeScrambleNan cx a b c d) := by
  unfold maybeScrambleNan; split
  · split
    · trivial
    · exact fun _ => trivial
  · trivial
theorem nr_trapIf {c : Prop} [Decidable c] : NoRe (trapIf c) := by unfold trapIf; split <;> trivial

theorem nr_forM {α : Type} {f : α → Prog Unit} (h : ∀ a, NoRe (f a)) : ∀ xs : List α, NoRe (xs.forM f)
  | [] => trivial
  | x :: xs => (h x).mbind fun _ => nr_forM h xs

theorem nr_forIdx {α : Type} {xs : List α} {f : Nat → α → Prog Unit} (h : ∀ i a, NoRe (f i a)) : NoRe (forIdx xs f) := nr_forM (fun _ => h _ _) _

theorem nr_flatMapM {α β : Type} {f : α → Prog (List β)} (h : ∀ a, NoRe (f a)) (xs : List α) : NoRe (xs.flatMapM f) := by
  induction xs with
  | nil => rw [List.flatMapM_nil]; trivial
  | cons x xs ih => rw [List.flatMapM_cons]; exact (h x).mbind fun _ => ih.mbind fun _ => trivial

theorem nr_coerce {cx : Opts} : ∀ (ps : List (Nat × CoreValType)) (ws : List CoreValType), NoRe (lowerCoerceAll cx ps ws)
  | [], _ => by unfold lowerCoerceAll; trivial
  | _ :: _, [] => by unfold lowerCoerceAll; trivial
  | (fv, hv) :: ps, w :: ws => by
    unfold lowerCoerceAll
    refine NoRe.mbind ?_ fun _ => (nr_coerce ps ws).mbind fun _ => trivial
    unfold lowerCoerce; split <;> first | exact nr_scr | trivial

theorem nr_pad {cx : Opts} {k : Nat} {p : List Nat} {hv fs : List CoreValType} : NoRe (padVariant cx k p hv fs) := (nr_coerce _ _).mbind fun _ => trivial

mutual
def ScalarT : ValType → Bool
  | .string | .errorContext | .own _ | .borrow _ | .stream _ | .future _ | .map _ _ => false
  | .list t l => l.isSome && ScalarT t
  | .option t => ScalarT t
  | .record fs => ScalarFs fs
  | .tuple ts => ScalarTs ts
  | .variant cs => ScalarCs cs
  | .result a b => ScalarO a && ScalarO b
  | _ => true
def ScalarFs : List (String × ValType) → Bool
  | [] => true
  | (_, t) :: fs => ScalarT t && ScalarFs fs
def ScalarTs : List ValType → Bool
  | [] => true
  | t :: ts => ScalarT t && ScalarTs ts
def ScalarCs : List (String × Option ValType) → Bool
  | [] => true
  | (_, t) :: cs => ScalarO t && ScalarCs cs
def ScalarO : Option ValType → Bool
  | none => true
  | some t => ScalarT t
end

/-! ## 저장 -/

section
variable {cx : Opts}

mutual
theorem nr_store (t : ValType) (h : ScalarT t) (p : Nat) (v : Val) : NoRe (Abi.store cx p t v) := by
  cases t with
  | string | errorContext | own | borrow | stream | future | map => simp [ScalarT] at h
  | bool | u8 | u16 | u32 | u64 | s8 | s16 | s32 | s64 | char | flags => cases v <;> (simp only [Abi.store]; trivial)
  | f32 | f64 => cases v <;> simp only [Abi.store] <;> first | trivial | exact nr_scr.mbind fun _ => nr_int
  | list t l =>
    simp only [ScalarT, Bool.and_eq_true] at h
    cases l with
    | none => simp at h
    | some n => cases v <;> simp only [Abi.store] <;> first | trivial | exact nr_forIdx fun _ _ => nr_store t h.2 _ _
  | record fs => simp only [ScalarT] at h; cases v <;> simp only [Abi.store] <;> first | trivial | exact nr_storeFs fs h _ _
  | tuple ts => simp only [ScalarT] at h; cases v <;> simp only [Abi.store] <;> first | trivial | exact nr_storeTs ts h _ _ _
  | variant cs =>
    simp only [ScalarT] at h
    cases v <;> simp only [Abi.store] <;> try trivial
    split
    · exact nr_int.mbind fun _ => nr_storeCs cs h _ _ _
    · trivial
  | enum ls => cases v <;> simp only [Abi.store] <;> try trivial
               split <;> trivial
  | option t =>
    simp only [ScalarT] at h
    cases v <;> simp only [Abi.store] <;> try trivial
    split
    · trivial
    · exact nr_int.mbind fun _ => nr_store t h _ _
    · trivial
  | result a b =>
    simp only [ScalarT, Bool.and_eq_true] at h
    cases v <;> simp only [Abi.store] <;> try trivial
    split
    · exact nr_int.mbind fun _ => nr_storeO a h.1 _ _
    · exact nr_int.mbind fun _ => nr_storeO b h.2 _ _
    · trivial
theorem nr_storeFs (fs : List (String × ValType)) (h : ScalarFs fs) (p : Nat) (vs : List (String × Val)) : NoRe (storeFields cx p fs vs) := by
  match fs with
  | [] => simp only [storeFields]; trivial
  | (l, t) :: fs =>
    simp only [ScalarFs, Bool.and_eq_true] at h
    simp only [storeFields]
    split
    · exact (nr_store t h.1 _ _).mbind fun _ => nr_storeFs fs h.2 _ _
    · trivial
theorem nr_storeTs (ts : List ValType) (h : ScalarTs ts) (p i : Nat) (vs : List (String × Val)) : NoRe (storeTuple cx p i ts vs) := by
  match ts with
  | [] => simp only [storeTuple]; trivial
  | t :: ts =>
    simp only [ScalarTs, Bool.and_eq_true] at h
    simp only [storeTuple]
    split
    · exact (nr_store t h.1 _ _).mbind fun _ => nr_storeTs ts h.2 _ _ _
    · trivial
theorem nr_storeCs (cs : List (String × Option ValType)) (h : ScalarCs cs) (p k : Nat) (v : Option Val) : NoRe (storeCase cx p cs k v) := by
  match cs, k with
  | [], _ => simp only [storeCase]; trivial
  | (l, t) :: cs, 0 => simp only [ScalarCs, Bool.and_eq_true] at h; simp only [storeCase]; exact nr_storeO t h.1 _ _
  | (l, t) :: cs, k + 1 => simp only [ScalarCs, Bool.and_eq_true] at h; simp only [storeCase]; exact nr_storeCs cs h.2 _ _ _
theorem nr_storeO (t : Option ValType) (h : ScalarO t) (p : Nat) (v : Option Val) : NoRe (storeOpt cx p t v) := by
  match t, v with
  | none, none => simp only [storeOpt]; trivial
  | none, some _ => simp only [storeOpt]; trivial
  | some t, none => simp only [storeOpt]; trivial
  | some t, some v => simp only [ScalarO] at h; simp only [storeOpt]; exact nr_store t h _ _
end

/-! ## 평탄하게 내리기 -/

mutual
theorem nr_lower (t : ValType) (h : ScalarT t) (v : Val) : NoRe (lowerFlat cx t v) := by
  cases t with
  | string | errorContext | own | borrow | stream | future | map => simp [ScalarT] at h
  | bool | u8 | u16 | u32 | u64 | s8 | s16 | s32 | s64 | char | flags => cases v <;> (simp only [lowerFlat]; trivial)
  | f32 | f64 => cases v <;> simp only [lowerFlat] <;> first | trivial | exact nr_scr.mbind fun _ => trivial
  | list t l =>
    simp only [ScalarT, Bool.and_eq_true] at h
    cases l with
    | none => simp at h
    | some n => cases v <;> simp only [lowerFlat] <;> first | trivial | exact nr_flatMapM (fun _ => nr_lower t h.2 _) _
  | record fs => simp only [ScalarT] at h; cases v <;> simp only [lowerFlat] <;> first | trivial | exact nr_lowerFs fs h _
  | tuple ts => simp only [ScalarT] at h; cases v <;> simp only [lowerFlat] <;> first | trivial | exact nr_lowerTs ts h _ _
  | variant cs =>
    simp only [ScalarT] at h
    cases v <;> simp only [lowerFlat] <;> try trivial
    split
    · exact (nr_lowerCs cs h _ _).mbind fun _ => nr_pad
    · trivial
  | enum ls => cases v <;> simp only [lowerFlat] <;> try trivial
               split <;> trivial
  | option t =>
    simp only [ScalarT] at h
    cases v <;> simp only [lowerFlat] <;> try trivial
    split
    · exact nr_pad
    · exact (nr_lower t h _).mbind fun _ => nr_pad
    · trivial
  | result a b =>
    simp only [ScalarT, Bool.and_eq_true] at h
    cases v <;> simp only [lowerFlat] <;> try trivial
    split
    · exact (nr_lowerO a h.1 _).mbind fun _ => nr_pad
    · exact (nr_lowerO b h.2 _).mbind fun _ => nr_pad
    · trivial
theorem nr_lowerFs (fs : List (String × ValType)) (h : ScalarFs fs) (vs : List (String × Val)) : NoRe (lowerFlatFields cx fs vs) := by
  match fs with
  | [] => simp only [lowerFlatFields]; trivial
  | (l, t) :: fs =>
    simp only [ScalarFs, Bool.and_eq_true] at h
    simp only [lowerFlatFields]
    split
    · exact (nr_lower t h.1 _).mbind fun _ => (nr_lowerFs fs h.2 _).mbind fun _ => trivial
    · trivial
theorem nr_lowerTs (ts : List ValType) (h : ScalarTs ts) (i : Nat) (vs : List (String × Val)) : NoRe (lowerFlatTuple cx i ts vs) := by
  match ts with
  | [] => simp only [lowerFlatTuple]; trivial
  | t :: ts =>
    simp only [ScalarTs, Bool.and_eq_true] at h
    simp only [lowerFlatTuple]
    split
    · exact (nr_lower t h.1 _).mbind fun _ => (nr_lowerTs ts h.2 _ _).mbind fun _ => trivial
    · trivial
theorem nr_lowerCs (cs : List (String × Option ValType)) (h : ScalarCs cs) (k : Nat) (v : Option Val) : NoRe (lowerCase cx cs k v) := by
  match cs, k with
  | [], _ => simp only [lowerCase]; trivial
  | (l, t) :: cs, 0 => simp only [ScalarCs, Bool.and_eq_true] at h; simp only [lowerCase]; exact (nr_lowerO t h.1 _).mbind fun _ => trivial
  | (l, t) :: cs, k + 1 => simp only [ScalarCs, Bool.and_eq_true] at h; simp only [lowerCase]; exact nr_lowerCs cs h.2 _ _
theorem nr_lowerO (t : Option ValType) (h : ScalarO t) (v : Option Val) : NoRe (lowerFlatOpt cx t v) := by
  match t, v with
  | none, none => simp only [lowerFlatOpt]; trivial
  | none, some _ => simp only [lowerFlatOpt]; trivial
  | some t, none => simp only [lowerFlatOpt]; trivial
  | some t, some v => simp only [ScalarO] at h; simp only [lowerFlatOpt]; exact nr_lower t h _
end

theorem scalar_mem : ∀ {ts : List ValType}, ScalarTs ts → ∀ t ∈ ts, ScalarT t
  | [], _, _, h => by cases h
  | t :: ts, h, u, hu => by
    simp only [ScalarTs, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hu with rfl | hu
    · exact h.1
    · exact scalar_mem h.2 u hu

theorem nr_vals {max : Nat} {ts : List ValType} (h : ScalarTs ts) (hm : (flattenTypes cx ts).length ≤ max) (vs : List Val) (o : Option Iter) : NoRe (lowerFlatValues cx max vs ts o) := by
  unfold lowerFlatValues
  dsimp only
  rw [if_neg (by omega)]
  have : ∀ xs : List (Val × ValType), (∀ x ∈ xs, ScalarT x.2) → NoRe (xs.flatMapM fun (v, t) => lowerFlat cx t v) := by
    intro xs
    induction xs with
    | nil => intro _; rw [List.flatMapM_nil]; trivial
    | cons x xs ih =>
      intro h; rw [List.flatMapM_cons]
      exact (nr_lower _ (h x (List.mem_cons_self ..)) _).mbind fun _ => (ih fun y hy => h y (List.mem_cons_of_mem _ hy)).mbind fun _ => trivial
  exact this _ fun x hx => scalar_mem h _ (List.of_mem_zip hx).2

theorem nr_vals_out {max : Nat} {ts : List ValType} (h : ScalarTs ts) (vs : List Val) (h0 : CoreValType) (x : Nat) (r : Iter) : NoRe (lowerFlatValues cx max vs ts (some ((h0, x) :: r))) := by
  by_cases hm : (flattenTypes cx ts).length > max
  · unfold lowerFlatValues
    dsimp only
    rw [if_pos hm]
    refine NoRe.mbind (p := .ret _) trivial fun _ => nr_trapIf.mbind fun _ => NoRe.mbind (p := memLen _) (fun _ => trivial) fun _ => nr_trapIf.mbind fun _ => (nr_storeTs ts h _ _ _).mbind fun _ => trivial
  · exact nr_vals h (by omega) _ _

end

/-! ## 옮기기 -/

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]
variable {K : Contracts} {cn : Canon} {T : Prop} {m : moduleinst}

/-- `realloc`이 있다고 친 계약: 부를 일이 없으니 무엇이든 약속해도 된다 -/
def ghostK (cn : Canon) (m : moduleinst) (W : store → Blks → Prop) : Contracts where
  names := ["realloc"]
  pre _ _ _ _ := True
  post _ s vs s' vs' := ∃ r, coreResults vs' = some [r] ∧ r < 2 ^ (if cn.cx.mem64 then 64 else 32) ∧
    ∀ o os al ns L, CarriesAll (let pt : CoreValType := if cn.cx.mem64 then .i64 else .i32; [(pt, o), (pt, os), (pt, al), (pt, ns)]) vs → (W s ((o, os) :: L) ∨ (o = 0 ∧ os = 0 ∧ W s L)) →
      W s' ((r, ns) :: L) ∧ al ∣ r ∧ r < 2 ^ (8 * cn.cx.ptrSize) ∧ ns < 2 ^ (8 * cn.cx.ptrSize - 1) ∧ mlen s m ≤ mlen s' m ∧ WinB (membytes s m) (membytes s' m) L ∧
        ∀ i, i < os → i < ns → (membytes s' m)[r + i]? = (membytes s m)[o + i]?
  num h := by obtain ⟨r, h, -⟩ := h; rw [h]; rfl

theorem ghost_call {W : store → Blks → Prop} (h0 : m.MEMS[0]? = some 0) (hc : cn.cx.mem = 0) (inb : ∀ {s L b}, W s L → b ∈ L → b.1 + b.2 ≤ mlen s m) {s : store} {L : Blks} {o os al ns : Nat} {Q : Nat → store → Prop}
    (w : W s ((o, os) :: L) ∨ (o = 0 ∧ os = 0 ∧ W s L)) (ha : Al al)
    (h : ∀ r s', W s' ((r, ns) :: L) → al ∣ r → r < 2 ^ (8 * cn.cx.ptrSize) → ns < 2 ^ (8 * cn.cx.ptrSize - 1) → mlen s m ≤ mlen s' m →
      WinB (membytes s m) (membytes s' m) L → (∀ i, i < os → i < ns → (membytes s' m)[r + i]? = (membytes s m)[o + i]?) → Q r s') :
    VWP (ghostK cn m W) { cn with realloc := some "realloc" } T (reallocate cn.cx o os al ns) Q s := by
  unfold reallocate
  refine ⟨"realloc", rfl, List.mem_singleton.mpr rfl, fun vs hv => ⟨trivial, ?_⟩⟩
  rintro s' vs' ⟨r, h1, h2, h3⟩
  refine ⟨r, h1, h2, ?_⟩
  obtain ⟨h4, h5, h6, h7, h8, h9, h10⟩ := h3 o os al ns L hv w
  refine vwp_bind (vwp_rbind (vwp_bind (vwp_trapIf (fun h => absurd (alignTo_self ha.pos h5).symm h) fun _ => ?_)))
  rw [hc]
  exact vwp_size h0 (vwp_rbind (vwp_bind (vwp_trapIf (fun h => absurd (inb h4 (List.mem_cons_self ..)) (Nat.not_le.mpr h)) fun _ => vwp_ret (h r s' h4 h5 h6 h7 h8 h9 h10))))

theorem ghost_arena {W : store → Blks → Prop} (h0 : m.MEMS[0]? = some 0) (hc : cn.cx.mem = 0) (sep : ∀ {s L}, W s L → L.Pairwise Apart) (inb : ∀ {s L b}, W s L → b ∈ L → b.1 + b.2 ≤ mlen s m)
    (perm : ∀ {s L L'}, W s L → L.Perm L' → W s L')
    (put : ∀ {s L b a} {bs : List Nat}, W s L → b ∈ L → b.1 ≤ a → a + bs.length ≤ b.1 + b.2 → W (smemSet s m x0 a (bs.map byte.«%»)) L) :
    Arena (ghostK cn m W) { cn with realloc := some "realloc" } T m W where
  mem0 := h0
  cmem := hc
  sep := sep
  inb := inb
  perm := perm
  put := put
  alloc w ha h := ghost_call h0 hc inb (.inr ⟨rfl, rfl, w⟩) ha fun r s' h1 h2 h3 h4 h5 h6 _ => h r s' h1 h2 h3 h4 h5 h6

theorem ghost_mover {W : store → Blks → Prop} (h0 : m.MEMS[0]? = some 0) (hc : cn.cx.mem = 0) (inb : ∀ {s L b}, W s L → b ∈ L → b.1 + b.2 ≤ mlen s m) :
    Mover (ghostK cn m W) { cn with realloc := some "realloc" } T m W := fun w ha h => ghost_call h0 hc inb (.inl w) ha h

/-- `[q, q+n)` 안에만 적었다 -/
structure InW (m : moduleinst) (s0 : store) (q n : Nat) (s : store) (L : Blks) : Prop where
  sep : L.Pairwise Apart
  inb : ∀ b ∈ L, b.1 + b.2 ≤ mlen s m
  sub : ∀ b ∈ L, b.2 ≠ 0 → q ≤ b.1 ∧ b.1 + b.2 ≤ q + n
  eff : Eff m s0 s fun a => a < q ∨ q + n ≤ a
  len : mlen s m = mlen s0 m
  glob : ∀ x, sgval s m x = sgval s0 m x

theorem inw_arena (h0 : m.MEMS[0]? = some 0) (hc : cn.cx.mem = 0) {s0 : store} {q n : Nat} :
    Arena (ghostK cn m (InW m s0 q n)) { cn with realloc := some "realloc" } T m (InW m s0 q n) := by
  refine ghost_arena h0 hc (fun w => w.sep) (fun w hb => w.inb _ hb)
    (fun w hp => ⟨w.sep.perm hp Apart.symm, fun b hb => w.inb b (hp.mem_iff.mpr hb), fun b hb => w.sub b (hp.mem_iff.mpr hb), w.eff, w.len, w.glob⟩) ?_
  intro s L b a bs w hb h1 h2
  have hl := w.inb b hb
  refine ⟨w.sep, fun b' hb' => ?_, w.sub, ?_, ?_, fun x => ?_⟩
  · have := w.inb b' hb'; rw [smbytes_set]; simpa using this
  · by_cases h : b.2 = 0
    · have : bs = [] := List.length_eq_zero_iff.mp (by omega)
      subst this
      exact w.eff.step (Eff.set w.eff.mem a [] (by simp; omega)) fun x hx => by simp; omega
    · have := w.sub b hb h
      exact w.eff.step (Eff.set w.eff.mem a _ (by simp; omega)) fun x hx => by simp; omega
  · rw [smbytes_set]; simpa using w.len
  · rw [sgval_smemSet]; exact w.glob x

variable {cx : Opts}

/-- **평탄하게 내리기**: 저장소는 그대로이다 -/
theorem lower_scalars (h0 : m.MEMS[0]? = some 0) (hz : cn.cx.mem = 0) (hc : CxOk cx cn) {max : Nat} {ts : List ValType} (hp : PlainTs ts) (hs : ScalarTs ts) (hm : (flattenTypes cx ts).length ≤ max)
    {vs : List Val} (hv : FitsL AnyH ts vs) {s : store} (o : Option Iter) :
    VWP K cn T (lowerFlatValues cx max vs ts o) (fun xs s' => s' = s ∧ BdL (flattenTypes cx ts) xs ∧ HFTuple cx (membytes s m) true ts ((flattenTypes cx ts).zip xs) 0 (nm 0 vs) []) s := by
  have A : Arena (ghostK cn m fun s' L => s' = s ∧ L = []) { cn with realloc := some "realloc" } T m (fun s' L => s' = s ∧ L = []) :=
    ghost_arena h0 hz (by rintro _ _ ⟨-, rfl⟩; exact .nil) (by rintro _ _ _ ⟨-, rfl⟩ h; cases h) (by rintro _ _ _ ⟨h, rfl⟩ hp; exact ⟨h, List.nil_perm.mp hp⟩) (by rintro _ _ _ _ _ ⟨-, rfl⟩ h; cases h)
  have e : lowerFlatValues cx max vs ts o = lowerFlatValues cx max vs ts none := by
    unfold lowerFlatValues; dsimp only; rw [if_neg (by omega), if_neg (by omega)]
  rw [e]
  refine (nr_vals hs hm vs none).vwp (vwp_mono ?_ (lower_vals A ⟨hc.mem, hc.m64⟩ (P := AnyH) (fun _ _ => .inr (ghost_mover (W := fun s' L => s' = s ∧ L = []) h0 hz (by rintro _ _ _ ⟨-, rfl⟩ h; cases h))) hp hv ⟨rfl, rfl⟩))
  rintro xs s' ⟨L', ⟨rfl, h2⟩, -, -, h3, h4⟩
  rw [List.append_nil] at h2; subst h2
  unfold flatN at h3 h4; unfold ArgsAt at h4
  rw [if_neg (by omega)] at h3 h4; rw [if_neg (by omega)] at h4
  exact ⟨rfl, h3, h4⟩

/-- **정해진 자리에 적기**: 그 밖은 그대로이다 -/
theorem lower_scalars_out (h0 : m.MEMS[0]? = some 0) (hz : cn.cx.mem = 0) (hc : CxOk cx cn) {max : Nat} {ts : List ValType} (hp : PlainTs ts) (hs : ScalarTs ts) (hm : (flattenTypes cx ts).length > max)
    {vs : List Val} (hv : FitsL AnyH ts vs) {s : store} (hM : MemOk s m x0) {q : Nat} {vi : Iter} (hq : Cell vi cx.ptrType q) (ha : alignment cx (.tuple ts) ∣ q)
    (hl : q + elemSize cx (.tuple ts) ≤ mlen s m) :
    VWP K cn T (lowerFlatValues cx max vs ts (some vi)) (fun xs s' => xs = [] ∧ Eff m s s' (fun a => a < q ∨ q + elemSize cx (.tuple ts) ≤ a) ∧ mlen s' m = mlen s m ∧
      (∀ x, sgval s' m x = sgval s m x) ∧ ∃ L, TupAt cx (membytes s' m) ts q vs L) s := by
  have hin : In [(q, elemSize cx (.tuple ts))] q (elemSize cx (.tuple ts)) := ⟨_, List.mem_cons_self .., Nat.le_refl _, Nat.le_refl _⟩
  have hnr : NoRe (lowerFlatValues cx max vs ts (some vi)) := by obtain ⟨h, x, rfl, -⟩ := hq; exact nr_vals_out hs vs h x []
  refine hnr.vwp (vwp_mono ?_ (lower_out (inw_arena h0 hz (s0 := s) (q := q) (n := elemSize cx (.tuple ts))) ⟨hc.mem, hc.m64⟩ (P := AnyH) (fun _ _ => .inr (ghost_mover h0 hz fun w hb => w.inb _ hb)) hp hv
    ⟨by simp, by simpa using hl, by simp, .refl hM, rfl, fun _ => rfl⟩ hm hq ha hin))
  rintro xs s' ⟨rfl, L', w, -, -, h3⟩
  exact ⟨rfl, w.eff, w.len, w.glob, L', h3⟩

end

/-! ## 평탄 값 하나짜리 타입: 코어의 값으로 -/

/-- 코어 값 하나로 오는 타입의 값 -/
def one : ValType → Val → val
  | .bool, .bool b => i32c (if b then 1 else 0)
  | .u8, .int i | .u16, .int i | .u32, .int i => i32c i.toNat
  | .s8, .int i | .s16, .int i | .s32, .int i => i32c (i % 2 ^ 32).toNat
  | .u64, .int i => .CONST .I64 (.«%» i.toNat)
  | .s64, .int i => .CONST .I64 (.«%» (i % 2 ^ 64).toNat)
  | .char, .char c => i32c c.toNat
  | _, _ => i32c 0

def isOne : ValType → Bool
  | .bool | .u8 | .u16 | .u32 | .u64 | .s8 | .s16 | .s32 | .s64 | .char => true
  | _ => false

theorem carries_i64 {x : Nat} {v : val} (h : Carries (.i64, x) v) : v = .CONST .I64 (.«%» x) := by
  obtain ⟨-, h⟩ := h
  unfold valNat at h
  split at h <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq, false_and, true_and] at h
  subst h; rfl

def cellOf : ValType → CoreValType
  | .u64 | .s64 => .i64
  | _ => .i32

theorem flat_one {cx : Opts} {t : ValType} (ht : isOne t) : flattenType cx t = [cellOf t] := by
  cases t <;> simp only [isOne, Bool.false_eq_true] at ht <;> simp only [flattenType, cellOf]

theorem one_len {cx : Opts} {M : List Nat} {t : ValType} (ht : isOne t) {a : Val} {vi : Iter} {L : Blks} (h : HoldsFlat cx M true t vi a L) : ∃ c, vi = [c] := by
  cases t <;> simp only [isOne, Bool.false_eq_true] at ht <;> cases a <;> simp only [HoldsFlat] at h <;>
    first
    | (obtain ⟨-, y, ⟨h, x, rfl, -⟩, -⟩ := h; exact ⟨_, rfl⟩)
    | (obtain ⟨-, h, x, rfl, -⟩ := h; exact ⟨_, rfl⟩)

theorem one_ok {cx : Opts} {M : List Nat} {t : ValType} (ht : isOne t) {a : Val} (hf : Fits AnyH t a) {x : Nat} {L : Blks} (h : HoldsFlat cx M true t [(cellOf t, x)] a L)
    {v : val} (hv : Carries (cellOf t, x) v) : v = one t a := by
  have c32 : ∀ {y}, Cell [(.i32, x)] .i32 y → y = x := by rintro y ⟨h, x', e, -, rfl⟩; cases e; rfl
  have c64 : ∀ {y}, Cell [(.i64, x)] .i64 y → y = x := by rintro y ⟨h, x', e, -, rfl⟩; cases e; rfl
  have e32 : ∀ {a b : Nat}, a = b → i32c a = i32c b := by rintro _ _ rfl; rfl
  have e64 : ∀ {a b : Nat}, a = b → val.CONST .I64 (.«%» a) = val.CONST .I64 (.«%» b) := by rintro _ _ rfl; rfl
  cases t <;> simp only [isOne, Bool.false_eq_true] at ht <;> cases a <;> simp only [Fits] at hf <;> simp only [HoldsFlat, cellOf] at h hv
  case bool.bool b =>
    obtain ⟨-, rfl⟩ := carries_i32 hv
    obtain ⟨-, y, h1, rfl, h3⟩ := h; obtain rfl := c32 h1; have h3 := h3 trivial
    have : y = 0 ∨ y = 1 := by omega
    rcases this with rfl | rfl <;> rfl
  case char.char c => obtain ⟨-, rfl⟩ := carries_i32 hv; exact e32 (c32 h.2).symm
  case u64.int i | s64.int i =>
    obtain rfl := carries_i64 hv
    obtain ⟨-, y, h1, h2, h3⟩ := h; obtain rfl := c64 h1; have h3 := h3 trivial
    refine e64 ?_; omega
  all_goals
    obtain ⟨-, rfl⟩ := carries_i32 hv
    obtain ⟨-, y, h1, h2, h3⟩ := h; obtain rfl := c32 h1; have h3 := h3 trivial
    refine e32 ?_; omega

theorem args_one {cx : Opts} {M : List Nat} : ∀ {ts : List ValType} {i : Nat} {flat : List Nat} {args : List Val} {vs : List val} {L : Blks}, ts.all isOne →
    HFTuple cx M true ts ((flattenTypes cx ts).zip flat) i (nm i args) L → FitsL AnyH ts args → CarriesAll ((flattenTypes cx ts).zip flat) vs → vs = List.zipWith one ts args
  | [], i, flat, args, vs, L, _, _, _, hv => by
    simp only [flattenTypes, List.zip_nil_left] at hv; rw [List.eq_nil_of_length_eq_zero hv.1.symm]; rfl
  | t :: ts, i, flat, [], vs, L, _, _, hf, _ => hf.elim
  | t :: ts, i, flat, a :: args, vs, L, ht, h, hf, hv => by
    simp only [List.all_cons, Bool.and_eq_true] at ht
    have e : flattenTypes cx (t :: ts) = cellOf t :: flattenTypes cx ts := by unfold flattenTypes; rw [List.flatMap_cons, flat_one ht.1]; rfl
    rw [e] at h hv
    simp only [nm, HFTuple] at h
    obtain ⟨-, v1, v2, L1, L2, h1, -, h2, h3⟩ := h
    obtain ⟨c, rfl⟩ := one_len ht.1 h2
    cases flat with
    | nil => simp at h1
    | cons x flat =>
      simp only [List.zip_cons_cons, List.cons_append, List.nil_append, List.cons.injEq] at h1 hv
      obtain ⟨rfl, rfl⟩ := h1
      cases vs with
      | nil => cases hv.1
      | cons v vs =>
        have hv1 : Carries (cellOf t, x) v := hv.2 ((cellOf t, x), v) (by simp)
        have e1 := one_ok ht.1 hf.1 h2 hv1
        have e2 := args_one (vs := vs) ht.2 h3 hf.2 ⟨by simpa using hv.1, fun p hp => hv.2 p (by simp [hp])⟩
        rw [e1, e2]; rfl

/-- 거꾸로: 코어가 준 값이 그 값의 것이면 그 값으로 읽힌다 -/
theorem one_back {cx : Opts} {M : List Nat} {b : Bool} {t : ValType} (ht : isOne t) {a : Val} (hf : Fits AnyH t a) : ∃ x, valNat (one t a) = some (cellOf t, x) ∧ HoldsFlat cx M b t [(cellOf t, x)] a [] := by
  have w : ∀ {c x}, Cell [(c, x)] c x := fun {c x} => ⟨c, x, rfl, Below.refl c, by cases c <;> rfl⟩
  cases t <;> simp only [isOne, Bool.false_eq_true] at ht <;> cases a <;> simp only [Fits] at hf <;> refine ⟨_, rfl, ?_⟩ <;> simp only [HoldsFlat, cellOf, uval]
  case bool.bool b' => exact ⟨trivial, _, w, by cases b' <;> rfl, fun _ => by cases b' <;> decide⟩
  case char.char c => exact ⟨trivial, w⟩
  case u8.int i | u16.int i | u32.int i | u64.int i => exact ⟨trivial, _, w, by omega, fun _ => by omega⟩
  all_goals exact ⟨trivial, _, w, by unfold toSigned; split <;> omega, fun _ => by omega⟩

theorem res_one {cx : Opts} {M : List Nat} {b : Bool} : ∀ {ts : List ValType} {i : Nat} {as : List Val}, ts.all isOne → FitsL AnyH ts as →
    ∃ xs, (List.zipWith one ts as).mapM valNat = some xs ∧ xs = (flattenTypes cx ts).zip (xs.map (·.2)) ∧ HFTuple cx M b ts xs i (nm i as) []
  | [], i, [], _, _ => ⟨[], rfl, by simp, by simp [HFTuple, nm]⟩
  | t :: ts, i, a :: as, ht, hf => by
    simp only [List.all_cons, Bool.and_eq_true] at ht
    obtain ⟨x, h1, h2⟩ := one_back (cx := cx) (M := M) (b := b) ht.1 hf.1
    obtain ⟨xs, h3, h4, h5⟩ := res_one (cx := cx) (M := M) (b := b) (i := i + 1) ht.2 hf.2
    refine ⟨(cellOf t, x) :: xs, ?_, ?_, ?_⟩
    · rw [List.zipWith_cons_cons, List.mapM_cons, h1, h3]; rfl
    · have e : flattenTypes cx (t :: ts) = cellOf t :: flattenTypes cx ts := by unfold flattenTypes; rw [List.flatMap_cons, flat_one ht.1]; rfl
      rw [e, List.map_cons, List.zip_cons_cons, ← h4]
    · simp only [nm, HFTuple]
      exact ⟨trivial, [_], xs, [], [], rfl, rfl, h2, h5⟩

theorem ones_len {cx : Opts} : ∀ {ts : List ValType}, ts.all isOne → (flattenTypes cx ts).length = ts.length
  | [], _ => rfl
  | t :: ts, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    have := ones_len (cx := cx) h.2
    unfold flattenTypes at this ⊢; rw [List.flatMap_cons, flat_one h.1, List.length_append, this]; simp; omega

/-- 이 타입들의 값은 하나로만 읽힌다 -/
theorem same_one : ∀ {ts : List ValType} {as ws : List Val}, ts.all isOne → FitsL AnyH ts as → SameL as ws → ws = as
  | [], [], ws, _, _, h => by simpa only [SameL] using h
  | t :: ts, a :: as, ws, ht, hf, h => by
    simp only [List.all_cons, Bool.and_eq_true] at ht
    simp only [SameL] at h
    obtain ⟨w, ws', rfl, h1, h2⟩ := h
    rw [same_one ht.2 hf.2 h2]
    have hf := hf.1
    have ht := ht.1
    cases t <;> simp only [isOne, Bool.false_eq_true] at ht <;> cases a <;> simp only [Fits] at hf <;> simp only [Same] at h1 <;> rw [h1]

end Jeongbon.Lib
