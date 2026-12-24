import BestEx.Mem
import BestEx.Spec
import Jeongbon.Lib.AbiHeap

/-! # 메모리에 놓인 물건 목록과 명세의 값 -/

namespace BestEx
open Jeongbon Jeongbon.Wasm Jeongbon.Rules Jeongbon.Lib Jeongbon.Abi

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]
set_option linter.unusedSectionVars false
variable {s : store} {m : moduleinst} {cx : Opts}

/-- `p`의 `i`번째 자리가 물건 `x`이다 -/
def At (s : store) (m : moduleinst) (p i : Nat) (x : Item) : Prop :=
  nmA s m p i + nmL s m p i ≤ mlen s m ∧ txt s m (nmA s m p i) (nmL s m p i) = utf8Encode x.name ∧ prc s m p i = x.price ∧ qty s m p i = x.qty

theorem size4 (hm : cx.mem64 = false) : elemSize cx item = 16 := by
  simp [elemSize, item, elemSizeFields, alignment, alignmentRecord, Opts.ptrSize, hm, alignTo]
theorem align4 (hm : cx.mem64 = false) : alignment cx item = 4 := by
  simp [item, alignment, alignmentRecord, Opts.ptrSize, hm]

theorem al4 {a k : Nat} (ha : a % 4 = 0) (hk : k % 4 = 0) : alignTo (a + k) 4 = a + k :=
  alignTo_self (by decide) (Nat.dvd_of_mod_eq_zero (by omega))

theorem holds_str (hm : cx.mem64 = false) (he : cx.stringEncoding = .utf8) {a : Nat} {v : Val} {L : Blks} (h : Holds cx (membytes s m) .string a v L) :
    ∃ str h' n', v = .string str h' n' ∧ L = [(sld32 s m x0 a, sld32 s m x0 (a + 4))] ∧
      sld32 s m x0 a + sld32 s m x0 (a + 4) ≤ mlen s m ∧ txt s m (sld32 s m x0 a) (sld32 s m x0 (a + 4)) = utf8Encode str := by
  have ps : cx.ptrSize = 4 := by simp [Opts.ptrSize, hm]
  cases v <;> simp only [Holds] at h
  obtain ⟨q, n, b, rfl, h1, h2, h3⟩ := h
  rw [ps] at h1 h2
  obtain ⟨-, rfl⟩ := intAt4.mp h1; obtain ⟨-, rfl⟩ := intAt4.mp h2
  obtain ⟨h4, rfl, h5⟩ := (strAt8 he).mp h3
  exact ⟨_, _, _, rfl, rfl, h4, h5⟩

theorem holds_u32 {a : Nat} {v : Val} {L : Blks} (h : Holds cx (membytes s m) .u32 a v L) : v = .int (sld32 s m x0 a : Nat) ∧ L = [] := by
  cases v <;> simp only [Holds] at h
  obtain ⟨rfl, x, h1, rfl⟩ := h
  obtain ⟨-, rfl⟩ := intAt4.mp h1
  exact ⟨rfl, rfl⟩

theorem holds_item (hm : cx.mem64 = false) (he : cx.stringEncoding = .utf8) {p i : Nat} (hp : p % 4 = 0) {v : Val} {L : Blks}
    (h : Holds cx (membytes s m) item (p + 16 * i) v L) : ∃ x : Item, v = x.val ∧ L = [(nmA s m p i, nmL s m p i)] ∧ At s m p i x := by
  have ps : cx.ptrSize = 4 := by simp [Opts.ptrSize, hm]
  have ha : (p + 16 * i) % 4 = 0 := by omega
  unfold item at h
  cases v <;> simp only [Holds] at h
  rename_i vs
  simp only [HoldsFields, alignment, elemSize, ps] at h
  rcases vs with _ | ⟨⟨l1, v1⟩, vs⟩
  · exact h.elim
  obtain ⟨rfl, L1, L2, rfl, h1, h⟩ := h
  rcases vs with _ | ⟨⟨l2, v2⟩, vs⟩
  · exact h.elim
  obtain ⟨rfl, L3, L4, rfl, h2, h⟩ := h
  rcases vs with _ | ⟨⟨l3, v3⟩, vs⟩
  · exact h.elim
  obtain ⟨rfl, L5, L6, rfl, h3, rfl, rfl⟩ := h
  rw [show alignTo (p + 16 * i) 4 = p + 16 * i from al4 (k := 0) ha (by decide)] at h1 h2 h3
  rw [show alignTo (p + 16 * i + 2 * 4) 4 = p + 16 * i + 8 from al4 ha (by decide)] at h2 h3
  rw [show alignTo (p + 16 * i + 8 + 4) 4 = p + 16 * i + 12 from al4 (k := 12) ha (by decide)] at h3
  obtain ⟨str, g, k, rfl, rfl, h4, h5⟩ := holds_str hm he h1
  obtain ⟨rfl, rfl⟩ := holds_u32 h2; obtain ⟨rfl, rfl⟩ := holds_u32 h3
  exact ⟨⟨str, (g, k), prc s m p i, qty s m p i⟩, rfl, rfl, h4, h5, rfl, rfl⟩

/-- 놓인 목록은 물건들이고, 그 블록은 이름들이다 -/
theorem holds_items (hm : cx.mem64 = false) (he : cx.stringEncoding = .utf8) {p : Nat} (hp : p % 4 = 0) {L0 : List (Nat × Nat)} :
    ∀ {vs : List Val} {i : Nat} {L : Blks}, HoldsSeq (Holds cx (membytes s m) item) 16 (p + 16 * i) vs L →
      ∃ xs : List Item, vs = xs.map Item.val ∧ blk L ++ L0 = nms s m p i vs.length L0 ∧ ∀ (j : Nat) (x : Item), xs[j]? = some x → At s m p (i + j) x
  | [], i, L, h => by
    simp only [HoldsSeq] at h; subst h
    exact ⟨[], rfl, rfl, fun j x h => by simp at h⟩
  | v :: vs, i, L, h => by
    simp only [HoldsSeq] at h
    obtain ⟨L1, L2, rfl, h1, h2⟩ := h
    rw [show p + 16 * i + 16 = p + 16 * (i + 1) by omega] at h2
    obtain ⟨x, rfl, rfl, hx⟩ := holds_item hm he hp h1
    obtain ⟨xs, rfl, h3, h4⟩ := holds_items hm he hp (L0 := L0) h2
    refine ⟨x :: xs, rfl, ?_, fun j y hj => ?_⟩
    · show blk ((_, _) :: L2) ++ L0 = _
      rw [blk, List.length_cons, nms, ← h3]; exact bk_app.symm
    · cases j with
      | zero => obtain rfl : x = y := by simpa using hj
                exact hx
      | succ j => rw [show i + (j + 1) = i + 1 + j by omega]; exact h4 j y (by simpa using hj)

/-- `bi`가 고르는 것은 명세의 으뜸이다 -/
theorem bi_max {p : Nat} : ∀ {k : Nat}, 0 < k → ∀ j, j < k →
    prc s m p j * qty s m p j ≤ prc s m p (bi s m p k) * qty s m p (bi s m p k) ∧
    (j < bi s m p k → prc s m p j * qty s m p j < prc s m p (bi s m p k) * qty s m p (bi s m p k))
  | k + 1, _, j, hj => by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · obtain rfl : j = 0 := by omega
      simp [bi]
    have ih := bi_max (p := p) hk
    have hb := bi_lt (S := s) (m := m) (p := p) hk
    unfold bi; split
    · rename_i hc
      by_cases hjk : j = k
      · subst hjk; exact ⟨Nat.le_refl _, fun h => absurd h (Nat.lt_irrefl _)⟩
      · have := (ih j (by omega)).1; exact ⟨by omega, fun _ => by omega⟩
    · rename_i hc
      by_cases hjk : j = k
      · subst hjk; exact ⟨by omega, fun h => by omega⟩
      · exact ih j (by omega)

theorem isBest {p : Nat} {xs : List Item} (h : ∀ (j : Nat) (x : Item), xs[j]? = some x → At s m p (0 + j) x) (hn : 0 < xs.length) :
    ∃ x, xs[bi s m p xs.length]? = some x ∧ At s m p (bi s m p xs.length) x ∧ IsBest xs x := by
  have hb := bi_lt (S := s) (m := m) (p := p) hn
  have hx := List.getElem?_eq_getElem hb
  have ax := h _ _ hx; rw [Nat.zero_add] at ax
  refine ⟨_, hx, ax, _, hx, fun j y hy => ?_⟩
  have hj : j < xs.length := by
    rcases Nat.lt_or_ge j xs.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hy; cases hy
  have ay := h _ _ hy; rw [Nat.zero_add] at ay
  have := bi_max (s := s) (m := m) (p := p) hn j hj
  rw [ay.2.2.1, ay.2.2.2, ax.2.2.1, ax.2.2.2] at this
  exact this

/-- 돌려주는 자리: 꼬리표 1과 물건 -/
theorem ret_some (hm : cx.mem64 = false) (he : cx.stringEncoding = .utf8) {r : Nat} (hr : r % 4 = 0) (hl : r + 20 ≤ mlen s m) {x : Item} {enc : StringHint × Nat}
    (h1 : sld32 s m x0 r = 1) (h2 : sld32 s m x0 (r + 4) + sld32 s m x0 (r + 8) ≤ mlen s m)
    (h3 : txt s m (sld32 s m x0 (r + 4)) (sld32 s m x0 (r + 8)) = utf8Encode x.name)
    (h4 : sld32 s m x0 (r + 12) = x.price) (h5 : sld32 s m x0 (r + 16) = x.qty) :
    Holds cx (membytes s m) (.option item) r (.variant "some" (some { x with enc := enc }.val)) [(sld32 s m x0 (r + 4), sld32 s m x0 (r + 8))] := by
  have ps : cx.ptrSize = 4 := by simp [Opts.ptrSize, hm]
  simp only [Holds]
  refine ⟨trivial, intAt1 (by omega) h1 (by decide), ?_⟩
  rw [align4 hm, show max 1 4 = 4 from rfl, show alignTo (r + 1) 4 = r + 4 by unfold alignTo; omega]
  unfold item Item.val
  simp only [Holds, HoldsFields, alignment, elemSize, ps]
  have ha : (r + 4) % 4 = 0 := by omega
  rw [show alignTo (r + 4) 4 = r + 4 from al4 (k := 0) ha (by decide), show alignTo (r + 4 + 2 * 4) 4 = r + 4 + 8 from al4 ha (by decide),
    show alignTo (r + 4 + 8 + 4) 4 = r + 4 + 12 from al4 (k := 12) ha (by decide)]
  refine ⟨trivial, _, [], (List.append_nil _).symm, ⟨_, _, _, rfl, intAt4.mpr ⟨by omega, rfl⟩, intAt4.mpr ⟨by omega, rfl⟩, (strAt8 he).mpr ⟨h2, rfl, h3⟩⟩,
    trivial, [], [], rfl, ⟨?_, _, intAt4.mpr ⟨by omega, h4⟩, ?_⟩, trivial, [], [], rfl, ⟨?_, _, intAt4.mpr ⟨by omega, h5⟩, ?_⟩, ?_⟩ <;> first | trivial | exact ⟨trivial, trivial⟩ | rfl

theorem ret_none {r : Nat} (hl : r + 4 ≤ mlen s m) (h1 : sld32 s m x0 r = 0) : Holds cx (membytes s m) (.option item) r (.variant "none" none) [] := by
  simp only [Holds]
  exact ⟨trivial, trivial, intAt1 hl h1 (by decide)⟩

/-- 결과는 넘쳐서 주소 하나로 온다 -/
theorem res_at (hm : cx.mem64 = false) {r : Nat} {e : Bool} (hr : r % 4 = 0) (hl : r + 20 ≤ mlen s m) {v : Val} {L : Blks} (h : Holds cx (membytes s m) (.option item) r v L) :
    ResAt cx MAX_FLAT_RESULTS (membytes s m) e [.option item] [(.i32, r)] [v] L := by
  have ha : alignment cx (.option item) = 4 := by simp [alignment, alignmentRecord, item, Opts.ptrSize, hm]
  have ht : alignment cx (.tuple [.option item]) = 4 := by simp only [alignment, alignmentTuple] at ha ⊢; rw [ha]; rfl
  have hz : elemSize cx (.tuple [.option item]) = 20 := by
    simp [elemSize, elemSizeTuple, elemSizeFields, alignment, alignmentTuple, alignmentRecord, item, Opts.ptrSize, hm, alignTo]
  have hf : (flattenTypes cx [.option item]).length = 5 := by
    simp [flattenTypes, flattenType, flattenFields, item, joinFlat]
  have hp : cx.ptrType = .i32 := by simp [Opts.ptrType, hm]
  have h4 : alignTo r 4 = r := al4 (k := 0) hr (by decide)
  unfold ResAt
  rw [hf, ite_eq_left (show 5 > MAX_FLAT_RESULTS by decide), hp]
  refine ⟨r, cell1, by rw [ht, h4], by rw [hz, membytes_len]; exact hl, ?_⟩
  simp only [Lib.nm, HoldsTuple]
  rw [ha, h4]
  exact ⟨trivial, L, [], (List.append_nil _).symm, h, trivial, rfl⟩

theorem same_none {w : Val} (h : Same (.variant "none" none) w) : w = .variant "none" none := by
  simp only [Same, SameO] at h; obtain ⟨_, rfl, rfl⟩ := h; rfl

theorem same_some {x : Item} {w : Val} (h : Same (.variant "some" (some x.val)) w) : ∃ enc, w = .variant "some" (some { x with enc := enc }.val) := by
  unfold Item.val at h
  simp only [Same, SameO, SameF] at h
  obtain ⟨_, rfl, _, rfl, _, rfl, _, _, rfl, ⟨g, n, rfl⟩, _, _, rfl, rfl, _, _, rfl, rfl, rfl⟩ := h
  exact ⟨(g, n), rfl⟩

end
end BestEx
