import Jeongbon.Decode.Gen1

/-! # 손으로 쓴 파서: 조건이나 첫 바이트 범위로 고르는 문법 (무신뢰) -/

namespace Jeongbon.Decode
open Jeongbon.Wasm

noncomputable section

/-! ## 레인 번호 -/

def planeidx (_ : Nat) : P laneidx := fun s => match pbyte s with
  | some (.«%» k, s) => some (.«%» k, s)
  | none => none

theorem cons_Blaneidx {b : List Nat} {v : laneidx} (h : Blaneidx b v) :
    ∀ r f, b.length < f → planeidx f (b ++ r) = some (v, r) := by
  intro r f _
  cases h with | prod0 h1 _ h3 h4 =>
  simp only [bind_some_eq] at h1 h3
  destr
  cases_uN
  simp [planeidx, cons_Bbyte h4 r]

/-! ## 메모리 인자: 정렬 값의 크기로 메모리 번호 유무를 고른다 -/

def pmemarg (f : Nat) : P memidxop := fun s =>
  match pu32 f s with
  | some (.«%» n', s) =>
    if n' < 2 ^ 6 then
      match pu64 f s with
      | some (.«%» m', s) => match (((@uN.«%».ok? ((32 : Nat)) ((0 : Nat))) >>= fun _ => ((@uN.«%».ok? ((32 : Nat)) (n')) >>= fun _ => (@uN.«%».ok? ((64 : Nat)) (m')))) >>= fun _ => some ((@uN.«%» ((32 : Nat)) ((0 : Nat)), ({ ALIGN := @uN.«%» ((32 : Nat)) (n'), OFFSET := @uN.«%» ((64 : Nat)) (m') } : memarg)))) with
        | some v => some (v, s)
        | none => none
      | none => none
    else if n' < 2 ^ 7 then
      match pmemidx f s with
      | some (x, s) => match pu64 f s with
        | some (.«%» m', s) => match (((((((intToNat ((((n' : Nat) : Int) - ((((2 : Nat) ^ (6 : Nat)) : Nat) : Int)))) >>= fun v10 => some (v10)) >>= fun v11 => (@uN.«%».ok? ((32 : Nat)) (v11)) >>= fun _ => some (@uN.«%» ((32 : Nat)) (v11))) >>= fun v12 => some (v12)) >>= fun v13 => (@uN.«%».ok? ((64 : Nat)) (m')) >>= fun _ => some (({ ALIGN := v13, OFFSET := @uN.«%» ((64 : Nat)) (m') } : memarg))) >>= fun v14 => some ((x, v14))) >>= fun v15 => some (v15)) with
          | some v => some (v, s)
          | none => none
        | none => none
      | none => none
    else none
  | none => none

theorem cons_Bmemarg {b : List Nat} {v : memidxop} (h : Bmemarg b v) :
    ∀ r f, b.length < f → pmemarg f (b ++ r) = some (v, r) := by
  intro r f hf
  cases h with
  | prod0 h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
    simp only [bind_some_eq] at h4 h7
    destr
    try dsimp only [n, m] at *
    simp only [List.length_append] at hf
    simp only [List.append_assoc]
    simp (disch := first | assumption | omega) only [pmemarg, cons_Bu32 h5]
    split
    · simp (disch := first | assumption | omega) only [cons_Bu64 h8, h1]
    · simp only [Nat.reducePow] at *; omega
  | prod1 h1 _ h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 =>
    simp only [bind_some_eq] at h5 h10
    destr
    try dsimp only [n, m] at *
    simp only [List.length_append] at hf
    simp only [List.append_assoc]
    simp (disch := first | assumption | omega) only [pmemarg, cons_Bu32 h6]
    split
    · simp only [Nat.reducePow] at *; omega
    · simp (disch := first | assumption | omega) only [cons_Bmemidx h8, cons_Bu64 h11, h1]

/-! ## 부호 있는 33비트 수의 첫 바이트 -/

/-- 0 이상인 `s33`의 첫 바이트는 64보다 작거나 128 이상이다(64..127은 음수 한 바이트). -/
theorem s33_head {b : List Nat} {x : s33} (h : Bs33 b x) (hx : ((match x with | sN.«%» x0 => x0)) ≥ 0) :
    ∃ k t, b = k :: t ∧ (k < 64 ∨ k ≥ 128) := by
  cases h with | prod0 _ h =>
  cases h with
  | prod0 h1 h2 hb hc =>
    obtain ⟨k, rfl, rfl, -⟩ := Bbyte_inv hb
    simp only [bind_some_eq] at h1 h2 hc
    destr
    try dsimp only [n] at *
    simp only [Nat.reducePow] at *
    exact ⟨k, [], rfl, Or.inl (by omega)⟩
  | prod1 h1 h2 hb hc =>
    obtain ⟨k, rfl, rfl, -⟩ := Bbyte_inv hb
    simp only [bind_some_eq] at h1 h2 hc
    destr
    try dsimp only [n] at *
    simp only [Nat.reducePow] at *
    omega
  | prod2 _ _ _ _ _ _ _ he h4 h5 hb h6 _ hc =>
    subst he h4 h6
    obtain ⟨k, rfl, rfl, -⟩ := Bbyte_inv hb
    simp only [bind_some_eq] at h5 hc
    destr
    try dsimp only [n] at *
    simp only [Nat.reducePow] at *
    exact ⟨k, _, rfl, Or.inr (by omega)⟩

/-! ## 힙 타입: 추상 힙 타입(105..116) 아니면 0 이상인 s33 -/

def pheaptype (f : Nat) : P heaptype := fun s => match s with
  | k :: t => if 105 ≤ k ∧ k ≤ 116 then pabsheaptype f (k :: t) else
    match ps33 f (k :: t) with
    | some (x33, s) =>
      if ((match x33 with | sN.«%» x0 => x0)) ≥ (((0 : Nat) : Nat) : Int) then some (@heaptype._IDX («$s33_to_u32» (x33)), s)
      else none
    | none => none
  | [] => none

theorem absheaptype_head {b : List Nat} {v : heaptype} (h : Babsheaptype b v) :
    ∃ k, b = [k] ∧ 105 ≤ k ∧ k ≤ 116 := by
  cases h <;> (subst_vars; exact ⟨_, rfl, by omega, by omega⟩)

theorem cons_Bheaptype {b : List Nat} {v : heaptype} (h : Bheaptype b v) :
    ∀ r f, b.length < f → pheaptype f (b ++ r) = some (v, r) := by
  intro r f hf
  cases h with
  | prod0 _ h =>
    obtain ⟨k, rfl, h1, h2⟩ := absheaptype_head h
    have := cons_Babsheaptype h r f hf
    simp only [List.singleton_append] at this ⊢
    simp only [pheaptype, h1, h2, and_self, ↓reduceIte, this]
  | prod1 _ h hc =>
    destr
    obtain ⟨k, t, rfl, hk⟩ := s33_head h hc
    have := cons_Bs33 h r f hf
    simp only [List.cons_append] at this ⊢
    have hn : ¬ (105 ≤ k ∧ k ≤ 116) := by omega
    simp only [decide_eq_true_eq] at hc
    simp only [pheaptype, hn, ↓reduceIte, this, hc]

/-! ## 참조 타입 -/

def preftype (f : Nat) : P reftype := fun s => match s with
  | 99 :: s => match pheaptype f s with
    | some (ht, s) => some (@reftype.REF (some (@null.NULL)) (ht), s)
    | none => none
  | 100 :: s => match pheaptype f s with
    | some (ht, s) => some (@reftype.REF (none) (ht), s)
    | none => none
  | s => match pabsheaptype f s with
    | some (ht, s) => some (@reftype.REF (some (@null.NULL)) (ht), s)
    | none => none

theorem cons_Breftype {b : List Nat} {v : reftype} (h : Breftype b v) :
    ∀ r f, b.length < f → preftype f (b ++ r) = some (v, r) := by
  intro r f hf
  cases h with
  | prod0 _ h1 h2 h3 h4 h5 =>
    subst_vars
    simp only [List.length_append, List.length_singleton] at hf
    simp only [List.singleton_append, List.cons_append, List.append_assoc, List.nil_append]
    simp (disch := omega) only [preftype, cons_Bheaptype h5]
  | prod1 _ h1 h2 h3 h4 h5 =>
    subst_vars
    simp only [List.length_append, List.length_singleton] at hf
    simp only [List.singleton_append, List.cons_append, List.append_assoc, List.nil_append]
    simp (disch := omega) only [preftype, cons_Bheaptype h5]
  | prod2 _ h =>
    have := cons_Babsheaptype h r f hf
    cases h <;> (subst_vars; simp only [List.singleton_append] at this ⊢; simp only [preftype, this])

theorem reftype_head {b : List Nat} {v : reftype} (h : Breftype b v) :
    ∃ k t, b = k :: t ∧ 99 ≤ k ∧ k ≤ 116 := by
  cases h with
  | prod0 _ h1 h2 h3 h4 h5 => subst_vars; exact ⟨_, _, rfl, by omega, by omega⟩
  | prod1 _ h1 h2 h3 h4 h5 => subst_vars; exact ⟨_, _, rfl, by omega, by omega⟩
  | prod2 _ h =>
    obtain ⟨k, rfl, h1, h2⟩ := absheaptype_head h
    exact ⟨k, [], rfl, by omega, by omega⟩

/-! ## 값 타입: 첫 바이트 범위로 고른다 -/

def pvaltype (f : Nat) : P valtype := fun s => match s with
  | k :: t =>
    if 124 ≤ k then match pnumtype (k :: t) with
      | some (nt, s) => some (numtype.to_valtype (nt), s)
      | none => none
    else if k = 123 then match pvectype f (k :: t) with
      | some (vt, s) => some (vectype.to_valtype (vt), s)
      | none => none
    else match preftype f (k :: t) with
      | some (rt, s) => some (reftype.to_valtype (rt), s)
      | none => none
  | [] => none

theorem cons_Bvaltype {b : List Nat} {v : valtype} (h : Bvaltype b v) :
    ∀ r f, b.length < f → pvaltype f (b ++ r) = some (v, r) := by
  intro r f hf
  cases h with
  | prod0 h => cases h <;> (subst_vars; rfl)
  | prod1 h => cases h <;> (subst_vars; rfl)
  | prod2 _ h =>
    obtain ⟨k, t, rfl, h1, h2⟩ := reftype_head h
    have := cons_Breftype h r f hf
    simp only [List.cons_append] at this ⊢
    have n1 : ¬ 124 ≤ k := by omega
    have n2 : ¬ k = 123 := by omega
    simp only [pvaltype, n1, n2, ↓reduceIte, this]

theorem valtype_head {b : List Nat} {v : valtype} (h : Bvaltype b v) :
    ∃ k t, b = k :: t ∧ 99 ≤ k ∧ k ≤ 127 := by
  cases h with
  | prod0 h => cases h <;> (subst_vars; exact ⟨_, _, rfl, by omega, by omega⟩)
  | prod1 h => cases h <;> (subst_vars; exact ⟨_, _, rfl, by omega, by omega⟩)
  | prod2 _ h =>
    obtain ⟨k, t, rfl, h1, h2⟩ := reftype_head h
    exact ⟨k, t, rfl, by omega, by omega⟩

/-! ## 블록 타입: 0x40, 값 타입(99..127), 0 이상인 s33(0..63, 128..) -/

def pblocktype (f : Nat) : P blocktype := fun s => match s with
  | k :: t =>
    if k = 64 then some (@blocktype._RESULT (none), t)
    else if 99 ≤ k ∧ k ≤ 127 then match pvaltype f (k :: t) with
      | some (t', s) => some (@blocktype._RESULT (some (t')), s)
      | none => none
    else match ps33 f (k :: t) with
      | some (i, s) => match ((((((intToNat (((match i with | sN.«%» x0 => x0)))) >>= fun v2 => some (v2)) >>= fun v3 => (@uN.«%».ok? ((32 : Nat)) (v3)) >>= fun _ => some (@uN.«%» ((32 : Nat)) (v3))) >>= fun v4 => some (v4)) >>= fun v5 => some (@blocktype._IDX (v5))) >>= fun v6 => some (v6)) with
        | some v => some (v, s)
        | none => none
      | none => none
  | [] => none

theorem cons_Bblocktype {b : List Nat} {v : blocktype} (h : Bblocktype b v) :
    ∀ r f, b.length < f → pblocktype f (b ++ r) = some (v, r) := by
  intro r f hf
  cases h with
  | prod0 h => subst h; rfl
  | prod1 _ h =>
    obtain ⟨k, t, rfl, h1, h2⟩ := valtype_head h
    have := cons_Bvaltype h r f hf
    simp only [List.cons_append] at this ⊢
    have n1 : ¬ k = 64 := by omega
    simp only [pblocktype, n1, h1, h2, and_self, ↓reduceIte, this]
  | prod2 h1 _ h hc =>
    destr
    obtain ⟨k, t, rfl, hk⟩ := s33_head h hc
    have := cons_Bs33 h r f hf
    simp only [List.cons_append] at this ⊢
    have n1 : ¬ k = 64 := by omega
    have n2 : ¬ (99 ≤ k ∧ k ≤ 127) := by omega
    simp only [pblocktype, n1, n2, ↓reduceIte, this, h1]

/-! ## 첫 바이트 집합 -/

def first_Bnumtype (k : Nat) : Bool := k == 124 || k == 125 || k == 126 || k == 127

theorem Bnumtype_hd {b : List Nat} {v : numtype} (h : Bnumtype b v) : ∃ k t, b = k :: t ∧ first_Bnumtype k = true := by
  cases h <;> (subst_vars; exact ⟨_, _, rfl, rfl⟩)

def first_Blimits (k : Nat) : Bool := k == 0 || k == 1 || k == 4 || k == 5

theorem Blimits_hd {b : List Nat} {v : addrtype × limits} (h : Blimits b v) : ∃ k t, b = k :: t ∧ first_Blimits k = true := by
  cases h <;> (subst_vars; exact ⟨_, _, rfl, rfl⟩)

def first_Breftype (k : Nat) : Bool := k == 99 || k == 100 || k == 105 || k == 106 || k == 107 || k == 108 || k == 109 || k == 110 || k == 111 || k == 112 || k == 113 || k == 114 || k == 115 || k == 116

theorem Breftype_hd {b : List Nat} {v : reftype} (h : Breftype b v) : ∃ k t, b = k :: t ∧ first_Breftype k = true := by
  cases h with
  | prod0 _ h1 h2 h3 h4 h5 => subst_vars; exact ⟨_, _, rfl, rfl⟩
  | prod1 _ h1 h2 h3 h4 h5 => subst_vars; exact ⟨_, _, rfl, rfl⟩
  | prod2 _ h =>
    obtain ⟨k, t, rfl, hk⟩ := Babsheaptype_hd h
    exact ⟨k, t, rfl, by first | rfl | (simp only [first_Babsheaptype, first_Breftype, Bool.or_eq_true, beq_iff_eq, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at *; omega)⟩

def first_Bvaltype (k : Nat) : Bool := k == 99 || k == 100 || k == 105 || k == 106 || k == 107 || k == 108 || k == 109 || k == 110 || k == 111 || k == 112 || k == 113 || k == 114 || k == 115 || k == 116 || k == 123 || k == 124 || k == 125 || k == 126 || k == 127

theorem Bvaltype_hd {b : List Nat} {v : valtype} (h : Bvaltype b v) : ∃ k t, b = k :: t ∧ first_Bvaltype k = true := by
  cases h with
  | prod0 h =>
    obtain ⟨k, t, rfl, hk⟩ := Bnumtype_hd h
    exact ⟨k, t, rfl, by first | rfl | (simp only [first_Bnumtype, first_Bvaltype, Bool.or_eq_true, beq_iff_eq, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at *; omega)⟩
  | prod1 h =>
    obtain ⟨k, t, rfl, hk⟩ := Bvectype_hd h
    exact ⟨k, t, rfl, by first | rfl | (simp only [first_Bvectype, first_Bvaltype, Bool.or_eq_true, beq_iff_eq, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at *; omega)⟩
  | prod2 _ h =>
    obtain ⟨k, t, rfl, hk⟩ := Breftype_hd h
    exact ⟨k, t, rfl, by first | rfl | (simp only [first_Breftype, first_Bvaltype, Bool.or_eq_true, beq_iff_eq, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at *; omega)⟩

end

end Jeongbon.Decode
