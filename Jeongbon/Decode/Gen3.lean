import Jeongbon.Decode.Gen2

/-! # 생성된 파서와 소비 정리 (gen/decgen.py, 무신뢰) -/

namespace Jeongbon.Decode
open Jeongbon.Wasm

set_option maxHeartbeats 1000000

noncomputable section

/-! ## Bexternidx -/

def pexternidx.b0 (f : Nat) : P (externidx) := fun s =>
  match pfuncidx f s with
  | some (x, s) =>
    some ((@externidx.FUNC (x) : (externidx)), s)
  | _ => none

def pexternidx.b1 (f : Nat) : P (externidx) := fun s =>
  match ptableidx f s with
  | some (x, s) =>
    some ((@externidx.TABLE (x) : (externidx)), s)
  | _ => none

def pexternidx.b2 (f : Nat) : P (externidx) := fun s =>
  match pmemidx f s with
  | some (x, s) =>
    some ((@externidx.MEM (x) : (externidx)), s)
  | _ => none

def pexternidx.b3 (f : Nat) : P (externidx) := fun s =>
  match pglobalidx f s with
  | some (x, s) =>
    some ((@externidx.GLOBAL (x) : (externidx)), s)
  | _ => none

def pexternidx.b4 (f : Nat) : P (externidx) := fun s =>
  match ptagidx f s with
  | some (x, s) =>
    some ((@externidx.TAG (x) : (externidx)), s)
  | _ => none

def pexternidx (f : Nat) : P (externidx) := fun s => match s with
    | b :: s =>
      bif Nat.ble 2 b then
        bif Nat.ble 3 b then
          bif Nat.ble 4 b then
            bif Nat.beq b 4 then
              pexternidx.b4 f s
            else none
          else
            bif Nat.beq b 3 then
              pexternidx.b3 f s
            else none
        else
          bif Nat.beq b 2 then
            pexternidx.b2 f s
          else none
      else
        bif Nat.ble 1 b then
          bif Nat.beq b 1 then
            pexternidx.b1 f s
          else none
        else
          bif Nat.beq b 0 then
            pexternidx.b0 f s
          else none
    | [] => none

theorem pexternidx_0 (f : Nat) (s : List Nat) : pexternidx f (0 :: s) = pexternidx.b0 f s := rfl

theorem pexternidx_1 (f : Nat) (s : List Nat) : pexternidx f (1 :: s) = pexternidx.b1 f s := rfl

theorem pexternidx_2 (f : Nat) (s : List Nat) : pexternidx f (2 :: s) = pexternidx.b2 f s := rfl

theorem pexternidx_3 (f : Nat) (s : List Nat) : pexternidx f (3 :: s) = pexternidx.b3 f s := rfl

theorem pexternidx_4 (f : Nat) (s : List Nat) : pexternidx f (4 :: s) = pexternidx.b4 f s := rfl

theorem cons_Bexternidx {b : List Nat} {v : (externidx)} (h : Bexternidx b v) : ∀ r f, b.length < f → pexternidx f (b ++ r) = some (v, r) := by
  cases h with
  | prod0 h1 h2 h3 h4 h5 h6  =>
    intro r f hf
    destr
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc5 := cons_Bfuncidx h6
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc5
    simp (disch := first | rfl | omega) only [pexternidx_0, pexternidx.b0, hc5]
  | prod1 h1 h2 h3 h4 h5 h6  =>
    intro r f hf
    destr
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc5 := cons_Btableidx h6
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc5
    simp (disch := first | rfl | omega) only [pexternidx_1, pexternidx.b1, hc5]
  | prod2 h1 h2 h3 h4 h5 h6  =>
    intro r f hf
    destr
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc5 := cons_Bmemidx h6
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc5
    simp (disch := first | rfl | omega) only [pexternidx_2, pexternidx.b2, hc5]
  | prod3 h1 h2 h3 h4 h5 h6  =>
    intro r f hf
    destr
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc5 := cons_Bglobalidx h6
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc5
    simp (disch := first | rfl | omega) only [pexternidx_3, pexternidx.b3, hc5]
  | prod4 h1 h2 h3 h4 h5 h6  =>
    intro r f hf
    destr
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc5 := cons_Btagidx h6
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc5
    simp (disch := first | rfl | omega) only [pexternidx_4, pexternidx.b4, hc5]

def first_Bexternidx (k : Nat) : Bool := k == 0 || k == 1 || k == 2 || k == 3 || k == 4

theorem Bexternidx_hd {b : List Nat} {v : (externidx)} (h : Bexternidx b v) : ∃ k t, b = k :: t ∧ first_Bexternidx k = true := by
  cases h with
  | prod0 h1 h2 h3 h4 h5 h6 =>
    subst_vars
    exact ⟨_, _, rfl, rfl⟩
  | prod1 h1 h2 h3 h4 h5 h6 =>
    subst_vars
    exact ⟨_, _, rfl, rfl⟩
  | prod2 h1 h2 h3 h4 h5 h6 =>
    subst_vars
    exact ⟨_, _, rfl, rfl⟩
  | prod3 h1 h2 h3 h4 h5 h6 =>
    subst_vars
    exact ⟨_, _, rfl, rfl⟩
  | prod4 h1 h2 h3 h4 h5 h6 =>
    subst_vars
    exact ⟨_, _, rfl, rfl⟩

/-! ## Bresulttype -/

def presulttype.b0 (f : Nat) : P (resulttype) := fun s =>
  match plist (fun f => pvaltype f) f s with
  | some («t*», s) =>
    match ((okc_list___ok_ (valtype) («t*»)) >>= fun _ => some (@list.«%» (valtype) («t*»))) with
    | some v => some (v, s)
    | none => none
  | _ => none

def presulttype (f : Nat) : P (resulttype) := presulttype.b0 f

theorem cons_Bresulttype {b : List Nat} {v : (resulttype)} (h : Bresulttype b v) : ∀ r f, b.length < f → presulttype f (b ++ r) = some (v, r) := by
  cases h with
  | prod0 h1 h2 h3  =>
    intro r f hf
    destr
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc2 := (cons_Blist (fun h => cons_Bvaltype h)) h3
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc2
    try simp only [okc_list___ok__eq] at *
    simp (disch := first | rfl | omega) only [presulttype, presulttype.b0, hc2, h1, okc_list___ok__eq]


/-! ## Bmut -/

def pmut.b0 (f : Nat) : P (Option («mut»)) := fun s =>
  some ((none : (Option («mut»))), s)

def pmut.b1 (f : Nat) : P (Option («mut»)) := fun s =>
  some ((some (@«mut».MUT) : (Option («mut»))), s)

def pmut (f : Nat) : P (Option («mut»)) := fun s => match s with
    | b :: s =>
      bif Nat.ble 1 b then
        bif Nat.beq b 1 then
          pmut.b1 f s
        else none
      else
        bif Nat.beq b 0 then
          pmut.b0 f s
        else none
    | [] => none

theorem pmut_0 (f : Nat) (s : List Nat) : pmut f (0 :: s) = pmut.b0 f s := rfl

theorem pmut_1 (f : Nat) (s : List Nat) : pmut f (1 :: s) = pmut.b1 f s := rfl

theorem cons_Bmut {b : List Nat} {v : (Option («mut»))} (h : Bmut b v) : ∀ r f, b.length < f → pmut f (b ++ r) = some (v, r) := by
  cases h with
  | prod0 h1  =>
    intro r f hf
    destr
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pmut_0, pmut.b0]
  | prod1 h1  =>
    intro r f hf
    destr
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pmut_1, pmut.b1]

def first_Bmut (k : Nat) : Bool := k == 0 || k == 1

theorem Bmut_hd {b : List Nat} {v : (Option («mut»))} (h : Bmut b v) : ∃ k t, b = k :: t ∧ first_Bmut k = true := by
  cases h with
  | prod0 h1 =>
    subst_vars
    exact ⟨_, _, rfl, rfl⟩
  | prod1 h1 =>
    subst_vars
    exact ⟨_, _, rfl, rfl⟩

/-! ## Bpacktype -/

def ppacktype.b119 (f : Nat) : P (packtype) := fun s =>
  some ((@packtype.I16 : (packtype)), s)

def ppacktype.b120 (f : Nat) : P (packtype) := fun s =>
  some ((@packtype.I8 : (packtype)), s)

def ppacktype (f : Nat) : P (packtype) := fun s => match s with
    | b :: s =>
      bif Nat.ble 120 b then
        bif Nat.beq b 120 then
          ppacktype.b120 f s
        else none
      else
        bif Nat.beq b 119 then
          ppacktype.b119 f s
        else none
    | [] => none

theorem ppacktype_119 (f : Nat) (s : List Nat) : ppacktype f (119 :: s) = ppacktype.b119 f s := rfl

theorem ppacktype_120 (f : Nat) (s : List Nat) : ppacktype f (120 :: s) = ppacktype.b120 f s := rfl

theorem cons_Bpacktype {b : List Nat} {v : (packtype)} (h : Bpacktype b v) : ∀ r f, b.length < f → ppacktype f (b ++ r) = some (v, r) := by
  cases h with
  | prod0 h1  =>
    intro r f hf
    destr
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [ppacktype_119, ppacktype.b119]
  | prod1 h1  =>
    intro r f hf
    destr
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [ppacktype_120, ppacktype.b120]

def first_Bpacktype (k : Nat) : Bool := k == 119 || k == 120

theorem Bpacktype_hd {b : List Nat} {v : (packtype)} (h : Bpacktype b v) : ∃ k t, b = k :: t ∧ first_Bpacktype k = true := by
  cases h with
  | prod0 h1 =>
    subst_vars
    exact ⟨_, _, rfl, rfl⟩
  | prod1 h1 =>
    subst_vars
    exact ⟨_, _, rfl, rfl⟩

/-! ## Bstoragetype -/

def pstoragetype.bFBvaltype (f : Nat) : P (storagetype) := fun s =>
  match pvaltype f s with
  | some (t, s) =>
    some ((valtype.to_storagetype (t) : (storagetype)), s)
  | _ => none

def pstoragetype.bFBpacktype (f : Nat) : P (storagetype) := fun s =>
  match ppacktype f s with
  | some (pt, s) =>
    some ((packtype.to_storagetype (pt) : (storagetype)), s)
  | _ => none

def pstoragetype (f : Nat) : P (storagetype) := fun s => match s with
  | k :: t => if first_Bvaltype k then pstoragetype.bFBvaltype f (k :: t) else if first_Bpacktype k then pstoragetype.bFBpacktype f (k :: t) else none
  | [] => none

theorem cons_Bstoragetype {b : List Nat} {v : (storagetype)} (h : Bstoragetype b v) : ∀ r f, b.length < f → pstoragetype f (b ++ r) = some (v, r) := by
  cases h with
  | prod0 h1 h2  =>
    intro r f hf
    destr
    obtain ⟨k, t, rfl, hk⟩ := Bvaltype_hd h2
    have c0 : (first_Bvaltype k) = true := by first | rfl | (simp only [first_Bpacktype, first_Bvaltype, Bool.or_eq_true, beq_iff_eq, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at *; omega)
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc1 := cons_Bvaltype h2
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc1
    simp (disch := first | rfl | omega) only [pstoragetype, c0, ↓reduceIte, Bool.false_eq_true, pstoragetype.bFBvaltype, hc1]
  | prod1 h1  =>
    intro r f hf
    destr
    obtain ⟨k, t, rfl, hk⟩ := Bpacktype_hd h1
    have c0 : (first_Bvaltype k) = false := by first | rfl | (simp only [first_Bpacktype, first_Bvaltype, Bool.or_eq_true, beq_iff_eq, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at *; omega)
    have c1 : (first_Bpacktype k) = true := by first | rfl | (simp only [first_Bpacktype, first_Bvaltype, Bool.or_eq_true, beq_iff_eq, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at *; omega)
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc0 := cons_Bpacktype h1
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc0
    simp (disch := first | rfl | omega) only [pstoragetype, c0, c1, ↓reduceIte, Bool.false_eq_true, pstoragetype.bFBpacktype, hc0]

def first_Bstoragetype (k : Nat) : Bool := k == 99 || k == 100 || k == 105 || k == 106 || k == 107 || k == 108 || k == 109 || k == 110 || k == 111 || k == 112 || k == 113 || k == 114 || k == 115 || k == 116 || k == 119 || k == 120 || k == 123 || k == 124 || k == 125 || k == 126 || k == 127

theorem Bstoragetype_hd {b : List Nat} {v : (storagetype)} (h : Bstoragetype b v) : ∃ k t, b = k :: t ∧ first_Bstoragetype k = true := by
  cases h with
  | prod0 h1 h2 =>
    subst_vars
    obtain ⟨k, t, rfl, hk⟩ := Bvaltype_hd h2
    exact ⟨k, _, rfl, by first | rfl | (simp only [first_Bvaltype, first_Bstoragetype, Bool.or_eq_true, beq_iff_eq, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at *; omega)⟩
  | prod1 h1 =>
    subst_vars
    obtain ⟨k, t, rfl, hk⟩ := Bpacktype_hd h1
    exact ⟨k, _, rfl, by first | rfl | (simp only [first_Bpacktype, first_Bstoragetype, Bool.or_eq_true, beq_iff_eq, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at *; omega)⟩

/-! ## Bfieldtype -/

def pfieldtype.b0 (f : Nat) : P (fieldtype) := fun s =>
  match pstoragetype f s with
  | some (zt, s) =>
    match pmut f s with
    | some («mut?», s) =>
      some ((@fieldtype.«%%» («mut?») (zt) : (fieldtype)), s)
    | _ => none
  | _ => none

def pfieldtype (f : Nat) : P (fieldtype) := pfieldtype.b0 f

theorem cons_Bfieldtype {b : List Nat} {v : (fieldtype)} (h : Bfieldtype b v) : ∀ r f, b.length < f → pfieldtype f (b ++ r) = some (v, r) := by
  cases h with
  | prod0 h1 h2 h3 h4 h5 h6  =>
    intro r f hf
    destr
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc3 := cons_Bstoragetype h4
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc3
    have hc5 := cons_Bmut h6
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc5
    simp (disch := first | rfl | omega) only [pfieldtype, pfieldtype.b0, hc3, hc5]

def first_Bfieldtype (k : Nat) : Bool := k == 99 || k == 100 || k == 105 || k == 106 || k == 107 || k == 108 || k == 109 || k == 110 || k == 111 || k == 112 || k == 113 || k == 114 || k == 115 || k == 116 || k == 119 || k == 120 || k == 123 || k == 124 || k == 125 || k == 126 || k == 127

theorem Bfieldtype_hd {b : List Nat} {v : (fieldtype)} (h : Bfieldtype b v) : ∃ k t, b = k :: t ∧ first_Bfieldtype k = true := by
  cases h with
  | prod0 h1 h2 h3 h4 h5 h6 =>
    subst_vars
    obtain ⟨k, t, rfl, hk⟩ := Bstoragetype_hd h4
    exact ⟨k, _, rfl, by first | rfl | (simp only [first_Bstoragetype, first_Bfieldtype, Bool.or_eq_true, beq_iff_eq, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at *; omega)⟩

/-! ## Bcomptype -/

def pcomptype.b94 (f : Nat) : P (comptype) := fun s =>
  match pfieldtype f s with
  | some (ft, s) =>
    some ((@comptype.ARRAY (ft) : (comptype)), s)
  | _ => none

def pcomptype.b95 (f : Nat) : P (comptype) := fun s =>
  match plist (fun f => pfieldtype f) f s with
  | some («ft*», s) =>
    match (((okc_list___ok_ (fieldtype) («ft*»))) >>= fun _ => some (@comptype.STRUCT (@list.«%» (fieldtype) («ft*»)))) with
    | some v => some (v, s)
    | none => none
  | _ => none

def pcomptype.b96 (f : Nat) : P (comptype) := fun s =>
  match presulttype f s with
  | some (@list.«%» _ «t_1*», s) =>
    match presulttype f s with
    | some (@list.«%» _ «t_2*», s) =>
      match (((okc_list___ok_ (valtype) («t_1*»)) >>= fun _ => (okc_list___ok_ (valtype) («t_2*»))) >>= fun _ => some (@comptype.«FUNC%->%» (@list.«%» (valtype) («t_1*»)) (@list.«%» (valtype) («t_2*»)))) with
      | some v => some (v, s)
      | none => none
    | _ => none
  | _ => none

def pcomptype (f : Nat) : P (comptype) := fun s => match s with
    | b :: s =>
      bif Nat.ble 95 b then
        bif Nat.ble 96 b then
          bif Nat.beq b 96 then
            pcomptype.b96 f s
          else none
        else
          bif Nat.beq b 95 then
            pcomptype.b95 f s
          else none
      else
        bif Nat.beq b 94 then
          pcomptype.b94 f s
        else none
    | [] => none

theorem pcomptype_94 (f : Nat) (s : List Nat) : pcomptype f (94 :: s) = pcomptype.b94 f s := rfl

theorem pcomptype_95 (f : Nat) (s : List Nat) : pcomptype f (95 :: s) = pcomptype.b95 f s := rfl

theorem pcomptype_96 (f : Nat) (s : List Nat) : pcomptype f (96 :: s) = pcomptype.b96 f s := rfl

theorem cons_Bcomptype {b : List Nat} {v : (comptype)} (h : Bcomptype b v) : ∀ r f, b.length < f → pcomptype f (b ++ r) = some (v, r) := by
  cases h with
  | prod0 h1 h2 h3 h4 h5 h6  =>
    intro r f hf
    destr
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc5 := cons_Bfieldtype h6
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc5
    simp (disch := first | rfl | omega) only [pcomptype_94, pcomptype.b94, hc5]
  | prod1 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    destr
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := (cons_Blist (fun h => cons_Bfieldtype h)) h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_list___ok__eq] at *
    simp (disch := first | rfl | omega) only [pcomptype_95, pcomptype.b95, hc6, h1, okc_list___ok__eq]
  | prod2 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12  =>
    intro r f hf
    simp only [bind_some_eq] at h8 h11
    destr
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc8 := cons_Bresulttype h9
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc8
    have hc11 := cons_Bresulttype h12
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc11
    try simp only [okc_list___ok__eq] at *
    simp (disch := first | rfl | omega) only [pcomptype_96, pcomptype.b96, hc8, hc11, h1, okc_list___ok__eq]

def first_Bcomptype (k : Nat) : Bool := k == 94 || k == 95 || k == 96

theorem Bcomptype_hd {b : List Nat} {v : (comptype)} (h : Bcomptype b v) : ∃ k t, b = k :: t ∧ first_Bcomptype k = true := by
  cases h with
  | prod0 h1 h2 h3 h4 h5 h6 =>
    subst_vars
    exact ⟨_, _, rfl, rfl⟩
  | prod1 h1 h2 h3 h4 h5 h6 h7 =>
    subst_vars
    exact ⟨_, _, rfl, rfl⟩
  | prod2 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 =>
    subst_vars
    exact ⟨_, _, rfl, rfl⟩

/-! ## Bsubtype -/

def psubtype.bL79 (f : Nat) : P (subtype) := fun s =>
  match plist (fun f => ptypeidx f) f s with
  | some («x*», s) =>
    match pcomptype f s with
    | some (ct, s) =>
      some ((@subtype.SUB (some (@final.FINAL)) (List.map (fun x => @typeuse._IDX (x)) («x*»)) (ct) : (subtype)), s)
    | _ => none
  | _ => none

def psubtype.bL80 (f : Nat) : P (subtype) := fun s =>
  match plist (fun f => ptypeidx f) f s with
  | some («x*», s) =>
    match pcomptype f s with
    | some (ct, s) =>
      some ((@subtype.SUB (none) (List.map (fun x => @typeuse._IDX (x)) («x*»)) (ct) : (subtype)), s)
    | _ => none
  | _ => none

def psubtype.bFBcomptype (f : Nat) : P (subtype) := fun s =>
  match pcomptype f s with
  | some (ct, s) =>
    some ((@subtype.SUB (some (@final.FINAL)) ([]) (ct) : (subtype)), s)
  | _ => none

def psubtype (f : Nat) : P (subtype) := fun s => match s with
  | k :: t => if k == 79 then psubtype.bL79 f t else if k == 80 then psubtype.bL80 f t else if first_Bcomptype k then psubtype.bFBcomptype f (k :: t) else none
  | [] => none

theorem cons_Bsubtype {b : List Nat} {v : (subtype)} (h : Bsubtype b v) : ∀ r f, b.length < f → psubtype f (b ++ r) = some (v, r) := by
  cases h with
  | prod0 h1 h2 h3 h4 h5 h6 h7 h8 h9  =>
    intro r f hf
    destr
    have c0 : (79 == 79) = true := by first | rfl | (simp only [first_Bcomptype, Bool.or_eq_true, beq_iff_eq, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at *; omega)
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := (cons_Blist (fun h => cons_Btypeidx h)) h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    have hc8 := cons_Bcomptype h9
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc8
    simp (disch := first | rfl | omega) only [psubtype, c0, ↓reduceIte, Bool.false_eq_true, psubtype.bL79, hc6, hc8]
  | prod1 h1 h2 h3 h4 h5 h6 h7 h8 h9  =>
    intro r f hf
    destr
    have c0 : (80 == 79) = false := by first | rfl | (simp only [first_Bcomptype, Bool.or_eq_true, beq_iff_eq, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at *; omega)
    have c1 : (80 == 80) = true := by first | rfl | (simp only [first_Bcomptype, Bool.or_eq_true, beq_iff_eq, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at *; omega)
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := (cons_Blist (fun h => cons_Btypeidx h)) h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    have hc8 := cons_Bcomptype h9
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc8
    simp (disch := first | rfl | omega) only [psubtype, c0, c1, ↓reduceIte, Bool.false_eq_true, psubtype.bL80, hc6, hc8]
  | prod2 h1 h2  =>
    intro r f hf
    destr
    obtain ⟨k, t, rfl, hk⟩ := Bcomptype_hd h2
    have c0 : (k == 79) = false := by first | rfl | (simp only [first_Bcomptype, Bool.or_eq_true, beq_iff_eq, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at *; omega)
    have c1 : (k == 80) = false := by first | rfl | (simp only [first_Bcomptype, Bool.or_eq_true, beq_iff_eq, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at *; omega)
    have c2 : (first_Bcomptype k) = true := by first | rfl | (simp only [first_Bcomptype, Bool.or_eq_true, beq_iff_eq, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at *; omega)
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc1 := cons_Bcomptype h2
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc1
    simp (disch := first | rfl | omega) only [psubtype, c0, c1, c2, ↓reduceIte, Bool.false_eq_true, psubtype.bFBcomptype, hc1]

def first_Bsubtype (k : Nat) : Bool := k == 79 || k == 80 || k == 94 || k == 95 || k == 96

theorem Bsubtype_hd {b : List Nat} {v : (subtype)} (h : Bsubtype b v) : ∃ k t, b = k :: t ∧ first_Bsubtype k = true := by
  cases h with
  | prod0 h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
    subst_vars
    exact ⟨_, _, rfl, rfl⟩
  | prod1 h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
    subst_vars
    exact ⟨_, _, rfl, rfl⟩
  | prod2 h1 h2 =>
    subst_vars
    obtain ⟨k, t, rfl, hk⟩ := Bcomptype_hd h2
    exact ⟨k, _, rfl, by first | rfl | (simp only [first_Bcomptype, first_Bsubtype, Bool.or_eq_true, beq_iff_eq, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at *; omega)⟩

/-! ## Brectype -/

def prectype.bL78 (f : Nat) : P (rectype) := fun s =>
  match plist (fun f => psubtype f) f s with
  | some («st*», s) =>
    match (((okc_list___ok_ (subtype) («st*»))) >>= fun _ => some (@rectype.REC (@list.«%» (subtype) («st*»)))) with
    | some v => some (v, s)
    | none => none
  | _ => none

def prectype.bFBsubtype (f : Nat) : P (rectype) := fun s =>
  match psubtype f s with
  | some (st, s) =>
    match (((okc_list___ok_ (subtype) ([st]))) >>= fun _ => some (@rectype.REC (@list.«%» (subtype) ([st])))) with
    | some v => some (v, s)
    | none => none
  | _ => none

def prectype (f : Nat) : P (rectype) := fun s => match s with
  | k :: t => if k == 78 then prectype.bL78 f t else if first_Bsubtype k then prectype.bFBsubtype f (k :: t) else none
  | [] => none

theorem cons_Brectype {b : List Nat} {v : (rectype)} (h : Brectype b v) : ∀ r f, b.length < f → prectype f (b ++ r) = some (v, r) := by
  cases h with
  | prod0 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    destr
    have c0 : (78 == 78) = true := by first | rfl | (simp only [first_Bsubtype, Bool.or_eq_true, beq_iff_eq, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at *; omega)
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := (cons_Blist (fun h => cons_Bsubtype h)) h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_list___ok__eq] at *
    simp (disch := first | rfl | omega) only [prectype, c0, ↓reduceIte, Bool.false_eq_true, prectype.bL78, hc6, h1, okc_list___ok__eq]
  | prod1 h1 h2 h3  =>
    intro r f hf
    destr
    obtain ⟨k, t, rfl, hk⟩ := Bsubtype_hd h3
    have c0 : (k == 78) = false := by first | rfl | (simp only [first_Bsubtype, Bool.or_eq_true, beq_iff_eq, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at *; omega)
    have c1 : (first_Bsubtype k) = true := by first | rfl | (simp only [first_Bsubtype, Bool.or_eq_true, beq_iff_eq, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at *; omega)
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc2 := cons_Bsubtype h3
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc2
    try simp only [okc_list___ok__eq] at *
    simp (disch := first | rfl | omega) only [prectype, c0, c1, ↓reduceIte, Bool.false_eq_true, prectype.bFBsubtype, hc2, h1, okc_list___ok__eq]

def first_Brectype (k : Nat) : Bool := k == 78 || k == 79 || k == 80 || k == 94 || k == 95 || k == 96

theorem Brectype_hd {b : List Nat} {v : (rectype)} (h : Brectype b v) : ∃ k t, b = k :: t ∧ first_Brectype k = true := by
  cases h with
  | prod0 h1 h2 h3 h4 h5 h6 h7 =>
    subst_vars
    exact ⟨_, _, rfl, rfl⟩
  | prod1 h1 h2 h3 =>
    subst_vars
    obtain ⟨k, t, rfl, hk⟩ := Bsubtype_hd h3
    exact ⟨k, _, rfl, by first | rfl | (simp only [first_Bsubtype, first_Brectype, Bool.or_eq_true, beq_iff_eq, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at *; omega)⟩

/-! ## Btagtype -/

def ptagtype.b0 (f : Nat) : P (tagtype) := fun s =>
  match s with
  | 0 :: s =>
    match ptypeidx f s with
    | some (x, s) =>
      some ((@typeuse._IDX (x) : (tagtype)), s)
    | _ => none
  | _ => none

def ptagtype (f : Nat) : P (tagtype) := ptagtype.b0 f

theorem cons_Btagtype {b : List Nat} {v : (tagtype)} (h : Btagtype b v) : ∀ r f, b.length < f → ptagtype f (b ++ r) = some (v, r) := by
  cases h with
  | prod0 h1 h2 h3 h4 h5 h6  =>
    intro r f hf
    destr
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc5 := cons_Btypeidx h6
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc5
    simp (disch := first | rfl | omega) only [ptagtype, ptagtype.b0, hc5]

def first_Btagtype (k : Nat) : Bool := k == 0

theorem Btagtype_hd {b : List Nat} {v : (tagtype)} (h : Btagtype b v) : ∃ k t, b = k :: t ∧ first_Btagtype k = true := by
  cases h with
  | prod0 h1 h2 h3 h4 h5 h6 =>
    subst_vars
    exact ⟨_, _, rfl, rfl⟩

/-! ## Bglobaltype -/

def pglobaltype.b0 (f : Nat) : P (globaltype) := fun s =>
  match pvaltype f s with
  | some (t, s) =>
    match pmut f s with
    | some («mut?», s) =>
      some ((@globaltype.«%%» («mut?») (t) : (globaltype)), s)
    | _ => none
  | _ => none

def pglobaltype (f : Nat) : P (globaltype) := pglobaltype.b0 f

theorem cons_Bglobaltype {b : List Nat} {v : (globaltype)} (h : Bglobaltype b v) : ∀ r f, b.length < f → pglobaltype f (b ++ r) = some (v, r) := by
  cases h with
  | prod0 h1 h2 h3 h4 h5 h6  =>
    intro r f hf
    destr
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc3 := cons_Bvaltype h4
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc3
    have hc5 := cons_Bmut h6
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc5
    simp (disch := first | rfl | omega) only [pglobaltype, pglobaltype.b0, hc3, hc5]

def first_Bglobaltype (k : Nat) : Bool := k == 99 || k == 100 || k == 105 || k == 106 || k == 107 || k == 108 || k == 109 || k == 110 || k == 111 || k == 112 || k == 113 || k == 114 || k == 115 || k == 116 || k == 123 || k == 124 || k == 125 || k == 126 || k == 127

theorem Bglobaltype_hd {b : List Nat} {v : (globaltype)} (h : Bglobaltype b v) : ∃ k t, b = k :: t ∧ first_Bglobaltype k = true := by
  cases h with
  | prod0 h1 h2 h3 h4 h5 h6 =>
    subst_vars
    obtain ⟨k, t, rfl, hk⟩ := Bvaltype_hd h4
    exact ⟨k, _, rfl, by first | rfl | (simp only [first_Bvaltype, first_Bglobaltype, Bool.or_eq_true, beq_iff_eq, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at *; omega)⟩

/-! ## Bmemtype -/

def pmemtype.bFBlimits (f : Nat) : P (memtype) := fun s =>
  match plimits f s with
  | some ((«at», lim), s) =>
    some ((@memtype.«%%PAGE%» («at») (lim) (@share.UNSHARED) : (memtype)), s)
  | _ => none

def pmemtype.bL3 (f : Nat) : P (memtype) := fun s =>
  match pu64 f s with
  | some (@uN.«%» _ n', s) =>
    match pu64 f s with
    | some (@uN.«%» _ m', s) =>
      match ((((okc_uN___ok_ ((64 : Nat)) (n')) >>= fun _ => (okc_uN___ok_ ((64 : Nat)) (m')))) >>= fun _ => some (@memtype.«%%PAGE%» (@addrtype.I32) (@limits.«[%..%]» (@uN.«%» ((64 : Nat)) (n')) (some (@uN.«%» ((64 : Nat)) (m')))) (@share.SHARED))) with
      | some v => some (v, s)
      | none => none
    | _ => none
  | _ => none

def pmemtype.bL7 (f : Nat) : P (memtype) := fun s =>
  match pu64 f s with
  | some (@uN.«%» _ n', s) =>
    match pu64 f s with
    | some (@uN.«%» _ m', s) =>
      match ((((okc_uN___ok_ ((64 : Nat)) (n')) >>= fun _ => (okc_uN___ok_ ((64 : Nat)) (m')))) >>= fun _ => some (@memtype.«%%PAGE%» (@addrtype.I64) (@limits.«[%..%]» (@uN.«%» ((64 : Nat)) (n')) (some (@uN.«%» ((64 : Nat)) (m')))) (@share.SHARED))) with
      | some v => some (v, s)
      | none => none
    | _ => none
  | _ => none

def pmemtype (f : Nat) : P (memtype) := fun s => match s with
  | k :: t => if first_Blimits k then pmemtype.bFBlimits f (k :: t) else if k == 3 then pmemtype.bL3 f t else if k == 7 then pmemtype.bL7 f t else none
  | [] => none

theorem cons_Bmemtype {b : List Nat} {v : (memtype)} (h : Bmemtype b v) : ∀ r f, b.length < f → pmemtype f (b ++ r) = some (v, r) := by
  cases h with
  | prod0 h1 h2  =>
    intro r f hf
    destr
    obtain ⟨k, t, rfl, hk⟩ := Blimits_hd h2
    have c0 : (first_Blimits k) = true := by first | rfl | (simp only [first_Blimits, Bool.or_eq_true, beq_iff_eq, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at *; omega)
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc1 := cons_Blimits h2
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc1
    simp (disch := first | rfl | omega) only [pmemtype, c0, ↓reduceIte, Bool.false_eq_true, pmemtype.bFBlimits, hc1]
  | prod1 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10  =>
    intro r f hf
    simp only [bind_some_eq] at h6 h9
    destr
    have c0 : (first_Blimits 3) = false := by first | rfl | (simp only [first_Blimits, Bool.or_eq_true, beq_iff_eq, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at *; omega)
    have c1 : (3 == 3) = true := by first | rfl | (simp only [first_Blimits, Bool.or_eq_true, beq_iff_eq, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at *; omega)
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu64 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    have hc9 := cons_Bu64 h10
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc9
    try simp only [okc_uN___ok__eq] at *
    simp (disch := first | rfl | omega) only [pmemtype, c0, c1, ↓reduceIte, Bool.false_eq_true, pmemtype.bL3, hc6, hc9, h1, okc_uN___ok__eq]
  | prod2 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10  =>
    intro r f hf
    simp only [bind_some_eq] at h6 h9
    destr
    have c0 : (first_Blimits 7) = false := by first | rfl | (simp only [first_Blimits, Bool.or_eq_true, beq_iff_eq, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at *; omega)
    have c1 : (7 == 3) = false := by first | rfl | (simp only [first_Blimits, Bool.or_eq_true, beq_iff_eq, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at *; omega)
    have c2 : (7 == 7) = true := by first | rfl | (simp only [first_Blimits, Bool.or_eq_true, beq_iff_eq, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at *; omega)
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu64 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    have hc9 := cons_Bu64 h10
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc9
    try simp only [okc_uN___ok__eq] at *
    simp (disch := first | rfl | omega) only [pmemtype, c0, c1, c2, ↓reduceIte, Bool.false_eq_true, pmemtype.bL7, hc6, hc9, h1, okc_uN___ok__eq]

def first_Bmemtype (k : Nat) : Bool := k == 0 || k == 1 || k == 3 || k == 4 || k == 5 || k == 7

theorem Bmemtype_hd {b : List Nat} {v : (memtype)} (h : Bmemtype b v) : ∃ k t, b = k :: t ∧ first_Bmemtype k = true := by
  cases h with
  | prod0 h1 h2 =>
    subst_vars
    obtain ⟨k, t, rfl, hk⟩ := Blimits_hd h2
    exact ⟨k, _, rfl, by first | rfl | (simp only [first_Blimits, first_Bmemtype, Bool.or_eq_true, beq_iff_eq, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at *; omega)⟩
  | prod1 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
    subst_vars
    exact ⟨_, _, rfl, rfl⟩
  | prod2 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
    subst_vars
    exact ⟨_, _, rfl, rfl⟩

/-! ## Btabletype -/

def ptabletype.b0 (f : Nat) : P (tabletype) := fun s =>
  match preftype f s with
  | some (rt, s) =>
    match plimits f s with
    | some ((«at», lim), s) =>
      some ((@tabletype.«%%%» («at») (lim) (rt) : (tabletype)), s)
    | _ => none
  | _ => none

def ptabletype (f : Nat) : P (tabletype) := ptabletype.b0 f

theorem cons_Btabletype {b : List Nat} {v : (tabletype)} (h : Btabletype b v) : ∀ r f, b.length < f → ptabletype f (b ++ r) = some (v, r) := by
  cases h with
  | prod0 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    destr
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc4 := cons_Breftype h5
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc4
    have hc6 := cons_Blimits h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    simp (disch := first | rfl | omega) only [ptabletype, ptabletype.b0, hc4, hc6]

def first_Btabletype (k : Nat) : Bool := k == 99 || k == 100 || k == 105 || k == 106 || k == 107 || k == 108 || k == 109 || k == 110 || k == 111 || k == 112 || k == 113 || k == 114 || k == 115 || k == 116

theorem Btabletype_hd {b : List Nat} {v : (tabletype)} (h : Btabletype b v) : ∃ k t, b = k :: t ∧ first_Btabletype k = true := by
  cases h with
  | prod0 h1 h2 h3 h4 h5 h6 h7 =>
    subst_vars
    obtain ⟨k, t, rfl, hk⟩ := Breftype_hd h5
    exact ⟨k, _, rfl, by first | rfl | (simp only [first_Breftype, first_Btabletype, Bool.or_eq_true, beq_iff_eq, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at *; omega)⟩

/-! ## Bexterntype -/

def pexterntype.b0 (f : Nat) : P (externtype) := fun s =>
  match ptypeidx f s with
  | some (x, s) =>
    some ((@externtype.FUNC (@typeuse._IDX (x)) : (externtype)), s)
  | _ => none

def pexterntype.b1 (f : Nat) : P (externtype) := fun s =>
  match ptabletype f s with
  | some (tt, s) =>
    some ((@externtype.TABLE (tt) : (externtype)), s)
  | _ => none

def pexterntype.b2 (f : Nat) : P (externtype) := fun s =>
  match pmemtype f s with
  | some (mt, s) =>
    some ((@externtype.MEM (mt) : (externtype)), s)
  | _ => none

def pexterntype.b3 (f : Nat) : P (externtype) := fun s =>
  match pglobaltype f s with
  | some (gt, s) =>
    some ((@externtype.GLOBAL (gt) : (externtype)), s)
  | _ => none

def pexterntype.b4 (f : Nat) : P (externtype) := fun s =>
  match ptagtype f s with
  | some (jt, s) =>
    some ((@externtype.TAG (jt) : (externtype)), s)
  | _ => none

def pexterntype (f : Nat) : P (externtype) := fun s => match s with
    | b :: s =>
      bif Nat.ble 2 b then
        bif Nat.ble 3 b then
          bif Nat.ble 4 b then
            bif Nat.beq b 4 then
              pexterntype.b4 f s
            else none
          else
            bif Nat.beq b 3 then
              pexterntype.b3 f s
            else none
        else
          bif Nat.beq b 2 then
            pexterntype.b2 f s
          else none
      else
        bif Nat.ble 1 b then
          bif Nat.beq b 1 then
            pexterntype.b1 f s
          else none
        else
          bif Nat.beq b 0 then
            pexterntype.b0 f s
          else none
    | [] => none

theorem pexterntype_0 (f : Nat) (s : List Nat) : pexterntype f (0 :: s) = pexterntype.b0 f s := rfl

theorem pexterntype_1 (f : Nat) (s : List Nat) : pexterntype f (1 :: s) = pexterntype.b1 f s := rfl

theorem pexterntype_2 (f : Nat) (s : List Nat) : pexterntype f (2 :: s) = pexterntype.b2 f s := rfl

theorem pexterntype_3 (f : Nat) (s : List Nat) : pexterntype f (3 :: s) = pexterntype.b3 f s := rfl

theorem pexterntype_4 (f : Nat) (s : List Nat) : pexterntype f (4 :: s) = pexterntype.b4 f s := rfl

theorem cons_Bexterntype {b : List Nat} {v : (externtype)} (h : Bexterntype b v) : ∀ r f, b.length < f → pexterntype f (b ++ r) = some (v, r) := by
  cases h with
  | prod0 h1 h2 h3 h4 h5 h6  =>
    intro r f hf
    destr
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc5 := cons_Btypeidx h6
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc5
    simp (disch := first | rfl | omega) only [pexterntype_0, pexterntype.b0, hc5]
  | prod1 h1 h2 h3 h4 h5 h6  =>
    intro r f hf
    destr
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc5 := cons_Btabletype h6
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc5
    simp (disch := first | rfl | omega) only [pexterntype_1, pexterntype.b1, hc5]
  | prod2 h1 h2 h3 h4 h5 h6  =>
    intro r f hf
    destr
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc5 := cons_Bmemtype h6
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc5
    simp (disch := first | rfl | omega) only [pexterntype_2, pexterntype.b2, hc5]
  | prod3 h1 h2 h3 h4 h5 h6  =>
    intro r f hf
    destr
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc5 := cons_Bglobaltype h6
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc5
    simp (disch := first | rfl | omega) only [pexterntype_3, pexterntype.b3, hc5]
  | prod4 h1 h2 h3 h4 h5 h6  =>
    intro r f hf
    destr
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc5 := cons_Btagtype h6
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc5
    simp (disch := first | rfl | omega) only [pexterntype_4, pexterntype.b4, hc5]

def first_Bexterntype (k : Nat) : Bool := k == 0 || k == 1 || k == 2 || k == 3 || k == 4

theorem Bexterntype_hd {b : List Nat} {v : (externtype)} (h : Bexterntype b v) : ∃ k t, b = k :: t ∧ first_Bexterntype k = true := by
  cases h with
  | prod0 h1 h2 h3 h4 h5 h6 =>
    subst_vars
    exact ⟨_, _, rfl, rfl⟩
  | prod1 h1 h2 h3 h4 h5 h6 =>
    subst_vars
    exact ⟨_, _, rfl, rfl⟩
  | prod2 h1 h2 h3 h4 h5 h6 =>
    subst_vars
    exact ⟨_, _, rfl, rfl⟩
  | prod3 h1 h2 h3 h4 h5 h6 =>
    subst_vars
    exact ⟨_, _, rfl, rfl⟩
  | prod4 h1 h2 h3 h4 h5 h6 =>
    subst_vars
    exact ⟨_, _, rfl, rfl⟩

/-! ## Bexpr -/

def pexpr.b0 (f : Nat) : P (expr) := fun s =>
  match pstar (pinstr f) stopI f s with
  | some («in*», s) =>
    match s with
    | 11 :: s =>
      some ((«in*» : (expr)), s)
    | _ => none
  | _ => none

def pexpr (f : Nat) : P (expr) := pexpr.b0 f

theorem cons_Bexpr {b : List Nat} {v : (expr)} (h : Bexpr b v) : ∀ r f, b.length < f → pexpr f (b ++ r) = some (v, r) := by
  cases h with
  | prod0 h1 h2 h3 h4 h5 h6 h7 h8  =>
    intro r f hf
    destr
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hS0 := fun r => cons_star Binstr_head h5 h6 (fun i hi w v hw hv => cons_Binstr (h6 i hi w v hw hv)) 11 r f f rfl (by omega) (by omega)
    simp (disch := first | rfl | omega) only [pexpr, pexpr.b0, hS0]


/-! ## Belemkind -/

def pelemkind.b0 (f : Nat) : P (reftype) := fun s =>
  match s with
  | 0 :: s =>
    some ((@reftype.REF (none) (@heaptype.FUNC) : (reftype)), s)
  | _ => none

def pelemkind (f : Nat) : P (reftype) := pelemkind.b0 f

theorem cons_Belemkind {b : List Nat} {v : (reftype)} (h : Belemkind b v) : ∀ r f, b.length < f → pelemkind f (b ++ r) = some (v, r) := by
  cases h with
  | prod0 h1  =>
    intro r f hf
    destr
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pelemkind, pelemkind.b0]

def first_Belemkind (k : Nat) : Bool := k == 0

theorem Belemkind_hd {b : List Nat} {v : (reftype)} (h : Belemkind b v) : ∃ k t, b = k :: t ∧ first_Belemkind k = true := by
  cases h with
  | prod0 h1 =>
    subst_vars
    exact ⟨_, _, rfl, rfl⟩

/-! ## Belem -/

def pelem.bU0 (f : Nat) : P (elem) := fun s =>
  match pexpr f s with
  | some (e_o, s) =>
    match plist (fun f => pfuncidx f) f s with
    | some («y*», s) =>
      match ((((okc_uN___ok_ ((32 : Nat)) ((0 : Nat))))) >>= fun _ => some (@elem.ELEM (@reftype.REF (none) (@heaptype.FUNC)) (List.map (fun y => «$reffunc» (y)) («y*»)) (@elemmode.ACTIVE (@uN.«%» ((32 : Nat)) ((0 : Nat))) (e_o)))) with
      | some v => some (v, s)
      | none => none
    | _ => none
  | _ => none

def pelem.bU1 (f : Nat) : P (elem) := fun s =>
  match pelemkind f s with
  | some (rt, s) =>
    match plist (fun f => pfuncidx f) f s with
    | some («y*», s) =>
      some ((@elem.ELEM (rt) (List.map (fun y => «$reffunc» (y)) («y*»)) (@elemmode.PASSIVE) : (elem)), s)
    | _ => none
  | _ => none

def pelem.bU2 (f : Nat) : P (elem) := fun s =>
  match ptableidx f s with
  | some (x, s) =>
    match pexpr f s with
    | some (e, s) =>
      match pelemkind f s with
      | some (rt, s) =>
        match plist (fun f => pfuncidx f) f s with
        | some («y*», s) =>
          some ((@elem.ELEM (rt) (List.map (fun y => «$reffunc» (y)) («y*»)) (@elemmode.ACTIVE (x) (e)) : (elem)), s)
        | _ => none
      | _ => none
    | _ => none
  | _ => none

def pelem.bU3 (f : Nat) : P (elem) := fun s =>
  match pelemkind f s with
  | some (rt, s) =>
    match plist (fun f => pfuncidx f) f s with
    | some («y*», s) =>
      some ((@elem.ELEM (rt) (List.map (fun y => «$reffunc» (y)) («y*»)) (@elemmode.DECLARE) : (elem)), s)
    | _ => none
  | _ => none

def pelem.bU4 (f : Nat) : P (elem) := fun s =>
  match pexpr f s with
  | some (e_O, s) =>
    match plist (fun f => pexpr f) f s with
    | some («e*», s) =>
      match ((((okc_uN___ok_ ((32 : Nat)) ((0 : Nat))))) >>= fun _ => some (@elem.ELEM (@reftype.REF (some (@null.NULL)) (@heaptype.FUNC)) («e*») (@elemmode.ACTIVE (@uN.«%» ((32 : Nat)) ((0 : Nat))) (e_O)))) with
      | some v => some (v, s)
      | none => none
    | _ => none
  | _ => none

def pelem.bU5 (f : Nat) : P (elem) := fun s =>
  match preftype f s with
  | some (rt, s) =>
    match plist (fun f => pexpr f) f s with
    | some («e*», s) =>
      some ((@elem.ELEM (rt) («e*») (@elemmode.PASSIVE) : (elem)), s)
    | _ => none
  | _ => none

def pelem.bU6 (f : Nat) : P (elem) := fun s =>
  match ptableidx f s with
  | some (x, s) =>
    match pexpr f s with
    | some (e_O, s) =>
      match preftype f s with
      | some (rt, s) =>
        match plist (fun f => pexpr f) f s with
        | some («e*», s) =>
          some ((@elem.ELEM (rt) («e*») (@elemmode.ACTIVE (x) (e_O)) : (elem)), s)
        | _ => none
      | _ => none
    | _ => none
  | _ => none

def pelem.bU7 (f : Nat) : P (elem) := fun s =>
  match preftype f s with
  | some (rt, s) =>
    match plist (fun f => pexpr f) f s with
    | some («e*», s) =>
      some ((@elem.ELEM (rt) («e*») (@elemmode.DECLARE) : (elem)), s)
    | _ => none
  | _ => none

def pelem.d (f : Nat) : Nat → P (elem) := fun c s =>
  bif Nat.ble 4 c then
    bif Nat.ble 6 c then
      bif Nat.ble 7 c then
        bif Nat.beq c 7 then
          pelem.bU7 f s
        else none
      else
        bif Nat.beq c 6 then
          pelem.bU6 f s
        else none
    else
      bif Nat.ble 5 c then
        bif Nat.beq c 5 then
          pelem.bU5 f s
        else none
      else
        bif Nat.beq c 4 then
          pelem.bU4 f s
        else none
  else
    bif Nat.ble 2 c then
      bif Nat.ble 3 c then
        bif Nat.beq c 3 then
          pelem.bU3 f s
        else none
      else
        bif Nat.beq c 2 then
          pelem.bU2 f s
        else none
    else
      bif Nat.ble 1 c then
        bif Nat.beq c 1 then
          pelem.bU1 f s
        else none
      else
        bif Nat.beq c 0 then
          pelem.bU0 f s
        else none

def pelem (f : Nat) : P (elem) := fun s => match pu32 f s with
  | some (.«%» c, s) => pelem.d f c s
  | none => none

theorem pelem.d_0 (f : Nat) (s : List Nat) : pelem.d f 0 s = pelem.bU0 f s := rfl

theorem pelem.d_1 (f : Nat) (s : List Nat) : pelem.d f 1 s = pelem.bU1 f s := rfl

theorem pelem.d_2 (f : Nat) (s : List Nat) : pelem.d f 2 s = pelem.bU2 f s := rfl

theorem pelem.d_3 (f : Nat) (s : List Nat) : pelem.d f 3 s = pelem.bU3 f s := rfl

theorem pelem.d_4 (f : Nat) (s : List Nat) : pelem.d f 4 s = pelem.bU4 f s := rfl

theorem pelem.d_5 (f : Nat) (s : List Nat) : pelem.d f 5 s = pelem.bU5 f s := rfl

theorem pelem.d_6 (f : Nat) (s : List Nat) : pelem.d f 6 s = pelem.bU6 f s := rfl

theorem pelem.d_7 (f : Nat) (s : List Nat) : pelem.d f 7 s = pelem.bU7 f s := rfl

theorem cons_Belem {b : List Nat} {v : (elem)} (h : Belem b v) : ∀ r f, b.length < f → pelem f (b ++ r) = some (v, r) := by
  cases h with
  | prod0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    have hc8 := cons_Bexpr h9
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc8
    have hc10 := (cons_Blist (fun h => cons_Bfuncidx h)) h11
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc10
    try simp only [okc_uN___ok__eq] at *
    simp (disch := first | rfl | omega) only [pelem, pelem.d_0, pelem.bU0, hc6, hc8, hc10, h1, okc_uN___ok__eq]
  | prod1 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10  =>
    intro r f hf
    simp only [bind_some_eq] at h5
    destr
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc5 := cons_Bu32 h6
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc5
    have hc7 := cons_Belemkind h8
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc7
    have hc9 := (cons_Blist (fun h => cons_Bfuncidx h)) h10
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc9
    simp (disch := first | rfl | omega) only [pelem, pelem.d_1, pelem.bU1, hc5, hc7, hc9]
  | prod2 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16  =>
    intro r f hf
    simp only [bind_some_eq] at h7
    destr
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc7 := cons_Bu32 h8
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc7
    have hc9 := cons_Btableidx h10
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc9
    have hc11 := cons_Bexpr h12
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc11
    have hc13 := cons_Belemkind h14
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc13
    have hc15 := (cons_Blist (fun h => cons_Bfuncidx h)) h16
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc15
    simp (disch := first | rfl | omega) only [pelem, pelem.d_2, pelem.bU2, hc7, hc9, hc11, hc13, hc15]
  | prod3 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10  =>
    intro r f hf
    simp only [bind_some_eq] at h5
    destr
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc5 := cons_Bu32 h6
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc5
    have hc7 := cons_Belemkind h8
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc7
    have hc9 := (cons_Blist (fun h => cons_Bfuncidx h)) h10
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc9
    simp (disch := first | rfl | omega) only [pelem, pelem.d_3, pelem.bU3, hc5, hc7, hc9]
  | prod4 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    have hc8 := cons_Bexpr h9
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc8
    have hc10 := (cons_Blist (fun h => cons_Bexpr h)) h11
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc10
    try simp only [okc_uN___ok__eq] at *
    simp (disch := first | rfl | omega) only [pelem, pelem.d_4, pelem.bU4, hc6, hc8, hc10, h1, okc_uN___ok__eq]
  | prod5 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10  =>
    intro r f hf
    simp only [bind_some_eq] at h5
    destr
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc5 := cons_Bu32 h6
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc5
    have hc7 := cons_Breftype h8
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc7
    have hc9 := (cons_Blist (fun h => cons_Bexpr h)) h10
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc9
    simp (disch := first | rfl | omega) only [pelem, pelem.d_5, pelem.bU5, hc5, hc7, hc9]
  | prod6 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16  =>
    intro r f hf
    simp only [bind_some_eq] at h7
    destr
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc7 := cons_Bu32 h8
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc7
    have hc9 := cons_Btableidx h10
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc9
    have hc11 := cons_Bexpr h12
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc11
    have hc13 := cons_Breftype h14
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc13
    have hc15 := (cons_Blist (fun h => cons_Bexpr h)) h16
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc15
    simp (disch := first | rfl | omega) only [pelem, pelem.d_6, pelem.bU6, hc7, hc9, hc11, hc13, hc15]
  | prod7 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10  =>
    intro r f hf
    simp only [bind_some_eq] at h5
    destr
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc5 := cons_Bu32 h6
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc5
    have hc7 := cons_Breftype h8
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc7
    have hc9 := (cons_Blist (fun h => cons_Bexpr h)) h10
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc9
    simp (disch := first | rfl | omega) only [pelem, pelem.d_7, pelem.bU7, hc5, hc7, hc9]


/-! ## Blocals -/

def plocals.b0 (f : Nat) : P (List («local»)) := fun s =>
  match pu32 f s with
  | some (@uN.«%» _ n', s) =>
    match pvaltype f s with
    | some (t, s) =>
      some ((List.replicate (n') (@«local».LOCAL (t)) : (List («local»))), s)
    | _ => none
  | _ => none

def plocals (f : Nat) : P (List («local»)) := plocals.b0 f

theorem cons_Blocals {b : List Nat} {v : (List («local»))} (h : Blocals b v) : ∀ r f, b.length < f → plocals f (b ++ r) = some (v, r) := by
  cases h with
  | prod0 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h4
    destr
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc4 := cons_Bu32 h5
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc4
    have hc6 := cons_Bvaltype h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    simp (disch := first | rfl | omega) only [plocals, plocals.b0, hc4, hc6]


/-! ## Bdata -/

def pdata.bU0 (f : Nat) : P (data) := fun s =>
  match pexpr f s with
  | some (e, s) =>
    match plist (fun f => pbyteF f) f s with
    | some («b*», s) =>
      match ((((okc_uN___ok_ ((32 : Nat)) ((0 : Nat))))) >>= fun _ => some (@data.DATA («b*») (@datamode.ACTIVE (@uN.«%» ((32 : Nat)) ((0 : Nat))) (e)))) with
      | some v => some (v, s)
      | none => none
    | _ => none
  | _ => none

def pdata.bU1 (f : Nat) : P (data) := fun s =>
  match plist (fun f => pbyteF f) f s with
  | some («b*», s) =>
    some ((@data.DATA («b*») (@datamode.PASSIVE) : (data)), s)
  | _ => none

def pdata.bU2 (f : Nat) : P (data) := fun s =>
  match pmemidx f s with
  | some (x, s) =>
    match pexpr f s with
    | some (e, s) =>
      match plist (fun f => pbyteF f) f s with
      | some («b*», s) =>
        some ((@data.DATA («b*») (@datamode.ACTIVE (x) (e)) : (data)), s)
      | _ => none
    | _ => none
  | _ => none

def pdata.d (f : Nat) : Nat → P (data) := fun c s =>
  bif Nat.ble 1 c then
    bif Nat.ble 2 c then
      bif Nat.beq c 2 then
        pdata.bU2 f s
      else none
    else
      bif Nat.beq c 1 then
        pdata.bU1 f s
      else none
  else
    bif Nat.beq c 0 then
      pdata.bU0 f s
    else none

def pdata (f : Nat) : P (data) := fun s => match pu32 f s with
  | some (.«%» c, s) => pdata.d f c s
  | none => none

theorem pdata.d_0 (f : Nat) (s : List Nat) : pdata.d f 0 s = pdata.bU0 f s := rfl

theorem pdata.d_1 (f : Nat) (s : List Nat) : pdata.d f 1 s = pdata.bU1 f s := rfl

theorem pdata.d_2 (f : Nat) (s : List Nat) : pdata.d f 2 s = pdata.bU2 f s := rfl

theorem cons_Bdata {b : List Nat} {v : (data)} (h : Bdata b v) : ∀ r f, b.length < f → pdata f (b ++ r) = some (v, r) := by
  cases h with
  | prod0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    have hc8 := cons_Bexpr h9
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc8
    have hc10 := (cons_Blist (fun h => cons_BbyteF h)) h11
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc10
    try simp only [okc_uN___ok__eq] at *
    simp (disch := first | rfl | omega) only [pdata, pdata.d_0, pdata.bU0, hc6, hc8, hc10, h1, okc_uN___ok__eq]
  | prod1 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h4
    destr
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc4 := cons_Bu32 h5
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc4
    have hc6 := (cons_Blist (fun h => cons_BbyteF h)) h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    simp (disch := first | rfl | omega) only [pdata, pdata.d_1, pdata.bU1, hc4, hc6]
  | prod2 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    have hc8 := cons_Bmemidx h9
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc8
    have hc10 := cons_Bexpr h11
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc10
    have hc12 := (cons_Blist (fun h => cons_BbyteF h)) h13
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc12
    simp (disch := first | rfl | omega) only [pdata, pdata.d_2, pdata.bU2, hc6, hc8, hc10, hc12]


/-! ## Btype -/

def ptype.b0 (f : Nat) : P (type) := fun s =>
  match prectype f s with
  | some (qt, s) =>
    some ((@type.TYPE (qt) : (type)), s)
  | _ => none

def ptype (f : Nat) : P (type) := ptype.b0 f

theorem cons_Btype {b : List Nat} {v : (type)} (h : Btype b v) : ∀ r f, b.length < f → ptype f (b ++ r) = some (v, r) := by
  cases h with
  | prod0 h1 h2  =>
    intro r f hf
    destr
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc1 := cons_Brectype h2
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc1
    simp (disch := first | rfl | omega) only [ptype, ptype.b0, hc1]

def first_Btype (k : Nat) : Bool := k == 78 || k == 79 || k == 80 || k == 94 || k == 95 || k == 96

theorem Btype_hd {b : List Nat} {v : (type)} (h : Btype b v) : ∃ k t, b = k :: t ∧ first_Btype k = true := by
  cases h with
  | prod0 h1 h2 =>
    subst_vars
    obtain ⟨k, t, rfl, hk⟩ := Brectype_hd h2
    exact ⟨k, _, rfl, by first | rfl | (simp only [first_Brectype, first_Btype, Bool.or_eq_true, beq_iff_eq, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at *; omega)⟩

/-! ## Bmem -/

def pmem.b0 (f : Nat) : P (mem) := fun s =>
  match pmemtype f s with
  | some (mt, s) =>
    some ((@mem.MEMORY (mt) : (mem)), s)
  | _ => none

def pmem (f : Nat) : P (mem) := pmem.b0 f

theorem cons_Bmem {b : List Nat} {v : (mem)} (h : Bmem b v) : ∀ r f, b.length < f → pmem f (b ++ r) = some (v, r) := by
  cases h with
  | prod0 h1 h2  =>
    intro r f hf
    destr
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc1 := cons_Bmemtype h2
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc1
    simp (disch := first | rfl | omega) only [pmem, pmem.b0, hc1]

def first_Bmem (k : Nat) : Bool := k == 0 || k == 1 || k == 3 || k == 4 || k == 5 || k == 7

theorem Bmem_hd {b : List Nat} {v : (mem)} (h : Bmem b v) : ∃ k t, b = k :: t ∧ first_Bmem k = true := by
  cases h with
  | prod0 h1 h2 =>
    subst_vars
    obtain ⟨k, t, rfl, hk⟩ := Bmemtype_hd h2
    exact ⟨k, _, rfl, by first | rfl | (simp only [first_Bmemtype, first_Bmem, Bool.or_eq_true, beq_iff_eq, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at *; omega)⟩

/-! ## Btag -/

def ptag.b0 (f : Nat) : P (tag) := fun s =>
  match ptagtype f s with
  | some (jt, s) =>
    some ((@tag.TAG (jt) : (tag)), s)
  | _ => none

def ptag (f : Nat) : P (tag) := ptag.b0 f

theorem cons_Btag {b : List Nat} {v : (tag)} (h : Btag b v) : ∀ r f, b.length < f → ptag f (b ++ r) = some (v, r) := by
  cases h with
  | prod0 h1 h2  =>
    intro r f hf
    destr
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc1 := cons_Btagtype h2
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc1
    simp (disch := first | rfl | omega) only [ptag, ptag.b0, hc1]

def first_Btag (k : Nat) : Bool := k == 0

theorem Btag_hd {b : List Nat} {v : (tag)} (h : Btag b v) : ∃ k t, b = k :: t ∧ first_Btag k = true := by
  cases h with
  | prod0 h1 h2 =>
    subst_vars
    obtain ⟨k, t, rfl, hk⟩ := Btagtype_hd h2
    exact ⟨k, _, rfl, by first | rfl | (simp only [first_Btagtype, first_Btag, Bool.or_eq_true, beq_iff_eq, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at *; omega)⟩

/-! ## Bglobal -/

def pglobal.b0 (f : Nat) : P (global) := fun s =>
  match pglobaltype f s with
  | some (gt, s) =>
    match pexpr f s with
    | some (e, s) =>
      some ((@global.GLOBAL (gt) (e) : (global)), s)
    | _ => none
  | _ => none

def pglobal (f : Nat) : P (global) := pglobal.b0 f

theorem cons_Bglobal {b : List Nat} {v : (global)} (h : Bglobal b v) : ∀ r f, b.length < f → pglobal f (b ++ r) = some (v, r) := by
  cases h with
  | prod0 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    destr
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc4 := cons_Bglobaltype h5
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc4
    have hc6 := cons_Bexpr h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    simp (disch := first | rfl | omega) only [pglobal, pglobal.b0, hc4, hc6]

def first_Bglobal (k : Nat) : Bool := k == 99 || k == 100 || k == 105 || k == 106 || k == 107 || k == 108 || k == 109 || k == 110 || k == 111 || k == 112 || k == 113 || k == 114 || k == 115 || k == 116 || k == 123 || k == 124 || k == 125 || k == 126 || k == 127

theorem Bglobal_hd {b : List Nat} {v : (global)} (h : Bglobal b v) : ∃ k t, b = k :: t ∧ first_Bglobal k = true := by
  cases h with
  | prod0 h1 h2 h3 h4 h5 h6 h7 =>
    subst_vars
    obtain ⟨k, t, rfl, hk⟩ := Bglobaltype_hd h5
    exact ⟨k, _, rfl, by first | rfl | (simp only [first_Bglobaltype, first_Bglobal, Bool.or_eq_true, beq_iff_eq, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at *; omega)⟩

end

end Jeongbon.Decode
