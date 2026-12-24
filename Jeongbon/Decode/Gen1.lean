import Jeongbon.Decode.Det

/-! # 생성된 파서와 소비 정리 (gen/decgen.py, 무신뢰) -/

namespace Jeongbon.Decode
open Jeongbon.Wasm

set_option maxHeartbeats 1000000

noncomputable section

/-! ## Btypeidx -/

def ptypeidx.b0 (f : Nat) : P typeidx := fun s =>
  match pu32 f s with
  | some (x, s) =>
    some ((x : typeidx), s)
  | _ => none

def ptypeidx (f : Nat) : P typeidx := ptypeidx.b0 f

theorem cons_Btypeidx {b : List Nat} {v : typeidx} (h : Btypeidx b v) : ∀ r f, b.length < f → ptypeidx f (b ++ r) = some (v, r) := by
  cases h with
  | prod0 h1 h2  =>
    intro r f hf
    destr
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc1 := cons_Bu32 h2
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc1
    simp (disch := first | rfl | omega) only [ptypeidx, ptypeidx.b0, hc1]


/-! ## Btagidx -/

def ptagidx.b0 (f : Nat) : P tagidx := fun s =>
  match pu32 f s with
  | some (x, s) =>
    some ((x : tagidx), s)
  | _ => none

def ptagidx (f : Nat) : P tagidx := ptagidx.b0 f

theorem cons_Btagidx {b : List Nat} {v : tagidx} (h : Btagidx b v) : ∀ r f, b.length < f → ptagidx f (b ++ r) = some (v, r) := by
  cases h with
  | prod0 h1 h2  =>
    intro r f hf
    destr
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc1 := cons_Bu32 h2
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc1
    simp (disch := first | rfl | omega) only [ptagidx, ptagidx.b0, hc1]


/-! ## Bglobalidx -/

def pglobalidx.b0 (f : Nat) : P globalidx := fun s =>
  match pu32 f s with
  | some (x, s) =>
    some ((x : globalidx), s)
  | _ => none

def pglobalidx (f : Nat) : P globalidx := pglobalidx.b0 f

theorem cons_Bglobalidx {b : List Nat} {v : globalidx} (h : Bglobalidx b v) : ∀ r f, b.length < f → pglobalidx f (b ++ r) = some (v, r) := by
  cases h with
  | prod0 h1 h2  =>
    intro r f hf
    destr
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc1 := cons_Bu32 h2
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc1
    simp (disch := first | rfl | omega) only [pglobalidx, pglobalidx.b0, hc1]


/-! ## Bmemidx -/

def pmemidx.b0 (f : Nat) : P memidx := fun s =>
  match pu32 f s with
  | some (x, s) =>
    some ((x : memidx), s)
  | _ => none

def pmemidx (f : Nat) : P memidx := pmemidx.b0 f

theorem cons_Bmemidx {b : List Nat} {v : memidx} (h : Bmemidx b v) : ∀ r f, b.length < f → pmemidx f (b ++ r) = some (v, r) := by
  cases h with
  | prod0 h1 h2  =>
    intro r f hf
    destr
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc1 := cons_Bu32 h2
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc1
    simp (disch := first | rfl | omega) only [pmemidx, pmemidx.b0, hc1]


/-! ## Btableidx -/

def ptableidx.b0 (f : Nat) : P tableidx := fun s =>
  match pu32 f s with
  | some (x, s) =>
    some ((x : tableidx), s)
  | _ => none

def ptableidx (f : Nat) : P tableidx := ptableidx.b0 f

theorem cons_Btableidx {b : List Nat} {v : tableidx} (h : Btableidx b v) : ∀ r f, b.length < f → ptableidx f (b ++ r) = some (v, r) := by
  cases h with
  | prod0 h1 h2  =>
    intro r f hf
    destr
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc1 := cons_Bu32 h2
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc1
    simp (disch := first | rfl | omega) only [ptableidx, ptableidx.b0, hc1]


/-! ## Bfuncidx -/

def pfuncidx.b0 (f : Nat) : P funcidx := fun s =>
  match pu32 f s with
  | some (x, s) =>
    some ((x : funcidx), s)
  | _ => none

def pfuncidx (f : Nat) : P funcidx := pfuncidx.b0 f

theorem cons_Bfuncidx {b : List Nat} {v : funcidx} (h : Bfuncidx b v) : ∀ r f, b.length < f → pfuncidx f (b ++ r) = some (v, r) := by
  cases h with
  | prod0 h1 h2  =>
    intro r f hf
    destr
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc1 := cons_Bu32 h2
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc1
    simp (disch := first | rfl | omega) only [pfuncidx, pfuncidx.b0, hc1]


/-! ## Bdataidx -/

def pdataidx.b0 (f : Nat) : P dataidx := fun s =>
  match pu32 f s with
  | some (x, s) =>
    some ((x : dataidx), s)
  | _ => none

def pdataidx (f : Nat) : P dataidx := pdataidx.b0 f

theorem cons_Bdataidx {b : List Nat} {v : dataidx} (h : Bdataidx b v) : ∀ r f, b.length < f → pdataidx f (b ++ r) = some (v, r) := by
  cases h with
  | prod0 h1 h2  =>
    intro r f hf
    destr
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc1 := cons_Bu32 h2
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc1
    simp (disch := first | rfl | omega) only [pdataidx, pdataidx.b0, hc1]


/-! ## Belemidx -/

def pelemidx.b0 (f : Nat) : P elemidx := fun s =>
  match pu32 f s with
  | some (x, s) =>
    some ((x : elemidx), s)
  | _ => none

def pelemidx (f : Nat) : P elemidx := pelemidx.b0 f

theorem cons_Belemidx {b : List Nat} {v : elemidx} (h : Belemidx b v) : ∀ r f, b.length < f → pelemidx f (b ++ r) = some (v, r) := by
  cases h with
  | prod0 h1 h2  =>
    intro r f hf
    destr
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc1 := cons_Bu32 h2
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc1
    simp (disch := first | rfl | omega) only [pelemidx, pelemidx.b0, hc1]


/-! ## Blocalidx -/

def plocalidx.b0 (f : Nat) : P localidx := fun s =>
  match pu32 f s with
  | some (x, s) =>
    some ((x : localidx), s)
  | _ => none

def plocalidx (f : Nat) : P localidx := plocalidx.b0 f

theorem cons_Blocalidx {b : List Nat} {v : localidx} (h : Blocalidx b v) : ∀ r f, b.length < f → plocalidx f (b ++ r) = some (v, r) := by
  cases h with
  | prod0 h1 h2  =>
    intro r f hf
    destr
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc1 := cons_Bu32 h2
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc1
    simp (disch := first | rfl | omega) only [plocalidx, plocalidx.b0, hc1]


/-! ## Bfieldidx -/

def pfieldidx.b0 (f : Nat) : P fieldidx := fun s =>
  match pu32 f s with
  | some (x, s) =>
    some ((x : fieldidx), s)
  | _ => none

def pfieldidx (f : Nat) : P fieldidx := pfieldidx.b0 f

theorem cons_Bfieldidx {b : List Nat} {v : fieldidx} (h : Bfieldidx b v) : ∀ r f, b.length < f → pfieldidx f (b ++ r) = some (v, r) := by
  cases h with
  | prod0 h1 h2  =>
    intro r f hf
    destr
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc1 := cons_Bu32 h2
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc1
    simp (disch := first | rfl | omega) only [pfieldidx, pfieldidx.b0, hc1]


/-! ## Blabelidx -/

def plabelidx.b0 (f : Nat) : P labelidx := fun s =>
  match pu32 f s with
  | some (l, s) =>
    some ((l : labelidx), s)
  | _ => none

def plabelidx (f : Nat) : P labelidx := plabelidx.b0 f

theorem cons_Blabelidx {b : List Nat} {v : labelidx} (h : Blabelidx b v) : ∀ r f, b.length < f → plabelidx f (b ++ r) = some (v, r) := by
  cases h with
  | prod0 h1 h2  =>
    intro r f hf
    destr
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc1 := cons_Bu32 h2
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc1
    simp (disch := first | rfl | omega) only [plabelidx, plabelidx.b0, hc1]


/-! ## Bs33 -/

def ps33.b0 (f : Nat) : P s33 := fun s =>
  match psN f ((33 : Nat)) s with
  | some («<implicit-prod-result>», s) =>
    some ((«<implicit-prod-result>» : s33), s)
  | _ => none

def ps33 (f : Nat) : P s33 := ps33.b0 f

theorem cons_Bs33 {b : List Nat} {v : s33} (h : Bs33 b v) : ∀ r f, b.length < f → ps33 f (b ++ r) = some (v, r) := by
  cases h with
  | prod0 h1 h2  =>
    intro r f hf
    destr
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc1 := cons_BsN h2
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc1
    simp (disch := first | rfl | omega) only [ps33, ps33.b0, hc1]


/-! ## Bi32 -/

def pi32.b0 (f : Nat) : P i32 := fun s =>
  match piN f ((32 : Nat)) s with
  | some («<implicit-prod-result>», s) =>
    some ((«<implicit-prod-result>» : i32), s)
  | _ => none

def pi32 (f : Nat) : P i32 := pi32.b0 f

theorem cons_Bi32 {b : List Nat} {v : i32} (h : Bi32 b v) : ∀ r f, b.length < f → pi32 f (b ++ r) = some (v, r) := by
  cases h with
  | prod0 h1 h2  =>
    intro r f hf
    destr
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc1 := cons_BiN h2
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc1
    simp (disch := first | rfl | omega) only [pi32, pi32.b0, hc1]


/-! ## Bi64 -/

def pi64.b0 (f : Nat) : P i64 := fun s =>
  match piN f ((64 : Nat)) s with
  | some («<implicit-prod-result>», s) =>
    some ((«<implicit-prod-result>» : i64), s)
  | _ => none

def pi64 (f : Nat) : P i64 := pi64.b0 f

theorem cons_Bi64 {b : List Nat} {v : i64} (h : Bi64 b v) : ∀ r f, b.length < f → pi64 f (b ++ r) = some (v, r) := by
  cases h with
  | prod0 h1 h2  =>
    intro r f hf
    destr
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc1 := cons_BiN h2
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc1
    simp (disch := first | rfl | omega) only [pi64, pi64.b0, hc1]


/-! ## Bf32 -/

def pf32.b0 (f : Nat) : P f32 := fun s =>
  match pfN f ((32 : Nat)) s with
  | some («<implicit-prod-result>», s) =>
    some ((«<implicit-prod-result>» : f32), s)
  | _ => none

def pf32 (f : Nat) : P f32 := pf32.b0 f

theorem cons_Bf32 {b : List Nat} {v : f32} (h : Bf32 b v) : ∀ r f, b.length < f → pf32 f (b ++ r) = some (v, r) := by
  cases h with
  | prod0 h1 h2  =>
    intro r f hf
    destr
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc1 := cons_BfN h2
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc1
    simp (disch := first | rfl | omega) only [pf32, pf32.b0, hc1]


/-! ## Bf64 -/

def pf64.b0 (f : Nat) : P f64 := fun s =>
  match pfN f ((64 : Nat)) s with
  | some («<implicit-prod-result>», s) =>
    some ((«<implicit-prod-result>» : f64), s)
  | _ => none

def pf64 (f : Nat) : P f64 := pf64.b0 f

theorem cons_Bf64 {b : List Nat} {v : f64} (h : Bf64 b v) : ∀ r f, b.length < f → pf64 f (b ++ r) = some (v, r) := by
  cases h with
  | prod0 h1 h2  =>
    intro r f hf
    destr
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc1 := cons_BfN h2
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc1
    simp (disch := first | rfl | omega) only [pf64, pf64.b0, hc1]


/-! ## Babsheaptype -/

def pabsheaptype.b105 (f : Nat) : P heaptype := fun s =>
  some ((@heaptype.EXN : heaptype), s)

def pabsheaptype.b106 (f : Nat) : P heaptype := fun s =>
  some ((@heaptype.ARRAY : heaptype), s)

def pabsheaptype.b107 (f : Nat) : P heaptype := fun s =>
  some ((@heaptype.STRUCT : heaptype), s)

def pabsheaptype.b108 (f : Nat) : P heaptype := fun s =>
  some ((@heaptype.I31 : heaptype), s)

def pabsheaptype.b109 (f : Nat) : P heaptype := fun s =>
  some ((@heaptype.EQ : heaptype), s)

def pabsheaptype.b110 (f : Nat) : P heaptype := fun s =>
  some ((@heaptype.ANY : heaptype), s)

def pabsheaptype.b111 (f : Nat) : P heaptype := fun s =>
  some ((@heaptype.EXTERN : heaptype), s)

def pabsheaptype.b112 (f : Nat) : P heaptype := fun s =>
  some ((@heaptype.FUNC : heaptype), s)

def pabsheaptype.b113 (f : Nat) : P heaptype := fun s =>
  some ((@heaptype.NONE : heaptype), s)

def pabsheaptype.b114 (f : Nat) : P heaptype := fun s =>
  some ((@heaptype.NOEXTERN : heaptype), s)

def pabsheaptype.b115 (f : Nat) : P heaptype := fun s =>
  some ((@heaptype.NOFUNC : heaptype), s)

def pabsheaptype.b116 (f : Nat) : P heaptype := fun s =>
  some ((@heaptype.NOEXN : heaptype), s)

def pabsheaptype (f : Nat) : P heaptype := fun s => match s with
    | b :: s =>
      bif Nat.ble 111 b then
        bif Nat.ble 114 b then
          bif Nat.ble 115 b then
            bif Nat.ble 116 b then
              bif Nat.beq b 116 then
                pabsheaptype.b116 f s
              else none
            else
              bif Nat.beq b 115 then
                pabsheaptype.b115 f s
              else none
          else
            bif Nat.beq b 114 then
              pabsheaptype.b114 f s
            else none
        else
          bif Nat.ble 112 b then
            bif Nat.ble 113 b then
              bif Nat.beq b 113 then
                pabsheaptype.b113 f s
              else none
            else
              bif Nat.beq b 112 then
                pabsheaptype.b112 f s
              else none
          else
            bif Nat.beq b 111 then
              pabsheaptype.b111 f s
            else none
      else
        bif Nat.ble 108 b then
          bif Nat.ble 109 b then
            bif Nat.ble 110 b then
              bif Nat.beq b 110 then
                pabsheaptype.b110 f s
              else none
            else
              bif Nat.beq b 109 then
                pabsheaptype.b109 f s
              else none
          else
            bif Nat.beq b 108 then
              pabsheaptype.b108 f s
            else none
        else
          bif Nat.ble 106 b then
            bif Nat.ble 107 b then
              bif Nat.beq b 107 then
                pabsheaptype.b107 f s
              else none
            else
              bif Nat.beq b 106 then
                pabsheaptype.b106 f s
              else none
          else
            bif Nat.beq b 105 then
              pabsheaptype.b105 f s
            else none
    | [] => none

theorem pabsheaptype_105 (f : Nat) (s : List Nat) : pabsheaptype f (105 :: s) = pabsheaptype.b105 f s := rfl

theorem pabsheaptype_106 (f : Nat) (s : List Nat) : pabsheaptype f (106 :: s) = pabsheaptype.b106 f s := rfl

theorem pabsheaptype_107 (f : Nat) (s : List Nat) : pabsheaptype f (107 :: s) = pabsheaptype.b107 f s := rfl

theorem pabsheaptype_108 (f : Nat) (s : List Nat) : pabsheaptype f (108 :: s) = pabsheaptype.b108 f s := rfl

theorem pabsheaptype_109 (f : Nat) (s : List Nat) : pabsheaptype f (109 :: s) = pabsheaptype.b109 f s := rfl

theorem pabsheaptype_110 (f : Nat) (s : List Nat) : pabsheaptype f (110 :: s) = pabsheaptype.b110 f s := rfl

theorem pabsheaptype_111 (f : Nat) (s : List Nat) : pabsheaptype f (111 :: s) = pabsheaptype.b111 f s := rfl

theorem pabsheaptype_112 (f : Nat) (s : List Nat) : pabsheaptype f (112 :: s) = pabsheaptype.b112 f s := rfl

theorem pabsheaptype_113 (f : Nat) (s : List Nat) : pabsheaptype f (113 :: s) = pabsheaptype.b113 f s := rfl

theorem pabsheaptype_114 (f : Nat) (s : List Nat) : pabsheaptype f (114 :: s) = pabsheaptype.b114 f s := rfl

theorem pabsheaptype_115 (f : Nat) (s : List Nat) : pabsheaptype f (115 :: s) = pabsheaptype.b115 f s := rfl

theorem pabsheaptype_116 (f : Nat) (s : List Nat) : pabsheaptype f (116 :: s) = pabsheaptype.b116 f s := rfl

theorem cons_Babsheaptype {b : List Nat} {v : heaptype} (h : Babsheaptype b v) : ∀ r f, b.length < f → pabsheaptype f (b ++ r) = some (v, r) := by
  cases h with
  | prod0 h1  =>
    intro r f hf
    destr
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pabsheaptype_105, pabsheaptype.b105]
  | prod1 h1  =>
    intro r f hf
    destr
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pabsheaptype_106, pabsheaptype.b106]
  | prod2 h1  =>
    intro r f hf
    destr
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pabsheaptype_107, pabsheaptype.b107]
  | prod3 h1  =>
    intro r f hf
    destr
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pabsheaptype_108, pabsheaptype.b108]
  | prod4 h1  =>
    intro r f hf
    destr
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pabsheaptype_109, pabsheaptype.b109]
  | prod5 h1  =>
    intro r f hf
    destr
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pabsheaptype_110, pabsheaptype.b110]
  | prod6 h1  =>
    intro r f hf
    destr
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pabsheaptype_111, pabsheaptype.b111]
  | prod7 h1  =>
    intro r f hf
    destr
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pabsheaptype_112, pabsheaptype.b112]
  | prod8 h1  =>
    intro r f hf
    destr
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pabsheaptype_113, pabsheaptype.b113]
  | prod9 h1  =>
    intro r f hf
    destr
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pabsheaptype_114, pabsheaptype.b114]
  | prod10 h1  =>
    intro r f hf
    destr
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pabsheaptype_115, pabsheaptype.b115]
  | prod11 h1  =>
    intro r f hf
    destr
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pabsheaptype_116, pabsheaptype.b116]

def first_Babsheaptype (k : Nat) : Bool := k == 105 || k == 106 || k == 107 || k == 108 || k == 109 || k == 110 || k == 111 || k == 112 || k == 113 || k == 114 || k == 115 || k == 116

theorem Babsheaptype_hd {b : List Nat} {v : heaptype} (h : Babsheaptype b v) : ∃ k t, b = k :: t ∧ first_Babsheaptype k = true := by
  cases h with
  | prod0 h1 =>
    subst_vars
    exact ⟨_, _, rfl, rfl⟩
  | prod1 h1 =>
    subst_vars
    exact ⟨_, _, rfl, rfl⟩
  | prod2 h1 =>
    subst_vars
    exact ⟨_, _, rfl, rfl⟩
  | prod3 h1 =>
    subst_vars
    exact ⟨_, _, rfl, rfl⟩
  | prod4 h1 =>
    subst_vars
    exact ⟨_, _, rfl, rfl⟩
  | prod5 h1 =>
    subst_vars
    exact ⟨_, _, rfl, rfl⟩
  | prod6 h1 =>
    subst_vars
    exact ⟨_, _, rfl, rfl⟩
  | prod7 h1 =>
    subst_vars
    exact ⟨_, _, rfl, rfl⟩
  | prod8 h1 =>
    subst_vars
    exact ⟨_, _, rfl, rfl⟩
  | prod9 h1 =>
    subst_vars
    exact ⟨_, _, rfl, rfl⟩
  | prod10 h1 =>
    subst_vars
    exact ⟨_, _, rfl, rfl⟩
  | prod11 h1 =>
    subst_vars
    exact ⟨_, _, rfl, rfl⟩

/-! ## Bvectype -/

def pvectype.b0 (f : Nat) : P vectype := fun s =>
  match s with
  | 123 :: s =>
    some ((@vectype.V128 : vectype), s)
  | _ => none

def pvectype (f : Nat) : P vectype := pvectype.b0 f

theorem cons_Bvectype {b : List Nat} {v : vectype} (h : Bvectype b v) : ∀ r f, b.length < f → pvectype f (b ++ r) = some (v, r) := by
  cases h with
  | prod0 h1  =>
    intro r f hf
    destr
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pvectype, pvectype.b0]

def first_Bvectype (k : Nat) : Bool := k == 123

theorem Bvectype_hd {b : List Nat} {v : vectype} (h : Bvectype b v) : ∃ k t, b = k :: t ∧ first_Bvectype k = true := by
  cases h with
  | prod0 h1 =>
    subst_vars
    exact ⟨_, _, rfl, rfl⟩

/-! ## Bcastop -/

def pcastop.b0 (f : Nat) : P castop := fun s =>
  some (((none, none) : castop), s)

def pcastop.b1 (f : Nat) : P castop := fun s =>
  some (((some (@null.NULL), none) : castop), s)

def pcastop.b2 (f : Nat) : P castop := fun s =>
  some (((none, some (@null.NULL)) : castop), s)

def pcastop.b3 (f : Nat) : P castop := fun s =>
  some (((some (@null.NULL), some (@null.NULL)) : castop), s)

def pcastop (f : Nat) : P castop := fun s => match s with
    | b :: s =>
      bif Nat.ble 2 b then
        bif Nat.ble 3 b then
          bif Nat.beq b 3 then
            pcastop.b3 f s
          else none
        else
          bif Nat.beq b 2 then
            pcastop.b2 f s
          else none
      else
        bif Nat.ble 1 b then
          bif Nat.beq b 1 then
            pcastop.b1 f s
          else none
        else
          bif Nat.beq b 0 then
            pcastop.b0 f s
          else none
    | [] => none

theorem pcastop_0 (f : Nat) (s : List Nat) : pcastop f (0 :: s) = pcastop.b0 f s := rfl

theorem pcastop_1 (f : Nat) (s : List Nat) : pcastop f (1 :: s) = pcastop.b1 f s := rfl

theorem pcastop_2 (f : Nat) (s : List Nat) : pcastop f (2 :: s) = pcastop.b2 f s := rfl

theorem pcastop_3 (f : Nat) (s : List Nat) : pcastop f (3 :: s) = pcastop.b3 f s := rfl

theorem cons_Bcastop {b : List Nat} {v : castop} (h : Bcastop b v) : ∀ r f, b.length < f → pcastop f (b ++ r) = some (v, r) := by
  cases h with
  | prod0 h1  =>
    intro r f hf
    destr
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pcastop_0, pcastop.b0]
  | prod1 h1  =>
    intro r f hf
    destr
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pcastop_1, pcastop.b1]
  | prod2 h1  =>
    intro r f hf
    destr
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pcastop_2, pcastop.b2]
  | prod3 h1  =>
    intro r f hf
    destr
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pcastop_3, pcastop.b3]

def first_Bcastop (k : Nat) : Bool := k == 0 || k == 1 || k == 2 || k == 3

theorem Bcastop_hd {b : List Nat} {v : castop} (h : Bcastop b v) : ∃ k t, b = k :: t ∧ first_Bcastop k = true := by
  cases h with
  | prod0 h1 =>
    subst_vars
    exact ⟨_, _, rfl, rfl⟩
  | prod1 h1 =>
    subst_vars
    exact ⟨_, _, rfl, rfl⟩
  | prod2 h1 =>
    subst_vars
    exact ⟨_, _, rfl, rfl⟩
  | prod3 h1 =>
    subst_vars
    exact ⟨_, _, rfl, rfl⟩

end

end Jeongbon.Decode
