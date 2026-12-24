import Jeongbon.Decode.Hand3

/-! # 생성된 파서와 소비 정리 (gen/decgen.py, 무신뢰) -/

namespace Jeongbon.Decode
open Jeongbon.Wasm

set_option maxHeartbeats 1000000

noncomputable section

/-! ## Bimport -/

def pimport.b0 (f : Nat) : P («import») := fun s =>
  match pname f s with
  | some (nm_1, s) =>
    match pname f s with
    | some (nm_2, s) =>
      match pexterntype f s with
      | some (xt, s) =>
        some ((@«import».IMPORT (nm_1) (nm_2) (xt) : («import»)), s)
      | _ => none
    | _ => none
  | _ => none

def pimport (f : Nat) : P («import») := pimport.b0 f

theorem cons_Bimport {b : List Nat} {v : («import»)} (h : Bimport b v) : ∀ r f, b.length < f → pimport f (b ++ r) = some (v, r) := by
  cases h with
  | prod0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10  =>
    intro r f hf
    destr
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc5 := cons_Bname h6
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc5
    have hc7 := cons_Bname h8
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc7
    have hc9 := cons_Bexterntype h10
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc9
    simp (disch := first | rfl | omega) only [pimport, pimport.b0, hc5, hc7, hc9]


/-! ## Bexport -/

def pexport.b0 (f : Nat) : P («export») := fun s =>
  match pname f s with
  | some (nm, s) =>
    match pexternidx f s with
    | some (xx, s) =>
      some ((@«export».EXPORT (nm) (xx) : («export»)), s)
    | _ => none
  | _ => none

def pexport (f : Nat) : P («export») := pexport.b0 f

theorem cons_Bexport {b : List Nat} {v : («export»)} (h : Bexport b v) : ∀ r f, b.length < f → pexport f (b ++ r) = some (v, r) := by
  cases h with
  | prod0 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    destr
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc4 := cons_Bname h5
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc4
    have hc6 := cons_Bexternidx h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    simp (disch := first | rfl | omega) only [pexport, pexport.b0, hc4, hc6]


/-! ## Bfunc -/

def pfunc.b0 (f : Nat) : P (code) := fun s =>
  match plist (fun f => plocals f) f s with
  | some («loc**», s) =>
    match pexpr f s with
    | some (e, s) =>
      if (decide (List.length (List.flatten (List.map (fun «loc*» => «loc*») («loc**»))) < ((2 : Nat) ^ (32 : Nat)))) = true then
        some (((List.flatten (List.map (fun «loc*» => «loc*») («loc**»)), e) : (code)), s)
      else none
    | _ => none
  | _ => none

def pfunc (f : Nat) : P (code) := pfunc.b0 f

theorem cons_Bfunc {b : List Nat} {v : (code)} (h : Bfunc b v) : ∀ r f, b.length < f → pfunc f (b ++ r) = some (v, r) := by
  cases h with
  | prod0 h1 h2 h3 h4 h5 h6 h7 h8  =>
    intro r f hf
    destr
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc4 := (cons_Blist (fun h => cons_Blocals h)) h5
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc4
    have hc6 := cons_Bexpr h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [List.map_id', concat_eq] at h8
    simp (disch := first | rfl | omega) only [pfunc, pfunc.b0, hc4, hc6, List.map_id', concat_eq, h8, decide_true, ite_true]


/-! ## Bcode -/

def pcode.b0 (f : Nat) : P (code) := fun s =>
  match pu32 f s with
  | some (@uN.«%» _ len, s) =>
    match pfunc f s with
    | some (code', s) =>
      some ((code' : (code)), s)
    | _ => none
  | _ => none

def pcode (f : Nat) : P (code) := pcode.b0 f

theorem cons_Bcode {b : List Nat} {v : (code)} (h : Bcode b v) : ∀ r f, b.length < f → pcode f (b ++ r) = some (v, r) := by
  cases h with
  | prod0 h1 h2 h3 h4 h5 h6 h7 h8  =>
    intro r f hf
    simp only [bind_some_eq] at h4
    destr
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc4 := cons_Bu32 h5
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc4
    have hc6 := cons_Bfunc h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    simp (disch := first | rfl | omega) only [pcode, pcode.b0, hc4, hc6]


/-! ## Bstart -/

def pstart.b0 (f : Nat) : P (List (start)) := fun s =>
  match pfuncidx f s with
  | some (x, s) =>
    some (([@start.START (x)] : (List (start))), s)
  | _ => none

def pstart (f : Nat) : P (List (start)) := pstart.b0 f

theorem cons_Bstart {b : List Nat} {v : (List (start))} (h : Bstart b v) : ∀ r f, b.length < f → pstart f (b ++ r) = some (v, r) := by
  cases h with
  | prod0 h1 h2  =>
    intro r f hf
    destr
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc1 := cons_Bfuncidx h2
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc1
    simp (disch := first | rfl | omega) only [pstart, pstart.b0, hc1]


/-! ## Bdatacnt -/

def pdatacnt.b0 (f : Nat) : P (List (u32)) := fun s =>
  match pu32 f s with
  | some (@uN.«%» _ n', s) =>
    match (((okc_uN___ok_ ((32 : Nat)) (n'))) >>= fun _ => some ([@uN.«%» ((32 : Nat)) (n')])) with
    | some v => some (v, s)
    | none => none
  | _ => none

def pdatacnt (f : Nat) : P (List (u32)) := pdatacnt.b0 f

theorem cons_Bdatacnt {b : List Nat} {v : (List (u32))} (h : Bdatacnt b v) : ∀ r f, b.length < f → pdatacnt f (b ++ r) = some (v, r) := by
  cases h with
  | prod0 h1 h2 h3  =>
    intro r f hf
    simp only [bind_some_eq] at h2
    destr
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc2 := cons_Bu32 h3
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc2
    try simp only [okc_uN___ok__eq] at *
    simp (disch := first | rfl | omega) only [pdatacnt, pdatacnt.b0, hc2, h1, okc_uN___ok__eq]


/-! ## Bmagic -/

def pmagic.b0 (f : Nat) : P (Unit) := fun s =>
  match s with
  | 0 :: s =>
    match s with
    | 97 :: s =>
      match s with
      | 115 :: s =>
        match s with
        | 109 :: s =>
          some (((((), ())).2 : (Unit)), s)
        | _ => none
      | _ => none
    | _ => none
  | _ => none

def pmagic (f : Nat) : P (Unit) := pmagic.b0 f

theorem cons_Bmagic {b : List Nat} {v : (Unit)} (h : Bmagic b v) : ∀ r f, b.length < f → pmagic f (b ++ r) = some (v, r) := by
  cases h with
  | prod0 h1 h2 h3 h4 h5 h6 h7 h8 h9  =>
    intro r f hf
    destr
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pmagic, pmagic.b0]

def first_Bmagic (k : Nat) : Bool := k == 0

theorem Bmagic_hd {b : List Nat} {v : (Unit)} (h : Bmagic b v) : ∃ k t, b = k :: t ∧ first_Bmagic k = true := by
  cases h with
  | prod0 h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
    subst_vars
    exact ⟨_, _, rfl, rfl⟩

/-! ## Bversion -/

def pversion.b0 (f : Nat) : P (Unit) := fun s =>
  match s with
  | 1 :: s =>
    match s with
    | 0 :: s =>
      match s with
      | 0 :: s =>
        match s with
        | 0 :: s =>
          some (((((), ())).2 : (Unit)), s)
        | _ => none
      | _ => none
    | _ => none
  | _ => none

def pversion (f : Nat) : P (Unit) := pversion.b0 f

theorem cons_Bversion {b : List Nat} {v : (Unit)} (h : Bversion b v) : ∀ r f, b.length < f → pversion f (b ++ r) = some (v, r) := by
  cases h with
  | prod0 h1 h2 h3 h4 h5 h6 h7 h8 h9  =>
    intro r f hf
    destr
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pversion, pversion.b0]

def first_Bversion (k : Nat) : Bool := k == 1

theorem Bversion_hd {b : List Nat} {v : (Unit)} (h : Bversion b v) : ∃ k t, b = k :: t ∧ first_Bversion k = true := by
  cases h with
  | prod0 h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
    subst_vars
    exact ⟨_, _, rfl, rfl⟩

end

end Jeongbon.Decode
