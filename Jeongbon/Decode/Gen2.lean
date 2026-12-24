import Jeongbon.Decode.Hand2

/-! # 생성된 파서와 소비 정리 (gen/decgen.py, 무신뢰) -/

namespace Jeongbon.Decode
open Jeongbon.Wasm

set_option maxHeartbeats 1000000

noncomputable section

/-! ## Bcatch -/

def pcatch.b0 (f : Nat) : P «catch» := fun s =>
  match ptagidx f s with
  | some (x, s) =>
    match plabelidx f s with
    | some (l, s) =>
      some ((@«catch».CATCH (x) (l) : «catch»), s)
    | _ => none
  | _ => none

def pcatch.b1 (f : Nat) : P «catch» := fun s =>
  match ptagidx f s with
  | some (x, s) =>
    match plabelidx f s with
    | some (l, s) =>
      some ((@«catch».CATCH_REF (x) (l) : «catch»), s)
    | _ => none
  | _ => none

def pcatch.b2 (f : Nat) : P «catch» := fun s =>
  match plabelidx f s with
  | some (l, s) =>
    some ((@«catch».CATCH_ALL (l) : «catch»), s)
  | _ => none

def pcatch.b3 (f : Nat) : P «catch» := fun s =>
  match plabelidx f s with
  | some (l, s) =>
    some ((@«catch».CATCH_ALL_REF (l) : «catch»), s)
  | _ => none

def pcatch (f : Nat) : P «catch» := fun s => match s with
    | b :: s =>
      bif Nat.ble 2 b then
        bif Nat.ble 3 b then
          bif Nat.beq b 3 then
            pcatch.b3 f s
          else none
        else
          bif Nat.beq b 2 then
            pcatch.b2 f s
          else none
      else
        bif Nat.ble 1 b then
          bif Nat.beq b 1 then
            pcatch.b1 f s
          else none
        else
          bif Nat.beq b 0 then
            pcatch.b0 f s
          else none
    | [] => none

theorem pcatch_0 (f : Nat) (s : List Nat) : pcatch f (0 :: s) = pcatch.b0 f s := rfl

theorem pcatch_1 (f : Nat) (s : List Nat) : pcatch f (1 :: s) = pcatch.b1 f s := rfl

theorem pcatch_2 (f : Nat) (s : List Nat) : pcatch f (2 :: s) = pcatch.b2 f s := rfl

theorem pcatch_3 (f : Nat) (s : List Nat) : pcatch f (3 :: s) = pcatch.b3 f s := rfl

theorem cons_Bcatch {b : List Nat} {v : «catch»} (h : Bcatch b v) : ∀ r f, b.length < f → pcatch f (b ++ r) = some (v, r) := by
  cases h with
  | prod0 h1 h2 h3 h4 h5 h6 h7 h8 h9  =>
    intro r f hf
    destr
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Btagidx h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    have hc8 := cons_Blabelidx h9
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc8
    simp (disch := first | rfl | omega) only [pcatch_0, pcatch.b0, hc6, hc8]
  | prod1 h1 h2 h3 h4 h5 h6 h7 h8 h9  =>
    intro r f hf
    destr
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Btagidx h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    have hc8 := cons_Blabelidx h9
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc8
    simp (disch := first | rfl | omega) only [pcatch_1, pcatch.b1, hc6, hc8]
  | prod2 h1 h2 h3 h4 h5 h6  =>
    intro r f hf
    destr
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc5 := cons_Blabelidx h6
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc5
    simp (disch := first | rfl | omega) only [pcatch_2, pcatch.b2, hc5]
  | prod3 h1 h2 h3 h4 h5 h6  =>
    intro r f hf
    destr
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc5 := cons_Blabelidx h6
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc5
    simp (disch := first | rfl | omega) only [pcatch_3, pcatch.b3, hc5]

def first_Bcatch (k : Nat) : Bool := k == 0 || k == 1 || k == 2 || k == 3

theorem Bcatch_hd {b : List Nat} {v : «catch»} (h : Bcatch b v) : ∃ k t, b = k :: t ∧ first_Bcatch k = true := by
  cases h with
  | prod0 h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
    subst_vars
    exact ⟨_, _, rfl, rfl⟩
  | prod1 h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
    subst_vars
    exact ⟨_, _, rfl, rfl⟩
  | prod2 h1 h2 h3 h4 h5 h6 =>
    subst_vars
    exact ⟨_, _, rfl, rfl⟩
  | prod3 h1 h2 h3 h4 h5 h6 =>
    subst_vars
    exact ⟨_, _, rfl, rfl⟩

/-! ## Binstr -/

theorem Binstr_head {b : List Nat} {v : instr} (h : Binstr b v) : ∃ k t, b = k :: t ∧ stopI k = false := by
  cases h <;> (subst_vars; exact ⟨_, _, rfl, rfl⟩)

def pinstr.b0 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.UNREACHABLE : instr), s)

def pinstr.b1 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.NOP : instr), s)

def pinstr.b26 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.DROP : instr), s)

def pinstr.b27 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.SELECT (none) : instr), s)

def pinstr.b28 (pi : P instr) (g : Nat) : P instr := fun s =>
  match plist (fun f => pvaltype f) g s with
  | some («t*», s) =>
    some ((@instr.SELECT (some («t*»)) : instr), s)
  | _ => none

def pinstr.b2 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pblocktype g s with
  | some (bt, s) =>
    match pstar pi stopI g s with
    | some («in*», s) =>
      match s with
      | 11 :: s =>
        some ((@instr.BLOCK (bt) («in*») : instr), s)
      | _ => none
    | _ => none
  | _ => none

def pinstr.b3 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pblocktype g s with
  | some (bt, s) =>
    match pstar pi stopI g s with
    | some («in*», s) =>
      match s with
      | 11 :: s =>
        some ((@instr.LOOP (bt) («in*») : instr), s)
      | _ => none
    | _ => none
  | _ => none

def pinstr.b4 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pblocktype g s with
  | some (bt, s) =>
    match pstar pi stopI g s with
    | some (i1, 11 :: s) => some ((@instr.«IF%%ELSE%» (bt) (i1) ([]) : instr), s)
    | some (i1, 5 :: s) =>
      match pstar pi stopI g s with
      | some (i2, 11 :: s) => some ((@instr.«IF%%ELSE%» (bt) (i1) (i2) : instr), s)
      | _ => none
    | _ => none
  | _ => none

def pinstr.b8 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ptagidx g s with
  | some (x, s) =>
    some ((@instr.THROW (x) : instr), s)
  | _ => none

def pinstr.b10 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.THROW_REF : instr), s)

def pinstr.b12 (pi : P instr) (g : Nat) : P instr := fun s =>
  match plabelidx g s with
  | some (l, s) =>
    some ((@instr.BR (l) : instr), s)
  | _ => none

def pinstr.b13 (pi : P instr) (g : Nat) : P instr := fun s =>
  match plabelidx g s with
  | some (l, s) =>
    some ((@instr.BR_IF (l) : instr), s)
  | _ => none

def pinstr.b14 (pi : P instr) (g : Nat) : P instr := fun s =>
  match plist (fun f => plabelidx f) g s with
  | some («l*», s) =>
    match plabelidx g s with
    | some (l_n, s) =>
      some ((@instr.BR_TABLE («l*») (l_n) : instr), s)
    | _ => none
  | _ => none

def pinstr.b15 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.RETURN : instr), s)

def pinstr.b16 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pfuncidx g s with
  | some (x, s) =>
    some ((@instr.CALL (x) : instr), s)
  | _ => none

def pinstr.b17 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ptypeidx g s with
  | some (y, s) =>
    match ptableidx g s with
    | some (x, s) =>
      some ((@instr.CALL_INDIRECT (x) (@typeuse._IDX (y)) : instr), s)
    | _ => none
  | _ => none

def pinstr.b18 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pfuncidx g s with
  | some (x, s) =>
    some ((@instr.RETURN_CALL (x) : instr), s)
  | _ => none

def pinstr.b19 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ptypeidx g s with
  | some (y, s) =>
    match ptableidx g s with
    | some (x, s) =>
      some ((@instr.RETURN_CALL_INDIRECT (x) (@typeuse._IDX (y)) : instr), s)
    | _ => none
  | _ => none

def pinstr.b20 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ptypeidx g s with
  | some (x, s) =>
    some ((@instr.CALL_REF (@typeuse._IDX (x)) : instr), s)
  | _ => none

def pinstr.b21 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ptypeidx g s with
  | some (x, s) =>
    some ((@instr.RETURN_CALL_REF (@typeuse._IDX (x)) : instr), s)
  | _ => none

def pinstr.b31 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pblocktype g s with
  | some (bt, s) =>
    match plist (fun f => pcatch f) g s with
    | some («c*», s) =>
      match pstar pi stopI g s with
      | some («in*», s) =>
        match s with
        | 11 :: s =>
          match (((okc_list___ok_ («catch») («c*»))) >>= fun _ => some (@instr.TRY_TABLE (bt) (@list.«%» («catch») («c*»)) («in*»))) with
          | some v => some (v, s)
          | none => none
        | _ => none
      | _ => none
    | _ => none
  | _ => none

def pinstr.b213 (pi : P instr) (g : Nat) : P instr := fun s =>
  match plabelidx g s with
  | some (l, s) =>
    some ((@instr.BR_ON_NULL (l) : instr), s)
  | _ => none

def pinstr.b214 (pi : P instr) (g : Nat) : P instr := fun s =>
  match plabelidx g s with
  | some (l, s) =>
    some ((@instr.BR_ON_NON_NULL (l) : instr), s)
  | _ => none

def pinstr.b251_24 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pcastop g s with
  | some ((«null_1?», «null_2?»), s) =>
    match plabelidx g s with
    | some (l, s) =>
      match pheaptype g s with
      | some (ht_1, s) =>
        match pheaptype g s with
        | some (ht_2, s) =>
          some ((@instr.BR_ON_CAST (l) (@reftype.REF («null_1?») (ht_1)) (@reftype.REF («null_2?») (ht_2)) : instr), s)
        | _ => none
      | _ => none
    | _ => none
  | _ => none

def pinstr.b251_25 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pcastop g s with
  | some ((«null_1?», «null_2?»), s) =>
    match plabelidx g s with
    | some (l, s) =>
      match pheaptype g s with
      | some (ht_1, s) =>
        match pheaptype g s with
        | some (ht_2, s) =>
          some ((@instr.BR_ON_CAST_FAIL (l) (@reftype.REF («null_1?») (ht_1)) (@reftype.REF («null_2?») (ht_2)) : instr), s)
        | _ => none
      | _ => none
    | _ => none
  | _ => none

def pinstr.b32 (pi : P instr) (g : Nat) : P instr := fun s =>
  match plocalidx g s with
  | some (x, s) =>
    some ((@instr.«LOCAL.GET» (x) : instr), s)
  | _ => none

def pinstr.b33 (pi : P instr) (g : Nat) : P instr := fun s =>
  match plocalidx g s with
  | some (x, s) =>
    some ((@instr.«LOCAL.SET» (x) : instr), s)
  | _ => none

def pinstr.b34 (pi : P instr) (g : Nat) : P instr := fun s =>
  match plocalidx g s with
  | some (x, s) =>
    some ((@instr.«LOCAL.TEE» (x) : instr), s)
  | _ => none

def pinstr.b35 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pglobalidx g s with
  | some (x, s) =>
    some ((@instr.«GLOBAL.GET» (x) : instr), s)
  | _ => none

def pinstr.b36 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pglobalidx g s with
  | some (x, s) =>
    some ((@instr.«GLOBAL.SET» (x) : instr), s)
  | _ => none

def pinstr.b37 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ptableidx g s with
  | some (x, s) =>
    some ((@instr.«TABLE.GET» (x) : instr), s)
  | _ => none

def pinstr.b38 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ptableidx g s with
  | some (x, s) =>
    some ((@instr.«TABLE.SET» (x) : instr), s)
  | _ => none

def pinstr.b252_12 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pelemidx g s with
  | some (y, s) =>
    match ptableidx g s with
    | some (x, s) =>
      some ((@instr.«TABLE.INIT» (x) (y) : instr), s)
    | _ => none
  | _ => none

def pinstr.b252_13 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pelemidx g s with
  | some (x, s) =>
    some ((@instr.«ELEM.DROP» (x) : instr), s)
  | _ => none

def pinstr.b252_14 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ptableidx g s with
  | some (x_1, s) =>
    match ptableidx g s with
    | some (x_2, s) =>
      some ((@instr.«TABLE.COPY» (x_1) (x_2) : instr), s)
    | _ => none
  | _ => none

def pinstr.b252_15 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ptableidx g s with
  | some (x, s) =>
    some ((@instr.«TABLE.GROW» (x) : instr), s)
  | _ => none

def pinstr.b252_16 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ptableidx g s with
  | some (x, s) =>
    some ((@instr.«TABLE.SIZE» (x) : instr), s)
  | _ => none

def pinstr.b252_17 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ptableidx g s with
  | some (x, s) =>
    some ((@instr.«TABLE.FILL» (x) : instr), s)
  | _ => none

def pinstr.b40 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    some ((@instr.LOAD (@numtype.I32) (none) (x) (ao) : instr), s)
  | _ => none

def pinstr.b41 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    some ((@instr.LOAD (@numtype.I64) (none) (x) (ao) : instr), s)
  | _ => none

def pinstr.b42 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    some ((@instr.LOAD (@numtype.F32) (none) (x) (ao) : instr), s)
  | _ => none

def pinstr.b43 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    some ((@instr.LOAD (@numtype.F64) (none) (x) (ao) : instr), s)
  | _ => none

def pinstr.b44 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    match ((((okc_sz___ok_ ((8 : Nat))) >>= fun _ => (okc_loadop__inst0_____ok_ (@Inn.I32) (@sz.«%» ((8 : Nat))) (@sx.S)))) >>= fun _ => some (@instr.LOAD (@numtype.I32) (some (@loadop_.inst0.«%_%» (@Inn.I32) (@sz.«%» ((8 : Nat))) (@sx.S))) (x) (ao))) with
    | some v => some (v, s)
    | none => none
  | _ => none

def pinstr.b45 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    match ((((okc_sz___ok_ ((8 : Nat))) >>= fun _ => (okc_loadop__inst0_____ok_ (@Inn.I32) (@sz.«%» ((8 : Nat))) (@sx.U)))) >>= fun _ => some (@instr.LOAD (@numtype.I32) (some (@loadop_.inst0.«%_%» (@Inn.I32) (@sz.«%» ((8 : Nat))) (@sx.U))) (x) (ao))) with
    | some v => some (v, s)
    | none => none
  | _ => none

def pinstr.b46 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    match ((((okc_sz___ok_ ((16 : Nat))) >>= fun _ => (okc_loadop__inst0_____ok_ (@Inn.I32) (@sz.«%» ((16 : Nat))) (@sx.S)))) >>= fun _ => some (@instr.LOAD (@numtype.I32) (some (@loadop_.inst0.«%_%» (@Inn.I32) (@sz.«%» ((16 : Nat))) (@sx.S))) (x) (ao))) with
    | some v => some (v, s)
    | none => none
  | _ => none

def pinstr.b47 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    match ((((okc_sz___ok_ ((16 : Nat))) >>= fun _ => (okc_loadop__inst0_____ok_ (@Inn.I32) (@sz.«%» ((16 : Nat))) (@sx.U)))) >>= fun _ => some (@instr.LOAD (@numtype.I32) (some (@loadop_.inst0.«%_%» (@Inn.I32) (@sz.«%» ((16 : Nat))) (@sx.U))) (x) (ao))) with
    | some v => some (v, s)
    | none => none
  | _ => none

def pinstr.b48 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    match ((((okc_sz___ok_ ((8 : Nat))) >>= fun _ => (okc_loadop__inst0_____ok_ (@Inn.I64) (@sz.«%» ((8 : Nat))) (@sx.S)))) >>= fun _ => some (@instr.LOAD (@numtype.I64) (some (@loadop_.inst0.«%_%» (@Inn.I64) (@sz.«%» ((8 : Nat))) (@sx.S))) (x) (ao))) with
    | some v => some (v, s)
    | none => none
  | _ => none

def pinstr.b49 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    match ((((okc_sz___ok_ ((8 : Nat))) >>= fun _ => (okc_loadop__inst0_____ok_ (@Inn.I64) (@sz.«%» ((8 : Nat))) (@sx.U)))) >>= fun _ => some (@instr.LOAD (@numtype.I64) (some (@loadop_.inst0.«%_%» (@Inn.I64) (@sz.«%» ((8 : Nat))) (@sx.U))) (x) (ao))) with
    | some v => some (v, s)
    | none => none
  | _ => none

def pinstr.b50 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    match ((((okc_sz___ok_ ((16 : Nat))) >>= fun _ => (okc_loadop__inst0_____ok_ (@Inn.I64) (@sz.«%» ((16 : Nat))) (@sx.S)))) >>= fun _ => some (@instr.LOAD (@numtype.I64) (some (@loadop_.inst0.«%_%» (@Inn.I64) (@sz.«%» ((16 : Nat))) (@sx.S))) (x) (ao))) with
    | some v => some (v, s)
    | none => none
  | _ => none

def pinstr.b51 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    match ((((okc_sz___ok_ ((16 : Nat))) >>= fun _ => (okc_loadop__inst0_____ok_ (@Inn.I64) (@sz.«%» ((16 : Nat))) (@sx.U)))) >>= fun _ => some (@instr.LOAD (@numtype.I64) (some (@loadop_.inst0.«%_%» (@Inn.I64) (@sz.«%» ((16 : Nat))) (@sx.U))) (x) (ao))) with
    | some v => some (v, s)
    | none => none
  | _ => none

def pinstr.b52 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    match ((((okc_sz___ok_ ((32 : Nat))) >>= fun _ => (okc_loadop__inst0_____ok_ (@Inn.I64) (@sz.«%» ((32 : Nat))) (@sx.S)))) >>= fun _ => some (@instr.LOAD (@numtype.I64) (some (@loadop_.inst0.«%_%» (@Inn.I64) (@sz.«%» ((32 : Nat))) (@sx.S))) (x) (ao))) with
    | some v => some (v, s)
    | none => none
  | _ => none

def pinstr.b53 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    match ((((okc_sz___ok_ ((32 : Nat))) >>= fun _ => (okc_loadop__inst0_____ok_ (@Inn.I64) (@sz.«%» ((32 : Nat))) (@sx.U)))) >>= fun _ => some (@instr.LOAD (@numtype.I64) (some (@loadop_.inst0.«%_%» (@Inn.I64) (@sz.«%» ((32 : Nat))) (@sx.U))) (x) (ao))) with
    | some v => some (v, s)
    | none => none
  | _ => none

def pinstr.b54 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    some ((@instr.STORE (@numtype.I32) (none) (x) (ao) : instr), s)
  | _ => none

def pinstr.b55 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    some ((@instr.STORE (@numtype.I64) (none) (x) (ao) : instr), s)
  | _ => none

def pinstr.b56 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    some ((@instr.STORE (@numtype.F32) (none) (x) (ao) : instr), s)
  | _ => none

def pinstr.b57 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    some ((@instr.STORE (@numtype.F64) (none) (x) (ao) : instr), s)
  | _ => none

def pinstr.b58 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    match ((((okc_sz___ok_ ((8 : Nat))) >>= fun _ => (okc_storeop__inst0___ok_ (@Inn.I32) (@sz.«%» ((8 : Nat)))))) >>= fun _ => some (@instr.STORE (@numtype.I32) (some (@storeop_.inst0.«%» (@Inn.I32) (@sz.«%» ((8 : Nat))))) (x) (ao))) with
    | some v => some (v, s)
    | none => none
  | _ => none

def pinstr.b59 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    match ((((okc_sz___ok_ ((16 : Nat))) >>= fun _ => (okc_storeop__inst0___ok_ (@Inn.I32) (@sz.«%» ((16 : Nat)))))) >>= fun _ => some (@instr.STORE (@numtype.I32) (some (@storeop_.inst0.«%» (@Inn.I32) (@sz.«%» ((16 : Nat))))) (x) (ao))) with
    | some v => some (v, s)
    | none => none
  | _ => none

def pinstr.b60 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    match ((((okc_sz___ok_ ((8 : Nat))) >>= fun _ => (okc_storeop__inst0___ok_ (@Inn.I64) (@sz.«%» ((8 : Nat)))))) >>= fun _ => some (@instr.STORE (@numtype.I64) (some (@storeop_.inst0.«%» (@Inn.I64) (@sz.«%» ((8 : Nat))))) (x) (ao))) with
    | some v => some (v, s)
    | none => none
  | _ => none

def pinstr.b61 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    match ((((okc_sz___ok_ ((16 : Nat))) >>= fun _ => (okc_storeop__inst0___ok_ (@Inn.I64) (@sz.«%» ((16 : Nat)))))) >>= fun _ => some (@instr.STORE (@numtype.I64) (some (@storeop_.inst0.«%» (@Inn.I64) (@sz.«%» ((16 : Nat))))) (x) (ao))) with
    | some v => some (v, s)
    | none => none
  | _ => none

def pinstr.b62 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    match ((((okc_sz___ok_ ((32 : Nat))) >>= fun _ => (okc_storeop__inst0___ok_ (@Inn.I64) (@sz.«%» ((32 : Nat)))))) >>= fun _ => some (@instr.STORE (@numtype.I64) (some (@storeop_.inst0.«%» (@Inn.I64) (@sz.«%» ((32 : Nat))))) (x) (ao))) with
    | some v => some (v, s)
    | none => none
  | _ => none

def pinstr.b63 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemidx g s with
  | some (x, s) =>
    some ((@instr.«MEMORY.SIZE» (x) : instr), s)
  | _ => none

def pinstr.b64 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemidx g s with
  | some (x, s) =>
    some ((@instr.«MEMORY.GROW» (x) : instr), s)
  | _ => none

def pinstr.b252_8 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pdataidx g s with
  | some (y, s) =>
    match pmemidx g s with
    | some (x, s) =>
      some ((@instr.«MEMORY.INIT» (x) (y) : instr), s)
    | _ => none
  | _ => none

def pinstr.b252_9 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pdataidx g s with
  | some (x, s) =>
    some ((@instr.«DATA.DROP» (x) : instr), s)
  | _ => none

def pinstr.b252_10 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemidx g s with
  | some (x_1, s) =>
    match pmemidx g s with
    | some (x_2, s) =>
      some ((@instr.«MEMORY.COPY» (x_1) (x_2) : instr), s)
    | _ => none
  | _ => none

def pinstr.b252_11 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemidx g s with
  | some (x, s) =>
    some ((@instr.«MEMORY.FILL» (x) : instr), s)
  | _ => none

def pinstr.b254_0 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    some ((@instr.«MEMORY.ATOMIC.NOTIFY» (x) (ao) : instr), s)
  | _ => none

def pinstr.b254_1 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    some ((@instr.«MEMORY.ATOMIC.WAIT» (@Inn.I32) (x) (ao) : instr), s)
  | _ => none

def pinstr.b254_2 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    some ((@instr.«MEMORY.ATOMIC.WAIT» (@Inn.I64) (x) (ao) : instr), s)
  | _ => none

def pinstr.b254_3 (pi : P instr) (g : Nat) : P instr := fun s =>
  match s with
  | 0 :: s =>
    some ((@instr.«ATOMIC.FENCE» : instr), s)
  | _ => none

def pinstr.b254_16 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    some ((@instr.«ATOMIC.LOAD» (@Inn.I32) (none) (x) (ao) : instr), s)
  | _ => none

def pinstr.b254_17 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    some ((@instr.«ATOMIC.LOAD» (@Inn.I64) (none) (x) (ao) : instr), s)
  | _ => none

def pinstr.b254_18 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    match (((okc_sz___ok_ ((8 : Nat)))) >>= fun _ => some (@instr.«ATOMIC.LOAD» (@Inn.I32) (some (@sz.«%» ((8 : Nat)))) (x) (ao))) with
    | some v => some (v, s)
    | none => none
  | _ => none

def pinstr.b254_19 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    match (((okc_sz___ok_ ((16 : Nat)))) >>= fun _ => some (@instr.«ATOMIC.LOAD» (@Inn.I32) (some (@sz.«%» ((16 : Nat)))) (x) (ao))) with
    | some v => some (v, s)
    | none => none
  | _ => none

def pinstr.b254_20 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    match (((okc_sz___ok_ ((8 : Nat)))) >>= fun _ => some (@instr.«ATOMIC.LOAD» (@Inn.I64) (some (@sz.«%» ((8 : Nat)))) (x) (ao))) with
    | some v => some (v, s)
    | none => none
  | _ => none

def pinstr.b254_21 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    match (((okc_sz___ok_ ((16 : Nat)))) >>= fun _ => some (@instr.«ATOMIC.LOAD» (@Inn.I64) (some (@sz.«%» ((16 : Nat)))) (x) (ao))) with
    | some v => some (v, s)
    | none => none
  | _ => none

def pinstr.b254_22 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    match (((okc_sz___ok_ ((32 : Nat)))) >>= fun _ => some (@instr.«ATOMIC.LOAD» (@Inn.I64) (some (@sz.«%» ((32 : Nat)))) (x) (ao))) with
    | some v => some (v, s)
    | none => none
  | _ => none

def pinstr.b254_23 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    some ((@instr.«ATOMIC.STORE» (@Inn.I32) (none) (x) (ao) : instr), s)
  | _ => none

def pinstr.b254_24 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    some ((@instr.«ATOMIC.STORE» (@Inn.I64) (none) (x) (ao) : instr), s)
  | _ => none

def pinstr.b254_25 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    match (((okc_sz___ok_ ((8 : Nat)))) >>= fun _ => some (@instr.«ATOMIC.STORE» (@Inn.I32) (some (@sz.«%» ((8 : Nat)))) (x) (ao))) with
    | some v => some (v, s)
    | none => none
  | _ => none

def pinstr.b254_26 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    match (((okc_sz___ok_ ((16 : Nat)))) >>= fun _ => some (@instr.«ATOMIC.STORE» (@Inn.I32) (some (@sz.«%» ((16 : Nat)))) (x) (ao))) with
    | some v => some (v, s)
    | none => none
  | _ => none

def pinstr.b254_27 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    match (((okc_sz___ok_ ((8 : Nat)))) >>= fun _ => some (@instr.«ATOMIC.STORE» (@Inn.I64) (some (@sz.«%» ((8 : Nat)))) (x) (ao))) with
    | some v => some (v, s)
    | none => none
  | _ => none

def pinstr.b254_28 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    match (((okc_sz___ok_ ((16 : Nat)))) >>= fun _ => some (@instr.«ATOMIC.STORE» (@Inn.I64) (some (@sz.«%» ((16 : Nat)))) (x) (ao))) with
    | some v => some (v, s)
    | none => none
  | _ => none

def pinstr.b254_29 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    match (((okc_sz___ok_ ((32 : Nat)))) >>= fun _ => some (@instr.«ATOMIC.STORE» (@Inn.I64) (some (@sz.«%» ((32 : Nat)))) (x) (ao))) with
    | some v => some (v, s)
    | none => none
  | _ => none

def pinstr.b254_30 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    some ((@instr.«ATOMIC.RMW» (@Inn.I32) (none) (@atomicop.ADD) (x) (ao) : instr), s)
  | _ => none

def pinstr.b254_31 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    some ((@instr.«ATOMIC.RMW» (@Inn.I64) (none) (@atomicop.ADD) (x) (ao) : instr), s)
  | _ => none

def pinstr.b254_32 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    match (((okc_sz___ok_ ((8 : Nat)))) >>= fun _ => some (@instr.«ATOMIC.RMW» (@Inn.I32) (some (@sz.«%» ((8 : Nat)))) (@atomicop.ADD) (x) (ao))) with
    | some v => some (v, s)
    | none => none
  | _ => none

def pinstr.b254_33 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    match (((okc_sz___ok_ ((16 : Nat)))) >>= fun _ => some (@instr.«ATOMIC.RMW» (@Inn.I32) (some (@sz.«%» ((16 : Nat)))) (@atomicop.ADD) (x) (ao))) with
    | some v => some (v, s)
    | none => none
  | _ => none

def pinstr.b254_34 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    match (((okc_sz___ok_ ((8 : Nat)))) >>= fun _ => some (@instr.«ATOMIC.RMW» (@Inn.I64) (some (@sz.«%» ((8 : Nat)))) (@atomicop.ADD) (x) (ao))) with
    | some v => some (v, s)
    | none => none
  | _ => none

def pinstr.b254_35 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    match (((okc_sz___ok_ ((16 : Nat)))) >>= fun _ => some (@instr.«ATOMIC.RMW» (@Inn.I64) (some (@sz.«%» ((16 : Nat)))) (@atomicop.ADD) (x) (ao))) with
    | some v => some (v, s)
    | none => none
  | _ => none

def pinstr.b254_36 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    match (((okc_sz___ok_ ((32 : Nat)))) >>= fun _ => some (@instr.«ATOMIC.RMW» (@Inn.I64) (some (@sz.«%» ((32 : Nat)))) (@atomicop.ADD) (x) (ao))) with
    | some v => some (v, s)
    | none => none
  | _ => none

def pinstr.b254_37 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    some ((@instr.«ATOMIC.RMW» (@Inn.I32) (none) (@atomicop.SUB) (x) (ao) : instr), s)
  | _ => none

def pinstr.b254_38 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    some ((@instr.«ATOMIC.RMW» (@Inn.I64) (none) (@atomicop.SUB) (x) (ao) : instr), s)
  | _ => none

def pinstr.b254_39 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    match (((okc_sz___ok_ ((8 : Nat)))) >>= fun _ => some (@instr.«ATOMIC.RMW» (@Inn.I32) (some (@sz.«%» ((8 : Nat)))) (@atomicop.SUB) (x) (ao))) with
    | some v => some (v, s)
    | none => none
  | _ => none

def pinstr.b254_40 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    match (((okc_sz___ok_ ((16 : Nat)))) >>= fun _ => some (@instr.«ATOMIC.RMW» (@Inn.I32) (some (@sz.«%» ((16 : Nat)))) (@atomicop.SUB) (x) (ao))) with
    | some v => some (v, s)
    | none => none
  | _ => none

def pinstr.b254_41 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    match (((okc_sz___ok_ ((8 : Nat)))) >>= fun _ => some (@instr.«ATOMIC.RMW» (@Inn.I64) (some (@sz.«%» ((8 : Nat)))) (@atomicop.SUB) (x) (ao))) with
    | some v => some (v, s)
    | none => none
  | _ => none

def pinstr.b254_42 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    match (((okc_sz___ok_ ((16 : Nat)))) >>= fun _ => some (@instr.«ATOMIC.RMW» (@Inn.I64) (some (@sz.«%» ((16 : Nat)))) (@atomicop.SUB) (x) (ao))) with
    | some v => some (v, s)
    | none => none
  | _ => none

def pinstr.b254_43 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    match (((okc_sz___ok_ ((32 : Nat)))) >>= fun _ => some (@instr.«ATOMIC.RMW» (@Inn.I64) (some (@sz.«%» ((32 : Nat)))) (@atomicop.SUB) (x) (ao))) with
    | some v => some (v, s)
    | none => none
  | _ => none

def pinstr.b254_44 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    some ((@instr.«ATOMIC.RMW» (@Inn.I32) (none) (@atomicop.AND) (x) (ao) : instr), s)
  | _ => none

def pinstr.b254_45 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    some ((@instr.«ATOMIC.RMW» (@Inn.I64) (none) (@atomicop.AND) (x) (ao) : instr), s)
  | _ => none

def pinstr.b254_46 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    match (((okc_sz___ok_ ((8 : Nat)))) >>= fun _ => some (@instr.«ATOMIC.RMW» (@Inn.I32) (some (@sz.«%» ((8 : Nat)))) (@atomicop.AND) (x) (ao))) with
    | some v => some (v, s)
    | none => none
  | _ => none

def pinstr.b254_47 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    match (((okc_sz___ok_ ((16 : Nat)))) >>= fun _ => some (@instr.«ATOMIC.RMW» (@Inn.I32) (some (@sz.«%» ((16 : Nat)))) (@atomicop.AND) (x) (ao))) with
    | some v => some (v, s)
    | none => none
  | _ => none

def pinstr.b254_48 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    match (((okc_sz___ok_ ((8 : Nat)))) >>= fun _ => some (@instr.«ATOMIC.RMW» (@Inn.I64) (some (@sz.«%» ((8 : Nat)))) (@atomicop.AND) (x) (ao))) with
    | some v => some (v, s)
    | none => none
  | _ => none

def pinstr.b254_49 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    match (((okc_sz___ok_ ((16 : Nat)))) >>= fun _ => some (@instr.«ATOMIC.RMW» (@Inn.I64) (some (@sz.«%» ((16 : Nat)))) (@atomicop.AND) (x) (ao))) with
    | some v => some (v, s)
    | none => none
  | _ => none

def pinstr.b254_50 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    match (((okc_sz___ok_ ((32 : Nat)))) >>= fun _ => some (@instr.«ATOMIC.RMW» (@Inn.I64) (some (@sz.«%» ((32 : Nat)))) (@atomicop.AND) (x) (ao))) with
    | some v => some (v, s)
    | none => none
  | _ => none

def pinstr.b254_51 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    some ((@instr.«ATOMIC.RMW» (@Inn.I32) (none) (@atomicop.OR) (x) (ao) : instr), s)
  | _ => none

def pinstr.b254_52 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    some ((@instr.«ATOMIC.RMW» (@Inn.I64) (none) (@atomicop.OR) (x) (ao) : instr), s)
  | _ => none

def pinstr.b254_53 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    match (((okc_sz___ok_ ((8 : Nat)))) >>= fun _ => some (@instr.«ATOMIC.RMW» (@Inn.I32) (some (@sz.«%» ((8 : Nat)))) (@atomicop.OR) (x) (ao))) with
    | some v => some (v, s)
    | none => none
  | _ => none

def pinstr.b254_54 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    match (((okc_sz___ok_ ((16 : Nat)))) >>= fun _ => some (@instr.«ATOMIC.RMW» (@Inn.I32) (some (@sz.«%» ((16 : Nat)))) (@atomicop.OR) (x) (ao))) with
    | some v => some (v, s)
    | none => none
  | _ => none

def pinstr.b254_55 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    match (((okc_sz___ok_ ((8 : Nat)))) >>= fun _ => some (@instr.«ATOMIC.RMW» (@Inn.I64) (some (@sz.«%» ((8 : Nat)))) (@atomicop.OR) (x) (ao))) with
    | some v => some (v, s)
    | none => none
  | _ => none

def pinstr.b254_56 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    match (((okc_sz___ok_ ((16 : Nat)))) >>= fun _ => some (@instr.«ATOMIC.RMW» (@Inn.I64) (some (@sz.«%» ((16 : Nat)))) (@atomicop.OR) (x) (ao))) with
    | some v => some (v, s)
    | none => none
  | _ => none

def pinstr.b254_57 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    match (((okc_sz___ok_ ((32 : Nat)))) >>= fun _ => some (@instr.«ATOMIC.RMW» (@Inn.I64) (some (@sz.«%» ((32 : Nat)))) (@atomicop.OR) (x) (ao))) with
    | some v => some (v, s)
    | none => none
  | _ => none

def pinstr.b254_58 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    some ((@instr.«ATOMIC.RMW» (@Inn.I32) (none) (@atomicop.XOR) (x) (ao) : instr), s)
  | _ => none

def pinstr.b254_59 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    some ((@instr.«ATOMIC.RMW» (@Inn.I64) (none) (@atomicop.XOR) (x) (ao) : instr), s)
  | _ => none

def pinstr.b254_60 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    match (((okc_sz___ok_ ((8 : Nat)))) >>= fun _ => some (@instr.«ATOMIC.RMW» (@Inn.I32) (some (@sz.«%» ((8 : Nat)))) (@atomicop.XOR) (x) (ao))) with
    | some v => some (v, s)
    | none => none
  | _ => none

def pinstr.b254_61 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    match (((okc_sz___ok_ ((16 : Nat)))) >>= fun _ => some (@instr.«ATOMIC.RMW» (@Inn.I32) (some (@sz.«%» ((16 : Nat)))) (@atomicop.XOR) (x) (ao))) with
    | some v => some (v, s)
    | none => none
  | _ => none

def pinstr.b254_62 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    match (((okc_sz___ok_ ((8 : Nat)))) >>= fun _ => some (@instr.«ATOMIC.RMW» (@Inn.I64) (some (@sz.«%» ((8 : Nat)))) (@atomicop.XOR) (x) (ao))) with
    | some v => some (v, s)
    | none => none
  | _ => none

def pinstr.b254_63 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    match (((okc_sz___ok_ ((16 : Nat)))) >>= fun _ => some (@instr.«ATOMIC.RMW» (@Inn.I64) (some (@sz.«%» ((16 : Nat)))) (@atomicop.XOR) (x) (ao))) with
    | some v => some (v, s)
    | none => none
  | _ => none

def pinstr.b254_64 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    match (((okc_sz___ok_ ((32 : Nat)))) >>= fun _ => some (@instr.«ATOMIC.RMW» (@Inn.I64) (some (@sz.«%» ((32 : Nat)))) (@atomicop.XOR) (x) (ao))) with
    | some v => some (v, s)
    | none => none
  | _ => none

def pinstr.b254_65 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    some ((@instr.«ATOMIC.RMW» (@Inn.I32) (none) (@atomicop.XCHG) (x) (ao) : instr), s)
  | _ => none

def pinstr.b254_66 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    some ((@instr.«ATOMIC.RMW» (@Inn.I64) (none) (@atomicop.XCHG) (x) (ao) : instr), s)
  | _ => none

def pinstr.b254_67 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    match (((okc_sz___ok_ ((8 : Nat)))) >>= fun _ => some (@instr.«ATOMIC.RMW» (@Inn.I32) (some (@sz.«%» ((8 : Nat)))) (@atomicop.XCHG) (x) (ao))) with
    | some v => some (v, s)
    | none => none
  | _ => none

def pinstr.b254_68 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    match (((okc_sz___ok_ ((16 : Nat)))) >>= fun _ => some (@instr.«ATOMIC.RMW» (@Inn.I32) (some (@sz.«%» ((16 : Nat)))) (@atomicop.XCHG) (x) (ao))) with
    | some v => some (v, s)
    | none => none
  | _ => none

def pinstr.b254_69 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    match (((okc_sz___ok_ ((8 : Nat)))) >>= fun _ => some (@instr.«ATOMIC.RMW» (@Inn.I64) (some (@sz.«%» ((8 : Nat)))) (@atomicop.XCHG) (x) (ao))) with
    | some v => some (v, s)
    | none => none
  | _ => none

def pinstr.b254_70 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    match (((okc_sz___ok_ ((16 : Nat)))) >>= fun _ => some (@instr.«ATOMIC.RMW» (@Inn.I64) (some (@sz.«%» ((16 : Nat)))) (@atomicop.XCHG) (x) (ao))) with
    | some v => some (v, s)
    | none => none
  | _ => none

def pinstr.b254_71 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    match (((okc_sz___ok_ ((32 : Nat)))) >>= fun _ => some (@instr.«ATOMIC.RMW» (@Inn.I64) (some (@sz.«%» ((32 : Nat)))) (@atomicop.XCHG) (x) (ao))) with
    | some v => some (v, s)
    | none => none
  | _ => none

def pinstr.b254_72 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    some ((@instr.«ATOMIC.CMPXCHG» (@Inn.I32) (none) (x) (ao) : instr), s)
  | _ => none

def pinstr.b254_73 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    some ((@instr.«ATOMIC.CMPXCHG» (@Inn.I64) (none) (x) (ao) : instr), s)
  | _ => none

def pinstr.b254_74 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    match (((okc_sz___ok_ ((8 : Nat)))) >>= fun _ => some (@instr.«ATOMIC.CMPXCHG» (@Inn.I32) (some (@sz.«%» ((8 : Nat)))) (x) (ao))) with
    | some v => some (v, s)
    | none => none
  | _ => none

def pinstr.b254_75 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    match (((okc_sz___ok_ ((16 : Nat)))) >>= fun _ => some (@instr.«ATOMIC.CMPXCHG» (@Inn.I32) (some (@sz.«%» ((16 : Nat)))) (x) (ao))) with
    | some v => some (v, s)
    | none => none
  | _ => none

def pinstr.b254_76 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    match (((okc_sz___ok_ ((8 : Nat)))) >>= fun _ => some (@instr.«ATOMIC.CMPXCHG» (@Inn.I64) (some (@sz.«%» ((8 : Nat)))) (x) (ao))) with
    | some v => some (v, s)
    | none => none
  | _ => none

def pinstr.b254_77 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    match (((okc_sz___ok_ ((16 : Nat)))) >>= fun _ => some (@instr.«ATOMIC.CMPXCHG» (@Inn.I64) (some (@sz.«%» ((16 : Nat)))) (x) (ao))) with
    | some v => some (v, s)
    | none => none
  | _ => none

def pinstr.b254_78 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    match (((okc_sz___ok_ ((32 : Nat)))) >>= fun _ => some (@instr.«ATOMIC.CMPXCHG» (@Inn.I64) (some (@sz.«%» ((32 : Nat)))) (x) (ao))) with
    | some v => some (v, s)
    | none => none
  | _ => none

def pinstr.b208 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pheaptype g s with
  | some (ht, s) =>
    some ((@instr.«REF.NULL» (ht) : instr), s)
  | _ => none

def pinstr.b209 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.«REF.IS_NULL» : instr), s)

def pinstr.b210 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pfuncidx g s with
  | some (x, s) =>
    some ((@instr.«REF.FUNC» (x) : instr), s)
  | _ => none

def pinstr.b211 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.«REF.EQ» : instr), s)

def pinstr.b212 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.«REF.AS_NON_NULL» : instr), s)

def pinstr.b251_20 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pheaptype g s with
  | some (ht, s) =>
    some ((@instr.«REF.TEST» (@reftype.REF (none) (ht)) : instr), s)
  | _ => none

def pinstr.b251_21 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pheaptype g s with
  | some (ht, s) =>
    some ((@instr.«REF.TEST» (@reftype.REF (some (@null.NULL)) (ht)) : instr), s)
  | _ => none

def pinstr.b251_22 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pheaptype g s with
  | some (ht, s) =>
    some ((@instr.«REF.CAST» (@reftype.REF (none) (ht)) : instr), s)
  | _ => none

def pinstr.b251_23 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pheaptype g s with
  | some (ht, s) =>
    some ((@instr.«REF.CAST» (@reftype.REF (some (@null.NULL)) (ht)) : instr), s)
  | _ => none

def pinstr.b251_0 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ptypeidx g s with
  | some (x, s) =>
    some ((@instr.«STRUCT.NEW» (x) : instr), s)
  | _ => none

def pinstr.b251_1 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ptypeidx g s with
  | some (x, s) =>
    some ((@instr.«STRUCT.NEW_DEFAULT» (x) : instr), s)
  | _ => none

def pinstr.b251_2 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ptypeidx g s with
  | some (x, s) =>
    match pfieldidx g s with
    | some (i, s) =>
      some ((@instr.«STRUCT.GET» (none) (x) (i) : instr), s)
    | _ => none
  | _ => none

def pinstr.b251_3 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ptypeidx g s with
  | some (x, s) =>
    match pfieldidx g s with
    | some (i, s) =>
      some ((@instr.«STRUCT.GET» (some (@sx.S)) (x) (i) : instr), s)
    | _ => none
  | _ => none

def pinstr.b251_4 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ptypeidx g s with
  | some (x, s) =>
    match pfieldidx g s with
    | some (i, s) =>
      some ((@instr.«STRUCT.GET» (some (@sx.U)) (x) (i) : instr), s)
    | _ => none
  | _ => none

def pinstr.b251_5 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ptypeidx g s with
  | some (x, s) =>
    match pfieldidx g s with
    | some (i, s) =>
      some ((@instr.«STRUCT.SET» (x) (i) : instr), s)
    | _ => none
  | _ => none

def pinstr.b251_6 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ptypeidx g s with
  | some (x, s) =>
    some ((@instr.«ARRAY.NEW» (x) : instr), s)
  | _ => none

def pinstr.b251_7 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ptypeidx g s with
  | some (x, s) =>
    some ((@instr.«ARRAY.NEW_DEFAULT» (x) : instr), s)
  | _ => none

def pinstr.b251_8 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ptypeidx g s with
  | some (x, s) =>
    match pu32 g s with
    | some (@uN.«%» _ n', s) =>
      match (((okc_uN___ok_ ((32 : Nat)) (n'))) >>= fun _ => some (@instr.«ARRAY.NEW_FIXED» (x) (@uN.«%» ((32 : Nat)) (n')))) with
      | some v => some (v, s)
      | none => none
    | _ => none
  | _ => none

def pinstr.b251_9 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ptypeidx g s with
  | some (x, s) =>
    match pdataidx g s with
    | some (y, s) =>
      some ((@instr.«ARRAY.NEW_DATA» (x) (y) : instr), s)
    | _ => none
  | _ => none

def pinstr.b251_10 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ptypeidx g s with
  | some (x, s) =>
    match pelemidx g s with
    | some (y, s) =>
      some ((@instr.«ARRAY.NEW_ELEM» (x) (y) : instr), s)
    | _ => none
  | _ => none

def pinstr.b251_11 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ptypeidx g s with
  | some (x, s) =>
    some ((@instr.«ARRAY.GET» (none) (x) : instr), s)
  | _ => none

def pinstr.b251_12 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ptypeidx g s with
  | some (x, s) =>
    some ((@instr.«ARRAY.GET» (some (@sx.S)) (x) : instr), s)
  | _ => none

def pinstr.b251_13 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ptypeidx g s with
  | some (x, s) =>
    some ((@instr.«ARRAY.GET» (some (@sx.U)) (x) : instr), s)
  | _ => none

def pinstr.b251_14 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ptypeidx g s with
  | some (x, s) =>
    some ((@instr.«ARRAY.SET» (x) : instr), s)
  | _ => none

def pinstr.b251_15 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.«ARRAY.LEN» : instr), s)

def pinstr.b251_16 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ptypeidx g s with
  | some (x, s) =>
    some ((@instr.«ARRAY.FILL» (x) : instr), s)
  | _ => none

def pinstr.b251_17 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ptypeidx g s with
  | some (x_1, s) =>
    match ptypeidx g s with
    | some (x_2, s) =>
      some ((@instr.«ARRAY.COPY» (x_1) (x_2) : instr), s)
    | _ => none
  | _ => none

def pinstr.b251_18 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ptypeidx g s with
  | some (x, s) =>
    match pdataidx g s with
    | some (y, s) =>
      some ((@instr.«ARRAY.INIT_DATA» (x) (y) : instr), s)
    | _ => none
  | _ => none

def pinstr.b251_19 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ptypeidx g s with
  | some (x, s) =>
    match pelemidx g s with
    | some (y, s) =>
      some ((@instr.«ARRAY.INIT_ELEM» (x) (y) : instr), s)
    | _ => none
  | _ => none

def pinstr.b251_26 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.«ANY.CONVERT_EXTERN» : instr), s)

def pinstr.b251_27 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.«EXTERN.CONVERT_ANY» : instr), s)

def pinstr.b251_28 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.«REF.I31» : instr), s)

def pinstr.b251_29 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.«I31.GET» (@sx.S) : instr), s)

def pinstr.b251_30 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.«I31.GET» (@sx.U) : instr), s)

def pinstr.b65 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pi32 g s with
  | some (i, s) =>
    some ((@instr.CONST (@numtype.I32) (i) : instr), s)
  | _ => none

def pinstr.b66 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pi64 g s with
  | some (i, s) =>
    some ((@instr.CONST (@numtype.I64) (i) : instr), s)
  | _ => none

def pinstr.b67 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pf32 g s with
  | some (p, s) =>
    some ((@instr.CONST (@numtype.F32) (p) : instr), s)
  | _ => none

def pinstr.b68 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pf64 g s with
  | some (p, s) =>
    some ((@instr.CONST (@numtype.F64) (p) : instr), s)
  | _ => none

def pinstr.b69 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.TESTOP (@numtype.I32) (@testop_.inst0.EQZ (@Inn.I32)) : instr), s)

def pinstr.b70 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.RELOP (@numtype.I32) (@relop_.inst0.EQ (@Inn.I32)) : instr), s)

def pinstr.b71 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.RELOP (@numtype.I32) (@relop_.inst0.NE (@Inn.I32)) : instr), s)

def pinstr.b72 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.RELOP (@numtype.I32) (@relop_.inst0.LT (@Inn.I32) (@sx.S)) : instr), s)

def pinstr.b73 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.RELOP (@numtype.I32) (@relop_.inst0.LT (@Inn.I32) (@sx.U)) : instr), s)

def pinstr.b74 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.RELOP (@numtype.I32) (@relop_.inst0.GT (@Inn.I32) (@sx.S)) : instr), s)

def pinstr.b75 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.RELOP (@numtype.I32) (@relop_.inst0.GT (@Inn.I32) (@sx.U)) : instr), s)

def pinstr.b76 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.RELOP (@numtype.I32) (@relop_.inst0.LE (@Inn.I32) (@sx.S)) : instr), s)

def pinstr.b77 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.RELOP (@numtype.I32) (@relop_.inst0.LE (@Inn.I32) (@sx.U)) : instr), s)

def pinstr.b78 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.RELOP (@numtype.I32) (@relop_.inst0.GE (@Inn.I32) (@sx.S)) : instr), s)

def pinstr.b79 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.RELOP (@numtype.I32) (@relop_.inst0.GE (@Inn.I32) (@sx.U)) : instr), s)

def pinstr.b80 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.TESTOP (@numtype.I64) (@testop_.inst0.EQZ (@Inn.I64)) : instr), s)

def pinstr.b81 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.RELOP (@numtype.I64) (@relop_.inst0.EQ (@Inn.I64)) : instr), s)

def pinstr.b82 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.RELOP (@numtype.I64) (@relop_.inst0.NE (@Inn.I64)) : instr), s)

def pinstr.b83 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.RELOP (@numtype.I64) (@relop_.inst0.LT (@Inn.I64) (@sx.S)) : instr), s)

def pinstr.b84 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.RELOP (@numtype.I64) (@relop_.inst0.LT (@Inn.I64) (@sx.U)) : instr), s)

def pinstr.b85 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.RELOP (@numtype.I64) (@relop_.inst0.GT (@Inn.I64) (@sx.S)) : instr), s)

def pinstr.b86 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.RELOP (@numtype.I64) (@relop_.inst0.GT (@Inn.I64) (@sx.U)) : instr), s)

def pinstr.b87 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.RELOP (@numtype.I64) (@relop_.inst0.LE (@Inn.I64) (@sx.S)) : instr), s)

def pinstr.b88 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.RELOP (@numtype.I64) (@relop_.inst0.LE (@Inn.I64) (@sx.U)) : instr), s)

def pinstr.b89 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.RELOP (@numtype.I64) (@relop_.inst0.GE (@Inn.I64) (@sx.S)) : instr), s)

def pinstr.b90 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.RELOP (@numtype.I64) (@relop_.inst0.GE (@Inn.I64) (@sx.U)) : instr), s)

def pinstr.b91 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.RELOP (@numtype.F32) (@relop_.inst1.EQ (@Fnn.F32)) : instr), s)

def pinstr.b92 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.RELOP (@numtype.F32) (@relop_.inst1.NE (@Fnn.F32)) : instr), s)

def pinstr.b93 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.RELOP (@numtype.F32) (@relop_.inst1.LT (@Fnn.F32)) : instr), s)

def pinstr.b94 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.RELOP (@numtype.F32) (@relop_.inst1.GT (@Fnn.F32)) : instr), s)

def pinstr.b95 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.RELOP (@numtype.F32) (@relop_.inst1.LE (@Fnn.F32)) : instr), s)

def pinstr.b96 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.RELOP (@numtype.F32) (@relop_.inst1.GE (@Fnn.F32)) : instr), s)

def pinstr.b97 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.RELOP (@numtype.F64) (@relop_.inst1.EQ (@Fnn.F64)) : instr), s)

def pinstr.b98 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.RELOP (@numtype.F64) (@relop_.inst1.NE (@Fnn.F64)) : instr), s)

def pinstr.b99 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.RELOP (@numtype.F64) (@relop_.inst1.LT (@Fnn.F64)) : instr), s)

def pinstr.b100 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.RELOP (@numtype.F64) (@relop_.inst1.GT (@Fnn.F64)) : instr), s)

def pinstr.b101 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.RELOP (@numtype.F64) (@relop_.inst1.LE (@Fnn.F64)) : instr), s)

def pinstr.b102 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.RELOP (@numtype.F64) (@relop_.inst1.GE (@Fnn.F64)) : instr), s)

def pinstr.b103 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.UNOP (@numtype.I32) (@unop_.inst0.CLZ (@Inn.I32)) : instr), s)

def pinstr.b104 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.UNOP (@numtype.I32) (@unop_.inst0.CTZ (@Inn.I32)) : instr), s)

def pinstr.b105 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.UNOP (@numtype.I32) (@unop_.inst0.POPCNT (@Inn.I32)) : instr), s)

def pinstr.b106 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.BINOP (@numtype.I32) (@binop_.inst0.ADD (@Inn.I32)) : instr), s)

def pinstr.b107 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.BINOP (@numtype.I32) (@binop_.inst0.SUB (@Inn.I32)) : instr), s)

def pinstr.b108 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.BINOP (@numtype.I32) (@binop_.inst0.MUL (@Inn.I32)) : instr), s)

def pinstr.b109 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.BINOP (@numtype.I32) (@binop_.inst0.DIV (@Inn.I32) (@sx.S)) : instr), s)

def pinstr.b110 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.BINOP (@numtype.I32) (@binop_.inst0.DIV (@Inn.I32) (@sx.U)) : instr), s)

def pinstr.b111 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.BINOP (@numtype.I32) (@binop_.inst0.REM (@Inn.I32) (@sx.S)) : instr), s)

def pinstr.b112 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.BINOP (@numtype.I32) (@binop_.inst0.REM (@Inn.I32) (@sx.U)) : instr), s)

def pinstr.b113 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.BINOP (@numtype.I32) (@binop_.inst0.AND (@Inn.I32)) : instr), s)

def pinstr.b114 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.BINOP (@numtype.I32) (@binop_.inst0.OR (@Inn.I32)) : instr), s)

def pinstr.b115 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.BINOP (@numtype.I32) (@binop_.inst0.XOR (@Inn.I32)) : instr), s)

def pinstr.b116 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.BINOP (@numtype.I32) (@binop_.inst0.SHL (@Inn.I32)) : instr), s)

def pinstr.b117 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.BINOP (@numtype.I32) (@binop_.inst0.SHR (@Inn.I32) (@sx.S)) : instr), s)

def pinstr.b118 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.BINOP (@numtype.I32) (@binop_.inst0.SHR (@Inn.I32) (@sx.U)) : instr), s)

def pinstr.b119 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.BINOP (@numtype.I32) (@binop_.inst0.ROTL (@Inn.I32)) : instr), s)

def pinstr.b120 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.BINOP (@numtype.I32) (@binop_.inst0.ROTR (@Inn.I32)) : instr), s)

def pinstr.b121 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.UNOP (@numtype.I64) (@unop_.inst0.CLZ (@Inn.I64)) : instr), s)

def pinstr.b122 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.UNOP (@numtype.I64) (@unop_.inst0.CTZ (@Inn.I64)) : instr), s)

def pinstr.b123 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.UNOP (@numtype.I64) (@unop_.inst0.POPCNT (@Inn.I64)) : instr), s)

def pinstr.b192 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_sz___ok_ ((8 : Nat))) >>= fun _ => (okc_unop__inst0_EXTEND_ok_ (@Inn.I32) (@sz.«%» ((8 : Nat)))))) >>= fun _ => some (@instr.UNOP (@numtype.I32) (@unop_.inst0.EXTEND (@Inn.I32) (@sz.«%» ((8 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b193 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_sz___ok_ ((16 : Nat))) >>= fun _ => (okc_unop__inst0_EXTEND_ok_ (@Inn.I32) (@sz.«%» ((16 : Nat)))))) >>= fun _ => some (@instr.UNOP (@numtype.I32) (@unop_.inst0.EXTEND (@Inn.I32) (@sz.«%» ((16 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b194 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_sz___ok_ ((8 : Nat))) >>= fun _ => (okc_unop__inst0_EXTEND_ok_ (@Inn.I64) (@sz.«%» ((8 : Nat)))))) >>= fun _ => some (@instr.UNOP (@numtype.I64) (@unop_.inst0.EXTEND (@Inn.I64) (@sz.«%» ((8 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b195 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_sz___ok_ ((16 : Nat))) >>= fun _ => (okc_unop__inst0_EXTEND_ok_ (@Inn.I64) (@sz.«%» ((16 : Nat)))))) >>= fun _ => some (@instr.UNOP (@numtype.I64) (@unop_.inst0.EXTEND (@Inn.I64) (@sz.«%» ((16 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b196 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_sz___ok_ ((32 : Nat))) >>= fun _ => (okc_unop__inst0_EXTEND_ok_ (@Inn.I64) (@sz.«%» ((32 : Nat)))))) >>= fun _ => some (@instr.UNOP (@numtype.I64) (@unop_.inst0.EXTEND (@Inn.I64) (@sz.«%» ((32 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b124 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.BINOP (@numtype.I64) (@binop_.inst0.ADD (@Inn.I64)) : instr), s)

def pinstr.b125 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.BINOP (@numtype.I64) (@binop_.inst0.SUB (@Inn.I64)) : instr), s)

def pinstr.b126 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.BINOP (@numtype.I64) (@binop_.inst0.MUL (@Inn.I64)) : instr), s)

def pinstr.b127 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.BINOP (@numtype.I64) (@binop_.inst0.DIV (@Inn.I64) (@sx.S)) : instr), s)

def pinstr.b128 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.BINOP (@numtype.I64) (@binop_.inst0.DIV (@Inn.I64) (@sx.U)) : instr), s)

def pinstr.b129 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.BINOP (@numtype.I64) (@binop_.inst0.REM (@Inn.I64) (@sx.S)) : instr), s)

def pinstr.b130 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.BINOP (@numtype.I64) (@binop_.inst0.REM (@Inn.I64) (@sx.U)) : instr), s)

def pinstr.b131 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.BINOP (@numtype.I64) (@binop_.inst0.AND (@Inn.I64)) : instr), s)

def pinstr.b132 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.BINOP (@numtype.I64) (@binop_.inst0.OR (@Inn.I64)) : instr), s)

def pinstr.b133 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.BINOP (@numtype.I64) (@binop_.inst0.XOR (@Inn.I64)) : instr), s)

def pinstr.b134 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.BINOP (@numtype.I64) (@binop_.inst0.SHL (@Inn.I64)) : instr), s)

def pinstr.b135 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.BINOP (@numtype.I64) (@binop_.inst0.SHR (@Inn.I64) (@sx.S)) : instr), s)

def pinstr.b136 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.BINOP (@numtype.I64) (@binop_.inst0.SHR (@Inn.I64) (@sx.U)) : instr), s)

def pinstr.b137 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.BINOP (@numtype.I64) (@binop_.inst0.ROTL (@Inn.I64)) : instr), s)

def pinstr.b138 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.BINOP (@numtype.I64) (@binop_.inst0.ROTR (@Inn.I64)) : instr), s)

def pinstr.b139 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.UNOP (@numtype.F32) (@unop_.inst1.ABS (@Fnn.F32)) : instr), s)

def pinstr.b140 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.UNOP (@numtype.F32) (@unop_.inst1.NEG (@Fnn.F32)) : instr), s)

def pinstr.b141 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.UNOP (@numtype.F32) (@unop_.inst1.CEIL (@Fnn.F32)) : instr), s)

def pinstr.b142 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.UNOP (@numtype.F32) (@unop_.inst1.FLOOR (@Fnn.F32)) : instr), s)

def pinstr.b143 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.UNOP (@numtype.F32) (@unop_.inst1.TRUNC (@Fnn.F32)) : instr), s)

def pinstr.b144 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.UNOP (@numtype.F32) (@unop_.inst1.NEAREST (@Fnn.F32)) : instr), s)

def pinstr.b145 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.UNOP (@numtype.F32) (@unop_.inst1.SQRT (@Fnn.F32)) : instr), s)

def pinstr.b146 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.BINOP (@numtype.F32) (@binop_.inst1.ADD (@Fnn.F32)) : instr), s)

def pinstr.b147 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.BINOP (@numtype.F32) (@binop_.inst1.SUB (@Fnn.F32)) : instr), s)

def pinstr.b148 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.BINOP (@numtype.F32) (@binop_.inst1.MUL (@Fnn.F32)) : instr), s)

def pinstr.b149 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.BINOP (@numtype.F32) (@binop_.inst1.DIV (@Fnn.F32)) : instr), s)

def pinstr.b150 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.BINOP (@numtype.F32) (@binop_.inst1.MIN (@Fnn.F32)) : instr), s)

def pinstr.b151 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.BINOP (@numtype.F32) (@binop_.inst1.MAX (@Fnn.F32)) : instr), s)

def pinstr.b152 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.BINOP (@numtype.F32) (@binop_.inst1.COPYSIGN (@Fnn.F32)) : instr), s)

def pinstr.b153 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.UNOP (@numtype.F64) (@unop_.inst1.ABS (@Fnn.F64)) : instr), s)

def pinstr.b154 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.UNOP (@numtype.F64) (@unop_.inst1.NEG (@Fnn.F64)) : instr), s)

def pinstr.b155 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.UNOP (@numtype.F64) (@unop_.inst1.CEIL (@Fnn.F64)) : instr), s)

def pinstr.b156 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.UNOP (@numtype.F64) (@unop_.inst1.FLOOR (@Fnn.F64)) : instr), s)

def pinstr.b157 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.UNOP (@numtype.F64) (@unop_.inst1.TRUNC (@Fnn.F64)) : instr), s)

def pinstr.b158 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.UNOP (@numtype.F64) (@unop_.inst1.NEAREST (@Fnn.F64)) : instr), s)

def pinstr.b159 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.UNOP (@numtype.F64) (@unop_.inst1.SQRT (@Fnn.F64)) : instr), s)

def pinstr.b160 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.BINOP (@numtype.F64) (@binop_.inst1.ADD (@Fnn.F64)) : instr), s)

def pinstr.b161 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.BINOP (@numtype.F64) (@binop_.inst1.SUB (@Fnn.F64)) : instr), s)

def pinstr.b162 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.BINOP (@numtype.F64) (@binop_.inst1.MUL (@Fnn.F64)) : instr), s)

def pinstr.b163 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.BINOP (@numtype.F64) (@binop_.inst1.DIV (@Fnn.F64)) : instr), s)

def pinstr.b164 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.BINOP (@numtype.F64) (@binop_.inst1.MIN (@Fnn.F64)) : instr), s)

def pinstr.b165 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.BINOP (@numtype.F64) (@binop_.inst1.MAX (@Fnn.F64)) : instr), s)

def pinstr.b166 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.BINOP (@numtype.F64) (@binop_.inst1.COPYSIGN (@Fnn.F64)) : instr), s)

def pinstr.b167 (pi : P instr) (g : Nat) : P instr := fun s =>
  match (((okc_cvtop___inst0_WRAP_ok_ (@Inn.I64) (@Inn.I32))) >>= fun _ => some (@instr.CVTOP (@numtype.I32) (@numtype.I64) (@cvtop__.inst0.WRAP (@Inn.I64) (@Inn.I32)))) with
  | some v => some (v, s)
  | none => none

def pinstr.b168 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.CVTOP (@numtype.I32) (@numtype.F32) (@cvtop__.inst2.TRUNC (@Fnn.F32) (@Inn.I32) (@sx.S)) : instr), s)

def pinstr.b169 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.CVTOP (@numtype.I32) (@numtype.F32) (@cvtop__.inst2.TRUNC (@Fnn.F32) (@Inn.I32) (@sx.U)) : instr), s)

def pinstr.b170 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.CVTOP (@numtype.I32) (@numtype.F64) (@cvtop__.inst2.TRUNC (@Fnn.F64) (@Inn.I32) (@sx.S)) : instr), s)

def pinstr.b171 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.CVTOP (@numtype.I32) (@numtype.F64) (@cvtop__.inst2.TRUNC (@Fnn.F64) (@Inn.I32) (@sx.U)) : instr), s)

def pinstr.b172 (pi : P instr) (g : Nat) : P instr := fun s =>
  match (((okc_cvtop___inst0_EXTEND_ok_ (@Inn.I32) (@Inn.I64) (@sx.S))) >>= fun _ => some (@instr.CVTOP (@numtype.I64) (@numtype.I32) (@cvtop__.inst0.EXTEND (@Inn.I32) (@Inn.I64) (@sx.S)))) with
  | some v => some (v, s)
  | none => none

def pinstr.b173 (pi : P instr) (g : Nat) : P instr := fun s =>
  match (((okc_cvtop___inst0_EXTEND_ok_ (@Inn.I32) (@Inn.I64) (@sx.U))) >>= fun _ => some (@instr.CVTOP (@numtype.I64) (@numtype.I32) (@cvtop__.inst0.EXTEND (@Inn.I32) (@Inn.I64) (@sx.U)))) with
  | some v => some (v, s)
  | none => none

def pinstr.b174 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.CVTOP (@numtype.I64) (@numtype.F32) (@cvtop__.inst2.TRUNC (@Fnn.F32) (@Inn.I64) (@sx.S)) : instr), s)

def pinstr.b175 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.CVTOP (@numtype.I64) (@numtype.F32) (@cvtop__.inst2.TRUNC (@Fnn.F32) (@Inn.I64) (@sx.U)) : instr), s)

def pinstr.b176 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.CVTOP (@numtype.I64) (@numtype.F64) (@cvtop__.inst2.TRUNC (@Fnn.F64) (@Inn.I64) (@sx.S)) : instr), s)

def pinstr.b177 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.CVTOP (@numtype.I64) (@numtype.F64) (@cvtop__.inst2.TRUNC (@Fnn.F64) (@Inn.I64) (@sx.U)) : instr), s)

def pinstr.b178 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.CVTOP (@numtype.F32) (@numtype.I32) (@cvtop__.inst1.CONVERT (@Inn.I32) (@Fnn.F32) (@sx.S)) : instr), s)

def pinstr.b179 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.CVTOP (@numtype.F32) (@numtype.I32) (@cvtop__.inst1.CONVERT (@Inn.I32) (@Fnn.F32) (@sx.U)) : instr), s)

def pinstr.b180 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.CVTOP (@numtype.F32) (@numtype.I64) (@cvtop__.inst1.CONVERT (@Inn.I64) (@Fnn.F32) (@sx.S)) : instr), s)

def pinstr.b181 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.CVTOP (@numtype.F32) (@numtype.I64) (@cvtop__.inst1.CONVERT (@Inn.I64) (@Fnn.F32) (@sx.U)) : instr), s)

def pinstr.b182 (pi : P instr) (g : Nat) : P instr := fun s =>
  match (((okc_cvtop___inst3_DEMOTE_ok_ (@Fnn.F64) (@Fnn.F32))) >>= fun _ => some (@instr.CVTOP (@numtype.F32) (@numtype.F64) (@cvtop__.inst3.DEMOTE (@Fnn.F64) (@Fnn.F32)))) with
  | some v => some (v, s)
  | none => none

def pinstr.b183 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.CVTOP (@numtype.F64) (@numtype.I32) (@cvtop__.inst1.CONVERT (@Inn.I32) (@Fnn.F64) (@sx.S)) : instr), s)

def pinstr.b184 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.CVTOP (@numtype.F64) (@numtype.I32) (@cvtop__.inst1.CONVERT (@Inn.I32) (@Fnn.F64) (@sx.U)) : instr), s)

def pinstr.b185 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.CVTOP (@numtype.F64) (@numtype.I64) (@cvtop__.inst1.CONVERT (@Inn.I64) (@Fnn.F64) (@sx.S)) : instr), s)

def pinstr.b186 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.CVTOP (@numtype.F64) (@numtype.I64) (@cvtop__.inst1.CONVERT (@Inn.I64) (@Fnn.F64) (@sx.U)) : instr), s)

def pinstr.b187 (pi : P instr) (g : Nat) : P instr := fun s =>
  match (((okc_cvtop___inst3_PROMOTE_ok_ (@Fnn.F32) (@Fnn.F64))) >>= fun _ => some (@instr.CVTOP (@numtype.F64) (@numtype.F32) (@cvtop__.inst3.PROMOTE (@Fnn.F32) (@Fnn.F64)))) with
  | some v => some (v, s)
  | none => none

def pinstr.b188 (pi : P instr) (g : Nat) : P instr := fun s =>
  match (((okc_cvtop___inst2_REINTERPRET_ok_ (@Fnn.F32) (@Inn.I32))) >>= fun _ => some (@instr.CVTOP (@numtype.I32) (@numtype.F32) (@cvtop__.inst2.REINTERPRET (@Fnn.F32) (@Inn.I32)))) with
  | some v => some (v, s)
  | none => none

def pinstr.b189 (pi : P instr) (g : Nat) : P instr := fun s =>
  match (((okc_cvtop___inst2_REINTERPRET_ok_ (@Fnn.F64) (@Inn.I64))) >>= fun _ => some (@instr.CVTOP (@numtype.I64) (@numtype.F64) (@cvtop__.inst2.REINTERPRET (@Fnn.F64) (@Inn.I64)))) with
  | some v => some (v, s)
  | none => none

def pinstr.b190 (pi : P instr) (g : Nat) : P instr := fun s =>
  match (((okc_cvtop___inst1_REINTERPRET_ok_ (@Inn.I32) (@Fnn.F32))) >>= fun _ => some (@instr.CVTOP (@numtype.F32) (@numtype.I32) (@cvtop__.inst1.REINTERPRET (@Inn.I32) (@Fnn.F32)))) with
  | some v => some (v, s)
  | none => none

def pinstr.b191 (pi : P instr) (g : Nat) : P instr := fun s =>
  match (((okc_cvtop___inst1_REINTERPRET_ok_ (@Inn.I64) (@Fnn.F64))) >>= fun _ => some (@instr.CVTOP (@numtype.F64) (@numtype.I64) (@cvtop__.inst1.REINTERPRET (@Inn.I64) (@Fnn.F64)))) with
  | some v => some (v, s)
  | none => none

def pinstr.b252_0 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.CVTOP (@numtype.I32) (@numtype.F32) (@cvtop__.inst2.TRUNC_SAT (@Fnn.F32) (@Inn.I32) (@sx.S)) : instr), s)

def pinstr.b252_1 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.CVTOP (@numtype.I32) (@numtype.F32) (@cvtop__.inst2.TRUNC_SAT (@Fnn.F32) (@Inn.I32) (@sx.U)) : instr), s)

def pinstr.b252_2 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.CVTOP (@numtype.I32) (@numtype.F64) (@cvtop__.inst2.TRUNC_SAT (@Fnn.F64) (@Inn.I32) (@sx.S)) : instr), s)

def pinstr.b252_3 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.CVTOP (@numtype.I32) (@numtype.F64) (@cvtop__.inst2.TRUNC_SAT (@Fnn.F64) (@Inn.I32) (@sx.U)) : instr), s)

def pinstr.b252_4 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.CVTOP (@numtype.I64) (@numtype.F32) (@cvtop__.inst2.TRUNC_SAT (@Fnn.F32) (@Inn.I64) (@sx.S)) : instr), s)

def pinstr.b252_5 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.CVTOP (@numtype.I64) (@numtype.F32) (@cvtop__.inst2.TRUNC_SAT (@Fnn.F32) (@Inn.I64) (@sx.U)) : instr), s)

def pinstr.b252_6 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.CVTOP (@numtype.I64) (@numtype.F64) (@cvtop__.inst2.TRUNC_SAT (@Fnn.F64) (@Inn.I64) (@sx.S)) : instr), s)

def pinstr.b252_7 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.CVTOP (@numtype.I64) (@numtype.F64) (@cvtop__.inst2.TRUNC_SAT (@Fnn.F64) (@Inn.I64) (@sx.U)) : instr), s)

def pinstr.b253_0 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    some ((@instr.VLOAD (@vectype.V128) (none) (x) (ao) : instr), s)
  | _ => none

def pinstr.b253_1 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    match ((((okc_sz___ok_ ((8 : Nat))) >>= fun _ => (okc_dim___ok_ ((8 : Nat))) >>= fun _ => (okc_vloadop__SHAPE_X____ok_ (@vectype.V128) (@sz.«%» ((8 : Nat))) (@dim.«%» ((8 : Nat))) (@sx.S)))) >>= fun _ => some (@instr.VLOAD (@vectype.V128) (some (@vloadop_.«SHAPE%X%_%» (@vectype.V128) (@sz.«%» ((8 : Nat))) (@dim.«%» ((8 : Nat))) (@sx.S))) (x) (ao))) with
    | some v => some (v, s)
    | none => none
  | _ => none

def pinstr.b253_2 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    match ((((okc_sz___ok_ ((8 : Nat))) >>= fun _ => (okc_dim___ok_ ((8 : Nat))) >>= fun _ => (okc_vloadop__SHAPE_X____ok_ (@vectype.V128) (@sz.«%» ((8 : Nat))) (@dim.«%» ((8 : Nat))) (@sx.U)))) >>= fun _ => some (@instr.VLOAD (@vectype.V128) (some (@vloadop_.«SHAPE%X%_%» (@vectype.V128) (@sz.«%» ((8 : Nat))) (@dim.«%» ((8 : Nat))) (@sx.U))) (x) (ao))) with
    | some v => some (v, s)
    | none => none
  | _ => none

def pinstr.b253_3 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    match ((((okc_sz___ok_ ((16 : Nat))) >>= fun _ => (okc_dim___ok_ ((4 : Nat))) >>= fun _ => (okc_vloadop__SHAPE_X____ok_ (@vectype.V128) (@sz.«%» ((16 : Nat))) (@dim.«%» ((4 : Nat))) (@sx.S)))) >>= fun _ => some (@instr.VLOAD (@vectype.V128) (some (@vloadop_.«SHAPE%X%_%» (@vectype.V128) (@sz.«%» ((16 : Nat))) (@dim.«%» ((4 : Nat))) (@sx.S))) (x) (ao))) with
    | some v => some (v, s)
    | none => none
  | _ => none

def pinstr.b253_4 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    match ((((okc_sz___ok_ ((16 : Nat))) >>= fun _ => (okc_dim___ok_ ((4 : Nat))) >>= fun _ => (okc_vloadop__SHAPE_X____ok_ (@vectype.V128) (@sz.«%» ((16 : Nat))) (@dim.«%» ((4 : Nat))) (@sx.U)))) >>= fun _ => some (@instr.VLOAD (@vectype.V128) (some (@vloadop_.«SHAPE%X%_%» (@vectype.V128) (@sz.«%» ((16 : Nat))) (@dim.«%» ((4 : Nat))) (@sx.U))) (x) (ao))) with
    | some v => some (v, s)
    | none => none
  | _ => none

def pinstr.b253_5 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    match ((((okc_sz___ok_ ((32 : Nat))) >>= fun _ => (okc_dim___ok_ ((2 : Nat))) >>= fun _ => (okc_vloadop__SHAPE_X____ok_ (@vectype.V128) (@sz.«%» ((32 : Nat))) (@dim.«%» ((2 : Nat))) (@sx.S)))) >>= fun _ => some (@instr.VLOAD (@vectype.V128) (some (@vloadop_.«SHAPE%X%_%» (@vectype.V128) (@sz.«%» ((32 : Nat))) (@dim.«%» ((2 : Nat))) (@sx.S))) (x) (ao))) with
    | some v => some (v, s)
    | none => none
  | _ => none

def pinstr.b253_6 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    match ((((okc_sz___ok_ ((32 : Nat))) >>= fun _ => (okc_dim___ok_ ((2 : Nat))) >>= fun _ => (okc_vloadop__SHAPE_X____ok_ (@vectype.V128) (@sz.«%» ((32 : Nat))) (@dim.«%» ((2 : Nat))) (@sx.U)))) >>= fun _ => some (@instr.VLOAD (@vectype.V128) (some (@vloadop_.«SHAPE%X%_%» (@vectype.V128) (@sz.«%» ((32 : Nat))) (@dim.«%» ((2 : Nat))) (@sx.U))) (x) (ao))) with
    | some v => some (v, s)
    | none => none
  | _ => none

def pinstr.b253_7 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    match ((((okc_sz___ok_ ((8 : Nat))))) >>= fun _ => some (@instr.VLOAD (@vectype.V128) (some (@vloadop_.SPLAT (@vectype.V128) (@sz.«%» ((8 : Nat))))) (x) (ao))) with
    | some v => some (v, s)
    | none => none
  | _ => none

def pinstr.b253_8 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    match ((((okc_sz___ok_ ((16 : Nat))))) >>= fun _ => some (@instr.VLOAD (@vectype.V128) (some (@vloadop_.SPLAT (@vectype.V128) (@sz.«%» ((16 : Nat))))) (x) (ao))) with
    | some v => some (v, s)
    | none => none
  | _ => none

def pinstr.b253_9 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    match ((((okc_sz___ok_ ((32 : Nat))))) >>= fun _ => some (@instr.VLOAD (@vectype.V128) (some (@vloadop_.SPLAT (@vectype.V128) (@sz.«%» ((32 : Nat))))) (x) (ao))) with
    | some v => some (v, s)
    | none => none
  | _ => none

def pinstr.b253_10 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    match ((((okc_sz___ok_ ((64 : Nat))))) >>= fun _ => some (@instr.VLOAD (@vectype.V128) (some (@vloadop_.SPLAT (@vectype.V128) (@sz.«%» ((64 : Nat))))) (x) (ao))) with
    | some v => some (v, s)
    | none => none
  | _ => none

def pinstr.b253_11 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    some ((@instr.VSTORE (@vectype.V128) (x) (ao) : instr), s)
  | _ => none

def pinstr.b253_84 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    match planeidx g s with
    | some (i, s) =>
      match (((okc_sz___ok_ ((8 : Nat)))) >>= fun _ => some (@instr.VLOAD_LANE (@vectype.V128) (@sz.«%» ((8 : Nat))) (x) (ao) (i))) with
      | some v => some (v, s)
      | none => none
    | _ => none
  | _ => none

def pinstr.b253_85 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    match planeidx g s with
    | some (i, s) =>
      match (((okc_sz___ok_ ((16 : Nat)))) >>= fun _ => some (@instr.VLOAD_LANE (@vectype.V128) (@sz.«%» ((16 : Nat))) (x) (ao) (i))) with
      | some v => some (v, s)
      | none => none
    | _ => none
  | _ => none

def pinstr.b253_86 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    match planeidx g s with
    | some (i, s) =>
      match (((okc_sz___ok_ ((32 : Nat)))) >>= fun _ => some (@instr.VLOAD_LANE (@vectype.V128) (@sz.«%» ((32 : Nat))) (x) (ao) (i))) with
      | some v => some (v, s)
      | none => none
    | _ => none
  | _ => none

def pinstr.b253_87 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    match planeidx g s with
    | some (i, s) =>
      match (((okc_sz___ok_ ((64 : Nat)))) >>= fun _ => some (@instr.VLOAD_LANE (@vectype.V128) (@sz.«%» ((64 : Nat))) (x) (ao) (i))) with
      | some v => some (v, s)
      | none => none
    | _ => none
  | _ => none

def pinstr.b253_88 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    match planeidx g s with
    | some (i, s) =>
      match (((okc_sz___ok_ ((8 : Nat)))) >>= fun _ => some (@instr.VSTORE_LANE (@vectype.V128) (@sz.«%» ((8 : Nat))) (x) (ao) (i))) with
      | some v => some (v, s)
      | none => none
    | _ => none
  | _ => none

def pinstr.b253_89 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    match planeidx g s with
    | some (i, s) =>
      match (((okc_sz___ok_ ((16 : Nat)))) >>= fun _ => some (@instr.VSTORE_LANE (@vectype.V128) (@sz.«%» ((16 : Nat))) (x) (ao) (i))) with
      | some v => some (v, s)
      | none => none
    | _ => none
  | _ => none

def pinstr.b253_90 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    match planeidx g s with
    | some (i, s) =>
      match (((okc_sz___ok_ ((32 : Nat)))) >>= fun _ => some (@instr.VSTORE_LANE (@vectype.V128) (@sz.«%» ((32 : Nat))) (x) (ao) (i))) with
      | some v => some (v, s)
      | none => none
    | _ => none
  | _ => none

def pinstr.b253_91 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    match planeidx g s with
    | some (i, s) =>
      match (((okc_sz___ok_ ((64 : Nat)))) >>= fun _ => some (@instr.VSTORE_LANE (@vectype.V128) (@sz.«%» ((64 : Nat))) (x) (ao) (i))) with
      | some v => some (v, s)
      | none => none
    | _ => none
  | _ => none

def pinstr.b253_92 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    match ((((okc_sz___ok_ ((32 : Nat))) >>= fun _ => (okc_vloadop__ZERO_ok_ (@vectype.V128) (@sz.«%» ((32 : Nat)))))) >>= fun _ => some (@instr.VLOAD (@vectype.V128) (some (@vloadop_.ZERO (@vectype.V128) (@sz.«%» ((32 : Nat))))) (x) (ao))) with
    | some v => some (v, s)
    | none => none
  | _ => none

def pinstr.b253_93 (pi : P instr) (g : Nat) : P instr := fun s =>
  match pmemarg g s with
  | some ((x, ao), s) =>
    match ((((okc_sz___ok_ ((64 : Nat))) >>= fun _ => (okc_vloadop__ZERO_ok_ (@vectype.V128) (@sz.«%» ((64 : Nat)))))) >>= fun _ => some (@instr.VLOAD (@vectype.V128) (some (@vloadop_.ZERO (@vectype.V128) (@sz.«%» ((64 : Nat))))) (x) (ao))) with
    | some v => some (v, s)
    | none => none
  | _ => none

def pinstr.b253_12 (pi : P instr) (g : Nat) : P instr := fun s =>
  match some 16 with
  | some c =>
    match prep (fun f => pbyteF f) g c s with
    | some («b*», s) =>
      match ((((((if List.length («b*») = (16 : Nat) then some () else none)) >>= fun _ => invIB ((128 : Nat)) («b*»)) >>= fun v13 => some (v13)) >>= fun v14 => some (@instr.VCONST (@vectype.V128) (v14))) >>= fun v15 => some (v15)) with
      | some v => some (v, s)
      | none => none
    | _ => none
  | _ => none

def pinstr.b253_13 (pi : P instr) (g : Nat) : P instr := fun s =>
  match prep (fun f => planeidx f) g 16 s with
  | some (v12, s) =>
    let «l*» : List labelidx := v12.map (fun y => match y with | uN.«%» t => uN.«%» t)
    match (((((okc_dim___ok_ ((16 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I8) (@dim.«%» ((16 : Nat))))) >>= fun _ => (bshapeOk (@shape.«%X%» (@lanetype.I8) (@dim.«%» ((16 : Nat)))))) >>= fun _ => (((List.mapM (fun l => (okc_uN___ok_ ((8 : Nat)) (((match l with | uN.«%» x0 => x0)))) >>= fun _ => some (@uN.«%» ((8 : Nat)) (((match l with | uN.«%» x0 => x0))))) («l*»)) >>= fun v15 => ((if List.length (v15) = (16 : Nat) then some () else none)) >>= fun _ => some (v15)) >>= fun v16 => some (v16)) >>= fun v17 => (vshuffleOk (@bshape.«%» (@shape.«%X%» (@lanetype.I8) (@dim.«%» ((16 : Nat))))) (v17)) >>= fun _ => some (@instr.VSHUFFLE (@bshape.«%» (@shape.«%X%» (@lanetype.I8) (@dim.«%» ((16 : Nat))))) (v17))) >>= fun v18 => some (v18)) with
    | some v => some (v, s)
    | none => none
  | _ => none

def pinstr.b253_14 (pi : P instr) (g : Nat) : P instr := fun s =>
  match (((((okc_dim___ok_ ((16 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I8) (@dim.«%» ((16 : Nat))))) >>= fun _ => (bshapeOk (@shape.«%X%» (@lanetype.I8) (@dim.«%» ((16 : Nat))))))) >>= fun _ => some (@instr.VSWIZZLOP (@bshape.«%» (@shape.«%X%» (@lanetype.I8) (@dim.«%» ((16 : Nat))))) (@vswizzlop_.inst0.SWIZZLE (@dim.«%» ((16 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_256 (pi : P instr) (g : Nat) : P instr := fun s =>
  match (((((okc_dim___ok_ ((16 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I8) (@dim.«%» ((16 : Nat))))) >>= fun _ => (bshapeOk (@shape.«%X%» (@lanetype.I8) (@dim.«%» ((16 : Nat))))))) >>= fun _ => some (@instr.VSWIZZLOP (@bshape.«%» (@shape.«%X%» (@lanetype.I8) (@dim.«%» ((16 : Nat))))) (@vswizzlop_.inst0.RELAXED_SWIZZLE (@dim.«%» ((16 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_15 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((16 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I8) (@dim.«%» ((16 : Nat)))))) >>= fun _ => some (@instr.VSPLAT (@shape.«%X%» (@lanetype.I8) (@dim.«%» ((16 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_16 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((8 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I16) (@dim.«%» ((8 : Nat)))))) >>= fun _ => some (@instr.VSPLAT (@shape.«%X%» (@lanetype.I16) (@dim.«%» ((8 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_17 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((4 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I32) (@dim.«%» ((4 : Nat)))))) >>= fun _ => some (@instr.VSPLAT (@shape.«%X%» (@lanetype.I32) (@dim.«%» ((4 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_18 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((2 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I64) (@dim.«%» ((2 : Nat)))))) >>= fun _ => some (@instr.VSPLAT (@shape.«%X%» (@lanetype.I64) (@dim.«%» ((2 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_19 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((4 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.F32) (@dim.«%» ((4 : Nat)))))) >>= fun _ => some (@instr.VSPLAT (@shape.«%X%» (@lanetype.F32) (@dim.«%» ((4 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_20 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((2 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.F64) (@dim.«%» ((2 : Nat)))))) >>= fun _ => some (@instr.VSPLAT (@shape.«%X%» (@lanetype.F64) (@dim.«%» ((2 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_21 (pi : P instr) (g : Nat) : P instr := fun s =>
  match planeidx g s with
  | some (@uN.«%» _ t_l, s) =>
    let l : labelidx := .«%» t_l
    match ((((okc_dim___ok_ ((16 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I8) (@dim.«%» ((16 : Nat))))) >>= fun _ => (okc_uN___ok_ ((8 : Nat)) (((match l with | uN.«%» x0 => x0)))) >>= fun _ => (vextractOk (@shape.«%X%» (@lanetype.I8) (@dim.«%» ((16 : Nat)))) (some (@sx.S)) (@uN.«%» ((8 : Nat)) (((match l with | uN.«%» x0 => x0)))))) >>= fun _ => some (@instr.VEXTRACT_LANE (@shape.«%X%» (@lanetype.I8) (@dim.«%» ((16 : Nat)))) (some (@sx.S)) (@uN.«%» ((8 : Nat)) (((match l with | uN.«%» x0 => x0)))))) with
    | some v => some (v, s)
    | none => none
  | _ => none

def pinstr.b253_22 (pi : P instr) (g : Nat) : P instr := fun s =>
  match planeidx g s with
  | some (@uN.«%» _ t_l, s) =>
    let l : labelidx := .«%» t_l
    match ((((okc_dim___ok_ ((16 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I8) (@dim.«%» ((16 : Nat))))) >>= fun _ => (okc_uN___ok_ ((8 : Nat)) (((match l with | uN.«%» x0 => x0)))) >>= fun _ => (vextractOk (@shape.«%X%» (@lanetype.I8) (@dim.«%» ((16 : Nat)))) (some (@sx.U)) (@uN.«%» ((8 : Nat)) (((match l with | uN.«%» x0 => x0)))))) >>= fun _ => some (@instr.VEXTRACT_LANE (@shape.«%X%» (@lanetype.I8) (@dim.«%» ((16 : Nat)))) (some (@sx.U)) (@uN.«%» ((8 : Nat)) (((match l with | uN.«%» x0 => x0)))))) with
    | some v => some (v, s)
    | none => none
  | _ => none

def pinstr.b253_23 (pi : P instr) (g : Nat) : P instr := fun s =>
  match planeidx g s with
  | some (@uN.«%» _ t_l, s) =>
    let l : labelidx := .«%» t_l
    match ((((okc_dim___ok_ ((16 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I8) (@dim.«%» ((16 : Nat))))) >>= fun _ => (okc_uN___ok_ ((8 : Nat)) (((match l with | uN.«%» x0 => x0))))) >>= fun _ => some (@instr.VREPLACE_LANE (@shape.«%X%» (@lanetype.I8) (@dim.«%» ((16 : Nat)))) (@uN.«%» ((8 : Nat)) (((match l with | uN.«%» x0 => x0)))))) with
    | some v => some (v, s)
    | none => none
  | _ => none

def pinstr.b253_24 (pi : P instr) (g : Nat) : P instr := fun s =>
  match planeidx g s with
  | some (@uN.«%» _ t_l, s) =>
    let l : labelidx := .«%» t_l
    match ((((okc_dim___ok_ ((8 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I16) (@dim.«%» ((8 : Nat))))) >>= fun _ => (okc_uN___ok_ ((8 : Nat)) (((match l with | uN.«%» x0 => x0)))) >>= fun _ => (vextractOk (@shape.«%X%» (@lanetype.I16) (@dim.«%» ((8 : Nat)))) (some (@sx.S)) (@uN.«%» ((8 : Nat)) (((match l with | uN.«%» x0 => x0)))))) >>= fun _ => some (@instr.VEXTRACT_LANE (@shape.«%X%» (@lanetype.I16) (@dim.«%» ((8 : Nat)))) (some (@sx.S)) (@uN.«%» ((8 : Nat)) (((match l with | uN.«%» x0 => x0)))))) with
    | some v => some (v, s)
    | none => none
  | _ => none

def pinstr.b253_25 (pi : P instr) (g : Nat) : P instr := fun s =>
  match planeidx g s with
  | some (@uN.«%» _ t_l, s) =>
    let l : labelidx := .«%» t_l
    match ((((okc_dim___ok_ ((8 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I16) (@dim.«%» ((8 : Nat))))) >>= fun _ => (okc_uN___ok_ ((8 : Nat)) (((match l with | uN.«%» x0 => x0)))) >>= fun _ => (vextractOk (@shape.«%X%» (@lanetype.I16) (@dim.«%» ((8 : Nat)))) (some (@sx.U)) (@uN.«%» ((8 : Nat)) (((match l with | uN.«%» x0 => x0)))))) >>= fun _ => some (@instr.VEXTRACT_LANE (@shape.«%X%» (@lanetype.I16) (@dim.«%» ((8 : Nat)))) (some (@sx.U)) (@uN.«%» ((8 : Nat)) (((match l with | uN.«%» x0 => x0)))))) with
    | some v => some (v, s)
    | none => none
  | _ => none

def pinstr.b253_26 (pi : P instr) (g : Nat) : P instr := fun s =>
  match planeidx g s with
  | some (@uN.«%» _ t_l, s) =>
    let l : labelidx := .«%» t_l
    match ((((okc_dim___ok_ ((8 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I16) (@dim.«%» ((8 : Nat))))) >>= fun _ => (okc_uN___ok_ ((8 : Nat)) (((match l with | uN.«%» x0 => x0))))) >>= fun _ => some (@instr.VREPLACE_LANE (@shape.«%X%» (@lanetype.I16) (@dim.«%» ((8 : Nat)))) (@uN.«%» ((8 : Nat)) (((match l with | uN.«%» x0 => x0)))))) with
    | some v => some (v, s)
    | none => none
  | _ => none

def pinstr.b253_27 (pi : P instr) (g : Nat) : P instr := fun s =>
  match planeidx g s with
  | some (@uN.«%» _ t_l, s) =>
    let l : labelidx := .«%» t_l
    match ((((okc_dim___ok_ ((4 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I32) (@dim.«%» ((4 : Nat))))) >>= fun _ => (okc_uN___ok_ ((8 : Nat)) (((match l with | uN.«%» x0 => x0)))) >>= fun _ => (vextractOk (@shape.«%X%» (@lanetype.I32) (@dim.«%» ((4 : Nat)))) (none) (@uN.«%» ((8 : Nat)) (((match l with | uN.«%» x0 => x0)))))) >>= fun _ => some (@instr.VEXTRACT_LANE (@shape.«%X%» (@lanetype.I32) (@dim.«%» ((4 : Nat)))) (none) (@uN.«%» ((8 : Nat)) (((match l with | uN.«%» x0 => x0)))))) with
    | some v => some (v, s)
    | none => none
  | _ => none

def pinstr.b253_28 (pi : P instr) (g : Nat) : P instr := fun s =>
  match planeidx g s with
  | some (@uN.«%» _ t_l, s) =>
    let l : labelidx := .«%» t_l
    match ((((okc_dim___ok_ ((4 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I32) (@dim.«%» ((4 : Nat))))) >>= fun _ => (okc_uN___ok_ ((8 : Nat)) (((match l with | uN.«%» x0 => x0))))) >>= fun _ => some (@instr.VREPLACE_LANE (@shape.«%X%» (@lanetype.I32) (@dim.«%» ((4 : Nat)))) (@uN.«%» ((8 : Nat)) (((match l with | uN.«%» x0 => x0)))))) with
    | some v => some (v, s)
    | none => none
  | _ => none

def pinstr.b253_29 (pi : P instr) (g : Nat) : P instr := fun s =>
  match planeidx g s with
  | some (@uN.«%» _ t_l, s) =>
    let l : labelidx := .«%» t_l
    match ((((okc_dim___ok_ ((2 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I64) (@dim.«%» ((2 : Nat))))) >>= fun _ => (okc_uN___ok_ ((8 : Nat)) (((match l with | uN.«%» x0 => x0)))) >>= fun _ => (vextractOk (@shape.«%X%» (@lanetype.I64) (@dim.«%» ((2 : Nat)))) (none) (@uN.«%» ((8 : Nat)) (((match l with | uN.«%» x0 => x0)))))) >>= fun _ => some (@instr.VEXTRACT_LANE (@shape.«%X%» (@lanetype.I64) (@dim.«%» ((2 : Nat)))) (none) (@uN.«%» ((8 : Nat)) (((match l with | uN.«%» x0 => x0)))))) with
    | some v => some (v, s)
    | none => none
  | _ => none

def pinstr.b253_30 (pi : P instr) (g : Nat) : P instr := fun s =>
  match planeidx g s with
  | some (@uN.«%» _ t_l, s) =>
    let l : labelidx := .«%» t_l
    match ((((okc_dim___ok_ ((2 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I64) (@dim.«%» ((2 : Nat))))) >>= fun _ => (okc_uN___ok_ ((8 : Nat)) (((match l with | uN.«%» x0 => x0))))) >>= fun _ => some (@instr.VREPLACE_LANE (@shape.«%X%» (@lanetype.I64) (@dim.«%» ((2 : Nat)))) (@uN.«%» ((8 : Nat)) (((match l with | uN.«%» x0 => x0)))))) with
    | some v => some (v, s)
    | none => none
  | _ => none

def pinstr.b253_31 (pi : P instr) (g : Nat) : P instr := fun s =>
  match planeidx g s with
  | some (@uN.«%» _ t_l, s) =>
    let l : labelidx := .«%» t_l
    match ((((okc_dim___ok_ ((4 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.F32) (@dim.«%» ((4 : Nat))))) >>= fun _ => (okc_uN___ok_ ((8 : Nat)) (((match l with | uN.«%» x0 => x0)))) >>= fun _ => (vextractOk (@shape.«%X%» (@lanetype.F32) (@dim.«%» ((4 : Nat)))) (none) (@uN.«%» ((8 : Nat)) (((match l with | uN.«%» x0 => x0)))))) >>= fun _ => some (@instr.VEXTRACT_LANE (@shape.«%X%» (@lanetype.F32) (@dim.«%» ((4 : Nat)))) (none) (@uN.«%» ((8 : Nat)) (((match l with | uN.«%» x0 => x0)))))) with
    | some v => some (v, s)
    | none => none
  | _ => none

def pinstr.b253_32 (pi : P instr) (g : Nat) : P instr := fun s =>
  match planeidx g s with
  | some (@uN.«%» _ t_l, s) =>
    let l : labelidx := .«%» t_l
    match ((((okc_dim___ok_ ((4 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.F32) (@dim.«%» ((4 : Nat))))) >>= fun _ => (okc_uN___ok_ ((8 : Nat)) (((match l with | uN.«%» x0 => x0))))) >>= fun _ => some (@instr.VREPLACE_LANE (@shape.«%X%» (@lanetype.F32) (@dim.«%» ((4 : Nat)))) (@uN.«%» ((8 : Nat)) (((match l with | uN.«%» x0 => x0)))))) with
    | some v => some (v, s)
    | none => none
  | _ => none

def pinstr.b253_33 (pi : P instr) (g : Nat) : P instr := fun s =>
  match planeidx g s with
  | some (@uN.«%» _ t_l, s) =>
    let l : labelidx := .«%» t_l
    match ((((okc_dim___ok_ ((2 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.F64) (@dim.«%» ((2 : Nat))))) >>= fun _ => (okc_uN___ok_ ((8 : Nat)) (((match l with | uN.«%» x0 => x0)))) >>= fun _ => (vextractOk (@shape.«%X%» (@lanetype.F64) (@dim.«%» ((2 : Nat)))) (none) (@uN.«%» ((8 : Nat)) (((match l with | uN.«%» x0 => x0)))))) >>= fun _ => some (@instr.VEXTRACT_LANE (@shape.«%X%» (@lanetype.F64) (@dim.«%» ((2 : Nat)))) (none) (@uN.«%» ((8 : Nat)) (((match l with | uN.«%» x0 => x0)))))) with
    | some v => some (v, s)
    | none => none
  | _ => none

def pinstr.b253_34 (pi : P instr) (g : Nat) : P instr := fun s =>
  match planeidx g s with
  | some (@uN.«%» _ t_l, s) =>
    let l : labelidx := .«%» t_l
    match ((((okc_dim___ok_ ((2 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.F64) (@dim.«%» ((2 : Nat))))) >>= fun _ => (okc_uN___ok_ ((8 : Nat)) (((match l with | uN.«%» x0 => x0))))) >>= fun _ => some (@instr.VREPLACE_LANE (@shape.«%X%» (@lanetype.F64) (@dim.«%» ((2 : Nat)))) (@uN.«%» ((8 : Nat)) (((match l with | uN.«%» x0 => x0)))))) with
    | some v => some (v, s)
    | none => none
  | _ => none

def pinstr.b253_35 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((16 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I8) (@dim.«%» ((16 : Nat)))))) >>= fun _ => some (@instr.VRELOP (@shape.«%X%» (@lanetype.I8) (@dim.«%» ((16 : Nat)))) (@vrelop_.inst0.EQ (@Jnn.I8) (@dim.«%» ((16 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_36 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((16 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I8) (@dim.«%» ((16 : Nat)))))) >>= fun _ => some (@instr.VRELOP (@shape.«%X%» (@lanetype.I8) (@dim.«%» ((16 : Nat)))) (@vrelop_.inst0.NE (@Jnn.I8) (@dim.«%» ((16 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_37 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((16 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I8) (@dim.«%» ((16 : Nat))))) >>= fun _ => (okc_vrelop__inst0_LT_ok_ (@Jnn.I8) (@dim.«%» ((16 : Nat))) (@sx.S))) >>= fun _ => some (@instr.VRELOP (@shape.«%X%» (@lanetype.I8) (@dim.«%» ((16 : Nat)))) (@vrelop_.inst0.LT (@Jnn.I8) (@dim.«%» ((16 : Nat))) (@sx.S)))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_38 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((16 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I8) (@dim.«%» ((16 : Nat))))) >>= fun _ => (okc_vrelop__inst0_LT_ok_ (@Jnn.I8) (@dim.«%» ((16 : Nat))) (@sx.U))) >>= fun _ => some (@instr.VRELOP (@shape.«%X%» (@lanetype.I8) (@dim.«%» ((16 : Nat)))) (@vrelop_.inst0.LT (@Jnn.I8) (@dim.«%» ((16 : Nat))) (@sx.U)))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_39 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((16 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I8) (@dim.«%» ((16 : Nat))))) >>= fun _ => (okc_vrelop__inst0_GT_ok_ (@Jnn.I8) (@dim.«%» ((16 : Nat))) (@sx.S))) >>= fun _ => some (@instr.VRELOP (@shape.«%X%» (@lanetype.I8) (@dim.«%» ((16 : Nat)))) (@vrelop_.inst0.GT (@Jnn.I8) (@dim.«%» ((16 : Nat))) (@sx.S)))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_40 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((16 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I8) (@dim.«%» ((16 : Nat))))) >>= fun _ => (okc_vrelop__inst0_GT_ok_ (@Jnn.I8) (@dim.«%» ((16 : Nat))) (@sx.U))) >>= fun _ => some (@instr.VRELOP (@shape.«%X%» (@lanetype.I8) (@dim.«%» ((16 : Nat)))) (@vrelop_.inst0.GT (@Jnn.I8) (@dim.«%» ((16 : Nat))) (@sx.U)))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_41 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((16 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I8) (@dim.«%» ((16 : Nat))))) >>= fun _ => (okc_vrelop__inst0_LE_ok_ (@Jnn.I8) (@dim.«%» ((16 : Nat))) (@sx.S))) >>= fun _ => some (@instr.VRELOP (@shape.«%X%» (@lanetype.I8) (@dim.«%» ((16 : Nat)))) (@vrelop_.inst0.LE (@Jnn.I8) (@dim.«%» ((16 : Nat))) (@sx.S)))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_42 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((16 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I8) (@dim.«%» ((16 : Nat))))) >>= fun _ => (okc_vrelop__inst0_LE_ok_ (@Jnn.I8) (@dim.«%» ((16 : Nat))) (@sx.U))) >>= fun _ => some (@instr.VRELOP (@shape.«%X%» (@lanetype.I8) (@dim.«%» ((16 : Nat)))) (@vrelop_.inst0.LE (@Jnn.I8) (@dim.«%» ((16 : Nat))) (@sx.U)))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_43 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((16 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I8) (@dim.«%» ((16 : Nat))))) >>= fun _ => (okc_vrelop__inst0_GE_ok_ (@Jnn.I8) (@dim.«%» ((16 : Nat))) (@sx.S))) >>= fun _ => some (@instr.VRELOP (@shape.«%X%» (@lanetype.I8) (@dim.«%» ((16 : Nat)))) (@vrelop_.inst0.GE (@Jnn.I8) (@dim.«%» ((16 : Nat))) (@sx.S)))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_44 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((16 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I8) (@dim.«%» ((16 : Nat))))) >>= fun _ => (okc_vrelop__inst0_GE_ok_ (@Jnn.I8) (@dim.«%» ((16 : Nat))) (@sx.U))) >>= fun _ => some (@instr.VRELOP (@shape.«%X%» (@lanetype.I8) (@dim.«%» ((16 : Nat)))) (@vrelop_.inst0.GE (@Jnn.I8) (@dim.«%» ((16 : Nat))) (@sx.U)))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_45 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((8 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I16) (@dim.«%» ((8 : Nat)))))) >>= fun _ => some (@instr.VRELOP (@shape.«%X%» (@lanetype.I16) (@dim.«%» ((8 : Nat)))) (@vrelop_.inst0.EQ (@Jnn.I16) (@dim.«%» ((8 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_46 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((8 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I16) (@dim.«%» ((8 : Nat)))))) >>= fun _ => some (@instr.VRELOP (@shape.«%X%» (@lanetype.I16) (@dim.«%» ((8 : Nat)))) (@vrelop_.inst0.NE (@Jnn.I16) (@dim.«%» ((8 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_47 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((8 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I16) (@dim.«%» ((8 : Nat))))) >>= fun _ => (okc_vrelop__inst0_LT_ok_ (@Jnn.I16) (@dim.«%» ((8 : Nat))) (@sx.S))) >>= fun _ => some (@instr.VRELOP (@shape.«%X%» (@lanetype.I16) (@dim.«%» ((8 : Nat)))) (@vrelop_.inst0.LT (@Jnn.I16) (@dim.«%» ((8 : Nat))) (@sx.S)))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_48 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((8 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I16) (@dim.«%» ((8 : Nat))))) >>= fun _ => (okc_vrelop__inst0_LT_ok_ (@Jnn.I16) (@dim.«%» ((8 : Nat))) (@sx.U))) >>= fun _ => some (@instr.VRELOP (@shape.«%X%» (@lanetype.I16) (@dim.«%» ((8 : Nat)))) (@vrelop_.inst0.LT (@Jnn.I16) (@dim.«%» ((8 : Nat))) (@sx.U)))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_49 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((8 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I16) (@dim.«%» ((8 : Nat))))) >>= fun _ => (okc_vrelop__inst0_GT_ok_ (@Jnn.I16) (@dim.«%» ((8 : Nat))) (@sx.S))) >>= fun _ => some (@instr.VRELOP (@shape.«%X%» (@lanetype.I16) (@dim.«%» ((8 : Nat)))) (@vrelop_.inst0.GT (@Jnn.I16) (@dim.«%» ((8 : Nat))) (@sx.S)))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_50 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((8 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I16) (@dim.«%» ((8 : Nat))))) >>= fun _ => (okc_vrelop__inst0_GT_ok_ (@Jnn.I16) (@dim.«%» ((8 : Nat))) (@sx.U))) >>= fun _ => some (@instr.VRELOP (@shape.«%X%» (@lanetype.I16) (@dim.«%» ((8 : Nat)))) (@vrelop_.inst0.GT (@Jnn.I16) (@dim.«%» ((8 : Nat))) (@sx.U)))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_51 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((8 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I16) (@dim.«%» ((8 : Nat))))) >>= fun _ => (okc_vrelop__inst0_LE_ok_ (@Jnn.I16) (@dim.«%» ((8 : Nat))) (@sx.S))) >>= fun _ => some (@instr.VRELOP (@shape.«%X%» (@lanetype.I16) (@dim.«%» ((8 : Nat)))) (@vrelop_.inst0.LE (@Jnn.I16) (@dim.«%» ((8 : Nat))) (@sx.S)))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_52 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((8 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I16) (@dim.«%» ((8 : Nat))))) >>= fun _ => (okc_vrelop__inst0_LE_ok_ (@Jnn.I16) (@dim.«%» ((8 : Nat))) (@sx.U))) >>= fun _ => some (@instr.VRELOP (@shape.«%X%» (@lanetype.I16) (@dim.«%» ((8 : Nat)))) (@vrelop_.inst0.LE (@Jnn.I16) (@dim.«%» ((8 : Nat))) (@sx.U)))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_53 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((8 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I16) (@dim.«%» ((8 : Nat))))) >>= fun _ => (okc_vrelop__inst0_GE_ok_ (@Jnn.I16) (@dim.«%» ((8 : Nat))) (@sx.S))) >>= fun _ => some (@instr.VRELOP (@shape.«%X%» (@lanetype.I16) (@dim.«%» ((8 : Nat)))) (@vrelop_.inst0.GE (@Jnn.I16) (@dim.«%» ((8 : Nat))) (@sx.S)))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_54 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((8 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I16) (@dim.«%» ((8 : Nat))))) >>= fun _ => (okc_vrelop__inst0_GE_ok_ (@Jnn.I16) (@dim.«%» ((8 : Nat))) (@sx.U))) >>= fun _ => some (@instr.VRELOP (@shape.«%X%» (@lanetype.I16) (@dim.«%» ((8 : Nat)))) (@vrelop_.inst0.GE (@Jnn.I16) (@dim.«%» ((8 : Nat))) (@sx.U)))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_55 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((4 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I32) (@dim.«%» ((4 : Nat)))))) >>= fun _ => some (@instr.VRELOP (@shape.«%X%» (@lanetype.I32) (@dim.«%» ((4 : Nat)))) (@vrelop_.inst0.EQ (@Jnn.I32) (@dim.«%» ((4 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_56 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((4 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I32) (@dim.«%» ((4 : Nat)))))) >>= fun _ => some (@instr.VRELOP (@shape.«%X%» (@lanetype.I32) (@dim.«%» ((4 : Nat)))) (@vrelop_.inst0.NE (@Jnn.I32) (@dim.«%» ((4 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_57 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((4 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I32) (@dim.«%» ((4 : Nat))))) >>= fun _ => (okc_vrelop__inst0_LT_ok_ (@Jnn.I32) (@dim.«%» ((4 : Nat))) (@sx.S))) >>= fun _ => some (@instr.VRELOP (@shape.«%X%» (@lanetype.I32) (@dim.«%» ((4 : Nat)))) (@vrelop_.inst0.LT (@Jnn.I32) (@dim.«%» ((4 : Nat))) (@sx.S)))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_58 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((4 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I32) (@dim.«%» ((4 : Nat))))) >>= fun _ => (okc_vrelop__inst0_LT_ok_ (@Jnn.I32) (@dim.«%» ((4 : Nat))) (@sx.U))) >>= fun _ => some (@instr.VRELOP (@shape.«%X%» (@lanetype.I32) (@dim.«%» ((4 : Nat)))) (@vrelop_.inst0.LT (@Jnn.I32) (@dim.«%» ((4 : Nat))) (@sx.U)))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_59 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((4 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I32) (@dim.«%» ((4 : Nat))))) >>= fun _ => (okc_vrelop__inst0_GT_ok_ (@Jnn.I32) (@dim.«%» ((4 : Nat))) (@sx.S))) >>= fun _ => some (@instr.VRELOP (@shape.«%X%» (@lanetype.I32) (@dim.«%» ((4 : Nat)))) (@vrelop_.inst0.GT (@Jnn.I32) (@dim.«%» ((4 : Nat))) (@sx.S)))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_60 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((4 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I32) (@dim.«%» ((4 : Nat))))) >>= fun _ => (okc_vrelop__inst0_GT_ok_ (@Jnn.I32) (@dim.«%» ((4 : Nat))) (@sx.U))) >>= fun _ => some (@instr.VRELOP (@shape.«%X%» (@lanetype.I32) (@dim.«%» ((4 : Nat)))) (@vrelop_.inst0.GT (@Jnn.I32) (@dim.«%» ((4 : Nat))) (@sx.U)))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_61 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((4 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I32) (@dim.«%» ((4 : Nat))))) >>= fun _ => (okc_vrelop__inst0_LE_ok_ (@Jnn.I32) (@dim.«%» ((4 : Nat))) (@sx.S))) >>= fun _ => some (@instr.VRELOP (@shape.«%X%» (@lanetype.I32) (@dim.«%» ((4 : Nat)))) (@vrelop_.inst0.LE (@Jnn.I32) (@dim.«%» ((4 : Nat))) (@sx.S)))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_62 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((4 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I32) (@dim.«%» ((4 : Nat))))) >>= fun _ => (okc_vrelop__inst0_LE_ok_ (@Jnn.I32) (@dim.«%» ((4 : Nat))) (@sx.U))) >>= fun _ => some (@instr.VRELOP (@shape.«%X%» (@lanetype.I32) (@dim.«%» ((4 : Nat)))) (@vrelop_.inst0.LE (@Jnn.I32) (@dim.«%» ((4 : Nat))) (@sx.U)))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_63 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((4 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I32) (@dim.«%» ((4 : Nat))))) >>= fun _ => (okc_vrelop__inst0_GE_ok_ (@Jnn.I32) (@dim.«%» ((4 : Nat))) (@sx.S))) >>= fun _ => some (@instr.VRELOP (@shape.«%X%» (@lanetype.I32) (@dim.«%» ((4 : Nat)))) (@vrelop_.inst0.GE (@Jnn.I32) (@dim.«%» ((4 : Nat))) (@sx.S)))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_64 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((4 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I32) (@dim.«%» ((4 : Nat))))) >>= fun _ => (okc_vrelop__inst0_GE_ok_ (@Jnn.I32) (@dim.«%» ((4 : Nat))) (@sx.U))) >>= fun _ => some (@instr.VRELOP (@shape.«%X%» (@lanetype.I32) (@dim.«%» ((4 : Nat)))) (@vrelop_.inst0.GE (@Jnn.I32) (@dim.«%» ((4 : Nat))) (@sx.U)))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_65 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((4 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.F32) (@dim.«%» ((4 : Nat)))))) >>= fun _ => some (@instr.VRELOP (@shape.«%X%» (@lanetype.F32) (@dim.«%» ((4 : Nat)))) (@vrelop_.inst1.EQ (@Fnn.F32) (@dim.«%» ((4 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_66 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((4 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.F32) (@dim.«%» ((4 : Nat)))))) >>= fun _ => some (@instr.VRELOP (@shape.«%X%» (@lanetype.F32) (@dim.«%» ((4 : Nat)))) (@vrelop_.inst1.NE (@Fnn.F32) (@dim.«%» ((4 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_67 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((4 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.F32) (@dim.«%» ((4 : Nat)))))) >>= fun _ => some (@instr.VRELOP (@shape.«%X%» (@lanetype.F32) (@dim.«%» ((4 : Nat)))) (@vrelop_.inst1.LT (@Fnn.F32) (@dim.«%» ((4 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_68 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((4 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.F32) (@dim.«%» ((4 : Nat)))))) >>= fun _ => some (@instr.VRELOP (@shape.«%X%» (@lanetype.F32) (@dim.«%» ((4 : Nat)))) (@vrelop_.inst1.GT (@Fnn.F32) (@dim.«%» ((4 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_69 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((4 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.F32) (@dim.«%» ((4 : Nat)))))) >>= fun _ => some (@instr.VRELOP (@shape.«%X%» (@lanetype.F32) (@dim.«%» ((4 : Nat)))) (@vrelop_.inst1.LE (@Fnn.F32) (@dim.«%» ((4 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_70 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((4 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.F32) (@dim.«%» ((4 : Nat)))))) >>= fun _ => some (@instr.VRELOP (@shape.«%X%» (@lanetype.F32) (@dim.«%» ((4 : Nat)))) (@vrelop_.inst1.GE (@Fnn.F32) (@dim.«%» ((4 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_71 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((2 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.F64) (@dim.«%» ((2 : Nat)))))) >>= fun _ => some (@instr.VRELOP (@shape.«%X%» (@lanetype.F64) (@dim.«%» ((2 : Nat)))) (@vrelop_.inst1.EQ (@Fnn.F64) (@dim.«%» ((2 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_72 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((2 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.F64) (@dim.«%» ((2 : Nat)))))) >>= fun _ => some (@instr.VRELOP (@shape.«%X%» (@lanetype.F64) (@dim.«%» ((2 : Nat)))) (@vrelop_.inst1.NE (@Fnn.F64) (@dim.«%» ((2 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_73 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((2 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.F64) (@dim.«%» ((2 : Nat)))))) >>= fun _ => some (@instr.VRELOP (@shape.«%X%» (@lanetype.F64) (@dim.«%» ((2 : Nat)))) (@vrelop_.inst1.LT (@Fnn.F64) (@dim.«%» ((2 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_74 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((2 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.F64) (@dim.«%» ((2 : Nat)))))) >>= fun _ => some (@instr.VRELOP (@shape.«%X%» (@lanetype.F64) (@dim.«%» ((2 : Nat)))) (@vrelop_.inst1.GT (@Fnn.F64) (@dim.«%» ((2 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_75 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((2 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.F64) (@dim.«%» ((2 : Nat)))))) >>= fun _ => some (@instr.VRELOP (@shape.«%X%» (@lanetype.F64) (@dim.«%» ((2 : Nat)))) (@vrelop_.inst1.LE (@Fnn.F64) (@dim.«%» ((2 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_76 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((2 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.F64) (@dim.«%» ((2 : Nat)))))) >>= fun _ => some (@instr.VRELOP (@shape.«%X%» (@lanetype.F64) (@dim.«%» ((2 : Nat)))) (@vrelop_.inst1.GE (@Fnn.F64) (@dim.«%» ((2 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_77 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.VVUNOP (@vectype.V128) (@vvunop.NOT) : instr), s)

def pinstr.b253_78 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.VVBINOP (@vectype.V128) (@vvbinop.AND) : instr), s)

def pinstr.b253_79 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.VVBINOP (@vectype.V128) (@vvbinop.ANDNOT) : instr), s)

def pinstr.b253_80 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.VVBINOP (@vectype.V128) (@vvbinop.OR) : instr), s)

def pinstr.b253_81 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.VVBINOP (@vectype.V128) (@vvbinop.XOR) : instr), s)

def pinstr.b253_82 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.VVTERNOP (@vectype.V128) (@vvternop.BITSELECT) : instr), s)

def pinstr.b253_83 (pi : P instr) (g : Nat) : P instr := fun s =>
  some ((@instr.VVTESTOP (@vectype.V128) (@vvtestop.ANY_TRUE) : instr), s)

def pinstr.b253_96 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((16 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I8) (@dim.«%» ((16 : Nat)))))) >>= fun _ => some (@instr.VUNOP (@shape.«%X%» (@lanetype.I8) (@dim.«%» ((16 : Nat)))) (@vunop_.inst0.ABS (@Jnn.I8) (@dim.«%» ((16 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_97 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((16 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I8) (@dim.«%» ((16 : Nat)))))) >>= fun _ => some (@instr.VUNOP (@shape.«%X%» (@lanetype.I8) (@dim.«%» ((16 : Nat)))) (@vunop_.inst0.NEG (@Jnn.I8) (@dim.«%» ((16 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_98 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((16 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I8) (@dim.«%» ((16 : Nat))))) >>= fun _ => (okc_vunop__inst0_POPCNT_ok_ (@Jnn.I8) (@dim.«%» ((16 : Nat))))) >>= fun _ => some (@instr.VUNOP (@shape.«%X%» (@lanetype.I8) (@dim.«%» ((16 : Nat)))) (@vunop_.inst0.POPCNT (@Jnn.I8) (@dim.«%» ((16 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_99 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((16 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I8) (@dim.«%» ((16 : Nat)))))) >>= fun _ => some (@instr.VTESTOP (@shape.«%X%» (@lanetype.I8) (@dim.«%» ((16 : Nat)))) (@vtestop_.inst0.ALL_TRUE (@Jnn.I8) (@dim.«%» ((16 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_100 (pi : P instr) (g : Nat) : P instr := fun s =>
  match (((((okc_dim___ok_ ((16 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I8) (@dim.«%» ((16 : Nat))))) >>= fun _ => (ishapeOk (@shape.«%X%» (@lanetype.I8) (@dim.«%» ((16 : Nat))))))) >>= fun _ => some (@instr.VBITMASK (@ishape.«%» (@shape.«%X%» (@lanetype.I8) (@dim.«%» ((16 : Nat))))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_101 (pi : P instr) (g : Nat) : P instr := fun s =>
  match (((((okc_dim___ok_ ((16 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I8) (@dim.«%» ((16 : Nat))))) >>= fun _ => (ishapeOk (@shape.«%X%» (@lanetype.I8) (@dim.«%» ((16 : Nat)))))) >>= fun _ => (((okc_dim___ok_ ((8 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I16) (@dim.«%» ((8 : Nat))))) >>= fun _ => (ishapeOk (@shape.«%X%» (@lanetype.I16) (@dim.«%» ((8 : Nat)))))) >>= fun _ => (okc_instr_VNARROW_ok_ (@ishape.«%» (@shape.«%X%» (@lanetype.I8) (@dim.«%» ((16 : Nat))))) (@ishape.«%» (@shape.«%X%» (@lanetype.I16) (@dim.«%» ((8 : Nat))))) (@sx.S))) >>= fun _ => some (@instr.VNARROW (@ishape.«%» (@shape.«%X%» (@lanetype.I8) (@dim.«%» ((16 : Nat))))) (@ishape.«%» (@shape.«%X%» (@lanetype.I16) (@dim.«%» ((8 : Nat))))) (@sx.S))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_102 (pi : P instr) (g : Nat) : P instr := fun s =>
  match (((((okc_dim___ok_ ((16 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I8) (@dim.«%» ((16 : Nat))))) >>= fun _ => (ishapeOk (@shape.«%X%» (@lanetype.I8) (@dim.«%» ((16 : Nat)))))) >>= fun _ => (((okc_dim___ok_ ((8 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I16) (@dim.«%» ((8 : Nat))))) >>= fun _ => (ishapeOk (@shape.«%X%» (@lanetype.I16) (@dim.«%» ((8 : Nat)))))) >>= fun _ => (okc_instr_VNARROW_ok_ (@ishape.«%» (@shape.«%X%» (@lanetype.I8) (@dim.«%» ((16 : Nat))))) (@ishape.«%» (@shape.«%X%» (@lanetype.I16) (@dim.«%» ((8 : Nat))))) (@sx.U))) >>= fun _ => some (@instr.VNARROW (@ishape.«%» (@shape.«%X%» (@lanetype.I8) (@dim.«%» ((16 : Nat))))) (@ishape.«%» (@shape.«%X%» (@lanetype.I16) (@dim.«%» ((8 : Nat))))) (@sx.U))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_107 (pi : P instr) (g : Nat) : P instr := fun s =>
  match (((((okc_dim___ok_ ((16 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I8) (@dim.«%» ((16 : Nat))))) >>= fun _ => (ishapeOk (@shape.«%X%» (@lanetype.I8) (@dim.«%» ((16 : Nat))))))) >>= fun _ => some (@instr.VSHIFTOP (@ishape.«%» (@shape.«%X%» (@lanetype.I8) (@dim.«%» ((16 : Nat))))) (@vshiftop_.inst0.SHL (@Jnn.I8) (@dim.«%» ((16 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_108 (pi : P instr) (g : Nat) : P instr := fun s =>
  match (((((okc_dim___ok_ ((16 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I8) (@dim.«%» ((16 : Nat))))) >>= fun _ => (ishapeOk (@shape.«%X%» (@lanetype.I8) (@dim.«%» ((16 : Nat))))))) >>= fun _ => some (@instr.VSHIFTOP (@ishape.«%» (@shape.«%X%» (@lanetype.I8) (@dim.«%» ((16 : Nat))))) (@vshiftop_.inst0.SHR (@Jnn.I8) (@dim.«%» ((16 : Nat))) (@sx.S)))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_109 (pi : P instr) (g : Nat) : P instr := fun s =>
  match (((((okc_dim___ok_ ((16 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I8) (@dim.«%» ((16 : Nat))))) >>= fun _ => (ishapeOk (@shape.«%X%» (@lanetype.I8) (@dim.«%» ((16 : Nat))))))) >>= fun _ => some (@instr.VSHIFTOP (@ishape.«%» (@shape.«%X%» (@lanetype.I8) (@dim.«%» ((16 : Nat))))) (@vshiftop_.inst0.SHR (@Jnn.I8) (@dim.«%» ((16 : Nat))) (@sx.U)))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_110 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((16 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I8) (@dim.«%» ((16 : Nat)))))) >>= fun _ => some (@instr.VBINOP (@shape.«%X%» (@lanetype.I8) (@dim.«%» ((16 : Nat)))) (@vbinop_.inst0.ADD (@Jnn.I8) (@dim.«%» ((16 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_111 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((16 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I8) (@dim.«%» ((16 : Nat))))) >>= fun _ => (okc_vbinop__inst0_ADD_SAT_ok_ (@Jnn.I8) (@dim.«%» ((16 : Nat))) (@sx.S))) >>= fun _ => some (@instr.VBINOP (@shape.«%X%» (@lanetype.I8) (@dim.«%» ((16 : Nat)))) (@vbinop_.inst0.ADD_SAT (@Jnn.I8) (@dim.«%» ((16 : Nat))) (@sx.S)))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_112 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((16 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I8) (@dim.«%» ((16 : Nat))))) >>= fun _ => (okc_vbinop__inst0_ADD_SAT_ok_ (@Jnn.I8) (@dim.«%» ((16 : Nat))) (@sx.U))) >>= fun _ => some (@instr.VBINOP (@shape.«%X%» (@lanetype.I8) (@dim.«%» ((16 : Nat)))) (@vbinop_.inst0.ADD_SAT (@Jnn.I8) (@dim.«%» ((16 : Nat))) (@sx.U)))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_113 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((16 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I8) (@dim.«%» ((16 : Nat)))))) >>= fun _ => some (@instr.VBINOP (@shape.«%X%» (@lanetype.I8) (@dim.«%» ((16 : Nat)))) (@vbinop_.inst0.SUB (@Jnn.I8) (@dim.«%» ((16 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_114 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((16 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I8) (@dim.«%» ((16 : Nat))))) >>= fun _ => (okc_vbinop__inst0_SUB_SAT_ok_ (@Jnn.I8) (@dim.«%» ((16 : Nat))) (@sx.S))) >>= fun _ => some (@instr.VBINOP (@shape.«%X%» (@lanetype.I8) (@dim.«%» ((16 : Nat)))) (@vbinop_.inst0.SUB_SAT (@Jnn.I8) (@dim.«%» ((16 : Nat))) (@sx.S)))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_115 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((16 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I8) (@dim.«%» ((16 : Nat))))) >>= fun _ => (okc_vbinop__inst0_SUB_SAT_ok_ (@Jnn.I8) (@dim.«%» ((16 : Nat))) (@sx.U))) >>= fun _ => some (@instr.VBINOP (@shape.«%X%» (@lanetype.I8) (@dim.«%» ((16 : Nat)))) (@vbinop_.inst0.SUB_SAT (@Jnn.I8) (@dim.«%» ((16 : Nat))) (@sx.U)))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_118 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((16 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I8) (@dim.«%» ((16 : Nat))))) >>= fun _ => (okc_vbinop__inst0_MIN_ok_ (@Jnn.I8) (@dim.«%» ((16 : Nat))) (@sx.S))) >>= fun _ => some (@instr.VBINOP (@shape.«%X%» (@lanetype.I8) (@dim.«%» ((16 : Nat)))) (@vbinop_.inst0.MIN (@Jnn.I8) (@dim.«%» ((16 : Nat))) (@sx.S)))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_119 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((16 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I8) (@dim.«%» ((16 : Nat))))) >>= fun _ => (okc_vbinop__inst0_MIN_ok_ (@Jnn.I8) (@dim.«%» ((16 : Nat))) (@sx.U))) >>= fun _ => some (@instr.VBINOP (@shape.«%X%» (@lanetype.I8) (@dim.«%» ((16 : Nat)))) (@vbinop_.inst0.MIN (@Jnn.I8) (@dim.«%» ((16 : Nat))) (@sx.U)))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_120 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((16 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I8) (@dim.«%» ((16 : Nat))))) >>= fun _ => (okc_vbinop__inst0_MAX_ok_ (@Jnn.I8) (@dim.«%» ((16 : Nat))) (@sx.S))) >>= fun _ => some (@instr.VBINOP (@shape.«%X%» (@lanetype.I8) (@dim.«%» ((16 : Nat)))) (@vbinop_.inst0.MAX (@Jnn.I8) (@dim.«%» ((16 : Nat))) (@sx.S)))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_121 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((16 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I8) (@dim.«%» ((16 : Nat))))) >>= fun _ => (okc_vbinop__inst0_MAX_ok_ (@Jnn.I8) (@dim.«%» ((16 : Nat))) (@sx.U))) >>= fun _ => some (@instr.VBINOP (@shape.«%X%» (@lanetype.I8) (@dim.«%» ((16 : Nat)))) (@vbinop_.inst0.MAX (@Jnn.I8) (@dim.«%» ((16 : Nat))) (@sx.U)))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_123 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((16 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I8) (@dim.«%» ((16 : Nat))))) >>= fun _ => (okc_vbinop__inst0_AVGRU_ok_ (@Jnn.I8) (@dim.«%» ((16 : Nat))))) >>= fun _ => some (@instr.VBINOP (@shape.«%X%» (@lanetype.I8) (@dim.«%» ((16 : Nat)))) (@vbinop_.inst0.AVGRU (@Jnn.I8) (@dim.«%» ((16 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_124 (pi : P instr) (g : Nat) : P instr := fun s =>
  match (((((okc_dim___ok_ ((8 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I16) (@dim.«%» ((8 : Nat))))) >>= fun _ => (ishapeOk (@shape.«%X%» (@lanetype.I16) (@dim.«%» ((8 : Nat)))))) >>= fun _ => (((okc_dim___ok_ ((16 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I8) (@dim.«%» ((16 : Nat))))) >>= fun _ => (ishapeOk (@shape.«%X%» (@lanetype.I8) (@dim.«%» ((16 : Nat)))))) >>= fun _ => (okc_vextunop___inst0_EXTADD_PAIRWISE_ok_ (@Jnn.I8) (@dim.«%» ((16 : Nat))) (@Jnn.I16) (@dim.«%» ((8 : Nat))) (@sx.S))) >>= fun _ => some (@instr.VEXTUNOP (@ishape.«%» (@shape.«%X%» (@lanetype.I16) (@dim.«%» ((8 : Nat))))) (@ishape.«%» (@shape.«%X%» (@lanetype.I8) (@dim.«%» ((16 : Nat))))) (@vextunop__.inst0.EXTADD_PAIRWISE (@Jnn.I8) (@dim.«%» ((16 : Nat))) (@Jnn.I16) (@dim.«%» ((8 : Nat))) (@sx.S)))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_125 (pi : P instr) (g : Nat) : P instr := fun s =>
  match (((((okc_dim___ok_ ((8 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I16) (@dim.«%» ((8 : Nat))))) >>= fun _ => (ishapeOk (@shape.«%X%» (@lanetype.I16) (@dim.«%» ((8 : Nat)))))) >>= fun _ => (((okc_dim___ok_ ((16 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I8) (@dim.«%» ((16 : Nat))))) >>= fun _ => (ishapeOk (@shape.«%X%» (@lanetype.I8) (@dim.«%» ((16 : Nat)))))) >>= fun _ => (okc_vextunop___inst0_EXTADD_PAIRWISE_ok_ (@Jnn.I8) (@dim.«%» ((16 : Nat))) (@Jnn.I16) (@dim.«%» ((8 : Nat))) (@sx.U))) >>= fun _ => some (@instr.VEXTUNOP (@ishape.«%» (@shape.«%X%» (@lanetype.I16) (@dim.«%» ((8 : Nat))))) (@ishape.«%» (@shape.«%X%» (@lanetype.I8) (@dim.«%» ((16 : Nat))))) (@vextunop__.inst0.EXTADD_PAIRWISE (@Jnn.I8) (@dim.«%» ((16 : Nat))) (@Jnn.I16) (@dim.«%» ((8 : Nat))) (@sx.U)))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_128 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((8 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I16) (@dim.«%» ((8 : Nat)))))) >>= fun _ => some (@instr.VUNOP (@shape.«%X%» (@lanetype.I16) (@dim.«%» ((8 : Nat)))) (@vunop_.inst0.ABS (@Jnn.I16) (@dim.«%» ((8 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_129 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((8 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I16) (@dim.«%» ((8 : Nat)))))) >>= fun _ => some (@instr.VUNOP (@shape.«%X%» (@lanetype.I16) (@dim.«%» ((8 : Nat)))) (@vunop_.inst0.NEG (@Jnn.I16) (@dim.«%» ((8 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_130 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((8 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I16) (@dim.«%» ((8 : Nat))))) >>= fun _ => (okc_vbinop__inst0_Q15MULR_SATS_ok_ (@Jnn.I16) (@dim.«%» ((8 : Nat))))) >>= fun _ => some (@instr.VBINOP (@shape.«%X%» (@lanetype.I16) (@dim.«%» ((8 : Nat)))) (@vbinop_.inst0.Q15MULR_SATS (@Jnn.I16) (@dim.«%» ((8 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_142 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((8 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I16) (@dim.«%» ((8 : Nat)))))) >>= fun _ => some (@instr.VBINOP (@shape.«%X%» (@lanetype.I16) (@dim.«%» ((8 : Nat)))) (@vbinop_.inst0.ADD (@Jnn.I16) (@dim.«%» ((8 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_143 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((8 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I16) (@dim.«%» ((8 : Nat))))) >>= fun _ => (okc_vbinop__inst0_ADD_SAT_ok_ (@Jnn.I16) (@dim.«%» ((8 : Nat))) (@sx.S))) >>= fun _ => some (@instr.VBINOP (@shape.«%X%» (@lanetype.I16) (@dim.«%» ((8 : Nat)))) (@vbinop_.inst0.ADD_SAT (@Jnn.I16) (@dim.«%» ((8 : Nat))) (@sx.S)))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_144 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((8 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I16) (@dim.«%» ((8 : Nat))))) >>= fun _ => (okc_vbinop__inst0_ADD_SAT_ok_ (@Jnn.I16) (@dim.«%» ((8 : Nat))) (@sx.U))) >>= fun _ => some (@instr.VBINOP (@shape.«%X%» (@lanetype.I16) (@dim.«%» ((8 : Nat)))) (@vbinop_.inst0.ADD_SAT (@Jnn.I16) (@dim.«%» ((8 : Nat))) (@sx.U)))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_145 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((8 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I16) (@dim.«%» ((8 : Nat)))))) >>= fun _ => some (@instr.VBINOP (@shape.«%X%» (@lanetype.I16) (@dim.«%» ((8 : Nat)))) (@vbinop_.inst0.SUB (@Jnn.I16) (@dim.«%» ((8 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_146 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((8 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I16) (@dim.«%» ((8 : Nat))))) >>= fun _ => (okc_vbinop__inst0_SUB_SAT_ok_ (@Jnn.I16) (@dim.«%» ((8 : Nat))) (@sx.S))) >>= fun _ => some (@instr.VBINOP (@shape.«%X%» (@lanetype.I16) (@dim.«%» ((8 : Nat)))) (@vbinop_.inst0.SUB_SAT (@Jnn.I16) (@dim.«%» ((8 : Nat))) (@sx.S)))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_147 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((8 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I16) (@dim.«%» ((8 : Nat))))) >>= fun _ => (okc_vbinop__inst0_SUB_SAT_ok_ (@Jnn.I16) (@dim.«%» ((8 : Nat))) (@sx.U))) >>= fun _ => some (@instr.VBINOP (@shape.«%X%» (@lanetype.I16) (@dim.«%» ((8 : Nat)))) (@vbinop_.inst0.SUB_SAT (@Jnn.I16) (@dim.«%» ((8 : Nat))) (@sx.U)))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_149 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((8 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I16) (@dim.«%» ((8 : Nat))))) >>= fun _ => (okc_vbinop__inst0_MUL_ok_ (@Jnn.I16) (@dim.«%» ((8 : Nat))))) >>= fun _ => some (@instr.VBINOP (@shape.«%X%» (@lanetype.I16) (@dim.«%» ((8 : Nat)))) (@vbinop_.inst0.MUL (@Jnn.I16) (@dim.«%» ((8 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_150 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((8 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I16) (@dim.«%» ((8 : Nat))))) >>= fun _ => (okc_vbinop__inst0_MIN_ok_ (@Jnn.I16) (@dim.«%» ((8 : Nat))) (@sx.S))) >>= fun _ => some (@instr.VBINOP (@shape.«%X%» (@lanetype.I16) (@dim.«%» ((8 : Nat)))) (@vbinop_.inst0.MIN (@Jnn.I16) (@dim.«%» ((8 : Nat))) (@sx.S)))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_151 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((8 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I16) (@dim.«%» ((8 : Nat))))) >>= fun _ => (okc_vbinop__inst0_MIN_ok_ (@Jnn.I16) (@dim.«%» ((8 : Nat))) (@sx.U))) >>= fun _ => some (@instr.VBINOP (@shape.«%X%» (@lanetype.I16) (@dim.«%» ((8 : Nat)))) (@vbinop_.inst0.MIN (@Jnn.I16) (@dim.«%» ((8 : Nat))) (@sx.U)))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_152 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((8 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I16) (@dim.«%» ((8 : Nat))))) >>= fun _ => (okc_vbinop__inst0_MAX_ok_ (@Jnn.I16) (@dim.«%» ((8 : Nat))) (@sx.S))) >>= fun _ => some (@instr.VBINOP (@shape.«%X%» (@lanetype.I16) (@dim.«%» ((8 : Nat)))) (@vbinop_.inst0.MAX (@Jnn.I16) (@dim.«%» ((8 : Nat))) (@sx.S)))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_153 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((8 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I16) (@dim.«%» ((8 : Nat))))) >>= fun _ => (okc_vbinop__inst0_MAX_ok_ (@Jnn.I16) (@dim.«%» ((8 : Nat))) (@sx.U))) >>= fun _ => some (@instr.VBINOP (@shape.«%X%» (@lanetype.I16) (@dim.«%» ((8 : Nat)))) (@vbinop_.inst0.MAX (@Jnn.I16) (@dim.«%» ((8 : Nat))) (@sx.U)))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_155 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((8 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I16) (@dim.«%» ((8 : Nat))))) >>= fun _ => (okc_vbinop__inst0_AVGRU_ok_ (@Jnn.I16) (@dim.«%» ((8 : Nat))))) >>= fun _ => some (@instr.VBINOP (@shape.«%X%» (@lanetype.I16) (@dim.«%» ((8 : Nat)))) (@vbinop_.inst0.AVGRU (@Jnn.I16) (@dim.«%» ((8 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_273 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((8 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I16) (@dim.«%» ((8 : Nat))))) >>= fun _ => (okc_vbinop__inst0_RELAXED_Q15MULRS_ok_ (@Jnn.I16) (@dim.«%» ((8 : Nat))))) >>= fun _ => some (@instr.VBINOP (@shape.«%X%» (@lanetype.I16) (@dim.«%» ((8 : Nat)))) (@vbinop_.inst0.RELAXED_Q15MULRS (@Jnn.I16) (@dim.«%» ((8 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_131 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((8 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I16) (@dim.«%» ((8 : Nat)))))) >>= fun _ => some (@instr.VTESTOP (@shape.«%X%» (@lanetype.I16) (@dim.«%» ((8 : Nat)))) (@vtestop_.inst0.ALL_TRUE (@Jnn.I16) (@dim.«%» ((8 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_132 (pi : P instr) (g : Nat) : P instr := fun s =>
  match (((((okc_dim___ok_ ((8 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I16) (@dim.«%» ((8 : Nat))))) >>= fun _ => (ishapeOk (@shape.«%X%» (@lanetype.I16) (@dim.«%» ((8 : Nat))))))) >>= fun _ => some (@instr.VBITMASK (@ishape.«%» (@shape.«%X%» (@lanetype.I16) (@dim.«%» ((8 : Nat))))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_133 (pi : P instr) (g : Nat) : P instr := fun s =>
  match (((((okc_dim___ok_ ((8 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I16) (@dim.«%» ((8 : Nat))))) >>= fun _ => (ishapeOk (@shape.«%X%» (@lanetype.I16) (@dim.«%» ((8 : Nat)))))) >>= fun _ => (((okc_dim___ok_ ((4 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I32) (@dim.«%» ((4 : Nat))))) >>= fun _ => (ishapeOk (@shape.«%X%» (@lanetype.I32) (@dim.«%» ((4 : Nat)))))) >>= fun _ => (okc_instr_VNARROW_ok_ (@ishape.«%» (@shape.«%X%» (@lanetype.I16) (@dim.«%» ((8 : Nat))))) (@ishape.«%» (@shape.«%X%» (@lanetype.I32) (@dim.«%» ((4 : Nat))))) (@sx.S))) >>= fun _ => some (@instr.VNARROW (@ishape.«%» (@shape.«%X%» (@lanetype.I16) (@dim.«%» ((8 : Nat))))) (@ishape.«%» (@shape.«%X%» (@lanetype.I32) (@dim.«%» ((4 : Nat))))) (@sx.S))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_134 (pi : P instr) (g : Nat) : P instr := fun s =>
  match (((((okc_dim___ok_ ((8 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I16) (@dim.«%» ((8 : Nat))))) >>= fun _ => (ishapeOk (@shape.«%X%» (@lanetype.I16) (@dim.«%» ((8 : Nat)))))) >>= fun _ => (((okc_dim___ok_ ((4 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I32) (@dim.«%» ((4 : Nat))))) >>= fun _ => (ishapeOk (@shape.«%X%» (@lanetype.I32) (@dim.«%» ((4 : Nat)))))) >>= fun _ => (okc_instr_VNARROW_ok_ (@ishape.«%» (@shape.«%X%» (@lanetype.I16) (@dim.«%» ((8 : Nat))))) (@ishape.«%» (@shape.«%X%» (@lanetype.I32) (@dim.«%» ((4 : Nat))))) (@sx.U))) >>= fun _ => some (@instr.VNARROW (@ishape.«%» (@shape.«%X%» (@lanetype.I16) (@dim.«%» ((8 : Nat))))) (@ishape.«%» (@shape.«%X%» (@lanetype.I32) (@dim.«%» ((4 : Nat))))) (@sx.U))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_135 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((8 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I16) (@dim.«%» ((8 : Nat))))) >>= fun _ => ((okc_dim___ok_ ((16 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I8) (@dim.«%» ((16 : Nat))))) >>= fun _ => (okc_vcvtop___inst0_EXTEND_ok_ (@Jnn.I8) (@dim.«%» ((16 : Nat))) (@Jnn.I16) (@dim.«%» ((8 : Nat))) (@half.LOW) (@sx.S))) >>= fun _ => some (@instr.VCVTOP (@shape.«%X%» (@lanetype.I16) (@dim.«%» ((8 : Nat)))) (@shape.«%X%» (@lanetype.I8) (@dim.«%» ((16 : Nat)))) (@vcvtop__.inst0.EXTEND (@Jnn.I8) (@dim.«%» ((16 : Nat))) (@Jnn.I16) (@dim.«%» ((8 : Nat))) (@half.LOW) (@sx.S)))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_136 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((8 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I16) (@dim.«%» ((8 : Nat))))) >>= fun _ => ((okc_dim___ok_ ((16 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I8) (@dim.«%» ((16 : Nat))))) >>= fun _ => (okc_vcvtop___inst0_EXTEND_ok_ (@Jnn.I8) (@dim.«%» ((16 : Nat))) (@Jnn.I16) (@dim.«%» ((8 : Nat))) (@half.HIGH) (@sx.S))) >>= fun _ => some (@instr.VCVTOP (@shape.«%X%» (@lanetype.I16) (@dim.«%» ((8 : Nat)))) (@shape.«%X%» (@lanetype.I8) (@dim.«%» ((16 : Nat)))) (@vcvtop__.inst0.EXTEND (@Jnn.I8) (@dim.«%» ((16 : Nat))) (@Jnn.I16) (@dim.«%» ((8 : Nat))) (@half.HIGH) (@sx.S)))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_137 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((8 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I16) (@dim.«%» ((8 : Nat))))) >>= fun _ => ((okc_dim___ok_ ((16 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I8) (@dim.«%» ((16 : Nat))))) >>= fun _ => (okc_vcvtop___inst0_EXTEND_ok_ (@Jnn.I8) (@dim.«%» ((16 : Nat))) (@Jnn.I16) (@dim.«%» ((8 : Nat))) (@half.LOW) (@sx.U))) >>= fun _ => some (@instr.VCVTOP (@shape.«%X%» (@lanetype.I16) (@dim.«%» ((8 : Nat)))) (@shape.«%X%» (@lanetype.I8) (@dim.«%» ((16 : Nat)))) (@vcvtop__.inst0.EXTEND (@Jnn.I8) (@dim.«%» ((16 : Nat))) (@Jnn.I16) (@dim.«%» ((8 : Nat))) (@half.LOW) (@sx.U)))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_138 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((8 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I16) (@dim.«%» ((8 : Nat))))) >>= fun _ => ((okc_dim___ok_ ((16 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I8) (@dim.«%» ((16 : Nat))))) >>= fun _ => (okc_vcvtop___inst0_EXTEND_ok_ (@Jnn.I8) (@dim.«%» ((16 : Nat))) (@Jnn.I16) (@dim.«%» ((8 : Nat))) (@half.HIGH) (@sx.U))) >>= fun _ => some (@instr.VCVTOP (@shape.«%X%» (@lanetype.I16) (@dim.«%» ((8 : Nat)))) (@shape.«%X%» (@lanetype.I8) (@dim.«%» ((16 : Nat)))) (@vcvtop__.inst0.EXTEND (@Jnn.I8) (@dim.«%» ((16 : Nat))) (@Jnn.I16) (@dim.«%» ((8 : Nat))) (@half.HIGH) (@sx.U)))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_139 (pi : P instr) (g : Nat) : P instr := fun s =>
  match (((((okc_dim___ok_ ((8 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I16) (@dim.«%» ((8 : Nat))))) >>= fun _ => (ishapeOk (@shape.«%X%» (@lanetype.I16) (@dim.«%» ((8 : Nat))))))) >>= fun _ => some (@instr.VSHIFTOP (@ishape.«%» (@shape.«%X%» (@lanetype.I16) (@dim.«%» ((8 : Nat))))) (@vshiftop_.inst0.SHL (@Jnn.I16) (@dim.«%» ((8 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_140 (pi : P instr) (g : Nat) : P instr := fun s =>
  match (((((okc_dim___ok_ ((8 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I16) (@dim.«%» ((8 : Nat))))) >>= fun _ => (ishapeOk (@shape.«%X%» (@lanetype.I16) (@dim.«%» ((8 : Nat))))))) >>= fun _ => some (@instr.VSHIFTOP (@ishape.«%» (@shape.«%X%» (@lanetype.I16) (@dim.«%» ((8 : Nat))))) (@vshiftop_.inst0.SHR (@Jnn.I16) (@dim.«%» ((8 : Nat))) (@sx.S)))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_141 (pi : P instr) (g : Nat) : P instr := fun s =>
  match (((((okc_dim___ok_ ((8 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I16) (@dim.«%» ((8 : Nat))))) >>= fun _ => (ishapeOk (@shape.«%X%» (@lanetype.I16) (@dim.«%» ((8 : Nat))))))) >>= fun _ => some (@instr.VSHIFTOP (@ishape.«%» (@shape.«%X%» (@lanetype.I16) (@dim.«%» ((8 : Nat))))) (@vshiftop_.inst0.SHR (@Jnn.I16) (@dim.«%» ((8 : Nat))) (@sx.U)))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_156 (pi : P instr) (g : Nat) : P instr := fun s =>
  match (((((okc_dim___ok_ ((8 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I16) (@dim.«%» ((8 : Nat))))) >>= fun _ => (ishapeOk (@shape.«%X%» (@lanetype.I16) (@dim.«%» ((8 : Nat)))))) >>= fun _ => (((okc_dim___ok_ ((16 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I8) (@dim.«%» ((16 : Nat))))) >>= fun _ => (ishapeOk (@shape.«%X%» (@lanetype.I8) (@dim.«%» ((16 : Nat)))))) >>= fun _ => (okc_vextbinop___inst0_EXTMUL_ok_ (@Jnn.I8) (@dim.«%» ((16 : Nat))) (@Jnn.I16) (@dim.«%» ((8 : Nat))) (@half.LOW) (@sx.S))) >>= fun _ => some (@instr.VEXTBINOP (@ishape.«%» (@shape.«%X%» (@lanetype.I16) (@dim.«%» ((8 : Nat))))) (@ishape.«%» (@shape.«%X%» (@lanetype.I8) (@dim.«%» ((16 : Nat))))) (@vextbinop__.inst0.EXTMUL (@Jnn.I8) (@dim.«%» ((16 : Nat))) (@Jnn.I16) (@dim.«%» ((8 : Nat))) (@half.LOW) (@sx.S)))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_157 (pi : P instr) (g : Nat) : P instr := fun s =>
  match (((((okc_dim___ok_ ((8 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I16) (@dim.«%» ((8 : Nat))))) >>= fun _ => (ishapeOk (@shape.«%X%» (@lanetype.I16) (@dim.«%» ((8 : Nat)))))) >>= fun _ => (((okc_dim___ok_ ((16 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I8) (@dim.«%» ((16 : Nat))))) >>= fun _ => (ishapeOk (@shape.«%X%» (@lanetype.I8) (@dim.«%» ((16 : Nat)))))) >>= fun _ => (okc_vextbinop___inst0_EXTMUL_ok_ (@Jnn.I8) (@dim.«%» ((16 : Nat))) (@Jnn.I16) (@dim.«%» ((8 : Nat))) (@half.HIGH) (@sx.S))) >>= fun _ => some (@instr.VEXTBINOP (@ishape.«%» (@shape.«%X%» (@lanetype.I16) (@dim.«%» ((8 : Nat))))) (@ishape.«%» (@shape.«%X%» (@lanetype.I8) (@dim.«%» ((16 : Nat))))) (@vextbinop__.inst0.EXTMUL (@Jnn.I8) (@dim.«%» ((16 : Nat))) (@Jnn.I16) (@dim.«%» ((8 : Nat))) (@half.HIGH) (@sx.S)))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_158 (pi : P instr) (g : Nat) : P instr := fun s =>
  match (((((okc_dim___ok_ ((8 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I16) (@dim.«%» ((8 : Nat))))) >>= fun _ => (ishapeOk (@shape.«%X%» (@lanetype.I16) (@dim.«%» ((8 : Nat)))))) >>= fun _ => (((okc_dim___ok_ ((16 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I8) (@dim.«%» ((16 : Nat))))) >>= fun _ => (ishapeOk (@shape.«%X%» (@lanetype.I8) (@dim.«%» ((16 : Nat)))))) >>= fun _ => (okc_vextbinop___inst0_EXTMUL_ok_ (@Jnn.I8) (@dim.«%» ((16 : Nat))) (@Jnn.I16) (@dim.«%» ((8 : Nat))) (@half.LOW) (@sx.U))) >>= fun _ => some (@instr.VEXTBINOP (@ishape.«%» (@shape.«%X%» (@lanetype.I16) (@dim.«%» ((8 : Nat))))) (@ishape.«%» (@shape.«%X%» (@lanetype.I8) (@dim.«%» ((16 : Nat))))) (@vextbinop__.inst0.EXTMUL (@Jnn.I8) (@dim.«%» ((16 : Nat))) (@Jnn.I16) (@dim.«%» ((8 : Nat))) (@half.LOW) (@sx.U)))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_159 (pi : P instr) (g : Nat) : P instr := fun s =>
  match (((((okc_dim___ok_ ((8 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I16) (@dim.«%» ((8 : Nat))))) >>= fun _ => (ishapeOk (@shape.«%X%» (@lanetype.I16) (@dim.«%» ((8 : Nat)))))) >>= fun _ => (((okc_dim___ok_ ((16 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I8) (@dim.«%» ((16 : Nat))))) >>= fun _ => (ishapeOk (@shape.«%X%» (@lanetype.I8) (@dim.«%» ((16 : Nat)))))) >>= fun _ => (okc_vextbinop___inst0_EXTMUL_ok_ (@Jnn.I8) (@dim.«%» ((16 : Nat))) (@Jnn.I16) (@dim.«%» ((8 : Nat))) (@half.HIGH) (@sx.U))) >>= fun _ => some (@instr.VEXTBINOP (@ishape.«%» (@shape.«%X%» (@lanetype.I16) (@dim.«%» ((8 : Nat))))) (@ishape.«%» (@shape.«%X%» (@lanetype.I8) (@dim.«%» ((16 : Nat))))) (@vextbinop__.inst0.EXTMUL (@Jnn.I8) (@dim.«%» ((16 : Nat))) (@Jnn.I16) (@dim.«%» ((8 : Nat))) (@half.HIGH) (@sx.U)))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_274 (pi : P instr) (g : Nat) : P instr := fun s =>
  match (((((okc_dim___ok_ ((8 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I16) (@dim.«%» ((8 : Nat))))) >>= fun _ => (ishapeOk (@shape.«%X%» (@lanetype.I16) (@dim.«%» ((8 : Nat)))))) >>= fun _ => (((okc_dim___ok_ ((16 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I8) (@dim.«%» ((16 : Nat))))) >>= fun _ => (ishapeOk (@shape.«%X%» (@lanetype.I8) (@dim.«%» ((16 : Nat)))))) >>= fun _ => (okc_vextbinop___inst0_RELAXED_DOTS_ok_ (@Jnn.I8) (@dim.«%» ((16 : Nat))) (@Jnn.I16) (@dim.«%» ((8 : Nat))))) >>= fun _ => some (@instr.VEXTBINOP (@ishape.«%» (@shape.«%X%» (@lanetype.I16) (@dim.«%» ((8 : Nat))))) (@ishape.«%» (@shape.«%X%» (@lanetype.I8) (@dim.«%» ((16 : Nat))))) (@vextbinop__.inst0.RELAXED_DOTS (@Jnn.I8) (@dim.«%» ((16 : Nat))) (@Jnn.I16) (@dim.«%» ((8 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_126 (pi : P instr) (g : Nat) : P instr := fun s =>
  match (((((okc_dim___ok_ ((4 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I32) (@dim.«%» ((4 : Nat))))) >>= fun _ => (ishapeOk (@shape.«%X%» (@lanetype.I32) (@dim.«%» ((4 : Nat)))))) >>= fun _ => (((okc_dim___ok_ ((8 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I16) (@dim.«%» ((8 : Nat))))) >>= fun _ => (ishapeOk (@shape.«%X%» (@lanetype.I16) (@dim.«%» ((8 : Nat)))))) >>= fun _ => (okc_vextunop___inst0_EXTADD_PAIRWISE_ok_ (@Jnn.I16) (@dim.«%» ((8 : Nat))) (@Jnn.I32) (@dim.«%» ((4 : Nat))) (@sx.S))) >>= fun _ => some (@instr.VEXTUNOP (@ishape.«%» (@shape.«%X%» (@lanetype.I32) (@dim.«%» ((4 : Nat))))) (@ishape.«%» (@shape.«%X%» (@lanetype.I16) (@dim.«%» ((8 : Nat))))) (@vextunop__.inst0.EXTADD_PAIRWISE (@Jnn.I16) (@dim.«%» ((8 : Nat))) (@Jnn.I32) (@dim.«%» ((4 : Nat))) (@sx.S)))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_127 (pi : P instr) (g : Nat) : P instr := fun s =>
  match (((((okc_dim___ok_ ((4 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I32) (@dim.«%» ((4 : Nat))))) >>= fun _ => (ishapeOk (@shape.«%X%» (@lanetype.I32) (@dim.«%» ((4 : Nat)))))) >>= fun _ => (((okc_dim___ok_ ((8 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I16) (@dim.«%» ((8 : Nat))))) >>= fun _ => (ishapeOk (@shape.«%X%» (@lanetype.I16) (@dim.«%» ((8 : Nat)))))) >>= fun _ => (okc_vextunop___inst0_EXTADD_PAIRWISE_ok_ (@Jnn.I16) (@dim.«%» ((8 : Nat))) (@Jnn.I32) (@dim.«%» ((4 : Nat))) (@sx.U))) >>= fun _ => some (@instr.VEXTUNOP (@ishape.«%» (@shape.«%X%» (@lanetype.I32) (@dim.«%» ((4 : Nat))))) (@ishape.«%» (@shape.«%X%» (@lanetype.I16) (@dim.«%» ((8 : Nat))))) (@vextunop__.inst0.EXTADD_PAIRWISE (@Jnn.I16) (@dim.«%» ((8 : Nat))) (@Jnn.I32) (@dim.«%» ((4 : Nat))) (@sx.U)))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_160 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((4 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I32) (@dim.«%» ((4 : Nat)))))) >>= fun _ => some (@instr.VUNOP (@shape.«%X%» (@lanetype.I32) (@dim.«%» ((4 : Nat)))) (@vunop_.inst0.ABS (@Jnn.I32) (@dim.«%» ((4 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_161 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((4 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I32) (@dim.«%» ((4 : Nat)))))) >>= fun _ => some (@instr.VUNOP (@shape.«%X%» (@lanetype.I32) (@dim.«%» ((4 : Nat)))) (@vunop_.inst0.NEG (@Jnn.I32) (@dim.«%» ((4 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_163 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((4 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I32) (@dim.«%» ((4 : Nat)))))) >>= fun _ => some (@instr.VTESTOP (@shape.«%X%» (@lanetype.I32) (@dim.«%» ((4 : Nat)))) (@vtestop_.inst0.ALL_TRUE (@Jnn.I32) (@dim.«%» ((4 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_164 (pi : P instr) (g : Nat) : P instr := fun s =>
  match (((((okc_dim___ok_ ((4 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I32) (@dim.«%» ((4 : Nat))))) >>= fun _ => (ishapeOk (@shape.«%X%» (@lanetype.I32) (@dim.«%» ((4 : Nat))))))) >>= fun _ => some (@instr.VBITMASK (@ishape.«%» (@shape.«%X%» (@lanetype.I32) (@dim.«%» ((4 : Nat))))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_167 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((4 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I32) (@dim.«%» ((4 : Nat))))) >>= fun _ => ((okc_dim___ok_ ((8 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I16) (@dim.«%» ((8 : Nat))))) >>= fun _ => (okc_vcvtop___inst0_EXTEND_ok_ (@Jnn.I16) (@dim.«%» ((8 : Nat))) (@Jnn.I32) (@dim.«%» ((4 : Nat))) (@half.LOW) (@sx.S))) >>= fun _ => some (@instr.VCVTOP (@shape.«%X%» (@lanetype.I32) (@dim.«%» ((4 : Nat)))) (@shape.«%X%» (@lanetype.I16) (@dim.«%» ((8 : Nat)))) (@vcvtop__.inst0.EXTEND (@Jnn.I16) (@dim.«%» ((8 : Nat))) (@Jnn.I32) (@dim.«%» ((4 : Nat))) (@half.LOW) (@sx.S)))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_168 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((4 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I32) (@dim.«%» ((4 : Nat))))) >>= fun _ => ((okc_dim___ok_ ((8 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I16) (@dim.«%» ((8 : Nat))))) >>= fun _ => (okc_vcvtop___inst0_EXTEND_ok_ (@Jnn.I16) (@dim.«%» ((8 : Nat))) (@Jnn.I32) (@dim.«%» ((4 : Nat))) (@half.HIGH) (@sx.S))) >>= fun _ => some (@instr.VCVTOP (@shape.«%X%» (@lanetype.I32) (@dim.«%» ((4 : Nat)))) (@shape.«%X%» (@lanetype.I16) (@dim.«%» ((8 : Nat)))) (@vcvtop__.inst0.EXTEND (@Jnn.I16) (@dim.«%» ((8 : Nat))) (@Jnn.I32) (@dim.«%» ((4 : Nat))) (@half.HIGH) (@sx.S)))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_169 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((4 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I32) (@dim.«%» ((4 : Nat))))) >>= fun _ => ((okc_dim___ok_ ((8 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I16) (@dim.«%» ((8 : Nat))))) >>= fun _ => (okc_vcvtop___inst0_EXTEND_ok_ (@Jnn.I16) (@dim.«%» ((8 : Nat))) (@Jnn.I32) (@dim.«%» ((4 : Nat))) (@half.LOW) (@sx.U))) >>= fun _ => some (@instr.VCVTOP (@shape.«%X%» (@lanetype.I32) (@dim.«%» ((4 : Nat)))) (@shape.«%X%» (@lanetype.I16) (@dim.«%» ((8 : Nat)))) (@vcvtop__.inst0.EXTEND (@Jnn.I16) (@dim.«%» ((8 : Nat))) (@Jnn.I32) (@dim.«%» ((4 : Nat))) (@half.LOW) (@sx.U)))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_170 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((4 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I32) (@dim.«%» ((4 : Nat))))) >>= fun _ => ((okc_dim___ok_ ((8 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I16) (@dim.«%» ((8 : Nat))))) >>= fun _ => (okc_vcvtop___inst0_EXTEND_ok_ (@Jnn.I16) (@dim.«%» ((8 : Nat))) (@Jnn.I32) (@dim.«%» ((4 : Nat))) (@half.HIGH) (@sx.U))) >>= fun _ => some (@instr.VCVTOP (@shape.«%X%» (@lanetype.I32) (@dim.«%» ((4 : Nat)))) (@shape.«%X%» (@lanetype.I16) (@dim.«%» ((8 : Nat)))) (@vcvtop__.inst0.EXTEND (@Jnn.I16) (@dim.«%» ((8 : Nat))) (@Jnn.I32) (@dim.«%» ((4 : Nat))) (@half.HIGH) (@sx.U)))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_171 (pi : P instr) (g : Nat) : P instr := fun s =>
  match (((((okc_dim___ok_ ((4 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I32) (@dim.«%» ((4 : Nat))))) >>= fun _ => (ishapeOk (@shape.«%X%» (@lanetype.I32) (@dim.«%» ((4 : Nat))))))) >>= fun _ => some (@instr.VSHIFTOP (@ishape.«%» (@shape.«%X%» (@lanetype.I32) (@dim.«%» ((4 : Nat))))) (@vshiftop_.inst0.SHL (@Jnn.I32) (@dim.«%» ((4 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_172 (pi : P instr) (g : Nat) : P instr := fun s =>
  match (((((okc_dim___ok_ ((4 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I32) (@dim.«%» ((4 : Nat))))) >>= fun _ => (ishapeOk (@shape.«%X%» (@lanetype.I32) (@dim.«%» ((4 : Nat))))))) >>= fun _ => some (@instr.VSHIFTOP (@ishape.«%» (@shape.«%X%» (@lanetype.I32) (@dim.«%» ((4 : Nat))))) (@vshiftop_.inst0.SHR (@Jnn.I32) (@dim.«%» ((4 : Nat))) (@sx.S)))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_173 (pi : P instr) (g : Nat) : P instr := fun s =>
  match (((((okc_dim___ok_ ((4 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I32) (@dim.«%» ((4 : Nat))))) >>= fun _ => (ishapeOk (@shape.«%X%» (@lanetype.I32) (@dim.«%» ((4 : Nat))))))) >>= fun _ => some (@instr.VSHIFTOP (@ishape.«%» (@shape.«%X%» (@lanetype.I32) (@dim.«%» ((4 : Nat))))) (@vshiftop_.inst0.SHR (@Jnn.I32) (@dim.«%» ((4 : Nat))) (@sx.U)))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_174 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((4 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I32) (@dim.«%» ((4 : Nat)))))) >>= fun _ => some (@instr.VBINOP (@shape.«%X%» (@lanetype.I32) (@dim.«%» ((4 : Nat)))) (@vbinop_.inst0.ADD (@Jnn.I32) (@dim.«%» ((4 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_177 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((4 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I32) (@dim.«%» ((4 : Nat)))))) >>= fun _ => some (@instr.VBINOP (@shape.«%X%» (@lanetype.I32) (@dim.«%» ((4 : Nat)))) (@vbinop_.inst0.SUB (@Jnn.I32) (@dim.«%» ((4 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_181 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((4 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I32) (@dim.«%» ((4 : Nat))))) >>= fun _ => (okc_vbinop__inst0_MUL_ok_ (@Jnn.I32) (@dim.«%» ((4 : Nat))))) >>= fun _ => some (@instr.VBINOP (@shape.«%X%» (@lanetype.I32) (@dim.«%» ((4 : Nat)))) (@vbinop_.inst0.MUL (@Jnn.I32) (@dim.«%» ((4 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_182 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((4 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I32) (@dim.«%» ((4 : Nat))))) >>= fun _ => (okc_vbinop__inst0_MIN_ok_ (@Jnn.I32) (@dim.«%» ((4 : Nat))) (@sx.S))) >>= fun _ => some (@instr.VBINOP (@shape.«%X%» (@lanetype.I32) (@dim.«%» ((4 : Nat)))) (@vbinop_.inst0.MIN (@Jnn.I32) (@dim.«%» ((4 : Nat))) (@sx.S)))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_183 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((4 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I32) (@dim.«%» ((4 : Nat))))) >>= fun _ => (okc_vbinop__inst0_MIN_ok_ (@Jnn.I32) (@dim.«%» ((4 : Nat))) (@sx.U))) >>= fun _ => some (@instr.VBINOP (@shape.«%X%» (@lanetype.I32) (@dim.«%» ((4 : Nat)))) (@vbinop_.inst0.MIN (@Jnn.I32) (@dim.«%» ((4 : Nat))) (@sx.U)))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_184 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((4 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I32) (@dim.«%» ((4 : Nat))))) >>= fun _ => (okc_vbinop__inst0_MAX_ok_ (@Jnn.I32) (@dim.«%» ((4 : Nat))) (@sx.S))) >>= fun _ => some (@instr.VBINOP (@shape.«%X%» (@lanetype.I32) (@dim.«%» ((4 : Nat)))) (@vbinop_.inst0.MAX (@Jnn.I32) (@dim.«%» ((4 : Nat))) (@sx.S)))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_185 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((4 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I32) (@dim.«%» ((4 : Nat))))) >>= fun _ => (okc_vbinop__inst0_MAX_ok_ (@Jnn.I32) (@dim.«%» ((4 : Nat))) (@sx.U))) >>= fun _ => some (@instr.VBINOP (@shape.«%X%» (@lanetype.I32) (@dim.«%» ((4 : Nat)))) (@vbinop_.inst0.MAX (@Jnn.I32) (@dim.«%» ((4 : Nat))) (@sx.U)))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_186 (pi : P instr) (g : Nat) : P instr := fun s =>
  match (((((okc_dim___ok_ ((4 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I32) (@dim.«%» ((4 : Nat))))) >>= fun _ => (ishapeOk (@shape.«%X%» (@lanetype.I32) (@dim.«%» ((4 : Nat)))))) >>= fun _ => (((okc_dim___ok_ ((8 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I16) (@dim.«%» ((8 : Nat))))) >>= fun _ => (ishapeOk (@shape.«%X%» (@lanetype.I16) (@dim.«%» ((8 : Nat)))))) >>= fun _ => (okc_vextbinop___inst0_DOTS_ok_ (@Jnn.I16) (@dim.«%» ((8 : Nat))) (@Jnn.I32) (@dim.«%» ((4 : Nat))))) >>= fun _ => some (@instr.VEXTBINOP (@ishape.«%» (@shape.«%X%» (@lanetype.I32) (@dim.«%» ((4 : Nat))))) (@ishape.«%» (@shape.«%X%» (@lanetype.I16) (@dim.«%» ((8 : Nat))))) (@vextbinop__.inst0.DOTS (@Jnn.I16) (@dim.«%» ((8 : Nat))) (@Jnn.I32) (@dim.«%» ((4 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_188 (pi : P instr) (g : Nat) : P instr := fun s =>
  match (((((okc_dim___ok_ ((4 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I32) (@dim.«%» ((4 : Nat))))) >>= fun _ => (ishapeOk (@shape.«%X%» (@lanetype.I32) (@dim.«%» ((4 : Nat)))))) >>= fun _ => (((okc_dim___ok_ ((8 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I16) (@dim.«%» ((8 : Nat))))) >>= fun _ => (ishapeOk (@shape.«%X%» (@lanetype.I16) (@dim.«%» ((8 : Nat)))))) >>= fun _ => (okc_vextbinop___inst0_EXTMUL_ok_ (@Jnn.I16) (@dim.«%» ((8 : Nat))) (@Jnn.I32) (@dim.«%» ((4 : Nat))) (@half.LOW) (@sx.S))) >>= fun _ => some (@instr.VEXTBINOP (@ishape.«%» (@shape.«%X%» (@lanetype.I32) (@dim.«%» ((4 : Nat))))) (@ishape.«%» (@shape.«%X%» (@lanetype.I16) (@dim.«%» ((8 : Nat))))) (@vextbinop__.inst0.EXTMUL (@Jnn.I16) (@dim.«%» ((8 : Nat))) (@Jnn.I32) (@dim.«%» ((4 : Nat))) (@half.LOW) (@sx.S)))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_189 (pi : P instr) (g : Nat) : P instr := fun s =>
  match (((((okc_dim___ok_ ((4 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I32) (@dim.«%» ((4 : Nat))))) >>= fun _ => (ishapeOk (@shape.«%X%» (@lanetype.I32) (@dim.«%» ((4 : Nat)))))) >>= fun _ => (((okc_dim___ok_ ((8 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I16) (@dim.«%» ((8 : Nat))))) >>= fun _ => (ishapeOk (@shape.«%X%» (@lanetype.I16) (@dim.«%» ((8 : Nat)))))) >>= fun _ => (okc_vextbinop___inst0_EXTMUL_ok_ (@Jnn.I16) (@dim.«%» ((8 : Nat))) (@Jnn.I32) (@dim.«%» ((4 : Nat))) (@half.HIGH) (@sx.S))) >>= fun _ => some (@instr.VEXTBINOP (@ishape.«%» (@shape.«%X%» (@lanetype.I32) (@dim.«%» ((4 : Nat))))) (@ishape.«%» (@shape.«%X%» (@lanetype.I16) (@dim.«%» ((8 : Nat))))) (@vextbinop__.inst0.EXTMUL (@Jnn.I16) (@dim.«%» ((8 : Nat))) (@Jnn.I32) (@dim.«%» ((4 : Nat))) (@half.HIGH) (@sx.S)))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_190 (pi : P instr) (g : Nat) : P instr := fun s =>
  match (((((okc_dim___ok_ ((4 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I32) (@dim.«%» ((4 : Nat))))) >>= fun _ => (ishapeOk (@shape.«%X%» (@lanetype.I32) (@dim.«%» ((4 : Nat)))))) >>= fun _ => (((okc_dim___ok_ ((8 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I16) (@dim.«%» ((8 : Nat))))) >>= fun _ => (ishapeOk (@shape.«%X%» (@lanetype.I16) (@dim.«%» ((8 : Nat)))))) >>= fun _ => (okc_vextbinop___inst0_EXTMUL_ok_ (@Jnn.I16) (@dim.«%» ((8 : Nat))) (@Jnn.I32) (@dim.«%» ((4 : Nat))) (@half.LOW) (@sx.U))) >>= fun _ => some (@instr.VEXTBINOP (@ishape.«%» (@shape.«%X%» (@lanetype.I32) (@dim.«%» ((4 : Nat))))) (@ishape.«%» (@shape.«%X%» (@lanetype.I16) (@dim.«%» ((8 : Nat))))) (@vextbinop__.inst0.EXTMUL (@Jnn.I16) (@dim.«%» ((8 : Nat))) (@Jnn.I32) (@dim.«%» ((4 : Nat))) (@half.LOW) (@sx.U)))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_191 (pi : P instr) (g : Nat) : P instr := fun s =>
  match (((((okc_dim___ok_ ((4 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I32) (@dim.«%» ((4 : Nat))))) >>= fun _ => (ishapeOk (@shape.«%X%» (@lanetype.I32) (@dim.«%» ((4 : Nat)))))) >>= fun _ => (((okc_dim___ok_ ((8 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I16) (@dim.«%» ((8 : Nat))))) >>= fun _ => (ishapeOk (@shape.«%X%» (@lanetype.I16) (@dim.«%» ((8 : Nat)))))) >>= fun _ => (okc_vextbinop___inst0_EXTMUL_ok_ (@Jnn.I16) (@dim.«%» ((8 : Nat))) (@Jnn.I32) (@dim.«%» ((4 : Nat))) (@half.HIGH) (@sx.U))) >>= fun _ => some (@instr.VEXTBINOP (@ishape.«%» (@shape.«%X%» (@lanetype.I32) (@dim.«%» ((4 : Nat))))) (@ishape.«%» (@shape.«%X%» (@lanetype.I16) (@dim.«%» ((8 : Nat))))) (@vextbinop__.inst0.EXTMUL (@Jnn.I16) (@dim.«%» ((8 : Nat))) (@Jnn.I32) (@dim.«%» ((4 : Nat))) (@half.HIGH) (@sx.U)))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_275 (pi : P instr) (g : Nat) : P instr := fun s =>
  match (((((okc_dim___ok_ ((4 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I32) (@dim.«%» ((4 : Nat))))) >>= fun _ => (ishapeOk (@shape.«%X%» (@lanetype.I32) (@dim.«%» ((4 : Nat)))))) >>= fun _ => (((okc_dim___ok_ ((16 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I8) (@dim.«%» ((16 : Nat))))) >>= fun _ => (ishapeOk (@shape.«%X%» (@lanetype.I8) (@dim.«%» ((16 : Nat)))))) >>= fun _ => (okc_vextternop___inst0_RELAXED_DOT_ADDS_ok_ (@Jnn.I8) (@dim.«%» ((16 : Nat))) (@Jnn.I32) (@dim.«%» ((4 : Nat))))) >>= fun _ => some (@instr.VEXTTERNOP (@ishape.«%» (@shape.«%X%» (@lanetype.I32) (@dim.«%» ((4 : Nat))))) (@ishape.«%» (@shape.«%X%» (@lanetype.I8) (@dim.«%» ((16 : Nat))))) (@vextternop__.inst0.RELAXED_DOT_ADDS (@Jnn.I8) (@dim.«%» ((16 : Nat))) (@Jnn.I32) (@dim.«%» ((4 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_192 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((2 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I64) (@dim.«%» ((2 : Nat)))))) >>= fun _ => some (@instr.VUNOP (@shape.«%X%» (@lanetype.I64) (@dim.«%» ((2 : Nat)))) (@vunop_.inst0.ABS (@Jnn.I64) (@dim.«%» ((2 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_193 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((2 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I64) (@dim.«%» ((2 : Nat)))))) >>= fun _ => some (@instr.VUNOP (@shape.«%X%» (@lanetype.I64) (@dim.«%» ((2 : Nat)))) (@vunop_.inst0.NEG (@Jnn.I64) (@dim.«%» ((2 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_195 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((2 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I64) (@dim.«%» ((2 : Nat)))))) >>= fun _ => some (@instr.VTESTOP (@shape.«%X%» (@lanetype.I64) (@dim.«%» ((2 : Nat)))) (@vtestop_.inst0.ALL_TRUE (@Jnn.I64) (@dim.«%» ((2 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_196 (pi : P instr) (g : Nat) : P instr := fun s =>
  match (((((okc_dim___ok_ ((2 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I64) (@dim.«%» ((2 : Nat))))) >>= fun _ => (ishapeOk (@shape.«%X%» (@lanetype.I64) (@dim.«%» ((2 : Nat))))))) >>= fun _ => some (@instr.VBITMASK (@ishape.«%» (@shape.«%X%» (@lanetype.I64) (@dim.«%» ((2 : Nat))))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_199 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((2 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I64) (@dim.«%» ((2 : Nat))))) >>= fun _ => ((okc_dim___ok_ ((4 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I32) (@dim.«%» ((4 : Nat))))) >>= fun _ => (okc_vcvtop___inst0_EXTEND_ok_ (@Jnn.I32) (@dim.«%» ((4 : Nat))) (@Jnn.I64) (@dim.«%» ((2 : Nat))) (@half.LOW) (@sx.S))) >>= fun _ => some (@instr.VCVTOP (@shape.«%X%» (@lanetype.I64) (@dim.«%» ((2 : Nat)))) (@shape.«%X%» (@lanetype.I32) (@dim.«%» ((4 : Nat)))) (@vcvtop__.inst0.EXTEND (@Jnn.I32) (@dim.«%» ((4 : Nat))) (@Jnn.I64) (@dim.«%» ((2 : Nat))) (@half.LOW) (@sx.S)))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_200 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((2 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I64) (@dim.«%» ((2 : Nat))))) >>= fun _ => ((okc_dim___ok_ ((4 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I32) (@dim.«%» ((4 : Nat))))) >>= fun _ => (okc_vcvtop___inst0_EXTEND_ok_ (@Jnn.I32) (@dim.«%» ((4 : Nat))) (@Jnn.I64) (@dim.«%» ((2 : Nat))) (@half.HIGH) (@sx.S))) >>= fun _ => some (@instr.VCVTOP (@shape.«%X%» (@lanetype.I64) (@dim.«%» ((2 : Nat)))) (@shape.«%X%» (@lanetype.I32) (@dim.«%» ((4 : Nat)))) (@vcvtop__.inst0.EXTEND (@Jnn.I32) (@dim.«%» ((4 : Nat))) (@Jnn.I64) (@dim.«%» ((2 : Nat))) (@half.HIGH) (@sx.S)))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_201 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((2 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I64) (@dim.«%» ((2 : Nat))))) >>= fun _ => ((okc_dim___ok_ ((4 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I32) (@dim.«%» ((4 : Nat))))) >>= fun _ => (okc_vcvtop___inst0_EXTEND_ok_ (@Jnn.I32) (@dim.«%» ((4 : Nat))) (@Jnn.I64) (@dim.«%» ((2 : Nat))) (@half.LOW) (@sx.U))) >>= fun _ => some (@instr.VCVTOP (@shape.«%X%» (@lanetype.I64) (@dim.«%» ((2 : Nat)))) (@shape.«%X%» (@lanetype.I32) (@dim.«%» ((4 : Nat)))) (@vcvtop__.inst0.EXTEND (@Jnn.I32) (@dim.«%» ((4 : Nat))) (@Jnn.I64) (@dim.«%» ((2 : Nat))) (@half.LOW) (@sx.U)))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_202 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((2 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I64) (@dim.«%» ((2 : Nat))))) >>= fun _ => ((okc_dim___ok_ ((4 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I32) (@dim.«%» ((4 : Nat))))) >>= fun _ => (okc_vcvtop___inst0_EXTEND_ok_ (@Jnn.I32) (@dim.«%» ((4 : Nat))) (@Jnn.I64) (@dim.«%» ((2 : Nat))) (@half.HIGH) (@sx.U))) >>= fun _ => some (@instr.VCVTOP (@shape.«%X%» (@lanetype.I64) (@dim.«%» ((2 : Nat)))) (@shape.«%X%» (@lanetype.I32) (@dim.«%» ((4 : Nat)))) (@vcvtop__.inst0.EXTEND (@Jnn.I32) (@dim.«%» ((4 : Nat))) (@Jnn.I64) (@dim.«%» ((2 : Nat))) (@half.HIGH) (@sx.U)))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_203 (pi : P instr) (g : Nat) : P instr := fun s =>
  match (((((okc_dim___ok_ ((2 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I64) (@dim.«%» ((2 : Nat))))) >>= fun _ => (ishapeOk (@shape.«%X%» (@lanetype.I64) (@dim.«%» ((2 : Nat))))))) >>= fun _ => some (@instr.VSHIFTOP (@ishape.«%» (@shape.«%X%» (@lanetype.I64) (@dim.«%» ((2 : Nat))))) (@vshiftop_.inst0.SHL (@Jnn.I64) (@dim.«%» ((2 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_204 (pi : P instr) (g : Nat) : P instr := fun s =>
  match (((((okc_dim___ok_ ((2 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I64) (@dim.«%» ((2 : Nat))))) >>= fun _ => (ishapeOk (@shape.«%X%» (@lanetype.I64) (@dim.«%» ((2 : Nat))))))) >>= fun _ => some (@instr.VSHIFTOP (@ishape.«%» (@shape.«%X%» (@lanetype.I64) (@dim.«%» ((2 : Nat))))) (@vshiftop_.inst0.SHR (@Jnn.I64) (@dim.«%» ((2 : Nat))) (@sx.S)))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_205 (pi : P instr) (g : Nat) : P instr := fun s =>
  match (((((okc_dim___ok_ ((2 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I64) (@dim.«%» ((2 : Nat))))) >>= fun _ => (ishapeOk (@shape.«%X%» (@lanetype.I64) (@dim.«%» ((2 : Nat))))))) >>= fun _ => some (@instr.VSHIFTOP (@ishape.«%» (@shape.«%X%» (@lanetype.I64) (@dim.«%» ((2 : Nat))))) (@vshiftop_.inst0.SHR (@Jnn.I64) (@dim.«%» ((2 : Nat))) (@sx.U)))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_206 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((2 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I64) (@dim.«%» ((2 : Nat)))))) >>= fun _ => some (@instr.VBINOP (@shape.«%X%» (@lanetype.I64) (@dim.«%» ((2 : Nat)))) (@vbinop_.inst0.ADD (@Jnn.I64) (@dim.«%» ((2 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_209 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((2 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I64) (@dim.«%» ((2 : Nat)))))) >>= fun _ => some (@instr.VBINOP (@shape.«%X%» (@lanetype.I64) (@dim.«%» ((2 : Nat)))) (@vbinop_.inst0.SUB (@Jnn.I64) (@dim.«%» ((2 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_213 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((2 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I64) (@dim.«%» ((2 : Nat))))) >>= fun _ => (okc_vbinop__inst0_MUL_ok_ (@Jnn.I64) (@dim.«%» ((2 : Nat))))) >>= fun _ => some (@instr.VBINOP (@shape.«%X%» (@lanetype.I64) (@dim.«%» ((2 : Nat)))) (@vbinop_.inst0.MUL (@Jnn.I64) (@dim.«%» ((2 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_214 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((2 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I64) (@dim.«%» ((2 : Nat)))))) >>= fun _ => some (@instr.VRELOP (@shape.«%X%» (@lanetype.I64) (@dim.«%» ((2 : Nat)))) (@vrelop_.inst0.EQ (@Jnn.I64) (@dim.«%» ((2 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_215 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((2 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I64) (@dim.«%» ((2 : Nat)))))) >>= fun _ => some (@instr.VRELOP (@shape.«%X%» (@lanetype.I64) (@dim.«%» ((2 : Nat)))) (@vrelop_.inst0.NE (@Jnn.I64) (@dim.«%» ((2 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_216 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((2 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I64) (@dim.«%» ((2 : Nat))))) >>= fun _ => (okc_vrelop__inst0_LT_ok_ (@Jnn.I64) (@dim.«%» ((2 : Nat))) (@sx.S))) >>= fun _ => some (@instr.VRELOP (@shape.«%X%» (@lanetype.I64) (@dim.«%» ((2 : Nat)))) (@vrelop_.inst0.LT (@Jnn.I64) (@dim.«%» ((2 : Nat))) (@sx.S)))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_217 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((2 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I64) (@dim.«%» ((2 : Nat))))) >>= fun _ => (okc_vrelop__inst0_GT_ok_ (@Jnn.I64) (@dim.«%» ((2 : Nat))) (@sx.S))) >>= fun _ => some (@instr.VRELOP (@shape.«%X%» (@lanetype.I64) (@dim.«%» ((2 : Nat)))) (@vrelop_.inst0.GT (@Jnn.I64) (@dim.«%» ((2 : Nat))) (@sx.S)))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_218 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((2 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I64) (@dim.«%» ((2 : Nat))))) >>= fun _ => (okc_vrelop__inst0_LE_ok_ (@Jnn.I64) (@dim.«%» ((2 : Nat))) (@sx.S))) >>= fun _ => some (@instr.VRELOP (@shape.«%X%» (@lanetype.I64) (@dim.«%» ((2 : Nat)))) (@vrelop_.inst0.LE (@Jnn.I64) (@dim.«%» ((2 : Nat))) (@sx.S)))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_219 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((2 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I64) (@dim.«%» ((2 : Nat))))) >>= fun _ => (okc_vrelop__inst0_GE_ok_ (@Jnn.I64) (@dim.«%» ((2 : Nat))) (@sx.S))) >>= fun _ => some (@instr.VRELOP (@shape.«%X%» (@lanetype.I64) (@dim.«%» ((2 : Nat)))) (@vrelop_.inst0.GE (@Jnn.I64) (@dim.«%» ((2 : Nat))) (@sx.S)))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_220 (pi : P instr) (g : Nat) : P instr := fun s =>
  match (((((okc_dim___ok_ ((2 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I64) (@dim.«%» ((2 : Nat))))) >>= fun _ => (ishapeOk (@shape.«%X%» (@lanetype.I64) (@dim.«%» ((2 : Nat)))))) >>= fun _ => (((okc_dim___ok_ ((4 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I32) (@dim.«%» ((4 : Nat))))) >>= fun _ => (ishapeOk (@shape.«%X%» (@lanetype.I32) (@dim.«%» ((4 : Nat)))))) >>= fun _ => (okc_vextbinop___inst0_EXTMUL_ok_ (@Jnn.I32) (@dim.«%» ((4 : Nat))) (@Jnn.I64) (@dim.«%» ((2 : Nat))) (@half.LOW) (@sx.S))) >>= fun _ => some (@instr.VEXTBINOP (@ishape.«%» (@shape.«%X%» (@lanetype.I64) (@dim.«%» ((2 : Nat))))) (@ishape.«%» (@shape.«%X%» (@lanetype.I32) (@dim.«%» ((4 : Nat))))) (@vextbinop__.inst0.EXTMUL (@Jnn.I32) (@dim.«%» ((4 : Nat))) (@Jnn.I64) (@dim.«%» ((2 : Nat))) (@half.LOW) (@sx.S)))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_221 (pi : P instr) (g : Nat) : P instr := fun s =>
  match (((((okc_dim___ok_ ((2 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I64) (@dim.«%» ((2 : Nat))))) >>= fun _ => (ishapeOk (@shape.«%X%» (@lanetype.I64) (@dim.«%» ((2 : Nat)))))) >>= fun _ => (((okc_dim___ok_ ((4 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I32) (@dim.«%» ((4 : Nat))))) >>= fun _ => (ishapeOk (@shape.«%X%» (@lanetype.I32) (@dim.«%» ((4 : Nat)))))) >>= fun _ => (okc_vextbinop___inst0_EXTMUL_ok_ (@Jnn.I32) (@dim.«%» ((4 : Nat))) (@Jnn.I64) (@dim.«%» ((2 : Nat))) (@half.HIGH) (@sx.S))) >>= fun _ => some (@instr.VEXTBINOP (@ishape.«%» (@shape.«%X%» (@lanetype.I64) (@dim.«%» ((2 : Nat))))) (@ishape.«%» (@shape.«%X%» (@lanetype.I32) (@dim.«%» ((4 : Nat))))) (@vextbinop__.inst0.EXTMUL (@Jnn.I32) (@dim.«%» ((4 : Nat))) (@Jnn.I64) (@dim.«%» ((2 : Nat))) (@half.HIGH) (@sx.S)))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_222 (pi : P instr) (g : Nat) : P instr := fun s =>
  match (((((okc_dim___ok_ ((2 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I64) (@dim.«%» ((2 : Nat))))) >>= fun _ => (ishapeOk (@shape.«%X%» (@lanetype.I64) (@dim.«%» ((2 : Nat)))))) >>= fun _ => (((okc_dim___ok_ ((4 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I32) (@dim.«%» ((4 : Nat))))) >>= fun _ => (ishapeOk (@shape.«%X%» (@lanetype.I32) (@dim.«%» ((4 : Nat)))))) >>= fun _ => (okc_vextbinop___inst0_EXTMUL_ok_ (@Jnn.I32) (@dim.«%» ((4 : Nat))) (@Jnn.I64) (@dim.«%» ((2 : Nat))) (@half.LOW) (@sx.U))) >>= fun _ => some (@instr.VEXTBINOP (@ishape.«%» (@shape.«%X%» (@lanetype.I64) (@dim.«%» ((2 : Nat))))) (@ishape.«%» (@shape.«%X%» (@lanetype.I32) (@dim.«%» ((4 : Nat))))) (@vextbinop__.inst0.EXTMUL (@Jnn.I32) (@dim.«%» ((4 : Nat))) (@Jnn.I64) (@dim.«%» ((2 : Nat))) (@half.LOW) (@sx.U)))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_223 (pi : P instr) (g : Nat) : P instr := fun s =>
  match (((((okc_dim___ok_ ((2 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I64) (@dim.«%» ((2 : Nat))))) >>= fun _ => (ishapeOk (@shape.«%X%» (@lanetype.I64) (@dim.«%» ((2 : Nat)))))) >>= fun _ => (((okc_dim___ok_ ((4 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I32) (@dim.«%» ((4 : Nat))))) >>= fun _ => (ishapeOk (@shape.«%X%» (@lanetype.I32) (@dim.«%» ((4 : Nat)))))) >>= fun _ => (okc_vextbinop___inst0_EXTMUL_ok_ (@Jnn.I32) (@dim.«%» ((4 : Nat))) (@Jnn.I64) (@dim.«%» ((2 : Nat))) (@half.HIGH) (@sx.U))) >>= fun _ => some (@instr.VEXTBINOP (@ishape.«%» (@shape.«%X%» (@lanetype.I64) (@dim.«%» ((2 : Nat))))) (@ishape.«%» (@shape.«%X%» (@lanetype.I32) (@dim.«%» ((4 : Nat))))) (@vextbinop__.inst0.EXTMUL (@Jnn.I32) (@dim.«%» ((4 : Nat))) (@Jnn.I64) (@dim.«%» ((2 : Nat))) (@half.HIGH) (@sx.U)))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_103 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((4 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.F32) (@dim.«%» ((4 : Nat)))))) >>= fun _ => some (@instr.VUNOP (@shape.«%X%» (@lanetype.F32) (@dim.«%» ((4 : Nat)))) (@vunop_.inst1.CEIL (@Fnn.F32) (@dim.«%» ((4 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_104 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((4 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.F32) (@dim.«%» ((4 : Nat)))))) >>= fun _ => some (@instr.VUNOP (@shape.«%X%» (@lanetype.F32) (@dim.«%» ((4 : Nat)))) (@vunop_.inst1.FLOOR (@Fnn.F32) (@dim.«%» ((4 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_105 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((4 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.F32) (@dim.«%» ((4 : Nat)))))) >>= fun _ => some (@instr.VUNOP (@shape.«%X%» (@lanetype.F32) (@dim.«%» ((4 : Nat)))) (@vunop_.inst1.TRUNC (@Fnn.F32) (@dim.«%» ((4 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_106 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((4 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.F32) (@dim.«%» ((4 : Nat)))))) >>= fun _ => some (@instr.VUNOP (@shape.«%X%» (@lanetype.F32) (@dim.«%» ((4 : Nat)))) (@vunop_.inst1.NEAREST (@Fnn.F32) (@dim.«%» ((4 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_224 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((4 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.F32) (@dim.«%» ((4 : Nat)))))) >>= fun _ => some (@instr.VUNOP (@shape.«%X%» (@lanetype.F32) (@dim.«%» ((4 : Nat)))) (@vunop_.inst1.ABS (@Fnn.F32) (@dim.«%» ((4 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_225 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((4 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.F32) (@dim.«%» ((4 : Nat)))))) >>= fun _ => some (@instr.VUNOP (@shape.«%X%» (@lanetype.F32) (@dim.«%» ((4 : Nat)))) (@vunop_.inst1.NEG (@Fnn.F32) (@dim.«%» ((4 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_227 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((4 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.F32) (@dim.«%» ((4 : Nat)))))) >>= fun _ => some (@instr.VUNOP (@shape.«%X%» (@lanetype.F32) (@dim.«%» ((4 : Nat)))) (@vunop_.inst1.SQRT (@Fnn.F32) (@dim.«%» ((4 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_228 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((4 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.F32) (@dim.«%» ((4 : Nat)))))) >>= fun _ => some (@instr.VBINOP (@shape.«%X%» (@lanetype.F32) (@dim.«%» ((4 : Nat)))) (@vbinop_.inst1.ADD (@Fnn.F32) (@dim.«%» ((4 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_229 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((4 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.F32) (@dim.«%» ((4 : Nat)))))) >>= fun _ => some (@instr.VBINOP (@shape.«%X%» (@lanetype.F32) (@dim.«%» ((4 : Nat)))) (@vbinop_.inst1.SUB (@Fnn.F32) (@dim.«%» ((4 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_230 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((4 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.F32) (@dim.«%» ((4 : Nat)))))) >>= fun _ => some (@instr.VBINOP (@shape.«%X%» (@lanetype.F32) (@dim.«%» ((4 : Nat)))) (@vbinop_.inst1.MUL (@Fnn.F32) (@dim.«%» ((4 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_231 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((4 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.F32) (@dim.«%» ((4 : Nat)))))) >>= fun _ => some (@instr.VBINOP (@shape.«%X%» (@lanetype.F32) (@dim.«%» ((4 : Nat)))) (@vbinop_.inst1.DIV (@Fnn.F32) (@dim.«%» ((4 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_232 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((4 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.F32) (@dim.«%» ((4 : Nat)))))) >>= fun _ => some (@instr.VBINOP (@shape.«%X%» (@lanetype.F32) (@dim.«%» ((4 : Nat)))) (@vbinop_.inst1.MIN (@Fnn.F32) (@dim.«%» ((4 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_233 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((4 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.F32) (@dim.«%» ((4 : Nat)))))) >>= fun _ => some (@instr.VBINOP (@shape.«%X%» (@lanetype.F32) (@dim.«%» ((4 : Nat)))) (@vbinop_.inst1.MAX (@Fnn.F32) (@dim.«%» ((4 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_234 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((4 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.F32) (@dim.«%» ((4 : Nat)))))) >>= fun _ => some (@instr.VBINOP (@shape.«%X%» (@lanetype.F32) (@dim.«%» ((4 : Nat)))) (@vbinop_.inst1.PMIN (@Fnn.F32) (@dim.«%» ((4 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_235 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((4 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.F32) (@dim.«%» ((4 : Nat)))))) >>= fun _ => some (@instr.VBINOP (@shape.«%X%» (@lanetype.F32) (@dim.«%» ((4 : Nat)))) (@vbinop_.inst1.PMAX (@Fnn.F32) (@dim.«%» ((4 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_269 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((4 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.F32) (@dim.«%» ((4 : Nat)))))) >>= fun _ => some (@instr.VBINOP (@shape.«%X%» (@lanetype.F32) (@dim.«%» ((4 : Nat)))) (@vbinop_.inst1.RELAXED_MIN (@Fnn.F32) (@dim.«%» ((4 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_270 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((4 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.F32) (@dim.«%» ((4 : Nat)))))) >>= fun _ => some (@instr.VBINOP (@shape.«%X%» (@lanetype.F32) (@dim.«%» ((4 : Nat)))) (@vbinop_.inst1.RELAXED_MAX (@Fnn.F32) (@dim.«%» ((4 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_261 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((4 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.F32) (@dim.«%» ((4 : Nat)))))) >>= fun _ => some (@instr.VTERNOP (@shape.«%X%» (@lanetype.F32) (@dim.«%» ((4 : Nat)))) (@vternop_.inst1.RELAXED_MADD (@Fnn.F32) (@dim.«%» ((4 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_262 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((4 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.F32) (@dim.«%» ((4 : Nat)))))) >>= fun _ => some (@instr.VTERNOP (@shape.«%X%» (@lanetype.F32) (@dim.«%» ((4 : Nat)))) (@vternop_.inst1.RELAXED_NMADD (@Fnn.F32) (@dim.«%» ((4 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_116 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((2 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.F64) (@dim.«%» ((2 : Nat)))))) >>= fun _ => some (@instr.VUNOP (@shape.«%X%» (@lanetype.F64) (@dim.«%» ((2 : Nat)))) (@vunop_.inst1.CEIL (@Fnn.F64) (@dim.«%» ((2 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_117 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((2 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.F64) (@dim.«%» ((2 : Nat)))))) >>= fun _ => some (@instr.VUNOP (@shape.«%X%» (@lanetype.F64) (@dim.«%» ((2 : Nat)))) (@vunop_.inst1.FLOOR (@Fnn.F64) (@dim.«%» ((2 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_122 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((2 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.F64) (@dim.«%» ((2 : Nat)))))) >>= fun _ => some (@instr.VUNOP (@shape.«%X%» (@lanetype.F64) (@dim.«%» ((2 : Nat)))) (@vunop_.inst1.TRUNC (@Fnn.F64) (@dim.«%» ((2 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_148 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((2 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.F64) (@dim.«%» ((2 : Nat)))))) >>= fun _ => some (@instr.VUNOP (@shape.«%X%» (@lanetype.F64) (@dim.«%» ((2 : Nat)))) (@vunop_.inst1.NEAREST (@Fnn.F64) (@dim.«%» ((2 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_236 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((2 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.F64) (@dim.«%» ((2 : Nat)))))) >>= fun _ => some (@instr.VUNOP (@shape.«%X%» (@lanetype.F64) (@dim.«%» ((2 : Nat)))) (@vunop_.inst1.ABS (@Fnn.F64) (@dim.«%» ((2 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_237 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((2 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.F64) (@dim.«%» ((2 : Nat)))))) >>= fun _ => some (@instr.VUNOP (@shape.«%X%» (@lanetype.F64) (@dim.«%» ((2 : Nat)))) (@vunop_.inst1.NEG (@Fnn.F64) (@dim.«%» ((2 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_239 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((2 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.F64) (@dim.«%» ((2 : Nat)))))) >>= fun _ => some (@instr.VUNOP (@shape.«%X%» (@lanetype.F64) (@dim.«%» ((2 : Nat)))) (@vunop_.inst1.SQRT (@Fnn.F64) (@dim.«%» ((2 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_240 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((2 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.F64) (@dim.«%» ((2 : Nat)))))) >>= fun _ => some (@instr.VBINOP (@shape.«%X%» (@lanetype.F64) (@dim.«%» ((2 : Nat)))) (@vbinop_.inst1.ADD (@Fnn.F64) (@dim.«%» ((2 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_241 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((2 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.F64) (@dim.«%» ((2 : Nat)))))) >>= fun _ => some (@instr.VBINOP (@shape.«%X%» (@lanetype.F64) (@dim.«%» ((2 : Nat)))) (@vbinop_.inst1.SUB (@Fnn.F64) (@dim.«%» ((2 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_242 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((2 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.F64) (@dim.«%» ((2 : Nat)))))) >>= fun _ => some (@instr.VBINOP (@shape.«%X%» (@lanetype.F64) (@dim.«%» ((2 : Nat)))) (@vbinop_.inst1.MUL (@Fnn.F64) (@dim.«%» ((2 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_243 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((2 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.F64) (@dim.«%» ((2 : Nat)))))) >>= fun _ => some (@instr.VBINOP (@shape.«%X%» (@lanetype.F64) (@dim.«%» ((2 : Nat)))) (@vbinop_.inst1.DIV (@Fnn.F64) (@dim.«%» ((2 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_244 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((2 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.F64) (@dim.«%» ((2 : Nat)))))) >>= fun _ => some (@instr.VBINOP (@shape.«%X%» (@lanetype.F64) (@dim.«%» ((2 : Nat)))) (@vbinop_.inst1.MIN (@Fnn.F64) (@dim.«%» ((2 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_245 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((2 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.F64) (@dim.«%» ((2 : Nat)))))) >>= fun _ => some (@instr.VBINOP (@shape.«%X%» (@lanetype.F64) (@dim.«%» ((2 : Nat)))) (@vbinop_.inst1.MAX (@Fnn.F64) (@dim.«%» ((2 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_246 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((2 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.F64) (@dim.«%» ((2 : Nat)))))) >>= fun _ => some (@instr.VBINOP (@shape.«%X%» (@lanetype.F64) (@dim.«%» ((2 : Nat)))) (@vbinop_.inst1.PMIN (@Fnn.F64) (@dim.«%» ((2 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_247 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((2 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.F64) (@dim.«%» ((2 : Nat)))))) >>= fun _ => some (@instr.VBINOP (@shape.«%X%» (@lanetype.F64) (@dim.«%» ((2 : Nat)))) (@vbinop_.inst1.PMAX (@Fnn.F64) (@dim.«%» ((2 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_271 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((2 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.F64) (@dim.«%» ((2 : Nat)))))) >>= fun _ => some (@instr.VBINOP (@shape.«%X%» (@lanetype.F64) (@dim.«%» ((2 : Nat)))) (@vbinop_.inst1.RELAXED_MIN (@Fnn.F64) (@dim.«%» ((2 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_272 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((2 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.F64) (@dim.«%» ((2 : Nat)))))) >>= fun _ => some (@instr.VBINOP (@shape.«%X%» (@lanetype.F64) (@dim.«%» ((2 : Nat)))) (@vbinop_.inst1.RELAXED_MAX (@Fnn.F64) (@dim.«%» ((2 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_263 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((2 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.F64) (@dim.«%» ((2 : Nat)))))) >>= fun _ => some (@instr.VTERNOP (@shape.«%X%» (@lanetype.F64) (@dim.«%» ((2 : Nat)))) (@vternop_.inst1.RELAXED_MADD (@Fnn.F64) (@dim.«%» ((2 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_264 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((2 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.F64) (@dim.«%» ((2 : Nat)))))) >>= fun _ => some (@instr.VTERNOP (@shape.«%X%» (@lanetype.F64) (@dim.«%» ((2 : Nat)))) (@vternop_.inst1.RELAXED_NMADD (@Fnn.F64) (@dim.«%» ((2 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_265 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((16 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I8) (@dim.«%» ((16 : Nat)))))) >>= fun _ => some (@instr.VTERNOP (@shape.«%X%» (@lanetype.I8) (@dim.«%» ((16 : Nat)))) (@vternop_.inst0.RELAXED_LANESELECT (@Jnn.I8) (@dim.«%» ((16 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_266 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((8 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I16) (@dim.«%» ((8 : Nat)))))) >>= fun _ => some (@instr.VTERNOP (@shape.«%X%» (@lanetype.I16) (@dim.«%» ((8 : Nat)))) (@vternop_.inst0.RELAXED_LANESELECT (@Jnn.I16) (@dim.«%» ((8 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_267 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((4 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I32) (@dim.«%» ((4 : Nat)))))) >>= fun _ => some (@instr.VTERNOP (@shape.«%X%» (@lanetype.I32) (@dim.«%» ((4 : Nat)))) (@vternop_.inst0.RELAXED_LANESELECT (@Jnn.I32) (@dim.«%» ((4 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_268 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((2 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I64) (@dim.«%» ((2 : Nat)))))) >>= fun _ => some (@instr.VTERNOP (@shape.«%X%» (@lanetype.I64) (@dim.«%» ((2 : Nat)))) (@vternop_.inst0.RELAXED_LANESELECT (@Jnn.I64) (@dim.«%» ((2 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_94 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((4 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.F32) (@dim.«%» ((4 : Nat))))) >>= fun _ => ((okc_dim___ok_ ((2 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.F64) (@dim.«%» ((2 : Nat))))) >>= fun _ => (okc_vcvtop___inst3_DEMOTE_ok_ (@Fnn.F64) (@dim.«%» ((2 : Nat))) (@Fnn.F32) (@dim.«%» ((4 : Nat))) (@zero.ZERO))) >>= fun _ => some (@instr.VCVTOP (@shape.«%X%» (@lanetype.F32) (@dim.«%» ((4 : Nat)))) (@shape.«%X%» (@lanetype.F64) (@dim.«%» ((2 : Nat)))) (@vcvtop__.inst3.DEMOTE (@Fnn.F64) (@dim.«%» ((2 : Nat))) (@Fnn.F32) (@dim.«%» ((4 : Nat))) (@zero.ZERO)))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_95 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((2 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.F64) (@dim.«%» ((2 : Nat))))) >>= fun _ => ((okc_dim___ok_ ((4 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.F32) (@dim.«%» ((4 : Nat))))) >>= fun _ => (okc_vcvtop___inst3_PROMOTELOW_ok_ (@Fnn.F32) (@dim.«%» ((4 : Nat))) (@Fnn.F64) (@dim.«%» ((2 : Nat))))) >>= fun _ => some (@instr.VCVTOP (@shape.«%X%» (@lanetype.F64) (@dim.«%» ((2 : Nat)))) (@shape.«%X%» (@lanetype.F32) (@dim.«%» ((4 : Nat)))) (@vcvtop__.inst3.PROMOTELOW (@Fnn.F32) (@dim.«%» ((4 : Nat))) (@Fnn.F64) (@dim.«%» ((2 : Nat)))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_248 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((4 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I32) (@dim.«%» ((4 : Nat))))) >>= fun _ => ((okc_dim___ok_ ((4 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.F32) (@dim.«%» ((4 : Nat))))) >>= fun _ => (okc_vcvtop___inst2_TRUNC_SAT_ok_ (@Fnn.F32) (@dim.«%» ((4 : Nat))) (@Inn.I32) (@dim.«%» ((4 : Nat))) (@sx.S) (none))) >>= fun _ => some (@instr.VCVTOP (@shape.«%X%» (@lanetype.I32) (@dim.«%» ((4 : Nat)))) (@shape.«%X%» (@lanetype.F32) (@dim.«%» ((4 : Nat)))) (@vcvtop__.inst2.TRUNC_SAT (@Fnn.F32) (@dim.«%» ((4 : Nat))) (@Inn.I32) (@dim.«%» ((4 : Nat))) (@sx.S) (none)))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_249 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((4 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I32) (@dim.«%» ((4 : Nat))))) >>= fun _ => ((okc_dim___ok_ ((4 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.F32) (@dim.«%» ((4 : Nat))))) >>= fun _ => (okc_vcvtop___inst2_TRUNC_SAT_ok_ (@Fnn.F32) (@dim.«%» ((4 : Nat))) (@Inn.I32) (@dim.«%» ((4 : Nat))) (@sx.U) (none))) >>= fun _ => some (@instr.VCVTOP (@shape.«%X%» (@lanetype.I32) (@dim.«%» ((4 : Nat)))) (@shape.«%X%» (@lanetype.F32) (@dim.«%» ((4 : Nat)))) (@vcvtop__.inst2.TRUNC_SAT (@Fnn.F32) (@dim.«%» ((4 : Nat))) (@Inn.I32) (@dim.«%» ((4 : Nat))) (@sx.U) (none)))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_250 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((4 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.F32) (@dim.«%» ((4 : Nat))))) >>= fun _ => ((okc_dim___ok_ ((4 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I32) (@dim.«%» ((4 : Nat))))) >>= fun _ => (okc_vcvtop___inst1_CONVERT_ok_ (@Jnn.I32) (@dim.«%» ((4 : Nat))) (@Fnn.F32) (@dim.«%» ((4 : Nat))) (none) (@sx.S))) >>= fun _ => some (@instr.VCVTOP (@shape.«%X%» (@lanetype.F32) (@dim.«%» ((4 : Nat)))) (@shape.«%X%» (@lanetype.I32) (@dim.«%» ((4 : Nat)))) (@vcvtop__.inst1.CONVERT (@Jnn.I32) (@dim.«%» ((4 : Nat))) (@Fnn.F32) (@dim.«%» ((4 : Nat))) (none) (@sx.S)))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_251 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((4 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.F32) (@dim.«%» ((4 : Nat))))) >>= fun _ => ((okc_dim___ok_ ((4 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I32) (@dim.«%» ((4 : Nat))))) >>= fun _ => (okc_vcvtop___inst1_CONVERT_ok_ (@Jnn.I32) (@dim.«%» ((4 : Nat))) (@Fnn.F32) (@dim.«%» ((4 : Nat))) (none) (@sx.U))) >>= fun _ => some (@instr.VCVTOP (@shape.«%X%» (@lanetype.F32) (@dim.«%» ((4 : Nat)))) (@shape.«%X%» (@lanetype.I32) (@dim.«%» ((4 : Nat)))) (@vcvtop__.inst1.CONVERT (@Jnn.I32) (@dim.«%» ((4 : Nat))) (@Fnn.F32) (@dim.«%» ((4 : Nat))) (none) (@sx.U)))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_252 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((4 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I32) (@dim.«%» ((4 : Nat))))) >>= fun _ => ((okc_dim___ok_ ((2 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.F64) (@dim.«%» ((2 : Nat))))) >>= fun _ => (okc_vcvtop___inst2_TRUNC_SAT_ok_ (@Fnn.F64) (@dim.«%» ((2 : Nat))) (@Inn.I32) (@dim.«%» ((4 : Nat))) (@sx.S) (some (@zero.ZERO)))) >>= fun _ => some (@instr.VCVTOP (@shape.«%X%» (@lanetype.I32) (@dim.«%» ((4 : Nat)))) (@shape.«%X%» (@lanetype.F64) (@dim.«%» ((2 : Nat)))) (@vcvtop__.inst2.TRUNC_SAT (@Fnn.F64) (@dim.«%» ((2 : Nat))) (@Inn.I32) (@dim.«%» ((4 : Nat))) (@sx.S) (some (@zero.ZERO))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_253 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((4 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I32) (@dim.«%» ((4 : Nat))))) >>= fun _ => ((okc_dim___ok_ ((2 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.F64) (@dim.«%» ((2 : Nat))))) >>= fun _ => (okc_vcvtop___inst2_TRUNC_SAT_ok_ (@Fnn.F64) (@dim.«%» ((2 : Nat))) (@Inn.I32) (@dim.«%» ((4 : Nat))) (@sx.U) (some (@zero.ZERO)))) >>= fun _ => some (@instr.VCVTOP (@shape.«%X%» (@lanetype.I32) (@dim.«%» ((4 : Nat)))) (@shape.«%X%» (@lanetype.F64) (@dim.«%» ((2 : Nat)))) (@vcvtop__.inst2.TRUNC_SAT (@Fnn.F64) (@dim.«%» ((2 : Nat))) (@Inn.I32) (@dim.«%» ((4 : Nat))) (@sx.U) (some (@zero.ZERO))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_254 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((2 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.F64) (@dim.«%» ((2 : Nat))))) >>= fun _ => ((okc_dim___ok_ ((4 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I32) (@dim.«%» ((4 : Nat))))) >>= fun _ => (okc_vcvtop___inst1_CONVERT_ok_ (@Jnn.I32) (@dim.«%» ((4 : Nat))) (@Fnn.F64) (@dim.«%» ((2 : Nat))) (some (@half.LOW)) (@sx.S))) >>= fun _ => some (@instr.VCVTOP (@shape.«%X%» (@lanetype.F64) (@dim.«%» ((2 : Nat)))) (@shape.«%X%» (@lanetype.I32) (@dim.«%» ((4 : Nat)))) (@vcvtop__.inst1.CONVERT (@Jnn.I32) (@dim.«%» ((4 : Nat))) (@Fnn.F64) (@dim.«%» ((2 : Nat))) (some (@half.LOW)) (@sx.S)))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_255 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((2 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.F64) (@dim.«%» ((2 : Nat))))) >>= fun _ => ((okc_dim___ok_ ((4 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I32) (@dim.«%» ((4 : Nat))))) >>= fun _ => (okc_vcvtop___inst1_CONVERT_ok_ (@Jnn.I32) (@dim.«%» ((4 : Nat))) (@Fnn.F64) (@dim.«%» ((2 : Nat))) (some (@half.LOW)) (@sx.U))) >>= fun _ => some (@instr.VCVTOP (@shape.«%X%» (@lanetype.F64) (@dim.«%» ((2 : Nat)))) (@shape.«%X%» (@lanetype.I32) (@dim.«%» ((4 : Nat)))) (@vcvtop__.inst1.CONVERT (@Jnn.I32) (@dim.«%» ((4 : Nat))) (@Fnn.F64) (@dim.«%» ((2 : Nat))) (some (@half.LOW)) (@sx.U)))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_257 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((4 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I32) (@dim.«%» ((4 : Nat))))) >>= fun _ => ((okc_dim___ok_ ((4 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.F32) (@dim.«%» ((4 : Nat))))) >>= fun _ => (okc_vcvtop___inst2_RELAXED_TRUNC_ok_ (@Fnn.F32) (@dim.«%» ((4 : Nat))) (@Inn.I32) (@dim.«%» ((4 : Nat))) (@sx.S) (none))) >>= fun _ => some (@instr.VCVTOP (@shape.«%X%» (@lanetype.I32) (@dim.«%» ((4 : Nat)))) (@shape.«%X%» (@lanetype.F32) (@dim.«%» ((4 : Nat)))) (@vcvtop__.inst2.RELAXED_TRUNC (@Fnn.F32) (@dim.«%» ((4 : Nat))) (@Inn.I32) (@dim.«%» ((4 : Nat))) (@sx.S) (none)))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_258 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((4 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I32) (@dim.«%» ((4 : Nat))))) >>= fun _ => ((okc_dim___ok_ ((4 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.F32) (@dim.«%» ((4 : Nat))))) >>= fun _ => (okc_vcvtop___inst2_RELAXED_TRUNC_ok_ (@Fnn.F32) (@dim.«%» ((4 : Nat))) (@Inn.I32) (@dim.«%» ((4 : Nat))) (@sx.U) (none))) >>= fun _ => some (@instr.VCVTOP (@shape.«%X%» (@lanetype.I32) (@dim.«%» ((4 : Nat)))) (@shape.«%X%» (@lanetype.F32) (@dim.«%» ((4 : Nat)))) (@vcvtop__.inst2.RELAXED_TRUNC (@Fnn.F32) (@dim.«%» ((4 : Nat))) (@Inn.I32) (@dim.«%» ((4 : Nat))) (@sx.U) (none)))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_259 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((4 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I32) (@dim.«%» ((4 : Nat))))) >>= fun _ => ((okc_dim___ok_ ((2 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.F64) (@dim.«%» ((2 : Nat))))) >>= fun _ => (okc_vcvtop___inst2_RELAXED_TRUNC_ok_ (@Fnn.F64) (@dim.«%» ((2 : Nat))) (@Inn.I32) (@dim.«%» ((4 : Nat))) (@sx.S) (some (@zero.ZERO)))) >>= fun _ => some (@instr.VCVTOP (@shape.«%X%» (@lanetype.I32) (@dim.«%» ((4 : Nat)))) (@shape.«%X%» (@lanetype.F64) (@dim.«%» ((2 : Nat)))) (@vcvtop__.inst2.RELAXED_TRUNC (@Fnn.F64) (@dim.«%» ((2 : Nat))) (@Inn.I32) (@dim.«%» ((4 : Nat))) (@sx.S) (some (@zero.ZERO))))) with
  | some v => some (v, s)
  | none => none

def pinstr.b253_260 (pi : P instr) (g : Nat) : P instr := fun s =>
  match ((((okc_dim___ok_ ((4 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.I32) (@dim.«%» ((4 : Nat))))) >>= fun _ => ((okc_dim___ok_ ((2 : Nat))) >>= fun _ => (okc_shape__X__ok_ (@lanetype.F64) (@dim.«%» ((2 : Nat))))) >>= fun _ => (okc_vcvtop___inst2_RELAXED_TRUNC_ok_ (@Fnn.F64) (@dim.«%» ((2 : Nat))) (@Inn.I32) (@dim.«%» ((4 : Nat))) (@sx.U) (some (@zero.ZERO)))) >>= fun _ => some (@instr.VCVTOP (@shape.«%X%» (@lanetype.I32) (@dim.«%» ((4 : Nat)))) (@shape.«%X%» (@lanetype.F64) (@dim.«%» ((2 : Nat)))) (@vcvtop__.inst2.RELAXED_TRUNC (@Fnn.F64) (@dim.«%» ((2 : Nat))) (@Inn.I32) (@dim.«%» ((4 : Nat))) (@sx.U) (some (@zero.ZERO))))) with
  | some v => some (v, s)
  | none => none

def pinstr.d251 (pi : P instr) (g : Nat) : Nat → P instr := fun c s =>
  bif Nat.ble 15 c then
    bif Nat.ble 23 c then
      bif Nat.ble 27 c then
        bif Nat.ble 29 c then
          bif Nat.ble 30 c then
            bif Nat.beq c 30 then
              pinstr.b251_30 pi g s
            else none
          else
            bif Nat.beq c 29 then
              pinstr.b251_29 pi g s
            else none
        else
          bif Nat.ble 28 c then
            bif Nat.beq c 28 then
              pinstr.b251_28 pi g s
            else none
          else
            bif Nat.beq c 27 then
              pinstr.b251_27 pi g s
            else none
      else
        bif Nat.ble 25 c then
          bif Nat.ble 26 c then
            bif Nat.beq c 26 then
              pinstr.b251_26 pi g s
            else none
          else
            bif Nat.beq c 25 then
              pinstr.b251_25 pi g s
            else none
        else
          bif Nat.ble 24 c then
            bif Nat.beq c 24 then
              pinstr.b251_24 pi g s
            else none
          else
            bif Nat.beq c 23 then
              pinstr.b251_23 pi g s
            else none
    else
      bif Nat.ble 19 c then
        bif Nat.ble 21 c then
          bif Nat.ble 22 c then
            bif Nat.beq c 22 then
              pinstr.b251_22 pi g s
            else none
          else
            bif Nat.beq c 21 then
              pinstr.b251_21 pi g s
            else none
        else
          bif Nat.ble 20 c then
            bif Nat.beq c 20 then
              pinstr.b251_20 pi g s
            else none
          else
            bif Nat.beq c 19 then
              pinstr.b251_19 pi g s
            else none
      else
        bif Nat.ble 17 c then
          bif Nat.ble 18 c then
            bif Nat.beq c 18 then
              pinstr.b251_18 pi g s
            else none
          else
            bif Nat.beq c 17 then
              pinstr.b251_17 pi g s
            else none
        else
          bif Nat.ble 16 c then
            bif Nat.beq c 16 then
              pinstr.b251_16 pi g s
            else none
          else
            bif Nat.beq c 15 then
              pinstr.b251_15 pi g s
            else none
  else
    bif Nat.ble 7 c then
      bif Nat.ble 11 c then
        bif Nat.ble 13 c then
          bif Nat.ble 14 c then
            bif Nat.beq c 14 then
              pinstr.b251_14 pi g s
            else none
          else
            bif Nat.beq c 13 then
              pinstr.b251_13 pi g s
            else none
        else
          bif Nat.ble 12 c then
            bif Nat.beq c 12 then
              pinstr.b251_12 pi g s
            else none
          else
            bif Nat.beq c 11 then
              pinstr.b251_11 pi g s
            else none
      else
        bif Nat.ble 9 c then
          bif Nat.ble 10 c then
            bif Nat.beq c 10 then
              pinstr.b251_10 pi g s
            else none
          else
            bif Nat.beq c 9 then
              pinstr.b251_9 pi g s
            else none
        else
          bif Nat.ble 8 c then
            bif Nat.beq c 8 then
              pinstr.b251_8 pi g s
            else none
          else
            bif Nat.beq c 7 then
              pinstr.b251_7 pi g s
            else none
    else
      bif Nat.ble 3 c then
        bif Nat.ble 5 c then
          bif Nat.ble 6 c then
            bif Nat.beq c 6 then
              pinstr.b251_6 pi g s
            else none
          else
            bif Nat.beq c 5 then
              pinstr.b251_5 pi g s
            else none
        else
          bif Nat.ble 4 c then
            bif Nat.beq c 4 then
              pinstr.b251_4 pi g s
            else none
          else
            bif Nat.beq c 3 then
              pinstr.b251_3 pi g s
            else none
      else
        bif Nat.ble 1 c then
          bif Nat.ble 2 c then
            bif Nat.beq c 2 then
              pinstr.b251_2 pi g s
            else none
          else
            bif Nat.beq c 1 then
              pinstr.b251_1 pi g s
            else none
        else
          bif Nat.beq c 0 then
            pinstr.b251_0 pi g s
          else none

def pinstr.d252 (pi : P instr) (g : Nat) : Nat → P instr := fun c s =>
  bif Nat.ble 9 c then
    bif Nat.ble 13 c then
      bif Nat.ble 15 c then
        bif Nat.ble 16 c then
          bif Nat.ble 17 c then
            bif Nat.beq c 17 then
              pinstr.b252_17 pi g s
            else none
          else
            bif Nat.beq c 16 then
              pinstr.b252_16 pi g s
            else none
        else
          bif Nat.beq c 15 then
            pinstr.b252_15 pi g s
          else none
      else
        bif Nat.ble 14 c then
          bif Nat.beq c 14 then
            pinstr.b252_14 pi g s
          else none
        else
          bif Nat.beq c 13 then
            pinstr.b252_13 pi g s
          else none
    else
      bif Nat.ble 11 c then
        bif Nat.ble 12 c then
          bif Nat.beq c 12 then
            pinstr.b252_12 pi g s
          else none
        else
          bif Nat.beq c 11 then
            pinstr.b252_11 pi g s
          else none
      else
        bif Nat.ble 10 c then
          bif Nat.beq c 10 then
            pinstr.b252_10 pi g s
          else none
        else
          bif Nat.beq c 9 then
            pinstr.b252_9 pi g s
          else none
  else
    bif Nat.ble 4 c then
      bif Nat.ble 6 c then
        bif Nat.ble 7 c then
          bif Nat.ble 8 c then
            bif Nat.beq c 8 then
              pinstr.b252_8 pi g s
            else none
          else
            bif Nat.beq c 7 then
              pinstr.b252_7 pi g s
            else none
        else
          bif Nat.beq c 6 then
            pinstr.b252_6 pi g s
          else none
      else
        bif Nat.ble 5 c then
          bif Nat.beq c 5 then
            pinstr.b252_5 pi g s
          else none
        else
          bif Nat.beq c 4 then
            pinstr.b252_4 pi g s
          else none
    else
      bif Nat.ble 2 c then
        bif Nat.ble 3 c then
          bif Nat.beq c 3 then
            pinstr.b252_3 pi g s
          else none
        else
          bif Nat.beq c 2 then
            pinstr.b252_2 pi g s
          else none
      else
        bif Nat.ble 1 c then
          bif Nat.beq c 1 then
            pinstr.b252_1 pi g s
          else none
        else
          bif Nat.beq c 0 then
            pinstr.b252_0 pi g s
          else none

def pinstr.d254 (pi : P instr) (g : Nat) : Nat → P instr := fun c s =>
  bif Nat.ble 45 c then
    bif Nat.ble 62 c then
      bif Nat.ble 70 c then
        bif Nat.ble 74 c then
          bif Nat.ble 76 c then
            bif Nat.ble 77 c then
              bif Nat.ble 78 c then
                bif Nat.beq c 78 then
                  pinstr.b254_78 pi g s
                else none
              else
                bif Nat.beq c 77 then
                  pinstr.b254_77 pi g s
                else none
            else
              bif Nat.beq c 76 then
                pinstr.b254_76 pi g s
              else none
          else
            bif Nat.ble 75 c then
              bif Nat.beq c 75 then
                pinstr.b254_75 pi g s
              else none
            else
              bif Nat.beq c 74 then
                pinstr.b254_74 pi g s
              else none
        else
          bif Nat.ble 72 c then
            bif Nat.ble 73 c then
              bif Nat.beq c 73 then
                pinstr.b254_73 pi g s
              else none
            else
              bif Nat.beq c 72 then
                pinstr.b254_72 pi g s
              else none
          else
            bif Nat.ble 71 c then
              bif Nat.beq c 71 then
                pinstr.b254_71 pi g s
              else none
            else
              bif Nat.beq c 70 then
                pinstr.b254_70 pi g s
              else none
      else
        bif Nat.ble 66 c then
          bif Nat.ble 68 c then
            bif Nat.ble 69 c then
              bif Nat.beq c 69 then
                pinstr.b254_69 pi g s
              else none
            else
              bif Nat.beq c 68 then
                pinstr.b254_68 pi g s
              else none
          else
            bif Nat.ble 67 c then
              bif Nat.beq c 67 then
                pinstr.b254_67 pi g s
              else none
            else
              bif Nat.beq c 66 then
                pinstr.b254_66 pi g s
              else none
        else
          bif Nat.ble 64 c then
            bif Nat.ble 65 c then
              bif Nat.beq c 65 then
                pinstr.b254_65 pi g s
              else none
            else
              bif Nat.beq c 64 then
                pinstr.b254_64 pi g s
              else none
          else
            bif Nat.ble 63 c then
              bif Nat.beq c 63 then
                pinstr.b254_63 pi g s
              else none
            else
              bif Nat.beq c 62 then
                pinstr.b254_62 pi g s
              else none
    else
      bif Nat.ble 53 c then
        bif Nat.ble 57 c then
          bif Nat.ble 59 c then
            bif Nat.ble 60 c then
              bif Nat.ble 61 c then
                bif Nat.beq c 61 then
                  pinstr.b254_61 pi g s
                else none
              else
                bif Nat.beq c 60 then
                  pinstr.b254_60 pi g s
                else none
            else
              bif Nat.beq c 59 then
                pinstr.b254_59 pi g s
              else none
          else
            bif Nat.ble 58 c then
              bif Nat.beq c 58 then
                pinstr.b254_58 pi g s
              else none
            else
              bif Nat.beq c 57 then
                pinstr.b254_57 pi g s
              else none
        else
          bif Nat.ble 55 c then
            bif Nat.ble 56 c then
              bif Nat.beq c 56 then
                pinstr.b254_56 pi g s
              else none
            else
              bif Nat.beq c 55 then
                pinstr.b254_55 pi g s
              else none
          else
            bif Nat.ble 54 c then
              bif Nat.beq c 54 then
                pinstr.b254_54 pi g s
              else none
            else
              bif Nat.beq c 53 then
                pinstr.b254_53 pi g s
              else none
      else
        bif Nat.ble 49 c then
          bif Nat.ble 51 c then
            bif Nat.ble 52 c then
              bif Nat.beq c 52 then
                pinstr.b254_52 pi g s
              else none
            else
              bif Nat.beq c 51 then
                pinstr.b254_51 pi g s
              else none
          else
            bif Nat.ble 50 c then
              bif Nat.beq c 50 then
                pinstr.b254_50 pi g s
              else none
            else
              bif Nat.beq c 49 then
                pinstr.b254_49 pi g s
              else none
        else
          bif Nat.ble 47 c then
            bif Nat.ble 48 c then
              bif Nat.beq c 48 then
                pinstr.b254_48 pi g s
              else none
            else
              bif Nat.beq c 47 then
                pinstr.b254_47 pi g s
              else none
          else
            bif Nat.ble 46 c then
              bif Nat.beq c 46 then
                pinstr.b254_46 pi g s
              else none
            else
              bif Nat.beq c 45 then
                pinstr.b254_45 pi g s
              else none
  else
    bif Nat.ble 28 c then
      bif Nat.ble 36 c then
        bif Nat.ble 40 c then
          bif Nat.ble 42 c then
            bif Nat.ble 43 c then
              bif Nat.ble 44 c then
                bif Nat.beq c 44 then
                  pinstr.b254_44 pi g s
                else none
              else
                bif Nat.beq c 43 then
                  pinstr.b254_43 pi g s
                else none
            else
              bif Nat.beq c 42 then
                pinstr.b254_42 pi g s
              else none
          else
            bif Nat.ble 41 c then
              bif Nat.beq c 41 then
                pinstr.b254_41 pi g s
              else none
            else
              bif Nat.beq c 40 then
                pinstr.b254_40 pi g s
              else none
        else
          bif Nat.ble 38 c then
            bif Nat.ble 39 c then
              bif Nat.beq c 39 then
                pinstr.b254_39 pi g s
              else none
            else
              bif Nat.beq c 38 then
                pinstr.b254_38 pi g s
              else none
          else
            bif Nat.ble 37 c then
              bif Nat.beq c 37 then
                pinstr.b254_37 pi g s
              else none
            else
              bif Nat.beq c 36 then
                pinstr.b254_36 pi g s
              else none
      else
        bif Nat.ble 32 c then
          bif Nat.ble 34 c then
            bif Nat.ble 35 c then
              bif Nat.beq c 35 then
                pinstr.b254_35 pi g s
              else none
            else
              bif Nat.beq c 34 then
                pinstr.b254_34 pi g s
              else none
          else
            bif Nat.ble 33 c then
              bif Nat.beq c 33 then
                pinstr.b254_33 pi g s
              else none
            else
              bif Nat.beq c 32 then
                pinstr.b254_32 pi g s
              else none
        else
          bif Nat.ble 30 c then
            bif Nat.ble 31 c then
              bif Nat.beq c 31 then
                pinstr.b254_31 pi g s
              else none
            else
              bif Nat.beq c 30 then
                pinstr.b254_30 pi g s
              else none
          else
            bif Nat.ble 29 c then
              bif Nat.beq c 29 then
                pinstr.b254_29 pi g s
              else none
            else
              bif Nat.beq c 28 then
                pinstr.b254_28 pi g s
              else none
    else
      bif Nat.ble 20 c then
        bif Nat.ble 24 c then
          bif Nat.ble 26 c then
            bif Nat.ble 27 c then
              bif Nat.beq c 27 then
                pinstr.b254_27 pi g s
              else none
            else
              bif Nat.beq c 26 then
                pinstr.b254_26 pi g s
              else none
          else
            bif Nat.ble 25 c then
              bif Nat.beq c 25 then
                pinstr.b254_25 pi g s
              else none
            else
              bif Nat.beq c 24 then
                pinstr.b254_24 pi g s
              else none
        else
          bif Nat.ble 22 c then
            bif Nat.ble 23 c then
              bif Nat.beq c 23 then
                pinstr.b254_23 pi g s
              else none
            else
              bif Nat.beq c 22 then
                pinstr.b254_22 pi g s
              else none
          else
            bif Nat.ble 21 c then
              bif Nat.beq c 21 then
                pinstr.b254_21 pi g s
              else none
            else
              bif Nat.beq c 20 then
                pinstr.b254_20 pi g s
              else none
      else
        bif Nat.ble 16 c then
          bif Nat.ble 18 c then
            bif Nat.ble 19 c then
              bif Nat.beq c 19 then
                pinstr.b254_19 pi g s
              else none
            else
              bif Nat.beq c 18 then
                pinstr.b254_18 pi g s
              else none
          else
            bif Nat.ble 17 c then
              bif Nat.beq c 17 then
                pinstr.b254_17 pi g s
              else none
            else
              bif Nat.beq c 16 then
                pinstr.b254_16 pi g s
              else none
        else
          bif Nat.ble 2 c then
            bif Nat.ble 3 c then
              bif Nat.beq c 3 then
                pinstr.b254_3 pi g s
              else none
            else
              bif Nat.beq c 2 then
                pinstr.b254_2 pi g s
              else none
          else
            bif Nat.ble 1 c then
              bif Nat.beq c 1 then
                pinstr.b254_1 pi g s
              else none
            else
              bif Nat.beq c 0 then
                pinstr.b254_0 pi g s
              else none

def pinstr.d253 (pi : P instr) (g : Nat) : Nat → P instr := fun c s =>
  bif Nat.ble 128 c then
    bif Nat.ble 205 c then
      bif Nat.ble 244 c then
        bif Nat.ble 260 c then
          bif Nat.ble 268 c then
            bif Nat.ble 272 c then
              bif Nat.ble 274 c then
                bif Nat.ble 275 c then
                  bif Nat.beq c 275 then
                    pinstr.b253_275 pi g s
                  else none
                else
                  bif Nat.beq c 274 then
                    pinstr.b253_274 pi g s
                  else none
              else
                bif Nat.ble 273 c then
                  bif Nat.beq c 273 then
                    pinstr.b253_273 pi g s
                  else none
                else
                  bif Nat.beq c 272 then
                    pinstr.b253_272 pi g s
                  else none
            else
              bif Nat.ble 270 c then
                bif Nat.ble 271 c then
                  bif Nat.beq c 271 then
                    pinstr.b253_271 pi g s
                  else none
                else
                  bif Nat.beq c 270 then
                    pinstr.b253_270 pi g s
                  else none
              else
                bif Nat.ble 269 c then
                  bif Nat.beq c 269 then
                    pinstr.b253_269 pi g s
                  else none
                else
                  bif Nat.beq c 268 then
                    pinstr.b253_268 pi g s
                  else none
          else
            bif Nat.ble 264 c then
              bif Nat.ble 266 c then
                bif Nat.ble 267 c then
                  bif Nat.beq c 267 then
                    pinstr.b253_267 pi g s
                  else none
                else
                  bif Nat.beq c 266 then
                    pinstr.b253_266 pi g s
                  else none
              else
                bif Nat.ble 265 c then
                  bif Nat.beq c 265 then
                    pinstr.b253_265 pi g s
                  else none
                else
                  bif Nat.beq c 264 then
                    pinstr.b253_264 pi g s
                  else none
            else
              bif Nat.ble 262 c then
                bif Nat.ble 263 c then
                  bif Nat.beq c 263 then
                    pinstr.b253_263 pi g s
                  else none
                else
                  bif Nat.beq c 262 then
                    pinstr.b253_262 pi g s
                  else none
              else
                bif Nat.ble 261 c then
                  bif Nat.beq c 261 then
                    pinstr.b253_261 pi g s
                  else none
                else
                  bif Nat.beq c 260 then
                    pinstr.b253_260 pi g s
                  else none
        else
          bif Nat.ble 252 c then
            bif Nat.ble 256 c then
              bif Nat.ble 258 c then
                bif Nat.ble 259 c then
                  bif Nat.beq c 259 then
                    pinstr.b253_259 pi g s
                  else none
                else
                  bif Nat.beq c 258 then
                    pinstr.b253_258 pi g s
                  else none
              else
                bif Nat.ble 257 c then
                  bif Nat.beq c 257 then
                    pinstr.b253_257 pi g s
                  else none
                else
                  bif Nat.beq c 256 then
                    pinstr.b253_256 pi g s
                  else none
            else
              bif Nat.ble 254 c then
                bif Nat.ble 255 c then
                  bif Nat.beq c 255 then
                    pinstr.b253_255 pi g s
                  else none
                else
                  bif Nat.beq c 254 then
                    pinstr.b253_254 pi g s
                  else none
              else
                bif Nat.ble 253 c then
                  bif Nat.beq c 253 then
                    pinstr.b253_253 pi g s
                  else none
                else
                  bif Nat.beq c 252 then
                    pinstr.b253_252 pi g s
                  else none
          else
            bif Nat.ble 248 c then
              bif Nat.ble 250 c then
                bif Nat.ble 251 c then
                  bif Nat.beq c 251 then
                    pinstr.b253_251 pi g s
                  else none
                else
                  bif Nat.beq c 250 then
                    pinstr.b253_250 pi g s
                  else none
              else
                bif Nat.ble 249 c then
                  bif Nat.beq c 249 then
                    pinstr.b253_249 pi g s
                  else none
                else
                  bif Nat.beq c 248 then
                    pinstr.b253_248 pi g s
                  else none
            else
              bif Nat.ble 246 c then
                bif Nat.ble 247 c then
                  bif Nat.beq c 247 then
                    pinstr.b253_247 pi g s
                  else none
                else
                  bif Nat.beq c 246 then
                    pinstr.b253_246 pi g s
                  else none
              else
                bif Nat.ble 245 c then
                  bif Nat.beq c 245 then
                    pinstr.b253_245 pi g s
                  else none
                else
                  bif Nat.beq c 244 then
                    pinstr.b253_244 pi g s
                  else none
      else
        bif Nat.ble 227 c then
          bif Nat.ble 235 c then
            bif Nat.ble 240 c then
              bif Nat.ble 242 c then
                bif Nat.ble 243 c then
                  bif Nat.beq c 243 then
                    pinstr.b253_243 pi g s
                  else none
                else
                  bif Nat.beq c 242 then
                    pinstr.b253_242 pi g s
                  else none
              else
                bif Nat.ble 241 c then
                  bif Nat.beq c 241 then
                    pinstr.b253_241 pi g s
                  else none
                else
                  bif Nat.beq c 240 then
                    pinstr.b253_240 pi g s
                  else none
            else
              bif Nat.ble 237 c then
                bif Nat.ble 239 c then
                  bif Nat.beq c 239 then
                    pinstr.b253_239 pi g s
                  else none
                else
                  bif Nat.beq c 237 then
                    pinstr.b253_237 pi g s
                  else none
              else
                bif Nat.ble 236 c then
                  bif Nat.beq c 236 then
                    pinstr.b253_236 pi g s
                  else none
                else
                  bif Nat.beq c 235 then
                    pinstr.b253_235 pi g s
                  else none
          else
            bif Nat.ble 231 c then
              bif Nat.ble 233 c then
                bif Nat.ble 234 c then
                  bif Nat.beq c 234 then
                    pinstr.b253_234 pi g s
                  else none
                else
                  bif Nat.beq c 233 then
                    pinstr.b253_233 pi g s
                  else none
              else
                bif Nat.ble 232 c then
                  bif Nat.beq c 232 then
                    pinstr.b253_232 pi g s
                  else none
                else
                  bif Nat.beq c 231 then
                    pinstr.b253_231 pi g s
                  else none
            else
              bif Nat.ble 229 c then
                bif Nat.ble 230 c then
                  bif Nat.beq c 230 then
                    pinstr.b253_230 pi g s
                  else none
                else
                  bif Nat.beq c 229 then
                    pinstr.b253_229 pi g s
                  else none
              else
                bif Nat.ble 228 c then
                  bif Nat.beq c 228 then
                    pinstr.b253_228 pi g s
                  else none
                else
                  bif Nat.beq c 227 then
                    pinstr.b253_227 pi g s
                  else none
        else
          bif Nat.ble 218 c then
            bif Nat.ble 222 c then
              bif Nat.ble 224 c then
                bif Nat.ble 225 c then
                  bif Nat.beq c 225 then
                    pinstr.b253_225 pi g s
                  else none
                else
                  bif Nat.beq c 224 then
                    pinstr.b253_224 pi g s
                  else none
              else
                bif Nat.ble 223 c then
                  bif Nat.beq c 223 then
                    pinstr.b253_223 pi g s
                  else none
                else
                  bif Nat.beq c 222 then
                    pinstr.b253_222 pi g s
                  else none
            else
              bif Nat.ble 220 c then
                bif Nat.ble 221 c then
                  bif Nat.beq c 221 then
                    pinstr.b253_221 pi g s
                  else none
                else
                  bif Nat.beq c 220 then
                    pinstr.b253_220 pi g s
                  else none
              else
                bif Nat.ble 219 c then
                  bif Nat.beq c 219 then
                    pinstr.b253_219 pi g s
                  else none
                else
                  bif Nat.beq c 218 then
                    pinstr.b253_218 pi g s
                  else none
          else
            bif Nat.ble 214 c then
              bif Nat.ble 216 c then
                bif Nat.ble 217 c then
                  bif Nat.beq c 217 then
                    pinstr.b253_217 pi g s
                  else none
                else
                  bif Nat.beq c 216 then
                    pinstr.b253_216 pi g s
                  else none
              else
                bif Nat.ble 215 c then
                  bif Nat.beq c 215 then
                    pinstr.b253_215 pi g s
                  else none
                else
                  bif Nat.beq c 214 then
                    pinstr.b253_214 pi g s
                  else none
            else
              bif Nat.ble 209 c then
                bif Nat.ble 213 c then
                  bif Nat.beq c 213 then
                    pinstr.b253_213 pi g s
                  else none
                else
                  bif Nat.beq c 209 then
                    pinstr.b253_209 pi g s
                  else none
              else
                bif Nat.ble 206 c then
                  bif Nat.beq c 206 then
                    pinstr.b253_206 pi g s
                  else none
                else
                  bif Nat.beq c 205 then
                    pinstr.b253_205 pi g s
                  else none
    else
      bif Nat.ble 161 c then
        bif Nat.ble 185 c then
          bif Nat.ble 195 c then
            bif Nat.ble 201 c then
              bif Nat.ble 203 c then
                bif Nat.ble 204 c then
                  bif Nat.beq c 204 then
                    pinstr.b253_204 pi g s
                  else none
                else
                  bif Nat.beq c 203 then
                    pinstr.b253_203 pi g s
                  else none
              else
                bif Nat.ble 202 c then
                  bif Nat.beq c 202 then
                    pinstr.b253_202 pi g s
                  else none
                else
                  bif Nat.beq c 201 then
                    pinstr.b253_201 pi g s
                  else none
            else
              bif Nat.ble 199 c then
                bif Nat.ble 200 c then
                  bif Nat.beq c 200 then
                    pinstr.b253_200 pi g s
                  else none
                else
                  bif Nat.beq c 199 then
                    pinstr.b253_199 pi g s
                  else none
              else
                bif Nat.ble 196 c then
                  bif Nat.beq c 196 then
                    pinstr.b253_196 pi g s
                  else none
                else
                  bif Nat.beq c 195 then
                    pinstr.b253_195 pi g s
                  else none
          else
            bif Nat.ble 190 c then
              bif Nat.ble 192 c then
                bif Nat.ble 193 c then
                  bif Nat.beq c 193 then
                    pinstr.b253_193 pi g s
                  else none
                else
                  bif Nat.beq c 192 then
                    pinstr.b253_192 pi g s
                  else none
              else
                bif Nat.ble 191 c then
                  bif Nat.beq c 191 then
                    pinstr.b253_191 pi g s
                  else none
                else
                  bif Nat.beq c 190 then
                    pinstr.b253_190 pi g s
                  else none
            else
              bif Nat.ble 188 c then
                bif Nat.ble 189 c then
                  bif Nat.beq c 189 then
                    pinstr.b253_189 pi g s
                  else none
                else
                  bif Nat.beq c 188 then
                    pinstr.b253_188 pi g s
                  else none
              else
                bif Nat.ble 186 c then
                  bif Nat.beq c 186 then
                    pinstr.b253_186 pi g s
                  else none
                else
                  bif Nat.beq c 185 then
                    pinstr.b253_185 pi g s
                  else none
        else
          bif Nat.ble 172 c then
            bif Nat.ble 181 c then
              bif Nat.ble 183 c then
                bif Nat.ble 184 c then
                  bif Nat.beq c 184 then
                    pinstr.b253_184 pi g s
                  else none
                else
                  bif Nat.beq c 183 then
                    pinstr.b253_183 pi g s
                  else none
              else
                bif Nat.ble 182 c then
                  bif Nat.beq c 182 then
                    pinstr.b253_182 pi g s
                  else none
                else
                  bif Nat.beq c 181 then
                    pinstr.b253_181 pi g s
                  else none
            else
              bif Nat.ble 174 c then
                bif Nat.ble 177 c then
                  bif Nat.beq c 177 then
                    pinstr.b253_177 pi g s
                  else none
                else
                  bif Nat.beq c 174 then
                    pinstr.b253_174 pi g s
                  else none
              else
                bif Nat.ble 173 c then
                  bif Nat.beq c 173 then
                    pinstr.b253_173 pi g s
                  else none
                else
                  bif Nat.beq c 172 then
                    pinstr.b253_172 pi g s
                  else none
          else
            bif Nat.ble 168 c then
              bif Nat.ble 170 c then
                bif Nat.ble 171 c then
                  bif Nat.beq c 171 then
                    pinstr.b253_171 pi g s
                  else none
                else
                  bif Nat.beq c 170 then
                    pinstr.b253_170 pi g s
                  else none
              else
                bif Nat.ble 169 c then
                  bif Nat.beq c 169 then
                    pinstr.b253_169 pi g s
                  else none
                else
                  bif Nat.beq c 168 then
                    pinstr.b253_168 pi g s
                  else none
            else
              bif Nat.ble 164 c then
                bif Nat.ble 167 c then
                  bif Nat.beq c 167 then
                    pinstr.b253_167 pi g s
                  else none
                else
                  bif Nat.beq c 164 then
                    pinstr.b253_164 pi g s
                  else none
              else
                bif Nat.ble 163 c then
                  bif Nat.beq c 163 then
                    pinstr.b253_163 pi g s
                  else none
                else
                  bif Nat.beq c 161 then
                    pinstr.b253_161 pi g s
                  else none
      else
        bif Nat.ble 144 c then
          bif Nat.ble 152 c then
            bif Nat.ble 157 c then
              bif Nat.ble 159 c then
                bif Nat.ble 160 c then
                  bif Nat.beq c 160 then
                    pinstr.b253_160 pi g s
                  else none
                else
                  bif Nat.beq c 159 then
                    pinstr.b253_159 pi g s
                  else none
              else
                bif Nat.ble 158 c then
                  bif Nat.beq c 158 then
                    pinstr.b253_158 pi g s
                  else none
                else
                  bif Nat.beq c 157 then
                    pinstr.b253_157 pi g s
                  else none
            else
              bif Nat.ble 155 c then
                bif Nat.ble 156 c then
                  bif Nat.beq c 156 then
                    pinstr.b253_156 pi g s
                  else none
                else
                  bif Nat.beq c 155 then
                    pinstr.b253_155 pi g s
                  else none
              else
                bif Nat.ble 153 c then
                  bif Nat.beq c 153 then
                    pinstr.b253_153 pi g s
                  else none
                else
                  bif Nat.beq c 152 then
                    pinstr.b253_152 pi g s
                  else none
          else
            bif Nat.ble 148 c then
              bif Nat.ble 150 c then
                bif Nat.ble 151 c then
                  bif Nat.beq c 151 then
                    pinstr.b253_151 pi g s
                  else none
                else
                  bif Nat.beq c 150 then
                    pinstr.b253_150 pi g s
                  else none
              else
                bif Nat.ble 149 c then
                  bif Nat.beq c 149 then
                    pinstr.b253_149 pi g s
                  else none
                else
                  bif Nat.beq c 148 then
                    pinstr.b253_148 pi g s
                  else none
            else
              bif Nat.ble 146 c then
                bif Nat.ble 147 c then
                  bif Nat.beq c 147 then
                    pinstr.b253_147 pi g s
                  else none
                else
                  bif Nat.beq c 146 then
                    pinstr.b253_146 pi g s
                  else none
              else
                bif Nat.ble 145 c then
                  bif Nat.beq c 145 then
                    pinstr.b253_145 pi g s
                  else none
                else
                  bif Nat.beq c 144 then
                    pinstr.b253_144 pi g s
                  else none
        else
          bif Nat.ble 136 c then
            bif Nat.ble 140 c then
              bif Nat.ble 142 c then
                bif Nat.ble 143 c then
                  bif Nat.beq c 143 then
                    pinstr.b253_143 pi g s
                  else none
                else
                  bif Nat.beq c 142 then
                    pinstr.b253_142 pi g s
                  else none
              else
                bif Nat.ble 141 c then
                  bif Nat.beq c 141 then
                    pinstr.b253_141 pi g s
                  else none
                else
                  bif Nat.beq c 140 then
                    pinstr.b253_140 pi g s
                  else none
            else
              bif Nat.ble 138 c then
                bif Nat.ble 139 c then
                  bif Nat.beq c 139 then
                    pinstr.b253_139 pi g s
                  else none
                else
                  bif Nat.beq c 138 then
                    pinstr.b253_138 pi g s
                  else none
              else
                bif Nat.ble 137 c then
                  bif Nat.beq c 137 then
                    pinstr.b253_137 pi g s
                  else none
                else
                  bif Nat.beq c 136 then
                    pinstr.b253_136 pi g s
                  else none
          else
            bif Nat.ble 132 c then
              bif Nat.ble 134 c then
                bif Nat.ble 135 c then
                  bif Nat.beq c 135 then
                    pinstr.b253_135 pi g s
                  else none
                else
                  bif Nat.beq c 134 then
                    pinstr.b253_134 pi g s
                  else none
              else
                bif Nat.ble 133 c then
                  bif Nat.beq c 133 then
                    pinstr.b253_133 pi g s
                  else none
                else
                  bif Nat.beq c 132 then
                    pinstr.b253_132 pi g s
                  else none
            else
              bif Nat.ble 130 c then
                bif Nat.ble 131 c then
                  bif Nat.beq c 131 then
                    pinstr.b253_131 pi g s
                  else none
                else
                  bif Nat.beq c 130 then
                    pinstr.b253_130 pi g s
                  else none
              else
                bif Nat.ble 129 c then
                  bif Nat.beq c 129 then
                    pinstr.b253_129 pi g s
                  else none
                else
                  bif Nat.beq c 128 then
                    pinstr.b253_128 pi g s
                  else none
  else
    bif Nat.ble 64 c then
      bif Nat.ble 96 c then
        bif Nat.ble 112 c then
          bif Nat.ble 120 c then
            bif Nat.ble 124 c then
              bif Nat.ble 126 c then
                bif Nat.ble 127 c then
                  bif Nat.beq c 127 then
                    pinstr.b253_127 pi g s
                  else none
                else
                  bif Nat.beq c 126 then
                    pinstr.b253_126 pi g s
                  else none
              else
                bif Nat.ble 125 c then
                  bif Nat.beq c 125 then
                    pinstr.b253_125 pi g s
                  else none
                else
                  bif Nat.beq c 124 then
                    pinstr.b253_124 pi g s
                  else none
            else
              bif Nat.ble 122 c then
                bif Nat.ble 123 c then
                  bif Nat.beq c 123 then
                    pinstr.b253_123 pi g s
                  else none
                else
                  bif Nat.beq c 122 then
                    pinstr.b253_122 pi g s
                  else none
              else
                bif Nat.ble 121 c then
                  bif Nat.beq c 121 then
                    pinstr.b253_121 pi g s
                  else none
                else
                  bif Nat.beq c 120 then
                    pinstr.b253_120 pi g s
                  else none
          else
            bif Nat.ble 116 c then
              bif Nat.ble 118 c then
                bif Nat.ble 119 c then
                  bif Nat.beq c 119 then
                    pinstr.b253_119 pi g s
                  else none
                else
                  bif Nat.beq c 118 then
                    pinstr.b253_118 pi g s
                  else none
              else
                bif Nat.ble 117 c then
                  bif Nat.beq c 117 then
                    pinstr.b253_117 pi g s
                  else none
                else
                  bif Nat.beq c 116 then
                    pinstr.b253_116 pi g s
                  else none
            else
              bif Nat.ble 114 c then
                bif Nat.ble 115 c then
                  bif Nat.beq c 115 then
                    pinstr.b253_115 pi g s
                  else none
                else
                  bif Nat.beq c 114 then
                    pinstr.b253_114 pi g s
                  else none
              else
                bif Nat.ble 113 c then
                  bif Nat.beq c 113 then
                    pinstr.b253_113 pi g s
                  else none
                else
                  bif Nat.beq c 112 then
                    pinstr.b253_112 pi g s
                  else none
        else
          bif Nat.ble 104 c then
            bif Nat.ble 108 c then
              bif Nat.ble 110 c then
                bif Nat.ble 111 c then
                  bif Nat.beq c 111 then
                    pinstr.b253_111 pi g s
                  else none
                else
                  bif Nat.beq c 110 then
                    pinstr.b253_110 pi g s
                  else none
              else
                bif Nat.ble 109 c then
                  bif Nat.beq c 109 then
                    pinstr.b253_109 pi g s
                  else none
                else
                  bif Nat.beq c 108 then
                    pinstr.b253_108 pi g s
                  else none
            else
              bif Nat.ble 106 c then
                bif Nat.ble 107 c then
                  bif Nat.beq c 107 then
                    pinstr.b253_107 pi g s
                  else none
                else
                  bif Nat.beq c 106 then
                    pinstr.b253_106 pi g s
                  else none
              else
                bif Nat.ble 105 c then
                  bif Nat.beq c 105 then
                    pinstr.b253_105 pi g s
                  else none
                else
                  bif Nat.beq c 104 then
                    pinstr.b253_104 pi g s
                  else none
          else
            bif Nat.ble 100 c then
              bif Nat.ble 102 c then
                bif Nat.ble 103 c then
                  bif Nat.beq c 103 then
                    pinstr.b253_103 pi g s
                  else none
                else
                  bif Nat.beq c 102 then
                    pinstr.b253_102 pi g s
                  else none
              else
                bif Nat.ble 101 c then
                  bif Nat.beq c 101 then
                    pinstr.b253_101 pi g s
                  else none
                else
                  bif Nat.beq c 100 then
                    pinstr.b253_100 pi g s
                  else none
            else
              bif Nat.ble 98 c then
                bif Nat.ble 99 c then
                  bif Nat.beq c 99 then
                    pinstr.b253_99 pi g s
                  else none
                else
                  bif Nat.beq c 98 then
                    pinstr.b253_98 pi g s
                  else none
              else
                bif Nat.ble 97 c then
                  bif Nat.beq c 97 then
                    pinstr.b253_97 pi g s
                  else none
                else
                  bif Nat.beq c 96 then
                    pinstr.b253_96 pi g s
                  else none
      else
        bif Nat.ble 80 c then
          bif Nat.ble 88 c then
            bif Nat.ble 92 c then
              bif Nat.ble 94 c then
                bif Nat.ble 95 c then
                  bif Nat.beq c 95 then
                    pinstr.b253_95 pi g s
                  else none
                else
                  bif Nat.beq c 94 then
                    pinstr.b253_94 pi g s
                  else none
              else
                bif Nat.ble 93 c then
                  bif Nat.beq c 93 then
                    pinstr.b253_93 pi g s
                  else none
                else
                  bif Nat.beq c 92 then
                    pinstr.b253_92 pi g s
                  else none
            else
              bif Nat.ble 90 c then
                bif Nat.ble 91 c then
                  bif Nat.beq c 91 then
                    pinstr.b253_91 pi g s
                  else none
                else
                  bif Nat.beq c 90 then
                    pinstr.b253_90 pi g s
                  else none
              else
                bif Nat.ble 89 c then
                  bif Nat.beq c 89 then
                    pinstr.b253_89 pi g s
                  else none
                else
                  bif Nat.beq c 88 then
                    pinstr.b253_88 pi g s
                  else none
          else
            bif Nat.ble 84 c then
              bif Nat.ble 86 c then
                bif Nat.ble 87 c then
                  bif Nat.beq c 87 then
                    pinstr.b253_87 pi g s
                  else none
                else
                  bif Nat.beq c 86 then
                    pinstr.b253_86 pi g s
                  else none
              else
                bif Nat.ble 85 c then
                  bif Nat.beq c 85 then
                    pinstr.b253_85 pi g s
                  else none
                else
                  bif Nat.beq c 84 then
                    pinstr.b253_84 pi g s
                  else none
            else
              bif Nat.ble 82 c then
                bif Nat.ble 83 c then
                  bif Nat.beq c 83 then
                    pinstr.b253_83 pi g s
                  else none
                else
                  bif Nat.beq c 82 then
                    pinstr.b253_82 pi g s
                  else none
              else
                bif Nat.ble 81 c then
                  bif Nat.beq c 81 then
                    pinstr.b253_81 pi g s
                  else none
                else
                  bif Nat.beq c 80 then
                    pinstr.b253_80 pi g s
                  else none
        else
          bif Nat.ble 72 c then
            bif Nat.ble 76 c then
              bif Nat.ble 78 c then
                bif Nat.ble 79 c then
                  bif Nat.beq c 79 then
                    pinstr.b253_79 pi g s
                  else none
                else
                  bif Nat.beq c 78 then
                    pinstr.b253_78 pi g s
                  else none
              else
                bif Nat.ble 77 c then
                  bif Nat.beq c 77 then
                    pinstr.b253_77 pi g s
                  else none
                else
                  bif Nat.beq c 76 then
                    pinstr.b253_76 pi g s
                  else none
            else
              bif Nat.ble 74 c then
                bif Nat.ble 75 c then
                  bif Nat.beq c 75 then
                    pinstr.b253_75 pi g s
                  else none
                else
                  bif Nat.beq c 74 then
                    pinstr.b253_74 pi g s
                  else none
              else
                bif Nat.ble 73 c then
                  bif Nat.beq c 73 then
                    pinstr.b253_73 pi g s
                  else none
                else
                  bif Nat.beq c 72 then
                    pinstr.b253_72 pi g s
                  else none
          else
            bif Nat.ble 68 c then
              bif Nat.ble 70 c then
                bif Nat.ble 71 c then
                  bif Nat.beq c 71 then
                    pinstr.b253_71 pi g s
                  else none
                else
                  bif Nat.beq c 70 then
                    pinstr.b253_70 pi g s
                  else none
              else
                bif Nat.ble 69 c then
                  bif Nat.beq c 69 then
                    pinstr.b253_69 pi g s
                  else none
                else
                  bif Nat.beq c 68 then
                    pinstr.b253_68 pi g s
                  else none
            else
              bif Nat.ble 66 c then
                bif Nat.ble 67 c then
                  bif Nat.beq c 67 then
                    pinstr.b253_67 pi g s
                  else none
                else
                  bif Nat.beq c 66 then
                    pinstr.b253_66 pi g s
                  else none
              else
                bif Nat.ble 65 c then
                  bif Nat.beq c 65 then
                    pinstr.b253_65 pi g s
                  else none
                else
                  bif Nat.beq c 64 then
                    pinstr.b253_64 pi g s
                  else none
    else
      bif Nat.ble 32 c then
        bif Nat.ble 48 c then
          bif Nat.ble 56 c then
            bif Nat.ble 60 c then
              bif Nat.ble 62 c then
                bif Nat.ble 63 c then
                  bif Nat.beq c 63 then
                    pinstr.b253_63 pi g s
                  else none
                else
                  bif Nat.beq c 62 then
                    pinstr.b253_62 pi g s
                  else none
              else
                bif Nat.ble 61 c then
                  bif Nat.beq c 61 then
                    pinstr.b253_61 pi g s
                  else none
                else
                  bif Nat.beq c 60 then
                    pinstr.b253_60 pi g s
                  else none
            else
              bif Nat.ble 58 c then
                bif Nat.ble 59 c then
                  bif Nat.beq c 59 then
                    pinstr.b253_59 pi g s
                  else none
                else
                  bif Nat.beq c 58 then
                    pinstr.b253_58 pi g s
                  else none
              else
                bif Nat.ble 57 c then
                  bif Nat.beq c 57 then
                    pinstr.b253_57 pi g s
                  else none
                else
                  bif Nat.beq c 56 then
                    pinstr.b253_56 pi g s
                  else none
          else
            bif Nat.ble 52 c then
              bif Nat.ble 54 c then
                bif Nat.ble 55 c then
                  bif Nat.beq c 55 then
                    pinstr.b253_55 pi g s
                  else none
                else
                  bif Nat.beq c 54 then
                    pinstr.b253_54 pi g s
                  else none
              else
                bif Nat.ble 53 c then
                  bif Nat.beq c 53 then
                    pinstr.b253_53 pi g s
                  else none
                else
                  bif Nat.beq c 52 then
                    pinstr.b253_52 pi g s
                  else none
            else
              bif Nat.ble 50 c then
                bif Nat.ble 51 c then
                  bif Nat.beq c 51 then
                    pinstr.b253_51 pi g s
                  else none
                else
                  bif Nat.beq c 50 then
                    pinstr.b253_50 pi g s
                  else none
              else
                bif Nat.ble 49 c then
                  bif Nat.beq c 49 then
                    pinstr.b253_49 pi g s
                  else none
                else
                  bif Nat.beq c 48 then
                    pinstr.b253_48 pi g s
                  else none
        else
          bif Nat.ble 40 c then
            bif Nat.ble 44 c then
              bif Nat.ble 46 c then
                bif Nat.ble 47 c then
                  bif Nat.beq c 47 then
                    pinstr.b253_47 pi g s
                  else none
                else
                  bif Nat.beq c 46 then
                    pinstr.b253_46 pi g s
                  else none
              else
                bif Nat.ble 45 c then
                  bif Nat.beq c 45 then
                    pinstr.b253_45 pi g s
                  else none
                else
                  bif Nat.beq c 44 then
                    pinstr.b253_44 pi g s
                  else none
            else
              bif Nat.ble 42 c then
                bif Nat.ble 43 c then
                  bif Nat.beq c 43 then
                    pinstr.b253_43 pi g s
                  else none
                else
                  bif Nat.beq c 42 then
                    pinstr.b253_42 pi g s
                  else none
              else
                bif Nat.ble 41 c then
                  bif Nat.beq c 41 then
                    pinstr.b253_41 pi g s
                  else none
                else
                  bif Nat.beq c 40 then
                    pinstr.b253_40 pi g s
                  else none
          else
            bif Nat.ble 36 c then
              bif Nat.ble 38 c then
                bif Nat.ble 39 c then
                  bif Nat.beq c 39 then
                    pinstr.b253_39 pi g s
                  else none
                else
                  bif Nat.beq c 38 then
                    pinstr.b253_38 pi g s
                  else none
              else
                bif Nat.ble 37 c then
                  bif Nat.beq c 37 then
                    pinstr.b253_37 pi g s
                  else none
                else
                  bif Nat.beq c 36 then
                    pinstr.b253_36 pi g s
                  else none
            else
              bif Nat.ble 34 c then
                bif Nat.ble 35 c then
                  bif Nat.beq c 35 then
                    pinstr.b253_35 pi g s
                  else none
                else
                  bif Nat.beq c 34 then
                    pinstr.b253_34 pi g s
                  else none
              else
                bif Nat.ble 33 c then
                  bif Nat.beq c 33 then
                    pinstr.b253_33 pi g s
                  else none
                else
                  bif Nat.beq c 32 then
                    pinstr.b253_32 pi g s
                  else none
      else
        bif Nat.ble 16 c then
          bif Nat.ble 24 c then
            bif Nat.ble 28 c then
              bif Nat.ble 30 c then
                bif Nat.ble 31 c then
                  bif Nat.beq c 31 then
                    pinstr.b253_31 pi g s
                  else none
                else
                  bif Nat.beq c 30 then
                    pinstr.b253_30 pi g s
                  else none
              else
                bif Nat.ble 29 c then
                  bif Nat.beq c 29 then
                    pinstr.b253_29 pi g s
                  else none
                else
                  bif Nat.beq c 28 then
                    pinstr.b253_28 pi g s
                  else none
            else
              bif Nat.ble 26 c then
                bif Nat.ble 27 c then
                  bif Nat.beq c 27 then
                    pinstr.b253_27 pi g s
                  else none
                else
                  bif Nat.beq c 26 then
                    pinstr.b253_26 pi g s
                  else none
              else
                bif Nat.ble 25 c then
                  bif Nat.beq c 25 then
                    pinstr.b253_25 pi g s
                  else none
                else
                  bif Nat.beq c 24 then
                    pinstr.b253_24 pi g s
                  else none
          else
            bif Nat.ble 20 c then
              bif Nat.ble 22 c then
                bif Nat.ble 23 c then
                  bif Nat.beq c 23 then
                    pinstr.b253_23 pi g s
                  else none
                else
                  bif Nat.beq c 22 then
                    pinstr.b253_22 pi g s
                  else none
              else
                bif Nat.ble 21 c then
                  bif Nat.beq c 21 then
                    pinstr.b253_21 pi g s
                  else none
                else
                  bif Nat.beq c 20 then
                    pinstr.b253_20 pi g s
                  else none
            else
              bif Nat.ble 18 c then
                bif Nat.ble 19 c then
                  bif Nat.beq c 19 then
                    pinstr.b253_19 pi g s
                  else none
                else
                  bif Nat.beq c 18 then
                    pinstr.b253_18 pi g s
                  else none
              else
                bif Nat.ble 17 c then
                  bif Nat.beq c 17 then
                    pinstr.b253_17 pi g s
                  else none
                else
                  bif Nat.beq c 16 then
                    pinstr.b253_16 pi g s
                  else none
        else
          bif Nat.ble 8 c then
            bif Nat.ble 12 c then
              bif Nat.ble 14 c then
                bif Nat.ble 15 c then
                  bif Nat.beq c 15 then
                    pinstr.b253_15 pi g s
                  else none
                else
                  bif Nat.beq c 14 then
                    pinstr.b253_14 pi g s
                  else none
              else
                bif Nat.ble 13 c then
                  bif Nat.beq c 13 then
                    pinstr.b253_13 pi g s
                  else none
                else
                  bif Nat.beq c 12 then
                    pinstr.b253_12 pi g s
                  else none
            else
              bif Nat.ble 10 c then
                bif Nat.ble 11 c then
                  bif Nat.beq c 11 then
                    pinstr.b253_11 pi g s
                  else none
                else
                  bif Nat.beq c 10 then
                    pinstr.b253_10 pi g s
                  else none
              else
                bif Nat.ble 9 c then
                  bif Nat.beq c 9 then
                    pinstr.b253_9 pi g s
                  else none
                else
                  bif Nat.beq c 8 then
                    pinstr.b253_8 pi g s
                  else none
          else
            bif Nat.ble 4 c then
              bif Nat.ble 6 c then
                bif Nat.ble 7 c then
                  bif Nat.beq c 7 then
                    pinstr.b253_7 pi g s
                  else none
                else
                  bif Nat.beq c 6 then
                    pinstr.b253_6 pi g s
                  else none
              else
                bif Nat.ble 5 c then
                  bif Nat.beq c 5 then
                    pinstr.b253_5 pi g s
                  else none
                else
                  bif Nat.beq c 4 then
                    pinstr.b253_4 pi g s
                  else none
            else
              bif Nat.ble 2 c then
                bif Nat.ble 3 c then
                  bif Nat.beq c 3 then
                    pinstr.b253_3 pi g s
                  else none
                else
                  bif Nat.beq c 2 then
                    pinstr.b253_2 pi g s
                  else none
              else
                bif Nat.ble 1 c then
                  bif Nat.beq c 1 then
                    pinstr.b253_1 pi g s
                  else none
                else
                  bif Nat.beq c 0 then
                    pinstr.b253_0 pi g s
                  else none

def pinstr : Nat → P instr
  | 0 => fun _ => none
  | g + 1 => fun s => match s with
    | b :: s =>
      bif Nat.ble 110 b then
        bif Nat.ble 159 b then
          bif Nat.ble 183 b then
            bif Nat.ble 195 b then
              bif Nat.ble 212 b then
                bif Nat.ble 251 b then
                  bif Nat.ble 253 b then
                    bif Nat.ble 254 b then
                      bif Nat.beq b 254 then
                        (match pu32 g s with
                          | some (.«%» c, s) => pinstr.d254 (pinstr g) g c s
                          | none => none)
                      else none
                    else
                      bif Nat.beq b 253 then
                        (match pu32 g s with
                          | some (.«%» c, s) => pinstr.d253 (pinstr g) g c s
                          | none => none)
                      else none
                  else
                    bif Nat.ble 252 b then
                      bif Nat.beq b 252 then
                        (match pu32 g s with
                          | some (.«%» c, s) => pinstr.d252 (pinstr g) g c s
                          | none => none)
                      else none
                    else
                      bif Nat.beq b 251 then
                        (match pu32 g s with
                          | some (.«%» c, s) => pinstr.d251 (pinstr g) g c s
                          | none => none)
                      else none
                else
                  bif Nat.ble 213 b then
                    bif Nat.ble 214 b then
                      bif Nat.beq b 214 then
                        pinstr.b214 (pinstr g) g s
                      else none
                    else
                      bif Nat.beq b 213 then
                        pinstr.b213 (pinstr g) g s
                      else none
                  else
                    bif Nat.beq b 212 then
                      pinstr.b212 (pinstr g) g s
                    else none
              else
                bif Nat.ble 209 b then
                  bif Nat.ble 210 b then
                    bif Nat.ble 211 b then
                      bif Nat.beq b 211 then
                        pinstr.b211 (pinstr g) g s
                      else none
                    else
                      bif Nat.beq b 210 then
                        pinstr.b210 (pinstr g) g s
                      else none
                  else
                    bif Nat.beq b 209 then
                      pinstr.b209 (pinstr g) g s
                    else none
                else
                  bif Nat.ble 196 b then
                    bif Nat.ble 208 b then
                      bif Nat.beq b 208 then
                        pinstr.b208 (pinstr g) g s
                      else none
                    else
                      bif Nat.beq b 196 then
                        pinstr.b196 (pinstr g) g s
                      else none
                  else
                    bif Nat.beq b 195 then
                      pinstr.b195 (pinstr g) g s
                    else none
            else
              bif Nat.ble 189 b then
                bif Nat.ble 192 b then
                  bif Nat.ble 193 b then
                    bif Nat.ble 194 b then
                      bif Nat.beq b 194 then
                        pinstr.b194 (pinstr g) g s
                      else none
                    else
                      bif Nat.beq b 193 then
                        pinstr.b193 (pinstr g) g s
                      else none
                  else
                    bif Nat.beq b 192 then
                      pinstr.b192 (pinstr g) g s
                    else none
                else
                  bif Nat.ble 190 b then
                    bif Nat.ble 191 b then
                      bif Nat.beq b 191 then
                        pinstr.b191 (pinstr g) g s
                      else none
                    else
                      bif Nat.beq b 190 then
                        pinstr.b190 (pinstr g) g s
                      else none
                  else
                    bif Nat.beq b 189 then
                      pinstr.b189 (pinstr g) g s
                    else none
              else
                bif Nat.ble 186 b then
                  bif Nat.ble 187 b then
                    bif Nat.ble 188 b then
                      bif Nat.beq b 188 then
                        pinstr.b188 (pinstr g) g s
                      else none
                    else
                      bif Nat.beq b 187 then
                        pinstr.b187 (pinstr g) g s
                      else none
                  else
                    bif Nat.beq b 186 then
                      pinstr.b186 (pinstr g) g s
                    else none
                else
                  bif Nat.ble 184 b then
                    bif Nat.ble 185 b then
                      bif Nat.beq b 185 then
                        pinstr.b185 (pinstr g) g s
                      else none
                    else
                      bif Nat.beq b 184 then
                        pinstr.b184 (pinstr g) g s
                      else none
                  else
                    bif Nat.beq b 183 then
                      pinstr.b183 (pinstr g) g s
                    else none
          else
            bif Nat.ble 171 b then
              bif Nat.ble 177 b then
                bif Nat.ble 180 b then
                  bif Nat.ble 181 b then
                    bif Nat.ble 182 b then
                      bif Nat.beq b 182 then
                        pinstr.b182 (pinstr g) g s
                      else none
                    else
                      bif Nat.beq b 181 then
                        pinstr.b181 (pinstr g) g s
                      else none
                  else
                    bif Nat.beq b 180 then
                      pinstr.b180 (pinstr g) g s
                    else none
                else
                  bif Nat.ble 178 b then
                    bif Nat.ble 179 b then
                      bif Nat.beq b 179 then
                        pinstr.b179 (pinstr g) g s
                      else none
                    else
                      bif Nat.beq b 178 then
                        pinstr.b178 (pinstr g) g s
                      else none
                  else
                    bif Nat.beq b 177 then
                      pinstr.b177 (pinstr g) g s
                    else none
              else
                bif Nat.ble 174 b then
                  bif Nat.ble 175 b then
                    bif Nat.ble 176 b then
                      bif Nat.beq b 176 then
                        pinstr.b176 (pinstr g) g s
                      else none
                    else
                      bif Nat.beq b 175 then
                        pinstr.b175 (pinstr g) g s
                      else none
                  else
                    bif Nat.beq b 174 then
                      pinstr.b174 (pinstr g) g s
                    else none
                else
                  bif Nat.ble 172 b then
                    bif Nat.ble 173 b then
                      bif Nat.beq b 173 then
                        pinstr.b173 (pinstr g) g s
                      else none
                    else
                      bif Nat.beq b 172 then
                        pinstr.b172 (pinstr g) g s
                      else none
                  else
                    bif Nat.beq b 171 then
                      pinstr.b171 (pinstr g) g s
                    else none
            else
              bif Nat.ble 165 b then
                bif Nat.ble 168 b then
                  bif Nat.ble 169 b then
                    bif Nat.ble 170 b then
                      bif Nat.beq b 170 then
                        pinstr.b170 (pinstr g) g s
                      else none
                    else
                      bif Nat.beq b 169 then
                        pinstr.b169 (pinstr g) g s
                      else none
                  else
                    bif Nat.beq b 168 then
                      pinstr.b168 (pinstr g) g s
                    else none
                else
                  bif Nat.ble 166 b then
                    bif Nat.ble 167 b then
                      bif Nat.beq b 167 then
                        pinstr.b167 (pinstr g) g s
                      else none
                    else
                      bif Nat.beq b 166 then
                        pinstr.b166 (pinstr g) g s
                      else none
                  else
                    bif Nat.beq b 165 then
                      pinstr.b165 (pinstr g) g s
                    else none
              else
                bif Nat.ble 162 b then
                  bif Nat.ble 163 b then
                    bif Nat.ble 164 b then
                      bif Nat.beq b 164 then
                        pinstr.b164 (pinstr g) g s
                      else none
                    else
                      bif Nat.beq b 163 then
                        pinstr.b163 (pinstr g) g s
                      else none
                  else
                    bif Nat.beq b 162 then
                      pinstr.b162 (pinstr g) g s
                    else none
                else
                  bif Nat.ble 160 b then
                    bif Nat.ble 161 b then
                      bif Nat.beq b 161 then
                        pinstr.b161 (pinstr g) g s
                      else none
                    else
                      bif Nat.beq b 160 then
                        pinstr.b160 (pinstr g) g s
                      else none
                  else
                    bif Nat.beq b 159 then
                      pinstr.b159 (pinstr g) g s
                    else none
        else
          bif Nat.ble 134 b then
            bif Nat.ble 146 b then
              bif Nat.ble 152 b then
                bif Nat.ble 155 b then
                  bif Nat.ble 157 b then
                    bif Nat.ble 158 b then
                      bif Nat.beq b 158 then
                        pinstr.b158 (pinstr g) g s
                      else none
                    else
                      bif Nat.beq b 157 then
                        pinstr.b157 (pinstr g) g s
                      else none
                  else
                    bif Nat.ble 156 b then
                      bif Nat.beq b 156 then
                        pinstr.b156 (pinstr g) g s
                      else none
                    else
                      bif Nat.beq b 155 then
                        pinstr.b155 (pinstr g) g s
                      else none
                else
                  bif Nat.ble 153 b then
                    bif Nat.ble 154 b then
                      bif Nat.beq b 154 then
                        pinstr.b154 (pinstr g) g s
                      else none
                    else
                      bif Nat.beq b 153 then
                        pinstr.b153 (pinstr g) g s
                      else none
                  else
                    bif Nat.beq b 152 then
                      pinstr.b152 (pinstr g) g s
                    else none
              else
                bif Nat.ble 149 b then
                  bif Nat.ble 150 b then
                    bif Nat.ble 151 b then
                      bif Nat.beq b 151 then
                        pinstr.b151 (pinstr g) g s
                      else none
                    else
                      bif Nat.beq b 150 then
                        pinstr.b150 (pinstr g) g s
                      else none
                  else
                    bif Nat.beq b 149 then
                      pinstr.b149 (pinstr g) g s
                    else none
                else
                  bif Nat.ble 147 b then
                    bif Nat.ble 148 b then
                      bif Nat.beq b 148 then
                        pinstr.b148 (pinstr g) g s
                      else none
                    else
                      bif Nat.beq b 147 then
                        pinstr.b147 (pinstr g) g s
                      else none
                  else
                    bif Nat.beq b 146 then
                      pinstr.b146 (pinstr g) g s
                    else none
            else
              bif Nat.ble 140 b then
                bif Nat.ble 143 b then
                  bif Nat.ble 144 b then
                    bif Nat.ble 145 b then
                      bif Nat.beq b 145 then
                        pinstr.b145 (pinstr g) g s
                      else none
                    else
                      bif Nat.beq b 144 then
                        pinstr.b144 (pinstr g) g s
                      else none
                  else
                    bif Nat.beq b 143 then
                      pinstr.b143 (pinstr g) g s
                    else none
                else
                  bif Nat.ble 141 b then
                    bif Nat.ble 142 b then
                      bif Nat.beq b 142 then
                        pinstr.b142 (pinstr g) g s
                      else none
                    else
                      bif Nat.beq b 141 then
                        pinstr.b141 (pinstr g) g s
                      else none
                  else
                    bif Nat.beq b 140 then
                      pinstr.b140 (pinstr g) g s
                    else none
              else
                bif Nat.ble 137 b then
                  bif Nat.ble 138 b then
                    bif Nat.ble 139 b then
                      bif Nat.beq b 139 then
                        pinstr.b139 (pinstr g) g s
                      else none
                    else
                      bif Nat.beq b 138 then
                        pinstr.b138 (pinstr g) g s
                      else none
                  else
                    bif Nat.beq b 137 then
                      pinstr.b137 (pinstr g) g s
                    else none
                else
                  bif Nat.ble 135 b then
                    bif Nat.ble 136 b then
                      bif Nat.beq b 136 then
                        pinstr.b136 (pinstr g) g s
                      else none
                    else
                      bif Nat.beq b 135 then
                        pinstr.b135 (pinstr g) g s
                      else none
                  else
                    bif Nat.beq b 134 then
                      pinstr.b134 (pinstr g) g s
                    else none
          else
            bif Nat.ble 122 b then
              bif Nat.ble 128 b then
                bif Nat.ble 131 b then
                  bif Nat.ble 132 b then
                    bif Nat.ble 133 b then
                      bif Nat.beq b 133 then
                        pinstr.b133 (pinstr g) g s
                      else none
                    else
                      bif Nat.beq b 132 then
                        pinstr.b132 (pinstr g) g s
                      else none
                  else
                    bif Nat.beq b 131 then
                      pinstr.b131 (pinstr g) g s
                    else none
                else
                  bif Nat.ble 129 b then
                    bif Nat.ble 130 b then
                      bif Nat.beq b 130 then
                        pinstr.b130 (pinstr g) g s
                      else none
                    else
                      bif Nat.beq b 129 then
                        pinstr.b129 (pinstr g) g s
                      else none
                  else
                    bif Nat.beq b 128 then
                      pinstr.b128 (pinstr g) g s
                    else none
              else
                bif Nat.ble 125 b then
                  bif Nat.ble 126 b then
                    bif Nat.ble 127 b then
                      bif Nat.beq b 127 then
                        pinstr.b127 (pinstr g) g s
                      else none
                    else
                      bif Nat.beq b 126 then
                        pinstr.b126 (pinstr g) g s
                      else none
                  else
                    bif Nat.beq b 125 then
                      pinstr.b125 (pinstr g) g s
                    else none
                else
                  bif Nat.ble 123 b then
                    bif Nat.ble 124 b then
                      bif Nat.beq b 124 then
                        pinstr.b124 (pinstr g) g s
                      else none
                    else
                      bif Nat.beq b 123 then
                        pinstr.b123 (pinstr g) g s
                      else none
                  else
                    bif Nat.beq b 122 then
                      pinstr.b122 (pinstr g) g s
                    else none
            else
              bif Nat.ble 116 b then
                bif Nat.ble 119 b then
                  bif Nat.ble 120 b then
                    bif Nat.ble 121 b then
                      bif Nat.beq b 121 then
                        pinstr.b121 (pinstr g) g s
                      else none
                    else
                      bif Nat.beq b 120 then
                        pinstr.b120 (pinstr g) g s
                      else none
                  else
                    bif Nat.beq b 119 then
                      pinstr.b119 (pinstr g) g s
                    else none
                else
                  bif Nat.ble 117 b then
                    bif Nat.ble 118 b then
                      bif Nat.beq b 118 then
                        pinstr.b118 (pinstr g) g s
                      else none
                    else
                      bif Nat.beq b 117 then
                        pinstr.b117 (pinstr g) g s
                      else none
                  else
                    bif Nat.beq b 116 then
                      pinstr.b116 (pinstr g) g s
                    else none
              else
                bif Nat.ble 113 b then
                  bif Nat.ble 114 b then
                    bif Nat.ble 115 b then
                      bif Nat.beq b 115 then
                        pinstr.b115 (pinstr g) g s
                      else none
                    else
                      bif Nat.beq b 114 then
                        pinstr.b114 (pinstr g) g s
                      else none
                  else
                    bif Nat.beq b 113 then
                      pinstr.b113 (pinstr g) g s
                    else none
                else
                  bif Nat.ble 111 b then
                    bif Nat.ble 112 b then
                      bif Nat.beq b 112 then
                        pinstr.b112 (pinstr g) g s
                      else none
                    else
                      bif Nat.beq b 111 then
                        pinstr.b111 (pinstr g) g s
                      else none
                  else
                    bif Nat.beq b 110 then
                      pinstr.b110 (pinstr g) g s
                    else none
      else
        bif Nat.ble 61 b then
          bif Nat.ble 85 b then
            bif Nat.ble 97 b then
              bif Nat.ble 103 b then
                bif Nat.ble 106 b then
                  bif Nat.ble 108 b then
                    bif Nat.ble 109 b then
                      bif Nat.beq b 109 then
                        pinstr.b109 (pinstr g) g s
                      else none
                    else
                      bif Nat.beq b 108 then
                        pinstr.b108 (pinstr g) g s
                      else none
                  else
                    bif Nat.ble 107 b then
                      bif Nat.beq b 107 then
                        pinstr.b107 (pinstr g) g s
                      else none
                    else
                      bif Nat.beq b 106 then
                        pinstr.b106 (pinstr g) g s
                      else none
                else
                  bif Nat.ble 104 b then
                    bif Nat.ble 105 b then
                      bif Nat.beq b 105 then
                        pinstr.b105 (pinstr g) g s
                      else none
                    else
                      bif Nat.beq b 104 then
                        pinstr.b104 (pinstr g) g s
                      else none
                  else
                    bif Nat.beq b 103 then
                      pinstr.b103 (pinstr g) g s
                    else none
              else
                bif Nat.ble 100 b then
                  bif Nat.ble 101 b then
                    bif Nat.ble 102 b then
                      bif Nat.beq b 102 then
                        pinstr.b102 (pinstr g) g s
                      else none
                    else
                      bif Nat.beq b 101 then
                        pinstr.b101 (pinstr g) g s
                      else none
                  else
                    bif Nat.beq b 100 then
                      pinstr.b100 (pinstr g) g s
                    else none
                else
                  bif Nat.ble 98 b then
                    bif Nat.ble 99 b then
                      bif Nat.beq b 99 then
                        pinstr.b99 (pinstr g) g s
                      else none
                    else
                      bif Nat.beq b 98 then
                        pinstr.b98 (pinstr g) g s
                      else none
                  else
                    bif Nat.beq b 97 then
                      pinstr.b97 (pinstr g) g s
                    else none
            else
              bif Nat.ble 91 b then
                bif Nat.ble 94 b then
                  bif Nat.ble 95 b then
                    bif Nat.ble 96 b then
                      bif Nat.beq b 96 then
                        pinstr.b96 (pinstr g) g s
                      else none
                    else
                      bif Nat.beq b 95 then
                        pinstr.b95 (pinstr g) g s
                      else none
                  else
                    bif Nat.beq b 94 then
                      pinstr.b94 (pinstr g) g s
                    else none
                else
                  bif Nat.ble 92 b then
                    bif Nat.ble 93 b then
                      bif Nat.beq b 93 then
                        pinstr.b93 (pinstr g) g s
                      else none
                    else
                      bif Nat.beq b 92 then
                        pinstr.b92 (pinstr g) g s
                      else none
                  else
                    bif Nat.beq b 91 then
                      pinstr.b91 (pinstr g) g s
                    else none
              else
                bif Nat.ble 88 b then
                  bif Nat.ble 89 b then
                    bif Nat.ble 90 b then
                      bif Nat.beq b 90 then
                        pinstr.b90 (pinstr g) g s
                      else none
                    else
                      bif Nat.beq b 89 then
                        pinstr.b89 (pinstr g) g s
                      else none
                  else
                    bif Nat.beq b 88 then
                      pinstr.b88 (pinstr g) g s
                    else none
                else
                  bif Nat.ble 86 b then
                    bif Nat.ble 87 b then
                      bif Nat.beq b 87 then
                        pinstr.b87 (pinstr g) g s
                      else none
                    else
                      bif Nat.beq b 86 then
                        pinstr.b86 (pinstr g) g s
                      else none
                  else
                    bif Nat.beq b 85 then
                      pinstr.b85 (pinstr g) g s
                    else none
          else
            bif Nat.ble 73 b then
              bif Nat.ble 79 b then
                bif Nat.ble 82 b then
                  bif Nat.ble 83 b then
                    bif Nat.ble 84 b then
                      bif Nat.beq b 84 then
                        pinstr.b84 (pinstr g) g s
                      else none
                    else
                      bif Nat.beq b 83 then
                        pinstr.b83 (pinstr g) g s
                      else none
                  else
                    bif Nat.beq b 82 then
                      pinstr.b82 (pinstr g) g s
                    else none
                else
                  bif Nat.ble 80 b then
                    bif Nat.ble 81 b then
                      bif Nat.beq b 81 then
                        pinstr.b81 (pinstr g) g s
                      else none
                    else
                      bif Nat.beq b 80 then
                        pinstr.b80 (pinstr g) g s
                      else none
                  else
                    bif Nat.beq b 79 then
                      pinstr.b79 (pinstr g) g s
                    else none
              else
                bif Nat.ble 76 b then
                  bif Nat.ble 77 b then
                    bif Nat.ble 78 b then
                      bif Nat.beq b 78 then
                        pinstr.b78 (pinstr g) g s
                      else none
                    else
                      bif Nat.beq b 77 then
                        pinstr.b77 (pinstr g) g s
                      else none
                  else
                    bif Nat.beq b 76 then
                      pinstr.b76 (pinstr g) g s
                    else none
                else
                  bif Nat.ble 74 b then
                    bif Nat.ble 75 b then
                      bif Nat.beq b 75 then
                        pinstr.b75 (pinstr g) g s
                      else none
                    else
                      bif Nat.beq b 74 then
                        pinstr.b74 (pinstr g) g s
                      else none
                  else
                    bif Nat.beq b 73 then
                      pinstr.b73 (pinstr g) g s
                    else none
            else
              bif Nat.ble 67 b then
                bif Nat.ble 70 b then
                  bif Nat.ble 71 b then
                    bif Nat.ble 72 b then
                      bif Nat.beq b 72 then
                        pinstr.b72 (pinstr g) g s
                      else none
                    else
                      bif Nat.beq b 71 then
                        pinstr.b71 (pinstr g) g s
                      else none
                  else
                    bif Nat.beq b 70 then
                      pinstr.b70 (pinstr g) g s
                    else none
                else
                  bif Nat.ble 68 b then
                    bif Nat.ble 69 b then
                      bif Nat.beq b 69 then
                        pinstr.b69 (pinstr g) g s
                      else none
                    else
                      bif Nat.beq b 68 then
                        pinstr.b68 (pinstr g) g s
                      else none
                  else
                    bif Nat.beq b 67 then
                      pinstr.b67 (pinstr g) g s
                    else none
              else
                bif Nat.ble 64 b then
                  bif Nat.ble 65 b then
                    bif Nat.ble 66 b then
                      bif Nat.beq b 66 then
                        pinstr.b66 (pinstr g) g s
                      else none
                    else
                      bif Nat.beq b 65 then
                        pinstr.b65 (pinstr g) g s
                      else none
                  else
                    bif Nat.beq b 64 then
                      pinstr.b64 (pinstr g) g s
                    else none
                else
                  bif Nat.ble 62 b then
                    bif Nat.ble 63 b then
                      bif Nat.beq b 63 then
                        pinstr.b63 (pinstr g) g s
                      else none
                    else
                      bif Nat.beq b 62 then
                        pinstr.b62 (pinstr g) g s
                      else none
                  else
                    bif Nat.beq b 61 then
                      pinstr.b61 (pinstr g) g s
                    else none
        else
          bif Nat.ble 35 b then
            bif Nat.ble 48 b then
              bif Nat.ble 54 b then
                bif Nat.ble 57 b then
                  bif Nat.ble 59 b then
                    bif Nat.ble 60 b then
                      bif Nat.beq b 60 then
                        pinstr.b60 (pinstr g) g s
                      else none
                    else
                      bif Nat.beq b 59 then
                        pinstr.b59 (pinstr g) g s
                      else none
                  else
                    bif Nat.ble 58 b then
                      bif Nat.beq b 58 then
                        pinstr.b58 (pinstr g) g s
                      else none
                    else
                      bif Nat.beq b 57 then
                        pinstr.b57 (pinstr g) g s
                      else none
                else
                  bif Nat.ble 55 b then
                    bif Nat.ble 56 b then
                      bif Nat.beq b 56 then
                        pinstr.b56 (pinstr g) g s
                      else none
                    else
                      bif Nat.beq b 55 then
                        pinstr.b55 (pinstr g) g s
                      else none
                  else
                    bif Nat.beq b 54 then
                      pinstr.b54 (pinstr g) g s
                    else none
              else
                bif Nat.ble 51 b then
                  bif Nat.ble 52 b then
                    bif Nat.ble 53 b then
                      bif Nat.beq b 53 then
                        pinstr.b53 (pinstr g) g s
                      else none
                    else
                      bif Nat.beq b 52 then
                        pinstr.b52 (pinstr g) g s
                      else none
                  else
                    bif Nat.beq b 51 then
                      pinstr.b51 (pinstr g) g s
                    else none
                else
                  bif Nat.ble 49 b then
                    bif Nat.ble 50 b then
                      bif Nat.beq b 50 then
                        pinstr.b50 (pinstr g) g s
                      else none
                    else
                      bif Nat.beq b 49 then
                        pinstr.b49 (pinstr g) g s
                      else none
                  else
                    bif Nat.beq b 48 then
                      pinstr.b48 (pinstr g) g s
                    else none
            else
              bif Nat.ble 42 b then
                bif Nat.ble 45 b then
                  bif Nat.ble 46 b then
                    bif Nat.ble 47 b then
                      bif Nat.beq b 47 then
                        pinstr.b47 (pinstr g) g s
                      else none
                    else
                      bif Nat.beq b 46 then
                        pinstr.b46 (pinstr g) g s
                      else none
                  else
                    bif Nat.beq b 45 then
                      pinstr.b45 (pinstr g) g s
                    else none
                else
                  bif Nat.ble 43 b then
                    bif Nat.ble 44 b then
                      bif Nat.beq b 44 then
                        pinstr.b44 (pinstr g) g s
                      else none
                    else
                      bif Nat.beq b 43 then
                        pinstr.b43 (pinstr g) g s
                      else none
                  else
                    bif Nat.beq b 42 then
                      pinstr.b42 (pinstr g) g s
                    else none
              else
                bif Nat.ble 38 b then
                  bif Nat.ble 40 b then
                    bif Nat.ble 41 b then
                      bif Nat.beq b 41 then
                        pinstr.b41 (pinstr g) g s
                      else none
                    else
                      bif Nat.beq b 40 then
                        pinstr.b40 (pinstr g) g s
                      else none
                  else
                    bif Nat.beq b 38 then
                      pinstr.b38 (pinstr g) g s
                    else none
                else
                  bif Nat.ble 36 b then
                    bif Nat.ble 37 b then
                      bif Nat.beq b 37 then
                        pinstr.b37 (pinstr g) g s
                      else none
                    else
                      bif Nat.beq b 36 then
                        pinstr.b36 (pinstr g) g s
                      else none
                  else
                    bif Nat.beq b 35 then
                      pinstr.b35 (pinstr g) g s
                    else none
          else
            bif Nat.ble 17 b then
              bif Nat.ble 27 b then
                bif Nat.ble 32 b then
                  bif Nat.ble 33 b then
                    bif Nat.ble 34 b then
                      bif Nat.beq b 34 then
                        pinstr.b34 (pinstr g) g s
                      else none
                    else
                      bif Nat.beq b 33 then
                        pinstr.b33 (pinstr g) g s
                      else none
                  else
                    bif Nat.beq b 32 then
                      pinstr.b32 (pinstr g) g s
                    else none
                else
                  bif Nat.ble 28 b then
                    bif Nat.ble 31 b then
                      bif Nat.beq b 31 then
                        pinstr.b31 (pinstr g) g s
                      else none
                    else
                      bif Nat.beq b 28 then
                        pinstr.b28 (pinstr g) g s
                      else none
                  else
                    bif Nat.beq b 27 then
                      pinstr.b27 (pinstr g) g s
                    else none
              else
                bif Nat.ble 20 b then
                  bif Nat.ble 21 b then
                    bif Nat.ble 26 b then
                      bif Nat.beq b 26 then
                        pinstr.b26 (pinstr g) g s
                      else none
                    else
                      bif Nat.beq b 21 then
                        pinstr.b21 (pinstr g) g s
                      else none
                  else
                    bif Nat.beq b 20 then
                      pinstr.b20 (pinstr g) g s
                    else none
                else
                  bif Nat.ble 18 b then
                    bif Nat.ble 19 b then
                      bif Nat.beq b 19 then
                        pinstr.b19 (pinstr g) g s
                      else none
                    else
                      bif Nat.beq b 18 then
                        pinstr.b18 (pinstr g) g s
                      else none
                  else
                    bif Nat.beq b 17 then
                      pinstr.b17 (pinstr g) g s
                    else none
            else
              bif Nat.ble 10 b then
                bif Nat.ble 14 b then
                  bif Nat.ble 15 b then
                    bif Nat.ble 16 b then
                      bif Nat.beq b 16 then
                        pinstr.b16 (pinstr g) g s
                      else none
                    else
                      bif Nat.beq b 15 then
                        pinstr.b15 (pinstr g) g s
                      else none
                  else
                    bif Nat.beq b 14 then
                      pinstr.b14 (pinstr g) g s
                    else none
                else
                  bif Nat.ble 12 b then
                    bif Nat.ble 13 b then
                      bif Nat.beq b 13 then
                        pinstr.b13 (pinstr g) g s
                      else none
                    else
                      bif Nat.beq b 12 then
                        pinstr.b12 (pinstr g) g s
                      else none
                  else
                    bif Nat.beq b 10 then
                      pinstr.b10 (pinstr g) g s
                    else none
              else
                bif Nat.ble 3 b then
                  bif Nat.ble 4 b then
                    bif Nat.ble 8 b then
                      bif Nat.beq b 8 then
                        pinstr.b8 (pinstr g) g s
                      else none
                    else
                      bif Nat.beq b 4 then
                        pinstr.b4 (pinstr g) g s
                      else none
                  else
                    bif Nat.beq b 3 then
                      pinstr.b3 (pinstr g) g s
                    else none
                else
                  bif Nat.ble 1 b then
                    bif Nat.ble 2 b then
                      bif Nat.beq b 2 then
                        pinstr.b2 (pinstr g) g s
                      else none
                    else
                      bif Nat.beq b 1 then
                        pinstr.b1 (pinstr g) g s
                      else none
                  else
                    bif Nat.beq b 0 then
                      pinstr.b0 (pinstr g) g s
                    else none
    | [] => none

theorem pinstr.d251_0 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d251 pi g 0 s = pinstr.b251_0 pi g s := rfl

theorem pinstr.d251_1 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d251 pi g 1 s = pinstr.b251_1 pi g s := rfl

theorem pinstr.d251_2 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d251 pi g 2 s = pinstr.b251_2 pi g s := rfl

theorem pinstr.d251_3 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d251 pi g 3 s = pinstr.b251_3 pi g s := rfl

theorem pinstr.d251_4 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d251 pi g 4 s = pinstr.b251_4 pi g s := rfl

theorem pinstr.d251_5 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d251 pi g 5 s = pinstr.b251_5 pi g s := rfl

theorem pinstr.d251_6 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d251 pi g 6 s = pinstr.b251_6 pi g s := rfl

theorem pinstr.d251_7 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d251 pi g 7 s = pinstr.b251_7 pi g s := rfl

theorem pinstr.d251_8 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d251 pi g 8 s = pinstr.b251_8 pi g s := rfl

theorem pinstr.d251_9 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d251 pi g 9 s = pinstr.b251_9 pi g s := rfl

theorem pinstr.d251_10 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d251 pi g 10 s = pinstr.b251_10 pi g s := rfl

theorem pinstr.d251_11 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d251 pi g 11 s = pinstr.b251_11 pi g s := rfl

theorem pinstr.d251_12 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d251 pi g 12 s = pinstr.b251_12 pi g s := rfl

theorem pinstr.d251_13 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d251 pi g 13 s = pinstr.b251_13 pi g s := rfl

theorem pinstr.d251_14 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d251 pi g 14 s = pinstr.b251_14 pi g s := rfl

theorem pinstr.d251_15 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d251 pi g 15 s = pinstr.b251_15 pi g s := rfl

theorem pinstr.d251_16 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d251 pi g 16 s = pinstr.b251_16 pi g s := rfl

theorem pinstr.d251_17 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d251 pi g 17 s = pinstr.b251_17 pi g s := rfl

theorem pinstr.d251_18 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d251 pi g 18 s = pinstr.b251_18 pi g s := rfl

theorem pinstr.d251_19 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d251 pi g 19 s = pinstr.b251_19 pi g s := rfl

theorem pinstr.d251_20 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d251 pi g 20 s = pinstr.b251_20 pi g s := rfl

theorem pinstr.d251_21 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d251 pi g 21 s = pinstr.b251_21 pi g s := rfl

theorem pinstr.d251_22 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d251 pi g 22 s = pinstr.b251_22 pi g s := rfl

theorem pinstr.d251_23 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d251 pi g 23 s = pinstr.b251_23 pi g s := rfl

theorem pinstr.d251_24 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d251 pi g 24 s = pinstr.b251_24 pi g s := rfl

theorem pinstr.d251_25 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d251 pi g 25 s = pinstr.b251_25 pi g s := rfl

theorem pinstr.d251_26 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d251 pi g 26 s = pinstr.b251_26 pi g s := rfl

theorem pinstr.d251_27 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d251 pi g 27 s = pinstr.b251_27 pi g s := rfl

theorem pinstr.d251_28 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d251 pi g 28 s = pinstr.b251_28 pi g s := rfl

theorem pinstr.d251_29 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d251 pi g 29 s = pinstr.b251_29 pi g s := rfl

theorem pinstr.d251_30 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d251 pi g 30 s = pinstr.b251_30 pi g s := rfl

theorem pinstr.d252_0 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d252 pi g 0 s = pinstr.b252_0 pi g s := rfl

theorem pinstr.d252_1 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d252 pi g 1 s = pinstr.b252_1 pi g s := rfl

theorem pinstr.d252_2 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d252 pi g 2 s = pinstr.b252_2 pi g s := rfl

theorem pinstr.d252_3 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d252 pi g 3 s = pinstr.b252_3 pi g s := rfl

theorem pinstr.d252_4 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d252 pi g 4 s = pinstr.b252_4 pi g s := rfl

theorem pinstr.d252_5 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d252 pi g 5 s = pinstr.b252_5 pi g s := rfl

theorem pinstr.d252_6 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d252 pi g 6 s = pinstr.b252_6 pi g s := rfl

theorem pinstr.d252_7 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d252 pi g 7 s = pinstr.b252_7 pi g s := rfl

theorem pinstr.d252_8 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d252 pi g 8 s = pinstr.b252_8 pi g s := rfl

theorem pinstr.d252_9 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d252 pi g 9 s = pinstr.b252_9 pi g s := rfl

theorem pinstr.d252_10 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d252 pi g 10 s = pinstr.b252_10 pi g s := rfl

theorem pinstr.d252_11 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d252 pi g 11 s = pinstr.b252_11 pi g s := rfl

theorem pinstr.d252_12 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d252 pi g 12 s = pinstr.b252_12 pi g s := rfl

theorem pinstr.d252_13 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d252 pi g 13 s = pinstr.b252_13 pi g s := rfl

theorem pinstr.d252_14 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d252 pi g 14 s = pinstr.b252_14 pi g s := rfl

theorem pinstr.d252_15 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d252 pi g 15 s = pinstr.b252_15 pi g s := rfl

theorem pinstr.d252_16 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d252 pi g 16 s = pinstr.b252_16 pi g s := rfl

theorem pinstr.d252_17 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d252 pi g 17 s = pinstr.b252_17 pi g s := rfl

theorem pinstr.d254_0 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d254 pi g 0 s = pinstr.b254_0 pi g s := rfl

theorem pinstr.d254_1 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d254 pi g 1 s = pinstr.b254_1 pi g s := rfl

theorem pinstr.d254_2 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d254 pi g 2 s = pinstr.b254_2 pi g s := rfl

theorem pinstr.d254_3 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d254 pi g 3 s = pinstr.b254_3 pi g s := rfl

theorem pinstr.d254_16 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d254 pi g 16 s = pinstr.b254_16 pi g s := rfl

theorem pinstr.d254_17 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d254 pi g 17 s = pinstr.b254_17 pi g s := rfl

theorem pinstr.d254_18 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d254 pi g 18 s = pinstr.b254_18 pi g s := rfl

theorem pinstr.d254_19 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d254 pi g 19 s = pinstr.b254_19 pi g s := rfl

theorem pinstr.d254_20 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d254 pi g 20 s = pinstr.b254_20 pi g s := rfl

theorem pinstr.d254_21 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d254 pi g 21 s = pinstr.b254_21 pi g s := rfl

theorem pinstr.d254_22 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d254 pi g 22 s = pinstr.b254_22 pi g s := rfl

theorem pinstr.d254_23 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d254 pi g 23 s = pinstr.b254_23 pi g s := rfl

theorem pinstr.d254_24 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d254 pi g 24 s = pinstr.b254_24 pi g s := rfl

theorem pinstr.d254_25 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d254 pi g 25 s = pinstr.b254_25 pi g s := rfl

theorem pinstr.d254_26 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d254 pi g 26 s = pinstr.b254_26 pi g s := rfl

theorem pinstr.d254_27 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d254 pi g 27 s = pinstr.b254_27 pi g s := rfl

theorem pinstr.d254_28 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d254 pi g 28 s = pinstr.b254_28 pi g s := rfl

theorem pinstr.d254_29 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d254 pi g 29 s = pinstr.b254_29 pi g s := rfl

theorem pinstr.d254_30 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d254 pi g 30 s = pinstr.b254_30 pi g s := rfl

theorem pinstr.d254_31 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d254 pi g 31 s = pinstr.b254_31 pi g s := rfl

theorem pinstr.d254_32 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d254 pi g 32 s = pinstr.b254_32 pi g s := rfl

theorem pinstr.d254_33 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d254 pi g 33 s = pinstr.b254_33 pi g s := rfl

theorem pinstr.d254_34 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d254 pi g 34 s = pinstr.b254_34 pi g s := rfl

theorem pinstr.d254_35 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d254 pi g 35 s = pinstr.b254_35 pi g s := rfl

theorem pinstr.d254_36 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d254 pi g 36 s = pinstr.b254_36 pi g s := rfl

theorem pinstr.d254_37 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d254 pi g 37 s = pinstr.b254_37 pi g s := rfl

theorem pinstr.d254_38 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d254 pi g 38 s = pinstr.b254_38 pi g s := rfl

theorem pinstr.d254_39 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d254 pi g 39 s = pinstr.b254_39 pi g s := rfl

theorem pinstr.d254_40 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d254 pi g 40 s = pinstr.b254_40 pi g s := rfl

theorem pinstr.d254_41 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d254 pi g 41 s = pinstr.b254_41 pi g s := rfl

theorem pinstr.d254_42 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d254 pi g 42 s = pinstr.b254_42 pi g s := rfl

theorem pinstr.d254_43 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d254 pi g 43 s = pinstr.b254_43 pi g s := rfl

theorem pinstr.d254_44 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d254 pi g 44 s = pinstr.b254_44 pi g s := rfl

theorem pinstr.d254_45 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d254 pi g 45 s = pinstr.b254_45 pi g s := rfl

theorem pinstr.d254_46 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d254 pi g 46 s = pinstr.b254_46 pi g s := rfl

theorem pinstr.d254_47 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d254 pi g 47 s = pinstr.b254_47 pi g s := rfl

theorem pinstr.d254_48 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d254 pi g 48 s = pinstr.b254_48 pi g s := rfl

theorem pinstr.d254_49 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d254 pi g 49 s = pinstr.b254_49 pi g s := rfl

theorem pinstr.d254_50 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d254 pi g 50 s = pinstr.b254_50 pi g s := rfl

theorem pinstr.d254_51 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d254 pi g 51 s = pinstr.b254_51 pi g s := rfl

theorem pinstr.d254_52 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d254 pi g 52 s = pinstr.b254_52 pi g s := rfl

theorem pinstr.d254_53 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d254 pi g 53 s = pinstr.b254_53 pi g s := rfl

theorem pinstr.d254_54 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d254 pi g 54 s = pinstr.b254_54 pi g s := rfl

theorem pinstr.d254_55 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d254 pi g 55 s = pinstr.b254_55 pi g s := rfl

theorem pinstr.d254_56 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d254 pi g 56 s = pinstr.b254_56 pi g s := rfl

theorem pinstr.d254_57 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d254 pi g 57 s = pinstr.b254_57 pi g s := rfl

theorem pinstr.d254_58 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d254 pi g 58 s = pinstr.b254_58 pi g s := rfl

theorem pinstr.d254_59 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d254 pi g 59 s = pinstr.b254_59 pi g s := rfl

theorem pinstr.d254_60 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d254 pi g 60 s = pinstr.b254_60 pi g s := rfl

theorem pinstr.d254_61 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d254 pi g 61 s = pinstr.b254_61 pi g s := rfl

theorem pinstr.d254_62 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d254 pi g 62 s = pinstr.b254_62 pi g s := rfl

theorem pinstr.d254_63 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d254 pi g 63 s = pinstr.b254_63 pi g s := rfl

theorem pinstr.d254_64 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d254 pi g 64 s = pinstr.b254_64 pi g s := rfl

theorem pinstr.d254_65 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d254 pi g 65 s = pinstr.b254_65 pi g s := rfl

theorem pinstr.d254_66 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d254 pi g 66 s = pinstr.b254_66 pi g s := rfl

theorem pinstr.d254_67 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d254 pi g 67 s = pinstr.b254_67 pi g s := rfl

theorem pinstr.d254_68 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d254 pi g 68 s = pinstr.b254_68 pi g s := rfl

theorem pinstr.d254_69 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d254 pi g 69 s = pinstr.b254_69 pi g s := rfl

theorem pinstr.d254_70 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d254 pi g 70 s = pinstr.b254_70 pi g s := rfl

theorem pinstr.d254_71 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d254 pi g 71 s = pinstr.b254_71 pi g s := rfl

theorem pinstr.d254_72 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d254 pi g 72 s = pinstr.b254_72 pi g s := rfl

theorem pinstr.d254_73 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d254 pi g 73 s = pinstr.b254_73 pi g s := rfl

theorem pinstr.d254_74 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d254 pi g 74 s = pinstr.b254_74 pi g s := rfl

theorem pinstr.d254_75 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d254 pi g 75 s = pinstr.b254_75 pi g s := rfl

theorem pinstr.d254_76 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d254 pi g 76 s = pinstr.b254_76 pi g s := rfl

theorem pinstr.d254_77 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d254 pi g 77 s = pinstr.b254_77 pi g s := rfl

theorem pinstr.d254_78 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d254 pi g 78 s = pinstr.b254_78 pi g s := rfl

theorem pinstr.d253_0 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 0 s = pinstr.b253_0 pi g s := rfl

theorem pinstr.d253_1 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 1 s = pinstr.b253_1 pi g s := rfl

theorem pinstr.d253_2 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 2 s = pinstr.b253_2 pi g s := rfl

theorem pinstr.d253_3 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 3 s = pinstr.b253_3 pi g s := rfl

theorem pinstr.d253_4 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 4 s = pinstr.b253_4 pi g s := rfl

theorem pinstr.d253_5 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 5 s = pinstr.b253_5 pi g s := rfl

theorem pinstr.d253_6 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 6 s = pinstr.b253_6 pi g s := rfl

theorem pinstr.d253_7 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 7 s = pinstr.b253_7 pi g s := rfl

theorem pinstr.d253_8 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 8 s = pinstr.b253_8 pi g s := rfl

theorem pinstr.d253_9 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 9 s = pinstr.b253_9 pi g s := rfl

theorem pinstr.d253_10 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 10 s = pinstr.b253_10 pi g s := rfl

theorem pinstr.d253_11 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 11 s = pinstr.b253_11 pi g s := rfl

theorem pinstr.d253_12 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 12 s = pinstr.b253_12 pi g s := rfl

theorem pinstr.d253_13 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 13 s = pinstr.b253_13 pi g s := rfl

theorem pinstr.d253_14 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 14 s = pinstr.b253_14 pi g s := rfl

theorem pinstr.d253_15 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 15 s = pinstr.b253_15 pi g s := rfl

theorem pinstr.d253_16 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 16 s = pinstr.b253_16 pi g s := rfl

theorem pinstr.d253_17 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 17 s = pinstr.b253_17 pi g s := rfl

theorem pinstr.d253_18 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 18 s = pinstr.b253_18 pi g s := rfl

theorem pinstr.d253_19 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 19 s = pinstr.b253_19 pi g s := rfl

theorem pinstr.d253_20 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 20 s = pinstr.b253_20 pi g s := rfl

theorem pinstr.d253_21 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 21 s = pinstr.b253_21 pi g s := rfl

theorem pinstr.d253_22 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 22 s = pinstr.b253_22 pi g s := rfl

theorem pinstr.d253_23 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 23 s = pinstr.b253_23 pi g s := rfl

theorem pinstr.d253_24 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 24 s = pinstr.b253_24 pi g s := rfl

theorem pinstr.d253_25 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 25 s = pinstr.b253_25 pi g s := rfl

theorem pinstr.d253_26 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 26 s = pinstr.b253_26 pi g s := rfl

theorem pinstr.d253_27 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 27 s = pinstr.b253_27 pi g s := rfl

theorem pinstr.d253_28 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 28 s = pinstr.b253_28 pi g s := rfl

theorem pinstr.d253_29 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 29 s = pinstr.b253_29 pi g s := rfl

theorem pinstr.d253_30 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 30 s = pinstr.b253_30 pi g s := rfl

theorem pinstr.d253_31 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 31 s = pinstr.b253_31 pi g s := rfl

theorem pinstr.d253_32 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 32 s = pinstr.b253_32 pi g s := rfl

theorem pinstr.d253_33 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 33 s = pinstr.b253_33 pi g s := rfl

theorem pinstr.d253_34 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 34 s = pinstr.b253_34 pi g s := rfl

theorem pinstr.d253_35 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 35 s = pinstr.b253_35 pi g s := rfl

theorem pinstr.d253_36 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 36 s = pinstr.b253_36 pi g s := rfl

theorem pinstr.d253_37 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 37 s = pinstr.b253_37 pi g s := rfl

theorem pinstr.d253_38 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 38 s = pinstr.b253_38 pi g s := rfl

theorem pinstr.d253_39 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 39 s = pinstr.b253_39 pi g s := rfl

theorem pinstr.d253_40 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 40 s = pinstr.b253_40 pi g s := rfl

theorem pinstr.d253_41 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 41 s = pinstr.b253_41 pi g s := rfl

theorem pinstr.d253_42 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 42 s = pinstr.b253_42 pi g s := rfl

theorem pinstr.d253_43 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 43 s = pinstr.b253_43 pi g s := rfl

theorem pinstr.d253_44 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 44 s = pinstr.b253_44 pi g s := rfl

theorem pinstr.d253_45 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 45 s = pinstr.b253_45 pi g s := rfl

theorem pinstr.d253_46 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 46 s = pinstr.b253_46 pi g s := rfl

theorem pinstr.d253_47 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 47 s = pinstr.b253_47 pi g s := rfl

theorem pinstr.d253_48 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 48 s = pinstr.b253_48 pi g s := rfl

theorem pinstr.d253_49 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 49 s = pinstr.b253_49 pi g s := rfl

theorem pinstr.d253_50 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 50 s = pinstr.b253_50 pi g s := rfl

theorem pinstr.d253_51 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 51 s = pinstr.b253_51 pi g s := rfl

theorem pinstr.d253_52 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 52 s = pinstr.b253_52 pi g s := rfl

theorem pinstr.d253_53 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 53 s = pinstr.b253_53 pi g s := rfl

theorem pinstr.d253_54 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 54 s = pinstr.b253_54 pi g s := rfl

theorem pinstr.d253_55 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 55 s = pinstr.b253_55 pi g s := rfl

theorem pinstr.d253_56 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 56 s = pinstr.b253_56 pi g s := rfl

theorem pinstr.d253_57 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 57 s = pinstr.b253_57 pi g s := rfl

theorem pinstr.d253_58 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 58 s = pinstr.b253_58 pi g s := rfl

theorem pinstr.d253_59 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 59 s = pinstr.b253_59 pi g s := rfl

theorem pinstr.d253_60 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 60 s = pinstr.b253_60 pi g s := rfl

theorem pinstr.d253_61 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 61 s = pinstr.b253_61 pi g s := rfl

theorem pinstr.d253_62 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 62 s = pinstr.b253_62 pi g s := rfl

theorem pinstr.d253_63 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 63 s = pinstr.b253_63 pi g s := rfl

theorem pinstr.d253_64 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 64 s = pinstr.b253_64 pi g s := rfl

theorem pinstr.d253_65 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 65 s = pinstr.b253_65 pi g s := rfl

theorem pinstr.d253_66 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 66 s = pinstr.b253_66 pi g s := rfl

theorem pinstr.d253_67 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 67 s = pinstr.b253_67 pi g s := rfl

theorem pinstr.d253_68 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 68 s = pinstr.b253_68 pi g s := rfl

theorem pinstr.d253_69 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 69 s = pinstr.b253_69 pi g s := rfl

theorem pinstr.d253_70 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 70 s = pinstr.b253_70 pi g s := rfl

theorem pinstr.d253_71 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 71 s = pinstr.b253_71 pi g s := rfl

theorem pinstr.d253_72 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 72 s = pinstr.b253_72 pi g s := rfl

theorem pinstr.d253_73 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 73 s = pinstr.b253_73 pi g s := rfl

theorem pinstr.d253_74 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 74 s = pinstr.b253_74 pi g s := rfl

theorem pinstr.d253_75 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 75 s = pinstr.b253_75 pi g s := rfl

theorem pinstr.d253_76 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 76 s = pinstr.b253_76 pi g s := rfl

theorem pinstr.d253_77 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 77 s = pinstr.b253_77 pi g s := rfl

theorem pinstr.d253_78 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 78 s = pinstr.b253_78 pi g s := rfl

theorem pinstr.d253_79 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 79 s = pinstr.b253_79 pi g s := rfl

theorem pinstr.d253_80 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 80 s = pinstr.b253_80 pi g s := rfl

theorem pinstr.d253_81 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 81 s = pinstr.b253_81 pi g s := rfl

theorem pinstr.d253_82 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 82 s = pinstr.b253_82 pi g s := rfl

theorem pinstr.d253_83 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 83 s = pinstr.b253_83 pi g s := rfl

theorem pinstr.d253_84 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 84 s = pinstr.b253_84 pi g s := rfl

theorem pinstr.d253_85 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 85 s = pinstr.b253_85 pi g s := rfl

theorem pinstr.d253_86 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 86 s = pinstr.b253_86 pi g s := rfl

theorem pinstr.d253_87 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 87 s = pinstr.b253_87 pi g s := rfl

theorem pinstr.d253_88 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 88 s = pinstr.b253_88 pi g s := rfl

theorem pinstr.d253_89 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 89 s = pinstr.b253_89 pi g s := rfl

theorem pinstr.d253_90 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 90 s = pinstr.b253_90 pi g s := rfl

theorem pinstr.d253_91 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 91 s = pinstr.b253_91 pi g s := rfl

theorem pinstr.d253_92 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 92 s = pinstr.b253_92 pi g s := rfl

theorem pinstr.d253_93 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 93 s = pinstr.b253_93 pi g s := rfl

theorem pinstr.d253_94 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 94 s = pinstr.b253_94 pi g s := rfl

theorem pinstr.d253_95 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 95 s = pinstr.b253_95 pi g s := rfl

theorem pinstr.d253_96 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 96 s = pinstr.b253_96 pi g s := rfl

theorem pinstr.d253_97 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 97 s = pinstr.b253_97 pi g s := rfl

theorem pinstr.d253_98 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 98 s = pinstr.b253_98 pi g s := rfl

theorem pinstr.d253_99 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 99 s = pinstr.b253_99 pi g s := rfl

theorem pinstr.d253_100 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 100 s = pinstr.b253_100 pi g s := rfl

theorem pinstr.d253_101 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 101 s = pinstr.b253_101 pi g s := rfl

theorem pinstr.d253_102 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 102 s = pinstr.b253_102 pi g s := rfl

theorem pinstr.d253_103 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 103 s = pinstr.b253_103 pi g s := rfl

theorem pinstr.d253_104 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 104 s = pinstr.b253_104 pi g s := rfl

theorem pinstr.d253_105 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 105 s = pinstr.b253_105 pi g s := rfl

theorem pinstr.d253_106 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 106 s = pinstr.b253_106 pi g s := rfl

theorem pinstr.d253_107 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 107 s = pinstr.b253_107 pi g s := rfl

theorem pinstr.d253_108 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 108 s = pinstr.b253_108 pi g s := rfl

theorem pinstr.d253_109 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 109 s = pinstr.b253_109 pi g s := rfl

theorem pinstr.d253_110 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 110 s = pinstr.b253_110 pi g s := rfl

theorem pinstr.d253_111 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 111 s = pinstr.b253_111 pi g s := rfl

theorem pinstr.d253_112 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 112 s = pinstr.b253_112 pi g s := rfl

theorem pinstr.d253_113 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 113 s = pinstr.b253_113 pi g s := rfl

theorem pinstr.d253_114 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 114 s = pinstr.b253_114 pi g s := rfl

theorem pinstr.d253_115 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 115 s = pinstr.b253_115 pi g s := rfl

theorem pinstr.d253_116 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 116 s = pinstr.b253_116 pi g s := rfl

theorem pinstr.d253_117 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 117 s = pinstr.b253_117 pi g s := rfl

theorem pinstr.d253_118 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 118 s = pinstr.b253_118 pi g s := rfl

theorem pinstr.d253_119 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 119 s = pinstr.b253_119 pi g s := rfl

theorem pinstr.d253_120 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 120 s = pinstr.b253_120 pi g s := rfl

theorem pinstr.d253_121 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 121 s = pinstr.b253_121 pi g s := rfl

theorem pinstr.d253_122 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 122 s = pinstr.b253_122 pi g s := rfl

theorem pinstr.d253_123 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 123 s = pinstr.b253_123 pi g s := rfl

theorem pinstr.d253_124 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 124 s = pinstr.b253_124 pi g s := rfl

theorem pinstr.d253_125 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 125 s = pinstr.b253_125 pi g s := rfl

theorem pinstr.d253_126 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 126 s = pinstr.b253_126 pi g s := rfl

theorem pinstr.d253_127 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 127 s = pinstr.b253_127 pi g s := rfl

theorem pinstr.d253_128 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 128 s = pinstr.b253_128 pi g s := rfl

theorem pinstr.d253_129 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 129 s = pinstr.b253_129 pi g s := rfl

theorem pinstr.d253_130 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 130 s = pinstr.b253_130 pi g s := rfl

theorem pinstr.d253_131 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 131 s = pinstr.b253_131 pi g s := rfl

theorem pinstr.d253_132 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 132 s = pinstr.b253_132 pi g s := rfl

theorem pinstr.d253_133 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 133 s = pinstr.b253_133 pi g s := rfl

theorem pinstr.d253_134 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 134 s = pinstr.b253_134 pi g s := rfl

theorem pinstr.d253_135 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 135 s = pinstr.b253_135 pi g s := rfl

theorem pinstr.d253_136 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 136 s = pinstr.b253_136 pi g s := rfl

theorem pinstr.d253_137 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 137 s = pinstr.b253_137 pi g s := rfl

theorem pinstr.d253_138 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 138 s = pinstr.b253_138 pi g s := rfl

theorem pinstr.d253_139 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 139 s = pinstr.b253_139 pi g s := rfl

theorem pinstr.d253_140 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 140 s = pinstr.b253_140 pi g s := rfl

theorem pinstr.d253_141 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 141 s = pinstr.b253_141 pi g s := rfl

theorem pinstr.d253_142 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 142 s = pinstr.b253_142 pi g s := rfl

theorem pinstr.d253_143 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 143 s = pinstr.b253_143 pi g s := rfl

theorem pinstr.d253_144 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 144 s = pinstr.b253_144 pi g s := rfl

theorem pinstr.d253_145 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 145 s = pinstr.b253_145 pi g s := rfl

theorem pinstr.d253_146 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 146 s = pinstr.b253_146 pi g s := rfl

theorem pinstr.d253_147 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 147 s = pinstr.b253_147 pi g s := rfl

theorem pinstr.d253_148 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 148 s = pinstr.b253_148 pi g s := rfl

theorem pinstr.d253_149 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 149 s = pinstr.b253_149 pi g s := rfl

theorem pinstr.d253_150 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 150 s = pinstr.b253_150 pi g s := rfl

theorem pinstr.d253_151 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 151 s = pinstr.b253_151 pi g s := rfl

theorem pinstr.d253_152 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 152 s = pinstr.b253_152 pi g s := rfl

theorem pinstr.d253_153 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 153 s = pinstr.b253_153 pi g s := rfl

theorem pinstr.d253_155 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 155 s = pinstr.b253_155 pi g s := rfl

theorem pinstr.d253_156 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 156 s = pinstr.b253_156 pi g s := rfl

theorem pinstr.d253_157 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 157 s = pinstr.b253_157 pi g s := rfl

theorem pinstr.d253_158 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 158 s = pinstr.b253_158 pi g s := rfl

theorem pinstr.d253_159 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 159 s = pinstr.b253_159 pi g s := rfl

theorem pinstr.d253_160 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 160 s = pinstr.b253_160 pi g s := rfl

theorem pinstr.d253_161 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 161 s = pinstr.b253_161 pi g s := rfl

theorem pinstr.d253_163 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 163 s = pinstr.b253_163 pi g s := rfl

theorem pinstr.d253_164 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 164 s = pinstr.b253_164 pi g s := rfl

theorem pinstr.d253_167 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 167 s = pinstr.b253_167 pi g s := rfl

theorem pinstr.d253_168 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 168 s = pinstr.b253_168 pi g s := rfl

theorem pinstr.d253_169 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 169 s = pinstr.b253_169 pi g s := rfl

theorem pinstr.d253_170 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 170 s = pinstr.b253_170 pi g s := rfl

theorem pinstr.d253_171 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 171 s = pinstr.b253_171 pi g s := rfl

theorem pinstr.d253_172 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 172 s = pinstr.b253_172 pi g s := rfl

theorem pinstr.d253_173 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 173 s = pinstr.b253_173 pi g s := rfl

theorem pinstr.d253_174 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 174 s = pinstr.b253_174 pi g s := rfl

theorem pinstr.d253_177 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 177 s = pinstr.b253_177 pi g s := rfl

theorem pinstr.d253_181 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 181 s = pinstr.b253_181 pi g s := rfl

theorem pinstr.d253_182 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 182 s = pinstr.b253_182 pi g s := rfl

theorem pinstr.d253_183 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 183 s = pinstr.b253_183 pi g s := rfl

theorem pinstr.d253_184 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 184 s = pinstr.b253_184 pi g s := rfl

theorem pinstr.d253_185 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 185 s = pinstr.b253_185 pi g s := rfl

theorem pinstr.d253_186 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 186 s = pinstr.b253_186 pi g s := rfl

theorem pinstr.d253_188 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 188 s = pinstr.b253_188 pi g s := rfl

theorem pinstr.d253_189 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 189 s = pinstr.b253_189 pi g s := rfl

theorem pinstr.d253_190 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 190 s = pinstr.b253_190 pi g s := rfl

theorem pinstr.d253_191 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 191 s = pinstr.b253_191 pi g s := rfl

theorem pinstr.d253_192 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 192 s = pinstr.b253_192 pi g s := rfl

theorem pinstr.d253_193 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 193 s = pinstr.b253_193 pi g s := rfl

theorem pinstr.d253_195 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 195 s = pinstr.b253_195 pi g s := rfl

theorem pinstr.d253_196 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 196 s = pinstr.b253_196 pi g s := rfl

theorem pinstr.d253_199 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 199 s = pinstr.b253_199 pi g s := rfl

theorem pinstr.d253_200 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 200 s = pinstr.b253_200 pi g s := rfl

theorem pinstr.d253_201 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 201 s = pinstr.b253_201 pi g s := rfl

theorem pinstr.d253_202 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 202 s = pinstr.b253_202 pi g s := rfl

theorem pinstr.d253_203 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 203 s = pinstr.b253_203 pi g s := rfl

theorem pinstr.d253_204 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 204 s = pinstr.b253_204 pi g s := rfl

theorem pinstr.d253_205 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 205 s = pinstr.b253_205 pi g s := rfl

theorem pinstr.d253_206 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 206 s = pinstr.b253_206 pi g s := rfl

theorem pinstr.d253_209 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 209 s = pinstr.b253_209 pi g s := rfl

theorem pinstr.d253_213 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 213 s = pinstr.b253_213 pi g s := rfl

theorem pinstr.d253_214 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 214 s = pinstr.b253_214 pi g s := rfl

theorem pinstr.d253_215 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 215 s = pinstr.b253_215 pi g s := rfl

theorem pinstr.d253_216 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 216 s = pinstr.b253_216 pi g s := rfl

theorem pinstr.d253_217 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 217 s = pinstr.b253_217 pi g s := rfl

theorem pinstr.d253_218 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 218 s = pinstr.b253_218 pi g s := rfl

theorem pinstr.d253_219 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 219 s = pinstr.b253_219 pi g s := rfl

theorem pinstr.d253_220 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 220 s = pinstr.b253_220 pi g s := rfl

theorem pinstr.d253_221 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 221 s = pinstr.b253_221 pi g s := rfl

theorem pinstr.d253_222 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 222 s = pinstr.b253_222 pi g s := rfl

theorem pinstr.d253_223 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 223 s = pinstr.b253_223 pi g s := rfl

theorem pinstr.d253_224 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 224 s = pinstr.b253_224 pi g s := rfl

theorem pinstr.d253_225 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 225 s = pinstr.b253_225 pi g s := rfl

theorem pinstr.d253_227 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 227 s = pinstr.b253_227 pi g s := rfl

theorem pinstr.d253_228 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 228 s = pinstr.b253_228 pi g s := rfl

theorem pinstr.d253_229 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 229 s = pinstr.b253_229 pi g s := rfl

theorem pinstr.d253_230 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 230 s = pinstr.b253_230 pi g s := rfl

theorem pinstr.d253_231 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 231 s = pinstr.b253_231 pi g s := rfl

theorem pinstr.d253_232 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 232 s = pinstr.b253_232 pi g s := rfl

theorem pinstr.d253_233 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 233 s = pinstr.b253_233 pi g s := rfl

theorem pinstr.d253_234 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 234 s = pinstr.b253_234 pi g s := rfl

theorem pinstr.d253_235 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 235 s = pinstr.b253_235 pi g s := rfl

theorem pinstr.d253_236 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 236 s = pinstr.b253_236 pi g s := rfl

theorem pinstr.d253_237 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 237 s = pinstr.b253_237 pi g s := rfl

theorem pinstr.d253_239 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 239 s = pinstr.b253_239 pi g s := rfl

theorem pinstr.d253_240 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 240 s = pinstr.b253_240 pi g s := rfl

theorem pinstr.d253_241 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 241 s = pinstr.b253_241 pi g s := rfl

theorem pinstr.d253_242 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 242 s = pinstr.b253_242 pi g s := rfl

theorem pinstr.d253_243 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 243 s = pinstr.b253_243 pi g s := rfl

theorem pinstr.d253_244 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 244 s = pinstr.b253_244 pi g s := rfl

theorem pinstr.d253_245 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 245 s = pinstr.b253_245 pi g s := rfl

theorem pinstr.d253_246 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 246 s = pinstr.b253_246 pi g s := rfl

theorem pinstr.d253_247 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 247 s = pinstr.b253_247 pi g s := rfl

theorem pinstr.d253_248 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 248 s = pinstr.b253_248 pi g s := rfl

theorem pinstr.d253_249 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 249 s = pinstr.b253_249 pi g s := rfl

theorem pinstr.d253_250 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 250 s = pinstr.b253_250 pi g s := rfl

theorem pinstr.d253_251 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 251 s = pinstr.b253_251 pi g s := rfl

theorem pinstr.d253_252 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 252 s = pinstr.b253_252 pi g s := rfl

theorem pinstr.d253_253 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 253 s = pinstr.b253_253 pi g s := rfl

theorem pinstr.d253_254 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 254 s = pinstr.b253_254 pi g s := rfl

theorem pinstr.d253_255 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 255 s = pinstr.b253_255 pi g s := rfl

theorem pinstr.d253_256 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 256 s = pinstr.b253_256 pi g s := rfl

theorem pinstr.d253_257 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 257 s = pinstr.b253_257 pi g s := rfl

theorem pinstr.d253_258 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 258 s = pinstr.b253_258 pi g s := rfl

theorem pinstr.d253_259 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 259 s = pinstr.b253_259 pi g s := rfl

theorem pinstr.d253_260 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 260 s = pinstr.b253_260 pi g s := rfl

theorem pinstr.d253_261 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 261 s = pinstr.b253_261 pi g s := rfl

theorem pinstr.d253_262 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 262 s = pinstr.b253_262 pi g s := rfl

theorem pinstr.d253_263 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 263 s = pinstr.b253_263 pi g s := rfl

theorem pinstr.d253_264 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 264 s = pinstr.b253_264 pi g s := rfl

theorem pinstr.d253_265 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 265 s = pinstr.b253_265 pi g s := rfl

theorem pinstr.d253_266 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 266 s = pinstr.b253_266 pi g s := rfl

theorem pinstr.d253_267 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 267 s = pinstr.b253_267 pi g s := rfl

theorem pinstr.d253_268 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 268 s = pinstr.b253_268 pi g s := rfl

theorem pinstr.d253_269 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 269 s = pinstr.b253_269 pi g s := rfl

theorem pinstr.d253_270 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 270 s = pinstr.b253_270 pi g s := rfl

theorem pinstr.d253_271 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 271 s = pinstr.b253_271 pi g s := rfl

theorem pinstr.d253_272 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 272 s = pinstr.b253_272 pi g s := rfl

theorem pinstr.d253_273 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 273 s = pinstr.b253_273 pi g s := rfl

theorem pinstr.d253_274 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 274 s = pinstr.b253_274 pi g s := rfl

theorem pinstr.d253_275 (pi : P instr) (g : Nat) (s : List Nat) : pinstr.d253 pi g 275 s = pinstr.b253_275 pi g s := rfl

theorem pinstr_0 (g : Nat) (s : List Nat) : pinstr (g + 1) (0 :: s) = pinstr.b0 (pinstr g) g s := rfl

theorem pinstr_1 (g : Nat) (s : List Nat) : pinstr (g + 1) (1 :: s) = pinstr.b1 (pinstr g) g s := rfl

theorem pinstr_2 (g : Nat) (s : List Nat) : pinstr (g + 1) (2 :: s) = pinstr.b2 (pinstr g) g s := rfl

theorem pinstr_3 (g : Nat) (s : List Nat) : pinstr (g + 1) (3 :: s) = pinstr.b3 (pinstr g) g s := rfl

theorem pinstr_4 (g : Nat) (s : List Nat) : pinstr (g + 1) (4 :: s) = pinstr.b4 (pinstr g) g s := rfl

theorem pinstr_8 (g : Nat) (s : List Nat) : pinstr (g + 1) (8 :: s) = pinstr.b8 (pinstr g) g s := rfl

theorem pinstr_10 (g : Nat) (s : List Nat) : pinstr (g + 1) (10 :: s) = pinstr.b10 (pinstr g) g s := rfl

theorem pinstr_12 (g : Nat) (s : List Nat) : pinstr (g + 1) (12 :: s) = pinstr.b12 (pinstr g) g s := rfl

theorem pinstr_13 (g : Nat) (s : List Nat) : pinstr (g + 1) (13 :: s) = pinstr.b13 (pinstr g) g s := rfl

theorem pinstr_14 (g : Nat) (s : List Nat) : pinstr (g + 1) (14 :: s) = pinstr.b14 (pinstr g) g s := rfl

theorem pinstr_15 (g : Nat) (s : List Nat) : pinstr (g + 1) (15 :: s) = pinstr.b15 (pinstr g) g s := rfl

theorem pinstr_16 (g : Nat) (s : List Nat) : pinstr (g + 1) (16 :: s) = pinstr.b16 (pinstr g) g s := rfl

theorem pinstr_17 (g : Nat) (s : List Nat) : pinstr (g + 1) (17 :: s) = pinstr.b17 (pinstr g) g s := rfl

theorem pinstr_18 (g : Nat) (s : List Nat) : pinstr (g + 1) (18 :: s) = pinstr.b18 (pinstr g) g s := rfl

theorem pinstr_19 (g : Nat) (s : List Nat) : pinstr (g + 1) (19 :: s) = pinstr.b19 (pinstr g) g s := rfl

theorem pinstr_20 (g : Nat) (s : List Nat) : pinstr (g + 1) (20 :: s) = pinstr.b20 (pinstr g) g s := rfl

theorem pinstr_21 (g : Nat) (s : List Nat) : pinstr (g + 1) (21 :: s) = pinstr.b21 (pinstr g) g s := rfl

theorem pinstr_26 (g : Nat) (s : List Nat) : pinstr (g + 1) (26 :: s) = pinstr.b26 (pinstr g) g s := rfl

theorem pinstr_27 (g : Nat) (s : List Nat) : pinstr (g + 1) (27 :: s) = pinstr.b27 (pinstr g) g s := rfl

theorem pinstr_28 (g : Nat) (s : List Nat) : pinstr (g + 1) (28 :: s) = pinstr.b28 (pinstr g) g s := rfl

theorem pinstr_31 (g : Nat) (s : List Nat) : pinstr (g + 1) (31 :: s) = pinstr.b31 (pinstr g) g s := rfl

theorem pinstr_32 (g : Nat) (s : List Nat) : pinstr (g + 1) (32 :: s) = pinstr.b32 (pinstr g) g s := rfl

theorem pinstr_33 (g : Nat) (s : List Nat) : pinstr (g + 1) (33 :: s) = pinstr.b33 (pinstr g) g s := rfl

theorem pinstr_34 (g : Nat) (s : List Nat) : pinstr (g + 1) (34 :: s) = pinstr.b34 (pinstr g) g s := rfl

theorem pinstr_35 (g : Nat) (s : List Nat) : pinstr (g + 1) (35 :: s) = pinstr.b35 (pinstr g) g s := rfl

theorem pinstr_36 (g : Nat) (s : List Nat) : pinstr (g + 1) (36 :: s) = pinstr.b36 (pinstr g) g s := rfl

theorem pinstr_37 (g : Nat) (s : List Nat) : pinstr (g + 1) (37 :: s) = pinstr.b37 (pinstr g) g s := rfl

theorem pinstr_38 (g : Nat) (s : List Nat) : pinstr (g + 1) (38 :: s) = pinstr.b38 (pinstr g) g s := rfl

theorem pinstr_40 (g : Nat) (s : List Nat) : pinstr (g + 1) (40 :: s) = pinstr.b40 (pinstr g) g s := rfl

theorem pinstr_41 (g : Nat) (s : List Nat) : pinstr (g + 1) (41 :: s) = pinstr.b41 (pinstr g) g s := rfl

theorem pinstr_42 (g : Nat) (s : List Nat) : pinstr (g + 1) (42 :: s) = pinstr.b42 (pinstr g) g s := rfl

theorem pinstr_43 (g : Nat) (s : List Nat) : pinstr (g + 1) (43 :: s) = pinstr.b43 (pinstr g) g s := rfl

theorem pinstr_44 (g : Nat) (s : List Nat) : pinstr (g + 1) (44 :: s) = pinstr.b44 (pinstr g) g s := rfl

theorem pinstr_45 (g : Nat) (s : List Nat) : pinstr (g + 1) (45 :: s) = pinstr.b45 (pinstr g) g s := rfl

theorem pinstr_46 (g : Nat) (s : List Nat) : pinstr (g + 1) (46 :: s) = pinstr.b46 (pinstr g) g s := rfl

theorem pinstr_47 (g : Nat) (s : List Nat) : pinstr (g + 1) (47 :: s) = pinstr.b47 (pinstr g) g s := rfl

theorem pinstr_48 (g : Nat) (s : List Nat) : pinstr (g + 1) (48 :: s) = pinstr.b48 (pinstr g) g s := rfl

theorem pinstr_49 (g : Nat) (s : List Nat) : pinstr (g + 1) (49 :: s) = pinstr.b49 (pinstr g) g s := rfl

theorem pinstr_50 (g : Nat) (s : List Nat) : pinstr (g + 1) (50 :: s) = pinstr.b50 (pinstr g) g s := rfl

theorem pinstr_51 (g : Nat) (s : List Nat) : pinstr (g + 1) (51 :: s) = pinstr.b51 (pinstr g) g s := rfl

theorem pinstr_52 (g : Nat) (s : List Nat) : pinstr (g + 1) (52 :: s) = pinstr.b52 (pinstr g) g s := rfl

theorem pinstr_53 (g : Nat) (s : List Nat) : pinstr (g + 1) (53 :: s) = pinstr.b53 (pinstr g) g s := rfl

theorem pinstr_54 (g : Nat) (s : List Nat) : pinstr (g + 1) (54 :: s) = pinstr.b54 (pinstr g) g s := rfl

theorem pinstr_55 (g : Nat) (s : List Nat) : pinstr (g + 1) (55 :: s) = pinstr.b55 (pinstr g) g s := rfl

theorem pinstr_56 (g : Nat) (s : List Nat) : pinstr (g + 1) (56 :: s) = pinstr.b56 (pinstr g) g s := rfl

theorem pinstr_57 (g : Nat) (s : List Nat) : pinstr (g + 1) (57 :: s) = pinstr.b57 (pinstr g) g s := rfl

theorem pinstr_58 (g : Nat) (s : List Nat) : pinstr (g + 1) (58 :: s) = pinstr.b58 (pinstr g) g s := rfl

theorem pinstr_59 (g : Nat) (s : List Nat) : pinstr (g + 1) (59 :: s) = pinstr.b59 (pinstr g) g s := rfl

theorem pinstr_60 (g : Nat) (s : List Nat) : pinstr (g + 1) (60 :: s) = pinstr.b60 (pinstr g) g s := rfl

theorem pinstr_61 (g : Nat) (s : List Nat) : pinstr (g + 1) (61 :: s) = pinstr.b61 (pinstr g) g s := rfl

theorem pinstr_62 (g : Nat) (s : List Nat) : pinstr (g + 1) (62 :: s) = pinstr.b62 (pinstr g) g s := rfl

theorem pinstr_63 (g : Nat) (s : List Nat) : pinstr (g + 1) (63 :: s) = pinstr.b63 (pinstr g) g s := rfl

theorem pinstr_64 (g : Nat) (s : List Nat) : pinstr (g + 1) (64 :: s) = pinstr.b64 (pinstr g) g s := rfl

theorem pinstr_65 (g : Nat) (s : List Nat) : pinstr (g + 1) (65 :: s) = pinstr.b65 (pinstr g) g s := rfl

theorem pinstr_66 (g : Nat) (s : List Nat) : pinstr (g + 1) (66 :: s) = pinstr.b66 (pinstr g) g s := rfl

theorem pinstr_67 (g : Nat) (s : List Nat) : pinstr (g + 1) (67 :: s) = pinstr.b67 (pinstr g) g s := rfl

theorem pinstr_68 (g : Nat) (s : List Nat) : pinstr (g + 1) (68 :: s) = pinstr.b68 (pinstr g) g s := rfl

theorem pinstr_69 (g : Nat) (s : List Nat) : pinstr (g + 1) (69 :: s) = pinstr.b69 (pinstr g) g s := rfl

theorem pinstr_70 (g : Nat) (s : List Nat) : pinstr (g + 1) (70 :: s) = pinstr.b70 (pinstr g) g s := rfl

theorem pinstr_71 (g : Nat) (s : List Nat) : pinstr (g + 1) (71 :: s) = pinstr.b71 (pinstr g) g s := rfl

theorem pinstr_72 (g : Nat) (s : List Nat) : pinstr (g + 1) (72 :: s) = pinstr.b72 (pinstr g) g s := rfl

theorem pinstr_73 (g : Nat) (s : List Nat) : pinstr (g + 1) (73 :: s) = pinstr.b73 (pinstr g) g s := rfl

theorem pinstr_74 (g : Nat) (s : List Nat) : pinstr (g + 1) (74 :: s) = pinstr.b74 (pinstr g) g s := rfl

theorem pinstr_75 (g : Nat) (s : List Nat) : pinstr (g + 1) (75 :: s) = pinstr.b75 (pinstr g) g s := rfl

theorem pinstr_76 (g : Nat) (s : List Nat) : pinstr (g + 1) (76 :: s) = pinstr.b76 (pinstr g) g s := rfl

theorem pinstr_77 (g : Nat) (s : List Nat) : pinstr (g + 1) (77 :: s) = pinstr.b77 (pinstr g) g s := rfl

theorem pinstr_78 (g : Nat) (s : List Nat) : pinstr (g + 1) (78 :: s) = pinstr.b78 (pinstr g) g s := rfl

theorem pinstr_79 (g : Nat) (s : List Nat) : pinstr (g + 1) (79 :: s) = pinstr.b79 (pinstr g) g s := rfl

theorem pinstr_80 (g : Nat) (s : List Nat) : pinstr (g + 1) (80 :: s) = pinstr.b80 (pinstr g) g s := rfl

theorem pinstr_81 (g : Nat) (s : List Nat) : pinstr (g + 1) (81 :: s) = pinstr.b81 (pinstr g) g s := rfl

theorem pinstr_82 (g : Nat) (s : List Nat) : pinstr (g + 1) (82 :: s) = pinstr.b82 (pinstr g) g s := rfl

theorem pinstr_83 (g : Nat) (s : List Nat) : pinstr (g + 1) (83 :: s) = pinstr.b83 (pinstr g) g s := rfl

theorem pinstr_84 (g : Nat) (s : List Nat) : pinstr (g + 1) (84 :: s) = pinstr.b84 (pinstr g) g s := rfl

theorem pinstr_85 (g : Nat) (s : List Nat) : pinstr (g + 1) (85 :: s) = pinstr.b85 (pinstr g) g s := rfl

theorem pinstr_86 (g : Nat) (s : List Nat) : pinstr (g + 1) (86 :: s) = pinstr.b86 (pinstr g) g s := rfl

theorem pinstr_87 (g : Nat) (s : List Nat) : pinstr (g + 1) (87 :: s) = pinstr.b87 (pinstr g) g s := rfl

theorem pinstr_88 (g : Nat) (s : List Nat) : pinstr (g + 1) (88 :: s) = pinstr.b88 (pinstr g) g s := rfl

theorem pinstr_89 (g : Nat) (s : List Nat) : pinstr (g + 1) (89 :: s) = pinstr.b89 (pinstr g) g s := rfl

theorem pinstr_90 (g : Nat) (s : List Nat) : pinstr (g + 1) (90 :: s) = pinstr.b90 (pinstr g) g s := rfl

theorem pinstr_91 (g : Nat) (s : List Nat) : pinstr (g + 1) (91 :: s) = pinstr.b91 (pinstr g) g s := rfl

theorem pinstr_92 (g : Nat) (s : List Nat) : pinstr (g + 1) (92 :: s) = pinstr.b92 (pinstr g) g s := rfl

theorem pinstr_93 (g : Nat) (s : List Nat) : pinstr (g + 1) (93 :: s) = pinstr.b93 (pinstr g) g s := rfl

theorem pinstr_94 (g : Nat) (s : List Nat) : pinstr (g + 1) (94 :: s) = pinstr.b94 (pinstr g) g s := rfl

theorem pinstr_95 (g : Nat) (s : List Nat) : pinstr (g + 1) (95 :: s) = pinstr.b95 (pinstr g) g s := rfl

theorem pinstr_96 (g : Nat) (s : List Nat) : pinstr (g + 1) (96 :: s) = pinstr.b96 (pinstr g) g s := rfl

theorem pinstr_97 (g : Nat) (s : List Nat) : pinstr (g + 1) (97 :: s) = pinstr.b97 (pinstr g) g s := rfl

theorem pinstr_98 (g : Nat) (s : List Nat) : pinstr (g + 1) (98 :: s) = pinstr.b98 (pinstr g) g s := rfl

theorem pinstr_99 (g : Nat) (s : List Nat) : pinstr (g + 1) (99 :: s) = pinstr.b99 (pinstr g) g s := rfl

theorem pinstr_100 (g : Nat) (s : List Nat) : pinstr (g + 1) (100 :: s) = pinstr.b100 (pinstr g) g s := rfl

theorem pinstr_101 (g : Nat) (s : List Nat) : pinstr (g + 1) (101 :: s) = pinstr.b101 (pinstr g) g s := rfl

theorem pinstr_102 (g : Nat) (s : List Nat) : pinstr (g + 1) (102 :: s) = pinstr.b102 (pinstr g) g s := rfl

theorem pinstr_103 (g : Nat) (s : List Nat) : pinstr (g + 1) (103 :: s) = pinstr.b103 (pinstr g) g s := rfl

theorem pinstr_104 (g : Nat) (s : List Nat) : pinstr (g + 1) (104 :: s) = pinstr.b104 (pinstr g) g s := rfl

theorem pinstr_105 (g : Nat) (s : List Nat) : pinstr (g + 1) (105 :: s) = pinstr.b105 (pinstr g) g s := rfl

theorem pinstr_106 (g : Nat) (s : List Nat) : pinstr (g + 1) (106 :: s) = pinstr.b106 (pinstr g) g s := rfl

theorem pinstr_107 (g : Nat) (s : List Nat) : pinstr (g + 1) (107 :: s) = pinstr.b107 (pinstr g) g s := rfl

theorem pinstr_108 (g : Nat) (s : List Nat) : pinstr (g + 1) (108 :: s) = pinstr.b108 (pinstr g) g s := rfl

theorem pinstr_109 (g : Nat) (s : List Nat) : pinstr (g + 1) (109 :: s) = pinstr.b109 (pinstr g) g s := rfl

theorem pinstr_110 (g : Nat) (s : List Nat) : pinstr (g + 1) (110 :: s) = pinstr.b110 (pinstr g) g s := rfl

theorem pinstr_111 (g : Nat) (s : List Nat) : pinstr (g + 1) (111 :: s) = pinstr.b111 (pinstr g) g s := rfl

theorem pinstr_112 (g : Nat) (s : List Nat) : pinstr (g + 1) (112 :: s) = pinstr.b112 (pinstr g) g s := rfl

theorem pinstr_113 (g : Nat) (s : List Nat) : pinstr (g + 1) (113 :: s) = pinstr.b113 (pinstr g) g s := rfl

theorem pinstr_114 (g : Nat) (s : List Nat) : pinstr (g + 1) (114 :: s) = pinstr.b114 (pinstr g) g s := rfl

theorem pinstr_115 (g : Nat) (s : List Nat) : pinstr (g + 1) (115 :: s) = pinstr.b115 (pinstr g) g s := rfl

theorem pinstr_116 (g : Nat) (s : List Nat) : pinstr (g + 1) (116 :: s) = pinstr.b116 (pinstr g) g s := rfl

theorem pinstr_117 (g : Nat) (s : List Nat) : pinstr (g + 1) (117 :: s) = pinstr.b117 (pinstr g) g s := rfl

theorem pinstr_118 (g : Nat) (s : List Nat) : pinstr (g + 1) (118 :: s) = pinstr.b118 (pinstr g) g s := rfl

theorem pinstr_119 (g : Nat) (s : List Nat) : pinstr (g + 1) (119 :: s) = pinstr.b119 (pinstr g) g s := rfl

theorem pinstr_120 (g : Nat) (s : List Nat) : pinstr (g + 1) (120 :: s) = pinstr.b120 (pinstr g) g s := rfl

theorem pinstr_121 (g : Nat) (s : List Nat) : pinstr (g + 1) (121 :: s) = pinstr.b121 (pinstr g) g s := rfl

theorem pinstr_122 (g : Nat) (s : List Nat) : pinstr (g + 1) (122 :: s) = pinstr.b122 (pinstr g) g s := rfl

theorem pinstr_123 (g : Nat) (s : List Nat) : pinstr (g + 1) (123 :: s) = pinstr.b123 (pinstr g) g s := rfl

theorem pinstr_124 (g : Nat) (s : List Nat) : pinstr (g + 1) (124 :: s) = pinstr.b124 (pinstr g) g s := rfl

theorem pinstr_125 (g : Nat) (s : List Nat) : pinstr (g + 1) (125 :: s) = pinstr.b125 (pinstr g) g s := rfl

theorem pinstr_126 (g : Nat) (s : List Nat) : pinstr (g + 1) (126 :: s) = pinstr.b126 (pinstr g) g s := rfl

theorem pinstr_127 (g : Nat) (s : List Nat) : pinstr (g + 1) (127 :: s) = pinstr.b127 (pinstr g) g s := rfl

theorem pinstr_128 (g : Nat) (s : List Nat) : pinstr (g + 1) (128 :: s) = pinstr.b128 (pinstr g) g s := rfl

theorem pinstr_129 (g : Nat) (s : List Nat) : pinstr (g + 1) (129 :: s) = pinstr.b129 (pinstr g) g s := rfl

theorem pinstr_130 (g : Nat) (s : List Nat) : pinstr (g + 1) (130 :: s) = pinstr.b130 (pinstr g) g s := rfl

theorem pinstr_131 (g : Nat) (s : List Nat) : pinstr (g + 1) (131 :: s) = pinstr.b131 (pinstr g) g s := rfl

theorem pinstr_132 (g : Nat) (s : List Nat) : pinstr (g + 1) (132 :: s) = pinstr.b132 (pinstr g) g s := rfl

theorem pinstr_133 (g : Nat) (s : List Nat) : pinstr (g + 1) (133 :: s) = pinstr.b133 (pinstr g) g s := rfl

theorem pinstr_134 (g : Nat) (s : List Nat) : pinstr (g + 1) (134 :: s) = pinstr.b134 (pinstr g) g s := rfl

theorem pinstr_135 (g : Nat) (s : List Nat) : pinstr (g + 1) (135 :: s) = pinstr.b135 (pinstr g) g s := rfl

theorem pinstr_136 (g : Nat) (s : List Nat) : pinstr (g + 1) (136 :: s) = pinstr.b136 (pinstr g) g s := rfl

theorem pinstr_137 (g : Nat) (s : List Nat) : pinstr (g + 1) (137 :: s) = pinstr.b137 (pinstr g) g s := rfl

theorem pinstr_138 (g : Nat) (s : List Nat) : pinstr (g + 1) (138 :: s) = pinstr.b138 (pinstr g) g s := rfl

theorem pinstr_139 (g : Nat) (s : List Nat) : pinstr (g + 1) (139 :: s) = pinstr.b139 (pinstr g) g s := rfl

theorem pinstr_140 (g : Nat) (s : List Nat) : pinstr (g + 1) (140 :: s) = pinstr.b140 (pinstr g) g s := rfl

theorem pinstr_141 (g : Nat) (s : List Nat) : pinstr (g + 1) (141 :: s) = pinstr.b141 (pinstr g) g s := rfl

theorem pinstr_142 (g : Nat) (s : List Nat) : pinstr (g + 1) (142 :: s) = pinstr.b142 (pinstr g) g s := rfl

theorem pinstr_143 (g : Nat) (s : List Nat) : pinstr (g + 1) (143 :: s) = pinstr.b143 (pinstr g) g s := rfl

theorem pinstr_144 (g : Nat) (s : List Nat) : pinstr (g + 1) (144 :: s) = pinstr.b144 (pinstr g) g s := rfl

theorem pinstr_145 (g : Nat) (s : List Nat) : pinstr (g + 1) (145 :: s) = pinstr.b145 (pinstr g) g s := rfl

theorem pinstr_146 (g : Nat) (s : List Nat) : pinstr (g + 1) (146 :: s) = pinstr.b146 (pinstr g) g s := rfl

theorem pinstr_147 (g : Nat) (s : List Nat) : pinstr (g + 1) (147 :: s) = pinstr.b147 (pinstr g) g s := rfl

theorem pinstr_148 (g : Nat) (s : List Nat) : pinstr (g + 1) (148 :: s) = pinstr.b148 (pinstr g) g s := rfl

theorem pinstr_149 (g : Nat) (s : List Nat) : pinstr (g + 1) (149 :: s) = pinstr.b149 (pinstr g) g s := rfl

theorem pinstr_150 (g : Nat) (s : List Nat) : pinstr (g + 1) (150 :: s) = pinstr.b150 (pinstr g) g s := rfl

theorem pinstr_151 (g : Nat) (s : List Nat) : pinstr (g + 1) (151 :: s) = pinstr.b151 (pinstr g) g s := rfl

theorem pinstr_152 (g : Nat) (s : List Nat) : pinstr (g + 1) (152 :: s) = pinstr.b152 (pinstr g) g s := rfl

theorem pinstr_153 (g : Nat) (s : List Nat) : pinstr (g + 1) (153 :: s) = pinstr.b153 (pinstr g) g s := rfl

theorem pinstr_154 (g : Nat) (s : List Nat) : pinstr (g + 1) (154 :: s) = pinstr.b154 (pinstr g) g s := rfl

theorem pinstr_155 (g : Nat) (s : List Nat) : pinstr (g + 1) (155 :: s) = pinstr.b155 (pinstr g) g s := rfl

theorem pinstr_156 (g : Nat) (s : List Nat) : pinstr (g + 1) (156 :: s) = pinstr.b156 (pinstr g) g s := rfl

theorem pinstr_157 (g : Nat) (s : List Nat) : pinstr (g + 1) (157 :: s) = pinstr.b157 (pinstr g) g s := rfl

theorem pinstr_158 (g : Nat) (s : List Nat) : pinstr (g + 1) (158 :: s) = pinstr.b158 (pinstr g) g s := rfl

theorem pinstr_159 (g : Nat) (s : List Nat) : pinstr (g + 1) (159 :: s) = pinstr.b159 (pinstr g) g s := rfl

theorem pinstr_160 (g : Nat) (s : List Nat) : pinstr (g + 1) (160 :: s) = pinstr.b160 (pinstr g) g s := rfl

theorem pinstr_161 (g : Nat) (s : List Nat) : pinstr (g + 1) (161 :: s) = pinstr.b161 (pinstr g) g s := rfl

theorem pinstr_162 (g : Nat) (s : List Nat) : pinstr (g + 1) (162 :: s) = pinstr.b162 (pinstr g) g s := rfl

theorem pinstr_163 (g : Nat) (s : List Nat) : pinstr (g + 1) (163 :: s) = pinstr.b163 (pinstr g) g s := rfl

theorem pinstr_164 (g : Nat) (s : List Nat) : pinstr (g + 1) (164 :: s) = pinstr.b164 (pinstr g) g s := rfl

theorem pinstr_165 (g : Nat) (s : List Nat) : pinstr (g + 1) (165 :: s) = pinstr.b165 (pinstr g) g s := rfl

theorem pinstr_166 (g : Nat) (s : List Nat) : pinstr (g + 1) (166 :: s) = pinstr.b166 (pinstr g) g s := rfl

theorem pinstr_167 (g : Nat) (s : List Nat) : pinstr (g + 1) (167 :: s) = pinstr.b167 (pinstr g) g s := rfl

theorem pinstr_168 (g : Nat) (s : List Nat) : pinstr (g + 1) (168 :: s) = pinstr.b168 (pinstr g) g s := rfl

theorem pinstr_169 (g : Nat) (s : List Nat) : pinstr (g + 1) (169 :: s) = pinstr.b169 (pinstr g) g s := rfl

theorem pinstr_170 (g : Nat) (s : List Nat) : pinstr (g + 1) (170 :: s) = pinstr.b170 (pinstr g) g s := rfl

theorem pinstr_171 (g : Nat) (s : List Nat) : pinstr (g + 1) (171 :: s) = pinstr.b171 (pinstr g) g s := rfl

theorem pinstr_172 (g : Nat) (s : List Nat) : pinstr (g + 1) (172 :: s) = pinstr.b172 (pinstr g) g s := rfl

theorem pinstr_173 (g : Nat) (s : List Nat) : pinstr (g + 1) (173 :: s) = pinstr.b173 (pinstr g) g s := rfl

theorem pinstr_174 (g : Nat) (s : List Nat) : pinstr (g + 1) (174 :: s) = pinstr.b174 (pinstr g) g s := rfl

theorem pinstr_175 (g : Nat) (s : List Nat) : pinstr (g + 1) (175 :: s) = pinstr.b175 (pinstr g) g s := rfl

theorem pinstr_176 (g : Nat) (s : List Nat) : pinstr (g + 1) (176 :: s) = pinstr.b176 (pinstr g) g s := rfl

theorem pinstr_177 (g : Nat) (s : List Nat) : pinstr (g + 1) (177 :: s) = pinstr.b177 (pinstr g) g s := rfl

theorem pinstr_178 (g : Nat) (s : List Nat) : pinstr (g + 1) (178 :: s) = pinstr.b178 (pinstr g) g s := rfl

theorem pinstr_179 (g : Nat) (s : List Nat) : pinstr (g + 1) (179 :: s) = pinstr.b179 (pinstr g) g s := rfl

theorem pinstr_180 (g : Nat) (s : List Nat) : pinstr (g + 1) (180 :: s) = pinstr.b180 (pinstr g) g s := rfl

theorem pinstr_181 (g : Nat) (s : List Nat) : pinstr (g + 1) (181 :: s) = pinstr.b181 (pinstr g) g s := rfl

theorem pinstr_182 (g : Nat) (s : List Nat) : pinstr (g + 1) (182 :: s) = pinstr.b182 (pinstr g) g s := rfl

theorem pinstr_183 (g : Nat) (s : List Nat) : pinstr (g + 1) (183 :: s) = pinstr.b183 (pinstr g) g s := rfl

theorem pinstr_184 (g : Nat) (s : List Nat) : pinstr (g + 1) (184 :: s) = pinstr.b184 (pinstr g) g s := rfl

theorem pinstr_185 (g : Nat) (s : List Nat) : pinstr (g + 1) (185 :: s) = pinstr.b185 (pinstr g) g s := rfl

theorem pinstr_186 (g : Nat) (s : List Nat) : pinstr (g + 1) (186 :: s) = pinstr.b186 (pinstr g) g s := rfl

theorem pinstr_187 (g : Nat) (s : List Nat) : pinstr (g + 1) (187 :: s) = pinstr.b187 (pinstr g) g s := rfl

theorem pinstr_188 (g : Nat) (s : List Nat) : pinstr (g + 1) (188 :: s) = pinstr.b188 (pinstr g) g s := rfl

theorem pinstr_189 (g : Nat) (s : List Nat) : pinstr (g + 1) (189 :: s) = pinstr.b189 (pinstr g) g s := rfl

theorem pinstr_190 (g : Nat) (s : List Nat) : pinstr (g + 1) (190 :: s) = pinstr.b190 (pinstr g) g s := rfl

theorem pinstr_191 (g : Nat) (s : List Nat) : pinstr (g + 1) (191 :: s) = pinstr.b191 (pinstr g) g s := rfl

theorem pinstr_192 (g : Nat) (s : List Nat) : pinstr (g + 1) (192 :: s) = pinstr.b192 (pinstr g) g s := rfl

theorem pinstr_193 (g : Nat) (s : List Nat) : pinstr (g + 1) (193 :: s) = pinstr.b193 (pinstr g) g s := rfl

theorem pinstr_194 (g : Nat) (s : List Nat) : pinstr (g + 1) (194 :: s) = pinstr.b194 (pinstr g) g s := rfl

theorem pinstr_195 (g : Nat) (s : List Nat) : pinstr (g + 1) (195 :: s) = pinstr.b195 (pinstr g) g s := rfl

theorem pinstr_196 (g : Nat) (s : List Nat) : pinstr (g + 1) (196 :: s) = pinstr.b196 (pinstr g) g s := rfl

theorem pinstr_208 (g : Nat) (s : List Nat) : pinstr (g + 1) (208 :: s) = pinstr.b208 (pinstr g) g s := rfl

theorem pinstr_209 (g : Nat) (s : List Nat) : pinstr (g + 1) (209 :: s) = pinstr.b209 (pinstr g) g s := rfl

theorem pinstr_210 (g : Nat) (s : List Nat) : pinstr (g + 1) (210 :: s) = pinstr.b210 (pinstr g) g s := rfl

theorem pinstr_211 (g : Nat) (s : List Nat) : pinstr (g + 1) (211 :: s) = pinstr.b211 (pinstr g) g s := rfl

theorem pinstr_212 (g : Nat) (s : List Nat) : pinstr (g + 1) (212 :: s) = pinstr.b212 (pinstr g) g s := rfl

theorem pinstr_213 (g : Nat) (s : List Nat) : pinstr (g + 1) (213 :: s) = pinstr.b213 (pinstr g) g s := rfl

theorem pinstr_214 (g : Nat) (s : List Nat) : pinstr (g + 1) (214 :: s) = pinstr.b214 (pinstr g) g s := rfl

theorem pinstr_251 (g : Nat) (s : List Nat) : pinstr (g + 1) (251 :: s) = (match pu32 g s with
      | some (.«%» c, s) => pinstr.d251 (pinstr g) g c s
      | none => none) := rfl

theorem pinstr_252 (g : Nat) (s : List Nat) : pinstr (g + 1) (252 :: s) = (match pu32 g s with
      | some (.«%» c, s) => pinstr.d252 (pinstr g) g c s
      | none => none) := rfl

theorem pinstr_253 (g : Nat) (s : List Nat) : pinstr (g + 1) (253 :: s) = (match pu32 g s with
      | some (.«%» c, s) => pinstr.d253 (pinstr g) g c s
      | none => none) := rfl

theorem pinstr_254 (g : Nat) (s : List Nat) : pinstr (g + 1) (254 :: s) = (match pu32 g s with
      | some (.«%» c, s) => pinstr.d254 (pinstr g) g c s
      | none => none) := rfl

theorem cons_Binstr : ∀ {b : List Nat} {v : instr}, Binstr b v → ∀ r f, b.length < f → pinstr f (b ++ r) = some (v, r) := by
  intro b v h
  induction h with
  | prod0 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_0, pinstr.b0]
  | prod1 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_1, pinstr.b1]
  | prod2 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_26, pinstr.b26]
  | prod3 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_27, pinstr.b27]
  | prod4 h1 h2 h3 h4 h5 h6  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc5 := (cons_Blist (fun h => cons_Bvaltype h)) h6
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc5
    simp (disch := first | rfl | omega) only [pinstr_28, pinstr.b28, hc5]
  | prod5 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 ih1 =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bblocktype h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    have hS2 := fun r => cons_star Binstr_head h10 h11 ih1 11 r g g rfl (by omega) (by omega)
    simp (disch := first | rfl | omega) only [pinstr_2, pinstr.b2, hc6, hS2]
  | prod6 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 ih1 =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bblocktype h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    have hS2 := fun r => cons_star Binstr_head h10 h11 ih1 11 r g g rfl (by omega) (by omega)
    simp (disch := first | rfl | omega) only [pinstr_3, pinstr.b3, hc6, hS2]
  | prod7 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 ih1 =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bblocktype h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    have hS2 := fun r => cons_star Binstr_head h10 h11 ih1 11 r g g rfl (by omega) (by omega)
    simp (disch := first | rfl | omega) only [pinstr_4, pinstr.b4, hc6, hS2]
  | prod8 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 ih1 ih2 =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc7 := cons_Bblocktype h8
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc7
    have hS2 := fun r => cons_star Binstr_head h11 h12 ih1 5 r g g rfl (by omega) (by omega)
    have hS3 := fun r => cons_star Binstr_head h17 h18 ih2 11 r g g rfl (by omega) (by omega)
    simp (disch := first | rfl | omega) only [pinstr_4, pinstr.b4, hc7, hS2, hS3]
  | prod9 h1 h2 h3 h4 h5 h6  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc5 := cons_Btagidx h6
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc5
    simp (disch := first | rfl | omega) only [pinstr_8, pinstr.b8, hc5]
  | prod10 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_10, pinstr.b10]
  | prod11 h1 h2 h3 h4 h5 h6  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc5 := cons_Blabelidx h6
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc5
    simp (disch := first | rfl | omega) only [pinstr_12, pinstr.b12, hc5]
  | prod12 h1 h2 h3 h4 h5 h6  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc5 := cons_Blabelidx h6
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc5
    simp (disch := first | rfl | omega) only [pinstr_13, pinstr.b13, hc5]
  | prod13 h1 h2 h3 h4 h5 h6 h7 h8 h9  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := (cons_Blist (fun h => cons_Blabelidx h)) h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    have hc8 := cons_Blabelidx h9
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc8
    simp (disch := first | rfl | omega) only [pinstr_14, pinstr.b14, hc6, hc8]
  | prod14 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_15, pinstr.b15]
  | prod15 h1 h2 h3 h4 h5 h6  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc5 := cons_Bfuncidx h6
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc5
    simp (disch := first | rfl | omega) only [pinstr_16, pinstr.b16, hc5]
  | prod16 h1 h2 h3 h4 h5 h6 h7 h8 h9  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Btypeidx h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    have hc8 := cons_Btableidx h9
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc8
    simp (disch := first | rfl | omega) only [pinstr_17, pinstr.b17, hc6, hc8]
  | prod17 h1 h2 h3 h4 h5 h6  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc5 := cons_Bfuncidx h6
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc5
    simp (disch := first | rfl | omega) only [pinstr_18, pinstr.b18, hc5]
  | prod18 h1 h2 h3 h4 h5 h6 h7 h8 h9  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Btypeidx h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    have hc8 := cons_Btableidx h9
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc8
    simp (disch := first | rfl | omega) only [pinstr_19, pinstr.b19, hc6, hc8]
  | prod19 h1 h2 h3 h4 h5 h6  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc5 := cons_Btypeidx h6
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc5
    simp (disch := first | rfl | omega) only [pinstr_20, pinstr.b20, hc5]
  | prod20 h1 h2 h3 h4 h5 h6  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc5 := cons_Btypeidx h6
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc5
    simp (disch := first | rfl | omega) only [pinstr_21, pinstr.b21, hc5]
  | prod21 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 ih1 =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc8 := cons_Bblocktype h9
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc8
    have hc10 := (cons_Blist (fun h => cons_Bcatch h)) h11
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc10
    have hS4 := fun r => cons_star Binstr_head h14 h15 ih1 11 r g g rfl (by omega) (by omega)
    try simp only [okc_list___ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_31, pinstr.b31, hc8, hc10, hS4, h1, okc_list___ok__eq]
  | prod22 h1 h2 h3 h4 h5 h6  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc5 := cons_Blabelidx h6
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc5
    simp (disch := first | rfl | omega) only [pinstr_213, pinstr.b213, hc5]
  | prod23 h1 h2 h3 h4 h5 h6  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc5 := cons_Blabelidx h6
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc5
    simp (disch := first | rfl | omega) only [pinstr_214, pinstr.b214, hc5]
  | prod24 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17  =>
    intro r f hf
    simp only [bind_some_eq] at h8
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc8 := cons_Bu32 h9
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc8
    have hc10 := cons_Bcastop h11
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc10
    have hc12 := cons_Blabelidx h13
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc12
    have hc14 := cons_Bheaptype h15
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc14
    have hc16 := cons_Bheaptype h17
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc16
    simp (disch := first | rfl | omega) only [pinstr_251, pinstr.d251_24, pinstr.b251_24, hc8, hc10, hc12, hc14, hc16]
  | prod25 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17  =>
    intro r f hf
    simp only [bind_some_eq] at h8
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc8 := cons_Bu32 h9
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc8
    have hc10 := cons_Bcastop h11
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc10
    have hc12 := cons_Blabelidx h13
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc12
    have hc14 := cons_Bheaptype h15
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc14
    have hc16 := cons_Bheaptype h17
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc16
    simp (disch := first | rfl | omega) only [pinstr_251, pinstr.d251_25, pinstr.b251_25, hc8, hc10, hc12, hc14, hc16]
  | prod26 h1 h2 h3 h4 h5 h6  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc5 := cons_Blocalidx h6
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc5
    simp (disch := first | rfl | omega) only [pinstr_32, pinstr.b32, hc5]
  | prod27 h1 h2 h3 h4 h5 h6  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc5 := cons_Blocalidx h6
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc5
    simp (disch := first | rfl | omega) only [pinstr_33, pinstr.b33, hc5]
  | prod28 h1 h2 h3 h4 h5 h6  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc5 := cons_Blocalidx h6
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc5
    simp (disch := first | rfl | omega) only [pinstr_34, pinstr.b34, hc5]
  | prod29 h1 h2 h3 h4 h5 h6  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc5 := cons_Bglobalidx h6
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc5
    simp (disch := first | rfl | omega) only [pinstr_35, pinstr.b35, hc5]
  | prod30 h1 h2 h3 h4 h5 h6  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc5 := cons_Bglobalidx h6
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc5
    simp (disch := first | rfl | omega) only [pinstr_36, pinstr.b36, hc5]
  | prod31 h1 h2 h3 h4 h5 h6  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc5 := cons_Btableidx h6
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc5
    simp (disch := first | rfl | omega) only [pinstr_37, pinstr.b37, hc5]
  | prod32 h1 h2 h3 h4 h5 h6  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc5 := cons_Btableidx h6
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc5
    simp (disch := first | rfl | omega) only [pinstr_38, pinstr.b38, hc5]
  | prod33 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12  =>
    intro r f hf
    simp only [bind_some_eq] at h7
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc7 := cons_Bu32 h8
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc7
    have hc9 := cons_Belemidx h10
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc9
    have hc11 := cons_Btableidx h12
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc11
    simp (disch := first | rfl | omega) only [pinstr_252, pinstr.d252_12, pinstr.b252_12, hc7, hc9, hc11]
  | prod34 h1 h2 h3 h4 h5 h6 h7 h8 h9  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    have hc8 := cons_Belemidx h9
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc8
    simp (disch := first | rfl | omega) only [pinstr_252, pinstr.d252_13, pinstr.b252_13, hc6, hc8]
  | prod35 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12  =>
    intro r f hf
    simp only [bind_some_eq] at h7
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc7 := cons_Bu32 h8
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc7
    have hc9 := cons_Btableidx h10
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc9
    have hc11 := cons_Btableidx h12
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc11
    simp (disch := first | rfl | omega) only [pinstr_252, pinstr.d252_14, pinstr.b252_14, hc7, hc9, hc11]
  | prod36 h1 h2 h3 h4 h5 h6 h7 h8 h9  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    have hc8 := cons_Btableidx h9
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc8
    simp (disch := first | rfl | omega) only [pinstr_252, pinstr.d252_15, pinstr.b252_15, hc6, hc8]
  | prod37 h1 h2 h3 h4 h5 h6 h7 h8 h9  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    have hc8 := cons_Btableidx h9
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc8
    simp (disch := first | rfl | omega) only [pinstr_252, pinstr.d252_16, pinstr.b252_16, hc6, hc8]
  | prod38 h1 h2 h3 h4 h5 h6 h7 h8 h9  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    have hc8 := cons_Btableidx h9
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc8
    simp (disch := first | rfl | omega) only [pinstr_252, pinstr.d252_17, pinstr.b252_17, hc6, hc8]
  | prod39 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bmemarg h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    simp (disch := first | rfl | omega) only [pinstr_40, pinstr.b40, hc6]
  | prod40 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bmemarg h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    simp (disch := first | rfl | omega) only [pinstr_41, pinstr.b41, hc6]
  | prod41 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bmemarg h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    simp (disch := first | rfl | omega) only [pinstr_42, pinstr.b42, hc6]
  | prod42 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bmemarg h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    simp (disch := first | rfl | omega) only [pinstr_43, pinstr.b43, hc6]
  | prod43 h1 h2 h3 h4 h5 h6 h7 h8  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc7 := cons_Bmemarg h8
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc7
    try simp only [okc_loadop__inst0_____ok__eq] at *
    try simp only [okc_sz___ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_44, pinstr.b44, hc7, h1, okc_loadop__inst0_____ok__eq, okc_sz___ok__eq]
  | prod44 h1 h2 h3 h4 h5 h6 h7 h8  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc7 := cons_Bmemarg h8
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc7
    try simp only [okc_loadop__inst0_____ok__eq] at *
    try simp only [okc_sz___ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_45, pinstr.b45, hc7, h1, okc_loadop__inst0_____ok__eq, okc_sz___ok__eq]
  | prod45 h1 h2 h3 h4 h5 h6 h7 h8  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc7 := cons_Bmemarg h8
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc7
    try simp only [okc_loadop__inst0_____ok__eq] at *
    try simp only [okc_sz___ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_46, pinstr.b46, hc7, h1, okc_loadop__inst0_____ok__eq, okc_sz___ok__eq]
  | prod46 h1 h2 h3 h4 h5 h6 h7 h8  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc7 := cons_Bmemarg h8
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc7
    try simp only [okc_loadop__inst0_____ok__eq] at *
    try simp only [okc_sz___ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_47, pinstr.b47, hc7, h1, okc_loadop__inst0_____ok__eq, okc_sz___ok__eq]
  | prod47 h1 h2 h3 h4 h5 h6 h7 h8  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc7 := cons_Bmemarg h8
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc7
    try simp only [okc_loadop__inst0_____ok__eq] at *
    try simp only [okc_sz___ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_48, pinstr.b48, hc7, h1, okc_loadop__inst0_____ok__eq, okc_sz___ok__eq]
  | prod48 h1 h2 h3 h4 h5 h6 h7 h8  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc7 := cons_Bmemarg h8
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc7
    try simp only [okc_loadop__inst0_____ok__eq] at *
    try simp only [okc_sz___ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_49, pinstr.b49, hc7, h1, okc_loadop__inst0_____ok__eq, okc_sz___ok__eq]
  | prod49 h1 h2 h3 h4 h5 h6 h7 h8  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc7 := cons_Bmemarg h8
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc7
    try simp only [okc_loadop__inst0_____ok__eq] at *
    try simp only [okc_sz___ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_50, pinstr.b50, hc7, h1, okc_loadop__inst0_____ok__eq, okc_sz___ok__eq]
  | prod50 h1 h2 h3 h4 h5 h6 h7 h8  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc7 := cons_Bmemarg h8
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc7
    try simp only [okc_loadop__inst0_____ok__eq] at *
    try simp only [okc_sz___ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_51, pinstr.b51, hc7, h1, okc_loadop__inst0_____ok__eq, okc_sz___ok__eq]
  | prod51 h1 h2 h3 h4 h5 h6 h7 h8  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc7 := cons_Bmemarg h8
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc7
    try simp only [okc_loadop__inst0_____ok__eq] at *
    try simp only [okc_sz___ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_52, pinstr.b52, hc7, h1, okc_loadop__inst0_____ok__eq, okc_sz___ok__eq]
  | prod52 h1 h2 h3 h4 h5 h6 h7 h8  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc7 := cons_Bmemarg h8
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc7
    try simp only [okc_loadop__inst0_____ok__eq] at *
    try simp only [okc_sz___ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_53, pinstr.b53, hc7, h1, okc_loadop__inst0_____ok__eq, okc_sz___ok__eq]
  | prod53 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bmemarg h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    simp (disch := first | rfl | omega) only [pinstr_54, pinstr.b54, hc6]
  | prod54 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bmemarg h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    simp (disch := first | rfl | omega) only [pinstr_55, pinstr.b55, hc6]
  | prod55 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bmemarg h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    simp (disch := first | rfl | omega) only [pinstr_56, pinstr.b56, hc6]
  | prod56 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bmemarg h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    simp (disch := first | rfl | omega) only [pinstr_57, pinstr.b57, hc6]
  | prod57 h1 h2 h3 h4 h5 h6 h7 h8  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc7 := cons_Bmemarg h8
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc7
    try simp only [okc_storeop__inst0___ok__eq] at *
    try simp only [okc_sz___ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_58, pinstr.b58, hc7, h1, okc_storeop__inst0___ok__eq, okc_sz___ok__eq]
  | prod58 h1 h2 h3 h4 h5 h6 h7 h8  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc7 := cons_Bmemarg h8
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc7
    try simp only [okc_storeop__inst0___ok__eq] at *
    try simp only [okc_sz___ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_59, pinstr.b59, hc7, h1, okc_storeop__inst0___ok__eq, okc_sz___ok__eq]
  | prod59 h1 h2 h3 h4 h5 h6 h7 h8  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc7 := cons_Bmemarg h8
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc7
    try simp only [okc_storeop__inst0___ok__eq] at *
    try simp only [okc_sz___ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_60, pinstr.b60, hc7, h1, okc_storeop__inst0___ok__eq, okc_sz___ok__eq]
  | prod60 h1 h2 h3 h4 h5 h6 h7 h8  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc7 := cons_Bmemarg h8
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc7
    try simp only [okc_storeop__inst0___ok__eq] at *
    try simp only [okc_sz___ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_61, pinstr.b61, hc7, h1, okc_storeop__inst0___ok__eq, okc_sz___ok__eq]
  | prod61 h1 h2 h3 h4 h5 h6 h7 h8  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc7 := cons_Bmemarg h8
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc7
    try simp only [okc_storeop__inst0___ok__eq] at *
    try simp only [okc_sz___ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_62, pinstr.b62, hc7, h1, okc_storeop__inst0___ok__eq, okc_sz___ok__eq]
  | prod62 h1 h2 h3 h4 h5 h6  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc5 := cons_Bmemidx h6
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc5
    simp (disch := first | rfl | omega) only [pinstr_63, pinstr.b63, hc5]
  | prod63 h1 h2 h3 h4 h5 h6  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc5 := cons_Bmemidx h6
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc5
    simp (disch := first | rfl | omega) only [pinstr_64, pinstr.b64, hc5]
  | prod64 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12  =>
    intro r f hf
    simp only [bind_some_eq] at h7
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc7 := cons_Bu32 h8
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc7
    have hc9 := cons_Bdataidx h10
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc9
    have hc11 := cons_Bmemidx h12
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc11
    simp (disch := first | rfl | omega) only [pinstr_252, pinstr.d252_8, pinstr.b252_8, hc7, hc9, hc11]
  | prod65 h1 h2 h3 h4 h5 h6 h7 h8 h9  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    have hc8 := cons_Bdataidx h9
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc8
    simp (disch := first | rfl | omega) only [pinstr_252, pinstr.d252_9, pinstr.b252_9, hc6, hc8]
  | prod66 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12  =>
    intro r f hf
    simp only [bind_some_eq] at h7
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc7 := cons_Bu32 h8
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc7
    have hc9 := cons_Bmemidx h10
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc9
    have hc11 := cons_Bmemidx h12
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc11
    simp (disch := first | rfl | omega) only [pinstr_252, pinstr.d252_10, pinstr.b252_10, hc7, hc9, hc11]
  | prod67 h1 h2 h3 h4 h5 h6 h7 h8 h9  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    have hc8 := cons_Bmemidx h9
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc8
    simp (disch := first | rfl | omega) only [pinstr_252, pinstr.d252_11, pinstr.b252_11, hc6, hc8]
  | prod68 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10  =>
    intro r f hf
    simp only [bind_some_eq] at h7
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc7 := cons_Bu32 h8
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc7
    have hc9 := cons_Bmemarg h10
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc9
    simp (disch := first | rfl | omega) only [pinstr_254, pinstr.d254_0, pinstr.b254_0, hc7, hc9]
  | prod69 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10  =>
    intro r f hf
    simp only [bind_some_eq] at h7
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc7 := cons_Bu32 h8
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc7
    have hc9 := cons_Bmemarg h10
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc9
    simp (disch := first | rfl | omega) only [pinstr_254, pinstr.d254_1, pinstr.b254_1, hc7, hc9]
  | prod70 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10  =>
    intro r f hf
    simp only [bind_some_eq] at h7
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc7 := cons_Bu32 h8
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc7
    have hc9 := cons_Bmemarg h10
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc9
    simp (disch := first | rfl | omega) only [pinstr_254, pinstr.d254_2, pinstr.b254_2, hc7, hc9]
  | prod71 h1 h2 h3 h4 h5 h6 h7 h8  =>
    intro r f hf
    simp only [bind_some_eq] at h5
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc5 := cons_Bu32 h6
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc5
    simp (disch := first | rfl | omega) only [pinstr_254, pinstr.d254_3, pinstr.b254_3, hc5]
  | prod72 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10  =>
    intro r f hf
    simp only [bind_some_eq] at h7
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc7 := cons_Bu32 h8
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc7
    have hc9 := cons_Bmemarg h10
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc9
    simp (disch := first | rfl | omega) only [pinstr_254, pinstr.d254_16, pinstr.b254_16, hc7, hc9]
  | prod73 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10  =>
    intro r f hf
    simp only [bind_some_eq] at h7
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc7 := cons_Bu32 h8
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc7
    have hc9 := cons_Bmemarg h10
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc9
    simp (disch := first | rfl | omega) only [pinstr_254, pinstr.d254_17, pinstr.b254_17, hc7, hc9]
  | prod74 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11  =>
    intro r f hf
    simp only [bind_some_eq] at h8
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc8 := cons_Bu32 h9
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc8
    have hc10 := cons_Bmemarg h11
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc10
    try simp only [okc_sz___ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_254, pinstr.d254_18, pinstr.b254_18, hc8, hc10, h1, okc_sz___ok__eq]
  | prod75 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11  =>
    intro r f hf
    simp only [bind_some_eq] at h8
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc8 := cons_Bu32 h9
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc8
    have hc10 := cons_Bmemarg h11
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc10
    try simp only [okc_sz___ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_254, pinstr.d254_19, pinstr.b254_19, hc8, hc10, h1, okc_sz___ok__eq]
  | prod76 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11  =>
    intro r f hf
    simp only [bind_some_eq] at h8
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc8 := cons_Bu32 h9
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc8
    have hc10 := cons_Bmemarg h11
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc10
    try simp only [okc_sz___ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_254, pinstr.d254_20, pinstr.b254_20, hc8, hc10, h1, okc_sz___ok__eq]
  | prod77 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11  =>
    intro r f hf
    simp only [bind_some_eq] at h8
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc8 := cons_Bu32 h9
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc8
    have hc10 := cons_Bmemarg h11
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc10
    try simp only [okc_sz___ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_254, pinstr.d254_21, pinstr.b254_21, hc8, hc10, h1, okc_sz___ok__eq]
  | prod78 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11  =>
    intro r f hf
    simp only [bind_some_eq] at h8
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc8 := cons_Bu32 h9
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc8
    have hc10 := cons_Bmemarg h11
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc10
    try simp only [okc_sz___ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_254, pinstr.d254_22, pinstr.b254_22, hc8, hc10, h1, okc_sz___ok__eq]
  | prod79 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10  =>
    intro r f hf
    simp only [bind_some_eq] at h7
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc7 := cons_Bu32 h8
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc7
    have hc9 := cons_Bmemarg h10
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc9
    simp (disch := first | rfl | omega) only [pinstr_254, pinstr.d254_23, pinstr.b254_23, hc7, hc9]
  | prod80 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10  =>
    intro r f hf
    simp only [bind_some_eq] at h7
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc7 := cons_Bu32 h8
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc7
    have hc9 := cons_Bmemarg h10
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc9
    simp (disch := first | rfl | omega) only [pinstr_254, pinstr.d254_24, pinstr.b254_24, hc7, hc9]
  | prod81 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11  =>
    intro r f hf
    simp only [bind_some_eq] at h8
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc8 := cons_Bu32 h9
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc8
    have hc10 := cons_Bmemarg h11
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc10
    try simp only [okc_sz___ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_254, pinstr.d254_25, pinstr.b254_25, hc8, hc10, h1, okc_sz___ok__eq]
  | prod82 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11  =>
    intro r f hf
    simp only [bind_some_eq] at h8
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc8 := cons_Bu32 h9
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc8
    have hc10 := cons_Bmemarg h11
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc10
    try simp only [okc_sz___ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_254, pinstr.d254_26, pinstr.b254_26, hc8, hc10, h1, okc_sz___ok__eq]
  | prod83 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11  =>
    intro r f hf
    simp only [bind_some_eq] at h8
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc8 := cons_Bu32 h9
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc8
    have hc10 := cons_Bmemarg h11
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc10
    try simp only [okc_sz___ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_254, pinstr.d254_27, pinstr.b254_27, hc8, hc10, h1, okc_sz___ok__eq]
  | prod84 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11  =>
    intro r f hf
    simp only [bind_some_eq] at h8
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc8 := cons_Bu32 h9
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc8
    have hc10 := cons_Bmemarg h11
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc10
    try simp only [okc_sz___ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_254, pinstr.d254_28, pinstr.b254_28, hc8, hc10, h1, okc_sz___ok__eq]
  | prod85 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11  =>
    intro r f hf
    simp only [bind_some_eq] at h8
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc8 := cons_Bu32 h9
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc8
    have hc10 := cons_Bmemarg h11
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc10
    try simp only [okc_sz___ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_254, pinstr.d254_29, pinstr.b254_29, hc8, hc10, h1, okc_sz___ok__eq]
  | prod86 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10  =>
    intro r f hf
    simp only [bind_some_eq] at h7
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc7 := cons_Bu32 h8
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc7
    have hc9 := cons_Bmemarg h10
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc9
    simp (disch := first | rfl | omega) only [pinstr_254, pinstr.d254_30, pinstr.b254_30, hc7, hc9]
  | prod87 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10  =>
    intro r f hf
    simp only [bind_some_eq] at h7
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc7 := cons_Bu32 h8
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc7
    have hc9 := cons_Bmemarg h10
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc9
    simp (disch := first | rfl | omega) only [pinstr_254, pinstr.d254_31, pinstr.b254_31, hc7, hc9]
  | prod88 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11  =>
    intro r f hf
    simp only [bind_some_eq] at h8
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc8 := cons_Bu32 h9
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc8
    have hc10 := cons_Bmemarg h11
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc10
    try simp only [okc_sz___ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_254, pinstr.d254_32, pinstr.b254_32, hc8, hc10, h1, okc_sz___ok__eq]
  | prod89 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11  =>
    intro r f hf
    simp only [bind_some_eq] at h8
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc8 := cons_Bu32 h9
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc8
    have hc10 := cons_Bmemarg h11
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc10
    try simp only [okc_sz___ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_254, pinstr.d254_33, pinstr.b254_33, hc8, hc10, h1, okc_sz___ok__eq]
  | prod90 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11  =>
    intro r f hf
    simp only [bind_some_eq] at h8
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc8 := cons_Bu32 h9
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc8
    have hc10 := cons_Bmemarg h11
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc10
    try simp only [okc_sz___ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_254, pinstr.d254_34, pinstr.b254_34, hc8, hc10, h1, okc_sz___ok__eq]
  | prod91 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11  =>
    intro r f hf
    simp only [bind_some_eq] at h8
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc8 := cons_Bu32 h9
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc8
    have hc10 := cons_Bmemarg h11
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc10
    try simp only [okc_sz___ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_254, pinstr.d254_35, pinstr.b254_35, hc8, hc10, h1, okc_sz___ok__eq]
  | prod92 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11  =>
    intro r f hf
    simp only [bind_some_eq] at h8
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc8 := cons_Bu32 h9
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc8
    have hc10 := cons_Bmemarg h11
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc10
    try simp only [okc_sz___ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_254, pinstr.d254_36, pinstr.b254_36, hc8, hc10, h1, okc_sz___ok__eq]
  | prod93 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10  =>
    intro r f hf
    simp only [bind_some_eq] at h7
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc7 := cons_Bu32 h8
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc7
    have hc9 := cons_Bmemarg h10
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc9
    simp (disch := first | rfl | omega) only [pinstr_254, pinstr.d254_37, pinstr.b254_37, hc7, hc9]
  | prod94 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10  =>
    intro r f hf
    simp only [bind_some_eq] at h7
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc7 := cons_Bu32 h8
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc7
    have hc9 := cons_Bmemarg h10
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc9
    simp (disch := first | rfl | omega) only [pinstr_254, pinstr.d254_38, pinstr.b254_38, hc7, hc9]
  | prod95 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11  =>
    intro r f hf
    simp only [bind_some_eq] at h8
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc8 := cons_Bu32 h9
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc8
    have hc10 := cons_Bmemarg h11
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc10
    try simp only [okc_sz___ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_254, pinstr.d254_39, pinstr.b254_39, hc8, hc10, h1, okc_sz___ok__eq]
  | prod96 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11  =>
    intro r f hf
    simp only [bind_some_eq] at h8
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc8 := cons_Bu32 h9
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc8
    have hc10 := cons_Bmemarg h11
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc10
    try simp only [okc_sz___ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_254, pinstr.d254_40, pinstr.b254_40, hc8, hc10, h1, okc_sz___ok__eq]
  | prod97 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11  =>
    intro r f hf
    simp only [bind_some_eq] at h8
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc8 := cons_Bu32 h9
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc8
    have hc10 := cons_Bmemarg h11
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc10
    try simp only [okc_sz___ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_254, pinstr.d254_41, pinstr.b254_41, hc8, hc10, h1, okc_sz___ok__eq]
  | prod98 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11  =>
    intro r f hf
    simp only [bind_some_eq] at h8
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc8 := cons_Bu32 h9
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc8
    have hc10 := cons_Bmemarg h11
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc10
    try simp only [okc_sz___ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_254, pinstr.d254_42, pinstr.b254_42, hc8, hc10, h1, okc_sz___ok__eq]
  | prod99 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11  =>
    intro r f hf
    simp only [bind_some_eq] at h8
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc8 := cons_Bu32 h9
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc8
    have hc10 := cons_Bmemarg h11
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc10
    try simp only [okc_sz___ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_254, pinstr.d254_43, pinstr.b254_43, hc8, hc10, h1, okc_sz___ok__eq]
  | prod100 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10  =>
    intro r f hf
    simp only [bind_some_eq] at h7
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc7 := cons_Bu32 h8
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc7
    have hc9 := cons_Bmemarg h10
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc9
    simp (disch := first | rfl | omega) only [pinstr_254, pinstr.d254_44, pinstr.b254_44, hc7, hc9]
  | prod101 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10  =>
    intro r f hf
    simp only [bind_some_eq] at h7
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc7 := cons_Bu32 h8
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc7
    have hc9 := cons_Bmemarg h10
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc9
    simp (disch := first | rfl | omega) only [pinstr_254, pinstr.d254_45, pinstr.b254_45, hc7, hc9]
  | prod102 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11  =>
    intro r f hf
    simp only [bind_some_eq] at h8
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc8 := cons_Bu32 h9
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc8
    have hc10 := cons_Bmemarg h11
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc10
    try simp only [okc_sz___ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_254, pinstr.d254_46, pinstr.b254_46, hc8, hc10, h1, okc_sz___ok__eq]
  | prod103 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11  =>
    intro r f hf
    simp only [bind_some_eq] at h8
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc8 := cons_Bu32 h9
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc8
    have hc10 := cons_Bmemarg h11
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc10
    try simp only [okc_sz___ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_254, pinstr.d254_47, pinstr.b254_47, hc8, hc10, h1, okc_sz___ok__eq]
  | prod104 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11  =>
    intro r f hf
    simp only [bind_some_eq] at h8
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc8 := cons_Bu32 h9
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc8
    have hc10 := cons_Bmemarg h11
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc10
    try simp only [okc_sz___ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_254, pinstr.d254_48, pinstr.b254_48, hc8, hc10, h1, okc_sz___ok__eq]
  | prod105 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11  =>
    intro r f hf
    simp only [bind_some_eq] at h8
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc8 := cons_Bu32 h9
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc8
    have hc10 := cons_Bmemarg h11
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc10
    try simp only [okc_sz___ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_254, pinstr.d254_49, pinstr.b254_49, hc8, hc10, h1, okc_sz___ok__eq]
  | prod106 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11  =>
    intro r f hf
    simp only [bind_some_eq] at h8
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc8 := cons_Bu32 h9
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc8
    have hc10 := cons_Bmemarg h11
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc10
    try simp only [okc_sz___ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_254, pinstr.d254_50, pinstr.b254_50, hc8, hc10, h1, okc_sz___ok__eq]
  | prod107 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10  =>
    intro r f hf
    simp only [bind_some_eq] at h7
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc7 := cons_Bu32 h8
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc7
    have hc9 := cons_Bmemarg h10
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc9
    simp (disch := first | rfl | omega) only [pinstr_254, pinstr.d254_51, pinstr.b254_51, hc7, hc9]
  | prod108 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10  =>
    intro r f hf
    simp only [bind_some_eq] at h7
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc7 := cons_Bu32 h8
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc7
    have hc9 := cons_Bmemarg h10
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc9
    simp (disch := first | rfl | omega) only [pinstr_254, pinstr.d254_52, pinstr.b254_52, hc7, hc9]
  | prod109 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11  =>
    intro r f hf
    simp only [bind_some_eq] at h8
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc8 := cons_Bu32 h9
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc8
    have hc10 := cons_Bmemarg h11
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc10
    try simp only [okc_sz___ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_254, pinstr.d254_53, pinstr.b254_53, hc8, hc10, h1, okc_sz___ok__eq]
  | prod110 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11  =>
    intro r f hf
    simp only [bind_some_eq] at h8
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc8 := cons_Bu32 h9
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc8
    have hc10 := cons_Bmemarg h11
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc10
    try simp only [okc_sz___ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_254, pinstr.d254_54, pinstr.b254_54, hc8, hc10, h1, okc_sz___ok__eq]
  | prod111 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11  =>
    intro r f hf
    simp only [bind_some_eq] at h8
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc8 := cons_Bu32 h9
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc8
    have hc10 := cons_Bmemarg h11
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc10
    try simp only [okc_sz___ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_254, pinstr.d254_55, pinstr.b254_55, hc8, hc10, h1, okc_sz___ok__eq]
  | prod112 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11  =>
    intro r f hf
    simp only [bind_some_eq] at h8
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc8 := cons_Bu32 h9
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc8
    have hc10 := cons_Bmemarg h11
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc10
    try simp only [okc_sz___ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_254, pinstr.d254_56, pinstr.b254_56, hc8, hc10, h1, okc_sz___ok__eq]
  | prod113 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11  =>
    intro r f hf
    simp only [bind_some_eq] at h8
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc8 := cons_Bu32 h9
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc8
    have hc10 := cons_Bmemarg h11
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc10
    try simp only [okc_sz___ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_254, pinstr.d254_57, pinstr.b254_57, hc8, hc10, h1, okc_sz___ok__eq]
  | prod114 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10  =>
    intro r f hf
    simp only [bind_some_eq] at h7
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc7 := cons_Bu32 h8
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc7
    have hc9 := cons_Bmemarg h10
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc9
    simp (disch := first | rfl | omega) only [pinstr_254, pinstr.d254_58, pinstr.b254_58, hc7, hc9]
  | prod115 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10  =>
    intro r f hf
    simp only [bind_some_eq] at h7
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc7 := cons_Bu32 h8
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc7
    have hc9 := cons_Bmemarg h10
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc9
    simp (disch := first | rfl | omega) only [pinstr_254, pinstr.d254_59, pinstr.b254_59, hc7, hc9]
  | prod116 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11  =>
    intro r f hf
    simp only [bind_some_eq] at h8
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc8 := cons_Bu32 h9
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc8
    have hc10 := cons_Bmemarg h11
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc10
    try simp only [okc_sz___ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_254, pinstr.d254_60, pinstr.b254_60, hc8, hc10, h1, okc_sz___ok__eq]
  | prod117 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11  =>
    intro r f hf
    simp only [bind_some_eq] at h8
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc8 := cons_Bu32 h9
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc8
    have hc10 := cons_Bmemarg h11
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc10
    try simp only [okc_sz___ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_254, pinstr.d254_61, pinstr.b254_61, hc8, hc10, h1, okc_sz___ok__eq]
  | prod118 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11  =>
    intro r f hf
    simp only [bind_some_eq] at h8
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc8 := cons_Bu32 h9
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc8
    have hc10 := cons_Bmemarg h11
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc10
    try simp only [okc_sz___ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_254, pinstr.d254_62, pinstr.b254_62, hc8, hc10, h1, okc_sz___ok__eq]
  | prod119 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11  =>
    intro r f hf
    simp only [bind_some_eq] at h8
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc8 := cons_Bu32 h9
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc8
    have hc10 := cons_Bmemarg h11
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc10
    try simp only [okc_sz___ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_254, pinstr.d254_63, pinstr.b254_63, hc8, hc10, h1, okc_sz___ok__eq]
  | prod120 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11  =>
    intro r f hf
    simp only [bind_some_eq] at h8
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc8 := cons_Bu32 h9
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc8
    have hc10 := cons_Bmemarg h11
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc10
    try simp only [okc_sz___ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_254, pinstr.d254_64, pinstr.b254_64, hc8, hc10, h1, okc_sz___ok__eq]
  | prod121 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10  =>
    intro r f hf
    simp only [bind_some_eq] at h7
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc7 := cons_Bu32 h8
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc7
    have hc9 := cons_Bmemarg h10
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc9
    simp (disch := first | rfl | omega) only [pinstr_254, pinstr.d254_65, pinstr.b254_65, hc7, hc9]
  | prod122 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10  =>
    intro r f hf
    simp only [bind_some_eq] at h7
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc7 := cons_Bu32 h8
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc7
    have hc9 := cons_Bmemarg h10
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc9
    simp (disch := first | rfl | omega) only [pinstr_254, pinstr.d254_66, pinstr.b254_66, hc7, hc9]
  | prod123 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11  =>
    intro r f hf
    simp only [bind_some_eq] at h8
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc8 := cons_Bu32 h9
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc8
    have hc10 := cons_Bmemarg h11
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc10
    try simp only [okc_sz___ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_254, pinstr.d254_67, pinstr.b254_67, hc8, hc10, h1, okc_sz___ok__eq]
  | prod124 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11  =>
    intro r f hf
    simp only [bind_some_eq] at h8
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc8 := cons_Bu32 h9
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc8
    have hc10 := cons_Bmemarg h11
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc10
    try simp only [okc_sz___ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_254, pinstr.d254_68, pinstr.b254_68, hc8, hc10, h1, okc_sz___ok__eq]
  | prod125 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11  =>
    intro r f hf
    simp only [bind_some_eq] at h8
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc8 := cons_Bu32 h9
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc8
    have hc10 := cons_Bmemarg h11
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc10
    try simp only [okc_sz___ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_254, pinstr.d254_69, pinstr.b254_69, hc8, hc10, h1, okc_sz___ok__eq]
  | prod126 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11  =>
    intro r f hf
    simp only [bind_some_eq] at h8
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc8 := cons_Bu32 h9
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc8
    have hc10 := cons_Bmemarg h11
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc10
    try simp only [okc_sz___ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_254, pinstr.d254_70, pinstr.b254_70, hc8, hc10, h1, okc_sz___ok__eq]
  | prod127 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11  =>
    intro r f hf
    simp only [bind_some_eq] at h8
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc8 := cons_Bu32 h9
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc8
    have hc10 := cons_Bmemarg h11
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc10
    try simp only [okc_sz___ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_254, pinstr.d254_71, pinstr.b254_71, hc8, hc10, h1, okc_sz___ok__eq]
  | prod128 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10  =>
    intro r f hf
    simp only [bind_some_eq] at h7
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc7 := cons_Bu32 h8
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc7
    have hc9 := cons_Bmemarg h10
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc9
    simp (disch := first | rfl | omega) only [pinstr_254, pinstr.d254_72, pinstr.b254_72, hc7, hc9]
  | prod129 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10  =>
    intro r f hf
    simp only [bind_some_eq] at h7
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc7 := cons_Bu32 h8
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc7
    have hc9 := cons_Bmemarg h10
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc9
    simp (disch := first | rfl | omega) only [pinstr_254, pinstr.d254_73, pinstr.b254_73, hc7, hc9]
  | prod130 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11  =>
    intro r f hf
    simp only [bind_some_eq] at h8
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc8 := cons_Bu32 h9
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc8
    have hc10 := cons_Bmemarg h11
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc10
    try simp only [okc_sz___ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_254, pinstr.d254_74, pinstr.b254_74, hc8, hc10, h1, okc_sz___ok__eq]
  | prod131 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11  =>
    intro r f hf
    simp only [bind_some_eq] at h8
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc8 := cons_Bu32 h9
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc8
    have hc10 := cons_Bmemarg h11
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc10
    try simp only [okc_sz___ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_254, pinstr.d254_75, pinstr.b254_75, hc8, hc10, h1, okc_sz___ok__eq]
  | prod132 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11  =>
    intro r f hf
    simp only [bind_some_eq] at h8
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc8 := cons_Bu32 h9
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc8
    have hc10 := cons_Bmemarg h11
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc10
    try simp only [okc_sz___ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_254, pinstr.d254_76, pinstr.b254_76, hc8, hc10, h1, okc_sz___ok__eq]
  | prod133 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11  =>
    intro r f hf
    simp only [bind_some_eq] at h8
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc8 := cons_Bu32 h9
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc8
    have hc10 := cons_Bmemarg h11
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc10
    try simp only [okc_sz___ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_254, pinstr.d254_77, pinstr.b254_77, hc8, hc10, h1, okc_sz___ok__eq]
  | prod134 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11  =>
    intro r f hf
    simp only [bind_some_eq] at h8
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc8 := cons_Bu32 h9
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc8
    have hc10 := cons_Bmemarg h11
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc10
    try simp only [okc_sz___ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_254, pinstr.d254_78, pinstr.b254_78, hc8, hc10, h1, okc_sz___ok__eq]
  | prod135 h1 h2 h3 h4 h5 h6  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc5 := cons_Bheaptype h6
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc5
    simp (disch := first | rfl | omega) only [pinstr_208, pinstr.b208, hc5]
  | prod136 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_209, pinstr.b209]
  | prod137 h1 h2 h3 h4 h5 h6  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc5 := cons_Bfuncidx h6
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc5
    simp (disch := first | rfl | omega) only [pinstr_210, pinstr.b210, hc5]
  | prod138 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_211, pinstr.b211]
  | prod139 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_212, pinstr.b212]
  | prod140 h1 h2 h3 h4 h5 h6 h7 h8 h9  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    have hc8 := cons_Bheaptype h9
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc8
    simp (disch := first | rfl | omega) only [pinstr_251, pinstr.d251_20, pinstr.b251_20, hc6, hc8]
  | prod141 h1 h2 h3 h4 h5 h6 h7 h8 h9  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    have hc8 := cons_Bheaptype h9
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc8
    simp (disch := first | rfl | omega) only [pinstr_251, pinstr.d251_21, pinstr.b251_21, hc6, hc8]
  | prod142 h1 h2 h3 h4 h5 h6 h7 h8 h9  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    have hc8 := cons_Bheaptype h9
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc8
    simp (disch := first | rfl | omega) only [pinstr_251, pinstr.d251_22, pinstr.b251_22, hc6, hc8]
  | prod143 h1 h2 h3 h4 h5 h6 h7 h8 h9  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    have hc8 := cons_Bheaptype h9
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc8
    simp (disch := first | rfl | omega) only [pinstr_251, pinstr.d251_23, pinstr.b251_23, hc6, hc8]
  | prod144 h1 h2 h3 h4 h5 h6 h7 h8 h9  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    have hc8 := cons_Btypeidx h9
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc8
    simp (disch := first | rfl | omega) only [pinstr_251, pinstr.d251_0, pinstr.b251_0, hc6, hc8]
  | prod145 h1 h2 h3 h4 h5 h6 h7 h8 h9  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    have hc8 := cons_Btypeidx h9
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc8
    simp (disch := first | rfl | omega) only [pinstr_251, pinstr.d251_1, pinstr.b251_1, hc6, hc8]
  | prod146 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12  =>
    intro r f hf
    simp only [bind_some_eq] at h7
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc7 := cons_Bu32 h8
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc7
    have hc9 := cons_Btypeidx h10
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc9
    have hc11 := cons_Bfieldidx h12
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc11
    simp (disch := first | rfl | omega) only [pinstr_251, pinstr.d251_2, pinstr.b251_2, hc7, hc9, hc11]
  | prod147 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12  =>
    intro r f hf
    simp only [bind_some_eq] at h7
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc7 := cons_Bu32 h8
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc7
    have hc9 := cons_Btypeidx h10
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc9
    have hc11 := cons_Bfieldidx h12
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc11
    simp (disch := first | rfl | omega) only [pinstr_251, pinstr.d251_3, pinstr.b251_3, hc7, hc9, hc11]
  | prod148 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12  =>
    intro r f hf
    simp only [bind_some_eq] at h7
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc7 := cons_Bu32 h8
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc7
    have hc9 := cons_Btypeidx h10
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc9
    have hc11 := cons_Bfieldidx h12
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc11
    simp (disch := first | rfl | omega) only [pinstr_251, pinstr.d251_4, pinstr.b251_4, hc7, hc9, hc11]
  | prod149 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12  =>
    intro r f hf
    simp only [bind_some_eq] at h7
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc7 := cons_Bu32 h8
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc7
    have hc9 := cons_Btypeidx h10
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc9
    have hc11 := cons_Bfieldidx h12
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc11
    simp (disch := first | rfl | omega) only [pinstr_251, pinstr.d251_5, pinstr.b251_5, hc7, hc9, hc11]
  | prod150 h1 h2 h3 h4 h5 h6 h7 h8 h9  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    have hc8 := cons_Btypeidx h9
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc8
    simp (disch := first | rfl | omega) only [pinstr_251, pinstr.d251_6, pinstr.b251_6, hc6, hc8]
  | prod151 h1 h2 h3 h4 h5 h6 h7 h8 h9  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    have hc8 := cons_Btypeidx h9
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc8
    simp (disch := first | rfl | omega) only [pinstr_251, pinstr.d251_7, pinstr.b251_7, hc6, hc8]
  | prod152 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13  =>
    intro r f hf
    simp only [bind_some_eq] at h7 h12
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc7 := cons_Bu32 h8
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc7
    have hc9 := cons_Btypeidx h10
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc9
    have hc12 := cons_Bu32 h13
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc12
    try simp only [okc_uN___ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_251, pinstr.d251_8, pinstr.b251_8, hc7, hc9, hc12, h1, okc_uN___ok__eq]
  | prod153 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12  =>
    intro r f hf
    simp only [bind_some_eq] at h7
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc7 := cons_Bu32 h8
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc7
    have hc9 := cons_Btypeidx h10
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc9
    have hc11 := cons_Bdataidx h12
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc11
    simp (disch := first | rfl | omega) only [pinstr_251, pinstr.d251_9, pinstr.b251_9, hc7, hc9, hc11]
  | prod154 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12  =>
    intro r f hf
    simp only [bind_some_eq] at h7
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc7 := cons_Bu32 h8
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc7
    have hc9 := cons_Btypeidx h10
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc9
    have hc11 := cons_Belemidx h12
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc11
    simp (disch := first | rfl | omega) only [pinstr_251, pinstr.d251_10, pinstr.b251_10, hc7, hc9, hc11]
  | prod155 h1 h2 h3 h4 h5 h6 h7 h8 h9  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    have hc8 := cons_Btypeidx h9
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc8
    simp (disch := first | rfl | omega) only [pinstr_251, pinstr.d251_11, pinstr.b251_11, hc6, hc8]
  | prod156 h1 h2 h3 h4 h5 h6 h7 h8 h9  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    have hc8 := cons_Btypeidx h9
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc8
    simp (disch := first | rfl | omega) only [pinstr_251, pinstr.d251_12, pinstr.b251_12, hc6, hc8]
  | prod157 h1 h2 h3 h4 h5 h6 h7 h8 h9  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    have hc8 := cons_Btypeidx h9
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc8
    simp (disch := first | rfl | omega) only [pinstr_251, pinstr.d251_13, pinstr.b251_13, hc6, hc8]
  | prod158 h1 h2 h3 h4 h5 h6 h7 h8 h9  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    have hc8 := cons_Btypeidx h9
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc8
    simp (disch := first | rfl | omega) only [pinstr_251, pinstr.d251_14, pinstr.b251_14, hc6, hc8]
  | prod159 h1 h2 h3 h4 h5 h6  =>
    intro r f hf
    simp only [bind_some_eq] at h5
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc5 := cons_Bu32 h6
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc5
    simp (disch := first | rfl | omega) only [pinstr_251, pinstr.d251_15, pinstr.b251_15, hc5]
  | prod160 h1 h2 h3 h4 h5 h6 h7 h8 h9  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    have hc8 := cons_Btypeidx h9
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc8
    simp (disch := first | rfl | omega) only [pinstr_251, pinstr.d251_16, pinstr.b251_16, hc6, hc8]
  | prod161 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12  =>
    intro r f hf
    simp only [bind_some_eq] at h7
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc7 := cons_Bu32 h8
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc7
    have hc9 := cons_Btypeidx h10
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc9
    have hc11 := cons_Btypeidx h12
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc11
    simp (disch := first | rfl | omega) only [pinstr_251, pinstr.d251_17, pinstr.b251_17, hc7, hc9, hc11]
  | prod162 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12  =>
    intro r f hf
    simp only [bind_some_eq] at h7
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc7 := cons_Bu32 h8
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc7
    have hc9 := cons_Btypeidx h10
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc9
    have hc11 := cons_Bdataidx h12
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc11
    simp (disch := first | rfl | omega) only [pinstr_251, pinstr.d251_18, pinstr.b251_18, hc7, hc9, hc11]
  | prod163 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12  =>
    intro r f hf
    simp only [bind_some_eq] at h7
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc7 := cons_Bu32 h8
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc7
    have hc9 := cons_Btypeidx h10
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc9
    have hc11 := cons_Belemidx h12
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc11
    simp (disch := first | rfl | omega) only [pinstr_251, pinstr.d251_19, pinstr.b251_19, hc7, hc9, hc11]
  | prod164 h1 h2 h3 h4 h5 h6  =>
    intro r f hf
    simp only [bind_some_eq] at h5
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc5 := cons_Bu32 h6
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc5
    simp (disch := first | rfl | omega) only [pinstr_251, pinstr.d251_26, pinstr.b251_26, hc5]
  | prod165 h1 h2 h3 h4 h5 h6  =>
    intro r f hf
    simp only [bind_some_eq] at h5
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc5 := cons_Bu32 h6
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc5
    simp (disch := first | rfl | omega) only [pinstr_251, pinstr.d251_27, pinstr.b251_27, hc5]
  | prod166 h1 h2 h3 h4 h5 h6  =>
    intro r f hf
    simp only [bind_some_eq] at h5
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc5 := cons_Bu32 h6
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc5
    simp (disch := first | rfl | omega) only [pinstr_251, pinstr.d251_28, pinstr.b251_28, hc5]
  | prod167 h1 h2 h3 h4 h5 h6  =>
    intro r f hf
    simp only [bind_some_eq] at h5
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc5 := cons_Bu32 h6
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc5
    simp (disch := first | rfl | omega) only [pinstr_251, pinstr.d251_29, pinstr.b251_29, hc5]
  | prod168 h1 h2 h3 h4 h5 h6  =>
    intro r f hf
    simp only [bind_some_eq] at h5
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc5 := cons_Bu32 h6
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc5
    simp (disch := first | rfl | omega) only [pinstr_251, pinstr.d251_30, pinstr.b251_30, hc5]
  | prod169 h1 h2 h3 h4 h5 h6  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc5 := cons_Bi32 h6
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc5
    simp (disch := first | rfl | omega) only [pinstr_65, pinstr.b65, hc5]
  | prod170 h1 h2 h3 h4 h5 h6  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc5 := cons_Bi64 h6
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc5
    simp (disch := first | rfl | omega) only [pinstr_66, pinstr.b66, hc5]
  | prod171 h1 h2 h3 h4 h5 h6  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc5 := cons_Bf32 h6
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc5
    simp (disch := first | rfl | omega) only [pinstr_67, pinstr.b67, hc5]
  | prod172 h1 h2 h3 h4 h5 h6  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc5 := cons_Bf64 h6
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc5
    simp (disch := first | rfl | omega) only [pinstr_68, pinstr.b68, hc5]
  | prod173 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_69, pinstr.b69]
  | prod174 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_70, pinstr.b70]
  | prod175 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_71, pinstr.b71]
  | prod176 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_72, pinstr.b72]
  | prod177 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_73, pinstr.b73]
  | prod178 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_74, pinstr.b74]
  | prod179 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_75, pinstr.b75]
  | prod180 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_76, pinstr.b76]
  | prod181 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_77, pinstr.b77]
  | prod182 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_78, pinstr.b78]
  | prod183 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_79, pinstr.b79]
  | prod184 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_80, pinstr.b80]
  | prod185 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_81, pinstr.b81]
  | prod186 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_82, pinstr.b82]
  | prod187 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_83, pinstr.b83]
  | prod188 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_84, pinstr.b84]
  | prod189 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_85, pinstr.b85]
  | prod190 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_86, pinstr.b86]
  | prod191 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_87, pinstr.b87]
  | prod192 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_88, pinstr.b88]
  | prod193 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_89, pinstr.b89]
  | prod194 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_90, pinstr.b90]
  | prod195 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_91, pinstr.b91]
  | prod196 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_92, pinstr.b92]
  | prod197 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_93, pinstr.b93]
  | prod198 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_94, pinstr.b94]
  | prod199 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_95, pinstr.b95]
  | prod200 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_96, pinstr.b96]
  | prod201 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_97, pinstr.b97]
  | prod202 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_98, pinstr.b98]
  | prod203 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_99, pinstr.b99]
  | prod204 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_100, pinstr.b100]
  | prod205 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_101, pinstr.b101]
  | prod206 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_102, pinstr.b102]
  | prod207 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_103, pinstr.b103]
  | prod208 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_104, pinstr.b104]
  | prod209 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_105, pinstr.b105]
  | prod210 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_106, pinstr.b106]
  | prod211 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_107, pinstr.b107]
  | prod212 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_108, pinstr.b108]
  | prod213 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_109, pinstr.b109]
  | prod214 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_110, pinstr.b110]
  | prod215 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_111, pinstr.b111]
  | prod216 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_112, pinstr.b112]
  | prod217 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_113, pinstr.b113]
  | prod218 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_114, pinstr.b114]
  | prod219 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_115, pinstr.b115]
  | prod220 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_116, pinstr.b116]
  | prod221 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_117, pinstr.b117]
  | prod222 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_118, pinstr.b118]
  | prod223 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_119, pinstr.b119]
  | prod224 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_120, pinstr.b120]
  | prod225 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_121, pinstr.b121]
  | prod226 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_122, pinstr.b122]
  | prod227 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_123, pinstr.b123]
  | prod228 h1 h2  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    try simp only [okc_sz___ok__eq] at *
    try simp only [okc_unop__inst0_EXTEND_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_192, pinstr.b192, h1, okc_sz___ok__eq, okc_unop__inst0_EXTEND_ok__eq]
  | prod229 h1 h2  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    try simp only [okc_sz___ok__eq] at *
    try simp only [okc_unop__inst0_EXTEND_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_193, pinstr.b193, h1, okc_sz___ok__eq, okc_unop__inst0_EXTEND_ok__eq]
  | prod230 h1 h2  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    try simp only [okc_sz___ok__eq] at *
    try simp only [okc_unop__inst0_EXTEND_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_194, pinstr.b194, h1, okc_sz___ok__eq, okc_unop__inst0_EXTEND_ok__eq]
  | prod231 h1 h2  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    try simp only [okc_sz___ok__eq] at *
    try simp only [okc_unop__inst0_EXTEND_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_195, pinstr.b195, h1, okc_sz___ok__eq, okc_unop__inst0_EXTEND_ok__eq]
  | prod232 h1 h2  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    try simp only [okc_sz___ok__eq] at *
    try simp only [okc_unop__inst0_EXTEND_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_196, pinstr.b196, h1, okc_sz___ok__eq, okc_unop__inst0_EXTEND_ok__eq]
  | prod233 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_124, pinstr.b124]
  | prod234 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_125, pinstr.b125]
  | prod235 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_126, pinstr.b126]
  | prod236 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_127, pinstr.b127]
  | prod237 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_128, pinstr.b128]
  | prod238 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_129, pinstr.b129]
  | prod239 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_130, pinstr.b130]
  | prod240 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_131, pinstr.b131]
  | prod241 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_132, pinstr.b132]
  | prod242 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_133, pinstr.b133]
  | prod243 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_134, pinstr.b134]
  | prod244 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_135, pinstr.b135]
  | prod245 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_136, pinstr.b136]
  | prod246 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_137, pinstr.b137]
  | prod247 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_138, pinstr.b138]
  | prod248 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_139, pinstr.b139]
  | prod249 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_140, pinstr.b140]
  | prod250 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_141, pinstr.b141]
  | prod251 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_142, pinstr.b142]
  | prod252 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_143, pinstr.b143]
  | prod253 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_144, pinstr.b144]
  | prod254 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_145, pinstr.b145]
  | prod255 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_146, pinstr.b146]
  | prod256 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_147, pinstr.b147]
  | prod257 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_148, pinstr.b148]
  | prod258 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_149, pinstr.b149]
  | prod259 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_150, pinstr.b150]
  | prod260 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_151, pinstr.b151]
  | prod261 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_152, pinstr.b152]
  | prod262 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_153, pinstr.b153]
  | prod263 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_154, pinstr.b154]
  | prod264 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_155, pinstr.b155]
  | prod265 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_156, pinstr.b156]
  | prod266 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_157, pinstr.b157]
  | prod267 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_158, pinstr.b158]
  | prod268 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_159, pinstr.b159]
  | prod269 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_160, pinstr.b160]
  | prod270 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_161, pinstr.b161]
  | prod271 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_162, pinstr.b162]
  | prod272 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_163, pinstr.b163]
  | prod273 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_164, pinstr.b164]
  | prod274 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_165, pinstr.b165]
  | prod275 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_166, pinstr.b166]
  | prod276 h1 h2  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    try simp only [okc_cvtop___inst0_WRAP_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_167, pinstr.b167, h1, okc_cvtop___inst0_WRAP_ok__eq]
  | prod277 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_168, pinstr.b168]
  | prod278 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_169, pinstr.b169]
  | prod279 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_170, pinstr.b170]
  | prod280 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_171, pinstr.b171]
  | prod281 h1 h2  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    try simp only [okc_cvtop___inst0_EXTEND_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_172, pinstr.b172, h1, okc_cvtop___inst0_EXTEND_ok__eq]
  | prod282 h1 h2  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    try simp only [okc_cvtop___inst0_EXTEND_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_173, pinstr.b173, h1, okc_cvtop___inst0_EXTEND_ok__eq]
  | prod283 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_174, pinstr.b174]
  | prod284 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_175, pinstr.b175]
  | prod285 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_176, pinstr.b176]
  | prod286 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_177, pinstr.b177]
  | prod287 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_178, pinstr.b178]
  | prod288 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_179, pinstr.b179]
  | prod289 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_180, pinstr.b180]
  | prod290 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_181, pinstr.b181]
  | prod291 h1 h2  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    try simp only [okc_cvtop___inst3_DEMOTE_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_182, pinstr.b182, h1, okc_cvtop___inst3_DEMOTE_ok__eq]
  | prod292 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_183, pinstr.b183]
  | prod293 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_184, pinstr.b184]
  | prod294 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_185, pinstr.b185]
  | prod295 h1  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    simp (disch := first | rfl | omega) only [pinstr_186, pinstr.b186]
  | prod296 h1 h2  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    try simp only [okc_cvtop___inst3_PROMOTE_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_187, pinstr.b187, h1, okc_cvtop___inst3_PROMOTE_ok__eq]
  | prod297 h1 h2  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    try simp only [okc_cvtop___inst2_REINTERPRET_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_188, pinstr.b188, h1, okc_cvtop___inst2_REINTERPRET_ok__eq]
  | prod298 h1 h2  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    try simp only [okc_cvtop___inst2_REINTERPRET_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_189, pinstr.b189, h1, okc_cvtop___inst2_REINTERPRET_ok__eq]
  | prod299 h1 h2  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    try simp only [okc_cvtop___inst1_REINTERPRET_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_190, pinstr.b190, h1, okc_cvtop___inst1_REINTERPRET_ok__eq]
  | prod300 h1 h2  =>
    intro r f hf
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    try simp only [okc_cvtop___inst1_REINTERPRET_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_191, pinstr.b191, h1, okc_cvtop___inst1_REINTERPRET_ok__eq]
  | prod301 h1 h2 h3 h4 h5 h6  =>
    intro r f hf
    simp only [bind_some_eq] at h5
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc5 := cons_Bu32 h6
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc5
    simp (disch := first | rfl | omega) only [pinstr_252, pinstr.d252_0, pinstr.b252_0, hc5]
  | prod302 h1 h2 h3 h4 h5 h6  =>
    intro r f hf
    simp only [bind_some_eq] at h5
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc5 := cons_Bu32 h6
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc5
    simp (disch := first | rfl | omega) only [pinstr_252, pinstr.d252_1, pinstr.b252_1, hc5]
  | prod303 h1 h2 h3 h4 h5 h6  =>
    intro r f hf
    simp only [bind_some_eq] at h5
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc5 := cons_Bu32 h6
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc5
    simp (disch := first | rfl | omega) only [pinstr_252, pinstr.d252_2, pinstr.b252_2, hc5]
  | prod304 h1 h2 h3 h4 h5 h6  =>
    intro r f hf
    simp only [bind_some_eq] at h5
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc5 := cons_Bu32 h6
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc5
    simp (disch := first | rfl | omega) only [pinstr_252, pinstr.d252_3, pinstr.b252_3, hc5]
  | prod305 h1 h2 h3 h4 h5 h6  =>
    intro r f hf
    simp only [bind_some_eq] at h5
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc5 := cons_Bu32 h6
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc5
    simp (disch := first | rfl | omega) only [pinstr_252, pinstr.d252_4, pinstr.b252_4, hc5]
  | prod306 h1 h2 h3 h4 h5 h6  =>
    intro r f hf
    simp only [bind_some_eq] at h5
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc5 := cons_Bu32 h6
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc5
    simp (disch := first | rfl | omega) only [pinstr_252, pinstr.d252_5, pinstr.b252_5, hc5]
  | prod307 h1 h2 h3 h4 h5 h6  =>
    intro r f hf
    simp only [bind_some_eq] at h5
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc5 := cons_Bu32 h6
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc5
    simp (disch := first | rfl | omega) only [pinstr_252, pinstr.d252_6, pinstr.b252_6, hc5]
  | prod308 h1 h2 h3 h4 h5 h6  =>
    intro r f hf
    simp only [bind_some_eq] at h5
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc5 := cons_Bu32 h6
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc5
    simp (disch := first | rfl | omega) only [pinstr_252, pinstr.d252_7, pinstr.b252_7, hc5]
  | prod309 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10  =>
    intro r f hf
    simp only [bind_some_eq] at h7
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc7 := cons_Bu32 h8
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc7
    have hc9 := cons_Bmemarg h10
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc9
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_0, pinstr.b253_0, hc7, hc9]
  | prod310 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11  =>
    intro r f hf
    simp only [bind_some_eq] at h8
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc8 := cons_Bu32 h9
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc8
    have hc10 := cons_Bmemarg h11
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc10
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_sz___ok__eq] at *
    try simp only [okc_vloadop__SHAPE_X____ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_1, pinstr.b253_1, hc8, hc10, h1, okc_dim___ok__eq, okc_sz___ok__eq, okc_vloadop__SHAPE_X____ok__eq]
  | prod311 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11  =>
    intro r f hf
    simp only [bind_some_eq] at h8
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc8 := cons_Bu32 h9
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc8
    have hc10 := cons_Bmemarg h11
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc10
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_sz___ok__eq] at *
    try simp only [okc_vloadop__SHAPE_X____ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_2, pinstr.b253_2, hc8, hc10, h1, okc_dim___ok__eq, okc_sz___ok__eq, okc_vloadop__SHAPE_X____ok__eq]
  | prod312 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11  =>
    intro r f hf
    simp only [bind_some_eq] at h8
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc8 := cons_Bu32 h9
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc8
    have hc10 := cons_Bmemarg h11
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc10
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_sz___ok__eq] at *
    try simp only [okc_vloadop__SHAPE_X____ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_3, pinstr.b253_3, hc8, hc10, h1, okc_dim___ok__eq, okc_sz___ok__eq, okc_vloadop__SHAPE_X____ok__eq]
  | prod313 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11  =>
    intro r f hf
    simp only [bind_some_eq] at h8
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc8 := cons_Bu32 h9
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc8
    have hc10 := cons_Bmemarg h11
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc10
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_sz___ok__eq] at *
    try simp only [okc_vloadop__SHAPE_X____ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_4, pinstr.b253_4, hc8, hc10, h1, okc_dim___ok__eq, okc_sz___ok__eq, okc_vloadop__SHAPE_X____ok__eq]
  | prod314 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11  =>
    intro r f hf
    simp only [bind_some_eq] at h8
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc8 := cons_Bu32 h9
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc8
    have hc10 := cons_Bmemarg h11
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc10
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_sz___ok__eq] at *
    try simp only [okc_vloadop__SHAPE_X____ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_5, pinstr.b253_5, hc8, hc10, h1, okc_dim___ok__eq, okc_sz___ok__eq, okc_vloadop__SHAPE_X____ok__eq]
  | prod315 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11  =>
    intro r f hf
    simp only [bind_some_eq] at h8
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc8 := cons_Bu32 h9
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc8
    have hc10 := cons_Bmemarg h11
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc10
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_sz___ok__eq] at *
    try simp only [okc_vloadop__SHAPE_X____ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_6, pinstr.b253_6, hc8, hc10, h1, okc_dim___ok__eq, okc_sz___ok__eq, okc_vloadop__SHAPE_X____ok__eq]
  | prod316 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11  =>
    intro r f hf
    simp only [bind_some_eq] at h8
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc8 := cons_Bu32 h9
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc8
    have hc10 := cons_Bmemarg h11
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc10
    try simp only [okc_sz___ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_7, pinstr.b253_7, hc8, hc10, h1, okc_sz___ok__eq]
  | prod317 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11  =>
    intro r f hf
    simp only [bind_some_eq] at h8
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc8 := cons_Bu32 h9
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc8
    have hc10 := cons_Bmemarg h11
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc10
    try simp only [okc_sz___ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_8, pinstr.b253_8, hc8, hc10, h1, okc_sz___ok__eq]
  | prod318 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11  =>
    intro r f hf
    simp only [bind_some_eq] at h8
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc8 := cons_Bu32 h9
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc8
    have hc10 := cons_Bmemarg h11
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc10
    try simp only [okc_sz___ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_9, pinstr.b253_9, hc8, hc10, h1, okc_sz___ok__eq]
  | prod319 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11  =>
    intro r f hf
    simp only [bind_some_eq] at h8
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc8 := cons_Bu32 h9
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc8
    have hc10 := cons_Bmemarg h11
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc10
    try simp only [okc_sz___ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_10, pinstr.b253_10, hc8, hc10, h1, okc_sz___ok__eq]
  | prod320 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10  =>
    intro r f hf
    simp only [bind_some_eq] at h7
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc7 := cons_Bu32 h8
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc7
    have hc9 := cons_Bmemarg h10
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc9
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_11, pinstr.b253_11, hc7, hc9]
  | prod321 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14  =>
    intro r f hf
    simp only [bind_some_eq] at h9
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc9 := cons_Bu32 h10
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc9
    have hc11 := cons_Bmemarg h12
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc11
    have hc13 := cons_Blaneidx h14
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc13
    try simp only [okc_sz___ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_84, pinstr.b253_84, hc9, hc11, hc13, h1, okc_sz___ok__eq]
  | prod322 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14  =>
    intro r f hf
    simp only [bind_some_eq] at h9
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc9 := cons_Bu32 h10
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc9
    have hc11 := cons_Bmemarg h12
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc11
    have hc13 := cons_Blaneidx h14
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc13
    try simp only [okc_sz___ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_85, pinstr.b253_85, hc9, hc11, hc13, h1, okc_sz___ok__eq]
  | prod323 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14  =>
    intro r f hf
    simp only [bind_some_eq] at h9
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc9 := cons_Bu32 h10
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc9
    have hc11 := cons_Bmemarg h12
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc11
    have hc13 := cons_Blaneidx h14
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc13
    try simp only [okc_sz___ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_86, pinstr.b253_86, hc9, hc11, hc13, h1, okc_sz___ok__eq]
  | prod324 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14  =>
    intro r f hf
    simp only [bind_some_eq] at h9
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc9 := cons_Bu32 h10
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc9
    have hc11 := cons_Bmemarg h12
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc11
    have hc13 := cons_Blaneidx h14
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc13
    try simp only [okc_sz___ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_87, pinstr.b253_87, hc9, hc11, hc13, h1, okc_sz___ok__eq]
  | prod325 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14  =>
    intro r f hf
    simp only [bind_some_eq] at h9
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc9 := cons_Bu32 h10
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc9
    have hc11 := cons_Bmemarg h12
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc11
    have hc13 := cons_Blaneidx h14
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc13
    try simp only [okc_sz___ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_88, pinstr.b253_88, hc9, hc11, hc13, h1, okc_sz___ok__eq]
  | prod326 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14  =>
    intro r f hf
    simp only [bind_some_eq] at h9
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc9 := cons_Bu32 h10
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc9
    have hc11 := cons_Bmemarg h12
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc11
    have hc13 := cons_Blaneidx h14
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc13
    try simp only [okc_sz___ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_89, pinstr.b253_89, hc9, hc11, hc13, h1, okc_sz___ok__eq]
  | prod327 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14  =>
    intro r f hf
    simp only [bind_some_eq] at h9
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc9 := cons_Bu32 h10
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc9
    have hc11 := cons_Bmemarg h12
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc11
    have hc13 := cons_Blaneidx h14
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc13
    try simp only [okc_sz___ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_90, pinstr.b253_90, hc9, hc11, hc13, h1, okc_sz___ok__eq]
  | prod328 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14  =>
    intro r f hf
    simp only [bind_some_eq] at h9
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc9 := cons_Bu32 h10
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc9
    have hc11 := cons_Bmemarg h12
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc11
    have hc13 := cons_Blaneidx h14
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc13
    try simp only [okc_sz___ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_91, pinstr.b253_91, hc9, hc11, hc13, h1, okc_sz___ok__eq]
  | prod329 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11  =>
    intro r f hf
    simp only [bind_some_eq] at h8
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc8 := cons_Bu32 h9
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc8
    have hc10 := cons_Bmemarg h11
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc10
    try simp only [okc_sz___ok__eq] at *
    try simp only [okc_vloadop__ZERO_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_92, pinstr.b253_92, hc8, hc10, h1, okc_sz___ok__eq, okc_vloadop__ZERO_ok__eq]
  | prod330 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11  =>
    intro r f hf
    simp only [bind_some_eq] at h8
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc8 := cons_Bu32 h9
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc8
    have hc10 := cons_Bmemarg h11
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc10
    try simp only [okc_sz___ok__eq] at *
    try simp only [okc_vloadop__ZERO_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_93, pinstr.b253_93, hc8, hc10, h1, okc_sz___ok__eq, okc_vloadop__ZERO_ok__eq]
  | prod331 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13  =>
    intro r f hf
    simp only [bind_some_eq] at h7
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc7 := cons_Bu32 h8
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc7
    have hS2 := cons_rep (fun h => cons_BbyteF h) h11 h13
    rw [h12] at hS2
    try simp (disch := first | rfl | omega) only [inv_ibytes_eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_12, pinstr.b253_12, hc7, hS2, h1, inv_ibytes_eq]
  | prod332 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15  =>
    intro r f hf
    simp only [bind_some_eq] at h7
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    rename_i ls _ v10 v12 _ _ _
    have hB : ∀ i, i < v10.length → ∀ w v, v10[i]? = some w → v12[i]? = some v → Blaneidx w v := by
      intro i hi w v hw hv
      obtain ⟨l, hl⟩ : ∃ l, ls[i]? = some l := ⟨ls[i], List.getElem?_eq_getElem (by omega)⟩
      exact h15 i hi w l v hw hl hv
    have hS0 := cons_rep (fun h => cons_Blaneidx h) h12 hB
    rw [h13] at hS0
    have hL : ls = v12.map (fun y => match y with | uN.«%» t => uN.«%» t) := by
      apply List.ext_getElem?
      intro i
      by_cases hi : i < v10.length
      · obtain ⟨l, hl⟩ : ∃ l, ls[i]? = some l := ⟨ls[i], List.getElem?_eq_getElem (by omega)⟩
        obtain ⟨y, hy⟩ : ∃ y, v12[i]? = some y := ⟨v12[i], List.getElem?_eq_getElem (by omega)⟩
        obtain ⟨w, hw⟩ : ∃ w, v10[i]? = some w := ⟨v10[i], List.getElem?_eq_getElem hi⟩
        have hc := h14 i hi w l y hw hl hy
        simp only [bind_some_eq] at hc
        obtain ⟨_, _, hc⟩ := hc
        cases l
        simp only [Option.some.injEq] at hc
        subst hc
        simp [hl, hy]
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
    subst hL
    try simp only [okc_dim___ok__eq, okc_shape__X__ok__eq, okc_uN___ok__eq, bshape_ok_eq, vshuffle_ok_eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_13, pinstr.b253_13, cons_Bu32 h8, hS0, h1,
      okc_dim___ok__eq, okc_shape__X__ok__eq, okc_uN___ok__eq, bshape_ok_eq, vshuffle_ok_eq]
  | prod333 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [bshape_ok_eq] at *
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_14, pinstr.b253_14, hc6, h1, bshape_ok_eq, okc_dim___ok__eq, okc_shape__X__ok__eq]
  | prod334 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [bshape_ok_eq] at *
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_256, pinstr.b253_256, hc6, h1, bshape_ok_eq, okc_dim___ok__eq, okc_shape__X__ok__eq]
  | prod335 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_15, pinstr.b253_15, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq]
  | prod336 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_16, pinstr.b253_16, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq]
  | prod337 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_17, pinstr.b253_17, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq]
  | prod338 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_18, pinstr.b253_18, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq]
  | prod339 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_19, pinstr.b253_19, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq]
  | prod340 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_20, pinstr.b253_20, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq]
  | prod341 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11  =>
    intro r f hf
    simp only [bind_some_eq] at h7 h10
    destr
    cases_uN
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc7 := cons_Bu32 h8
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc7
    have hc10 := cons_Blaneidx h11
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc10
    try simp only [vextract_ok_eq] at *
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_uN___ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_21, pinstr.b253_21, hc7, hc10, h1, vextract_ok_eq, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_uN___ok__eq]
  | prod342 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11  =>
    intro r f hf
    simp only [bind_some_eq] at h7 h10
    destr
    cases_uN
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc7 := cons_Bu32 h8
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc7
    have hc10 := cons_Blaneidx h11
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc10
    try simp only [vextract_ok_eq] at *
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_uN___ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_22, pinstr.b253_22, hc7, hc10, h1, vextract_ok_eq, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_uN___ok__eq]
  | prod343 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11  =>
    intro r f hf
    simp only [bind_some_eq] at h7 h10
    destr
    cases_uN
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc7 := cons_Bu32 h8
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc7
    have hc10 := cons_Blaneidx h11
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc10
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_uN___ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_23, pinstr.b253_23, hc7, hc10, h1, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_uN___ok__eq]
  | prod344 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11  =>
    intro r f hf
    simp only [bind_some_eq] at h7 h10
    destr
    cases_uN
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc7 := cons_Bu32 h8
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc7
    have hc10 := cons_Blaneidx h11
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc10
    try simp only [vextract_ok_eq] at *
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_uN___ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_24, pinstr.b253_24, hc7, hc10, h1, vextract_ok_eq, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_uN___ok__eq]
  | prod345 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11  =>
    intro r f hf
    simp only [bind_some_eq] at h7 h10
    destr
    cases_uN
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc7 := cons_Bu32 h8
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc7
    have hc10 := cons_Blaneidx h11
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc10
    try simp only [vextract_ok_eq] at *
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_uN___ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_25, pinstr.b253_25, hc7, hc10, h1, vextract_ok_eq, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_uN___ok__eq]
  | prod346 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11  =>
    intro r f hf
    simp only [bind_some_eq] at h7 h10
    destr
    cases_uN
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc7 := cons_Bu32 h8
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc7
    have hc10 := cons_Blaneidx h11
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc10
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_uN___ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_26, pinstr.b253_26, hc7, hc10, h1, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_uN___ok__eq]
  | prod347 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11  =>
    intro r f hf
    simp only [bind_some_eq] at h7 h10
    destr
    cases_uN
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc7 := cons_Bu32 h8
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc7
    have hc10 := cons_Blaneidx h11
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc10
    try simp only [vextract_ok_eq] at *
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_uN___ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_27, pinstr.b253_27, hc7, hc10, h1, vextract_ok_eq, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_uN___ok__eq]
  | prod348 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11  =>
    intro r f hf
    simp only [bind_some_eq] at h7 h10
    destr
    cases_uN
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc7 := cons_Bu32 h8
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc7
    have hc10 := cons_Blaneidx h11
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc10
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_uN___ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_28, pinstr.b253_28, hc7, hc10, h1, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_uN___ok__eq]
  | prod349 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11  =>
    intro r f hf
    simp only [bind_some_eq] at h7 h10
    destr
    cases_uN
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc7 := cons_Bu32 h8
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc7
    have hc10 := cons_Blaneidx h11
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc10
    try simp only [vextract_ok_eq] at *
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_uN___ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_29, pinstr.b253_29, hc7, hc10, h1, vextract_ok_eq, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_uN___ok__eq]
  | prod350 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11  =>
    intro r f hf
    simp only [bind_some_eq] at h7 h10
    destr
    cases_uN
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc7 := cons_Bu32 h8
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc7
    have hc10 := cons_Blaneidx h11
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc10
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_uN___ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_30, pinstr.b253_30, hc7, hc10, h1, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_uN___ok__eq]
  | prod351 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11  =>
    intro r f hf
    simp only [bind_some_eq] at h7 h10
    destr
    cases_uN
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc7 := cons_Bu32 h8
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc7
    have hc10 := cons_Blaneidx h11
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc10
    try simp only [vextract_ok_eq] at *
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_uN___ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_31, pinstr.b253_31, hc7, hc10, h1, vextract_ok_eq, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_uN___ok__eq]
  | prod352 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11  =>
    intro r f hf
    simp only [bind_some_eq] at h7 h10
    destr
    cases_uN
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc7 := cons_Bu32 h8
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc7
    have hc10 := cons_Blaneidx h11
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc10
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_uN___ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_32, pinstr.b253_32, hc7, hc10, h1, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_uN___ok__eq]
  | prod353 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11  =>
    intro r f hf
    simp only [bind_some_eq] at h7 h10
    destr
    cases_uN
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc7 := cons_Bu32 h8
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc7
    have hc10 := cons_Blaneidx h11
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc10
    try simp only [vextract_ok_eq] at *
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_uN___ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_33, pinstr.b253_33, hc7, hc10, h1, vextract_ok_eq, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_uN___ok__eq]
  | prod354 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11  =>
    intro r f hf
    simp only [bind_some_eq] at h7 h10
    destr
    cases_uN
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc7 := cons_Bu32 h8
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc7
    have hc10 := cons_Blaneidx h11
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc10
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_uN___ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_34, pinstr.b253_34, hc7, hc10, h1, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_uN___ok__eq]
  | prod355 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_35, pinstr.b253_35, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq]
  | prod356 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_36, pinstr.b253_36, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq]
  | prod357 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_vrelop__inst0_LT_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_37, pinstr.b253_37, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_vrelop__inst0_LT_ok__eq]
  | prod358 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_vrelop__inst0_LT_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_38, pinstr.b253_38, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_vrelop__inst0_LT_ok__eq]
  | prod359 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_vrelop__inst0_GT_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_39, pinstr.b253_39, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_vrelop__inst0_GT_ok__eq]
  | prod360 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_vrelop__inst0_GT_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_40, pinstr.b253_40, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_vrelop__inst0_GT_ok__eq]
  | prod361 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_vrelop__inst0_LE_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_41, pinstr.b253_41, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_vrelop__inst0_LE_ok__eq]
  | prod362 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_vrelop__inst0_LE_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_42, pinstr.b253_42, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_vrelop__inst0_LE_ok__eq]
  | prod363 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_vrelop__inst0_GE_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_43, pinstr.b253_43, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_vrelop__inst0_GE_ok__eq]
  | prod364 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_vrelop__inst0_GE_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_44, pinstr.b253_44, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_vrelop__inst0_GE_ok__eq]
  | prod365 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_45, pinstr.b253_45, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq]
  | prod366 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_46, pinstr.b253_46, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq]
  | prod367 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_vrelop__inst0_LT_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_47, pinstr.b253_47, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_vrelop__inst0_LT_ok__eq]
  | prod368 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_vrelop__inst0_LT_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_48, pinstr.b253_48, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_vrelop__inst0_LT_ok__eq]
  | prod369 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_vrelop__inst0_GT_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_49, pinstr.b253_49, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_vrelop__inst0_GT_ok__eq]
  | prod370 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_vrelop__inst0_GT_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_50, pinstr.b253_50, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_vrelop__inst0_GT_ok__eq]
  | prod371 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_vrelop__inst0_LE_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_51, pinstr.b253_51, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_vrelop__inst0_LE_ok__eq]
  | prod372 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_vrelop__inst0_LE_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_52, pinstr.b253_52, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_vrelop__inst0_LE_ok__eq]
  | prod373 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_vrelop__inst0_GE_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_53, pinstr.b253_53, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_vrelop__inst0_GE_ok__eq]
  | prod374 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_vrelop__inst0_GE_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_54, pinstr.b253_54, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_vrelop__inst0_GE_ok__eq]
  | prod375 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_55, pinstr.b253_55, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq]
  | prod376 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_56, pinstr.b253_56, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq]
  | prod377 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_vrelop__inst0_LT_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_57, pinstr.b253_57, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_vrelop__inst0_LT_ok__eq]
  | prod378 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_vrelop__inst0_LT_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_58, pinstr.b253_58, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_vrelop__inst0_LT_ok__eq]
  | prod379 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_vrelop__inst0_GT_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_59, pinstr.b253_59, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_vrelop__inst0_GT_ok__eq]
  | prod380 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_vrelop__inst0_GT_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_60, pinstr.b253_60, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_vrelop__inst0_GT_ok__eq]
  | prod381 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_vrelop__inst0_LE_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_61, pinstr.b253_61, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_vrelop__inst0_LE_ok__eq]
  | prod382 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_vrelop__inst0_LE_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_62, pinstr.b253_62, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_vrelop__inst0_LE_ok__eq]
  | prod383 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_vrelop__inst0_GE_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_63, pinstr.b253_63, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_vrelop__inst0_GE_ok__eq]
  | prod384 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_vrelop__inst0_GE_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_64, pinstr.b253_64, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_vrelop__inst0_GE_ok__eq]
  | prod385 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_65, pinstr.b253_65, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq]
  | prod386 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_66, pinstr.b253_66, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq]
  | prod387 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_67, pinstr.b253_67, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq]
  | prod388 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_68, pinstr.b253_68, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq]
  | prod389 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_69, pinstr.b253_69, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq]
  | prod390 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_70, pinstr.b253_70, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq]
  | prod391 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_71, pinstr.b253_71, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq]
  | prod392 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_72, pinstr.b253_72, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq]
  | prod393 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_73, pinstr.b253_73, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq]
  | prod394 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_74, pinstr.b253_74, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq]
  | prod395 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_75, pinstr.b253_75, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq]
  | prod396 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_76, pinstr.b253_76, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq]
  | prod397 h1 h2 h3 h4 h5 h6  =>
    intro r f hf
    simp only [bind_some_eq] at h5
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc5 := cons_Bu32 h6
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc5
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_77, pinstr.b253_77, hc5]
  | prod398 h1 h2 h3 h4 h5 h6  =>
    intro r f hf
    simp only [bind_some_eq] at h5
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc5 := cons_Bu32 h6
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc5
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_78, pinstr.b253_78, hc5]
  | prod399 h1 h2 h3 h4 h5 h6  =>
    intro r f hf
    simp only [bind_some_eq] at h5
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc5 := cons_Bu32 h6
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc5
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_79, pinstr.b253_79, hc5]
  | prod400 h1 h2 h3 h4 h5 h6  =>
    intro r f hf
    simp only [bind_some_eq] at h5
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc5 := cons_Bu32 h6
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc5
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_80, pinstr.b253_80, hc5]
  | prod401 h1 h2 h3 h4 h5 h6  =>
    intro r f hf
    simp only [bind_some_eq] at h5
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc5 := cons_Bu32 h6
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc5
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_81, pinstr.b253_81, hc5]
  | prod402 h1 h2 h3 h4 h5 h6  =>
    intro r f hf
    simp only [bind_some_eq] at h5
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc5 := cons_Bu32 h6
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc5
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_82, pinstr.b253_82, hc5]
  | prod403 h1 h2 h3 h4 h5 h6  =>
    intro r f hf
    simp only [bind_some_eq] at h5
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc5 := cons_Bu32 h6
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc5
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_83, pinstr.b253_83, hc5]
  | prod404 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_96, pinstr.b253_96, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq]
  | prod405 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_97, pinstr.b253_97, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq]
  | prod406 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_vunop__inst0_POPCNT_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_98, pinstr.b253_98, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_vunop__inst0_POPCNT_ok__eq]
  | prod407 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_99, pinstr.b253_99, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq]
  | prod408 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [ishape_ok_eq] at *
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_100, pinstr.b253_100, hc6, h1, ishape_ok_eq, okc_dim___ok__eq, okc_shape__X__ok__eq]
  | prod409 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [ishape_ok_eq] at *
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_instr_VNARROW_ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_101, pinstr.b253_101, hc6, h1, ishape_ok_eq, okc_dim___ok__eq, okc_instr_VNARROW_ok__eq, okc_shape__X__ok__eq]
  | prod410 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [ishape_ok_eq] at *
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_instr_VNARROW_ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_102, pinstr.b253_102, hc6, h1, ishape_ok_eq, okc_dim___ok__eq, okc_instr_VNARROW_ok__eq, okc_shape__X__ok__eq]
  | prod411 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [ishape_ok_eq] at *
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_107, pinstr.b253_107, hc6, h1, ishape_ok_eq, okc_dim___ok__eq, okc_shape__X__ok__eq]
  | prod412 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [ishape_ok_eq] at *
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_108, pinstr.b253_108, hc6, h1, ishape_ok_eq, okc_dim___ok__eq, okc_shape__X__ok__eq]
  | prod413 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [ishape_ok_eq] at *
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_109, pinstr.b253_109, hc6, h1, ishape_ok_eq, okc_dim___ok__eq, okc_shape__X__ok__eq]
  | prod414 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_110, pinstr.b253_110, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq]
  | prod415 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_vbinop__inst0_ADD_SAT_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_111, pinstr.b253_111, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_vbinop__inst0_ADD_SAT_ok__eq]
  | prod416 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_vbinop__inst0_ADD_SAT_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_112, pinstr.b253_112, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_vbinop__inst0_ADD_SAT_ok__eq]
  | prod417 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_113, pinstr.b253_113, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq]
  | prod418 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_vbinop__inst0_SUB_SAT_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_114, pinstr.b253_114, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_vbinop__inst0_SUB_SAT_ok__eq]
  | prod419 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_vbinop__inst0_SUB_SAT_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_115, pinstr.b253_115, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_vbinop__inst0_SUB_SAT_ok__eq]
  | prod420 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_vbinop__inst0_MIN_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_118, pinstr.b253_118, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_vbinop__inst0_MIN_ok__eq]
  | prod421 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_vbinop__inst0_MIN_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_119, pinstr.b253_119, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_vbinop__inst0_MIN_ok__eq]
  | prod422 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_vbinop__inst0_MAX_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_120, pinstr.b253_120, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_vbinop__inst0_MAX_ok__eq]
  | prod423 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_vbinop__inst0_MAX_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_121, pinstr.b253_121, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_vbinop__inst0_MAX_ok__eq]
  | prod424 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_vbinop__inst0_AVGRU_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_123, pinstr.b253_123, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_vbinop__inst0_AVGRU_ok__eq]
  | prod425 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [ishape_ok_eq] at *
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_vextunop___inst0_EXTADD_PAIRWISE_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_124, pinstr.b253_124, hc6, h1, ishape_ok_eq, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_vextunop___inst0_EXTADD_PAIRWISE_ok__eq]
  | prod426 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [ishape_ok_eq] at *
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_vextunop___inst0_EXTADD_PAIRWISE_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_125, pinstr.b253_125, hc6, h1, ishape_ok_eq, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_vextunop___inst0_EXTADD_PAIRWISE_ok__eq]
  | prod427 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_128, pinstr.b253_128, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq]
  | prod428 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_129, pinstr.b253_129, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq]
  | prod429 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_vbinop__inst0_Q15MULR_SATS_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_130, pinstr.b253_130, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_vbinop__inst0_Q15MULR_SATS_ok__eq]
  | prod430 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_142, pinstr.b253_142, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq]
  | prod431 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_vbinop__inst0_ADD_SAT_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_143, pinstr.b253_143, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_vbinop__inst0_ADD_SAT_ok__eq]
  | prod432 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_vbinop__inst0_ADD_SAT_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_144, pinstr.b253_144, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_vbinop__inst0_ADD_SAT_ok__eq]
  | prod433 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_145, pinstr.b253_145, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq]
  | prod434 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_vbinop__inst0_SUB_SAT_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_146, pinstr.b253_146, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_vbinop__inst0_SUB_SAT_ok__eq]
  | prod435 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_vbinop__inst0_SUB_SAT_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_147, pinstr.b253_147, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_vbinop__inst0_SUB_SAT_ok__eq]
  | prod436 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_vbinop__inst0_MUL_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_149, pinstr.b253_149, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_vbinop__inst0_MUL_ok__eq]
  | prod437 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_vbinop__inst0_MIN_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_150, pinstr.b253_150, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_vbinop__inst0_MIN_ok__eq]
  | prod438 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_vbinop__inst0_MIN_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_151, pinstr.b253_151, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_vbinop__inst0_MIN_ok__eq]
  | prod439 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_vbinop__inst0_MAX_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_152, pinstr.b253_152, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_vbinop__inst0_MAX_ok__eq]
  | prod440 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_vbinop__inst0_MAX_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_153, pinstr.b253_153, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_vbinop__inst0_MAX_ok__eq]
  | prod441 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_vbinop__inst0_AVGRU_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_155, pinstr.b253_155, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_vbinop__inst0_AVGRU_ok__eq]
  | prod442 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_vbinop__inst0_RELAXED_Q15MULRS_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_273, pinstr.b253_273, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_vbinop__inst0_RELAXED_Q15MULRS_ok__eq]
  | prod443 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_131, pinstr.b253_131, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq]
  | prod444 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [ishape_ok_eq] at *
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_132, pinstr.b253_132, hc6, h1, ishape_ok_eq, okc_dim___ok__eq, okc_shape__X__ok__eq]
  | prod445 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [ishape_ok_eq] at *
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_instr_VNARROW_ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_133, pinstr.b253_133, hc6, h1, ishape_ok_eq, okc_dim___ok__eq, okc_instr_VNARROW_ok__eq, okc_shape__X__ok__eq]
  | prod446 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [ishape_ok_eq] at *
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_instr_VNARROW_ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_134, pinstr.b253_134, hc6, h1, ishape_ok_eq, okc_dim___ok__eq, okc_instr_VNARROW_ok__eq, okc_shape__X__ok__eq]
  | prod447 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_vcvtop___inst0_EXTEND_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_135, pinstr.b253_135, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_vcvtop___inst0_EXTEND_ok__eq]
  | prod448 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_vcvtop___inst0_EXTEND_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_136, pinstr.b253_136, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_vcvtop___inst0_EXTEND_ok__eq]
  | prod449 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_vcvtop___inst0_EXTEND_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_137, pinstr.b253_137, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_vcvtop___inst0_EXTEND_ok__eq]
  | prod450 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_vcvtop___inst0_EXTEND_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_138, pinstr.b253_138, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_vcvtop___inst0_EXTEND_ok__eq]
  | prod451 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [ishape_ok_eq] at *
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_139, pinstr.b253_139, hc6, h1, ishape_ok_eq, okc_dim___ok__eq, okc_shape__X__ok__eq]
  | prod452 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [ishape_ok_eq] at *
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_140, pinstr.b253_140, hc6, h1, ishape_ok_eq, okc_dim___ok__eq, okc_shape__X__ok__eq]
  | prod453 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [ishape_ok_eq] at *
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_141, pinstr.b253_141, hc6, h1, ishape_ok_eq, okc_dim___ok__eq, okc_shape__X__ok__eq]
  | prod454 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [ishape_ok_eq] at *
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_vextbinop___inst0_EXTMUL_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_156, pinstr.b253_156, hc6, h1, ishape_ok_eq, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_vextbinop___inst0_EXTMUL_ok__eq]
  | prod455 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [ishape_ok_eq] at *
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_vextbinop___inst0_EXTMUL_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_157, pinstr.b253_157, hc6, h1, ishape_ok_eq, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_vextbinop___inst0_EXTMUL_ok__eq]
  | prod456 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [ishape_ok_eq] at *
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_vextbinop___inst0_EXTMUL_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_158, pinstr.b253_158, hc6, h1, ishape_ok_eq, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_vextbinop___inst0_EXTMUL_ok__eq]
  | prod457 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [ishape_ok_eq] at *
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_vextbinop___inst0_EXTMUL_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_159, pinstr.b253_159, hc6, h1, ishape_ok_eq, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_vextbinop___inst0_EXTMUL_ok__eq]
  | prod458 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [ishape_ok_eq] at *
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_vextbinop___inst0_RELAXED_DOTS_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_274, pinstr.b253_274, hc6, h1, ishape_ok_eq, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_vextbinop___inst0_RELAXED_DOTS_ok__eq]
  | prod459 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [ishape_ok_eq] at *
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_vextunop___inst0_EXTADD_PAIRWISE_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_126, pinstr.b253_126, hc6, h1, ishape_ok_eq, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_vextunop___inst0_EXTADD_PAIRWISE_ok__eq]
  | prod460 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [ishape_ok_eq] at *
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_vextunop___inst0_EXTADD_PAIRWISE_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_127, pinstr.b253_127, hc6, h1, ishape_ok_eq, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_vextunop___inst0_EXTADD_PAIRWISE_ok__eq]
  | prod461 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_160, pinstr.b253_160, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq]
  | prod462 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_161, pinstr.b253_161, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq]
  | prod463 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_163, pinstr.b253_163, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq]
  | prod464 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [ishape_ok_eq] at *
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_164, pinstr.b253_164, hc6, h1, ishape_ok_eq, okc_dim___ok__eq, okc_shape__X__ok__eq]
  | prod465 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_vcvtop___inst0_EXTEND_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_167, pinstr.b253_167, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_vcvtop___inst0_EXTEND_ok__eq]
  | prod466 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_vcvtop___inst0_EXTEND_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_168, pinstr.b253_168, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_vcvtop___inst0_EXTEND_ok__eq]
  | prod467 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_vcvtop___inst0_EXTEND_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_169, pinstr.b253_169, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_vcvtop___inst0_EXTEND_ok__eq]
  | prod468 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_vcvtop___inst0_EXTEND_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_170, pinstr.b253_170, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_vcvtop___inst0_EXTEND_ok__eq]
  | prod469 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [ishape_ok_eq] at *
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_171, pinstr.b253_171, hc6, h1, ishape_ok_eq, okc_dim___ok__eq, okc_shape__X__ok__eq]
  | prod470 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [ishape_ok_eq] at *
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_172, pinstr.b253_172, hc6, h1, ishape_ok_eq, okc_dim___ok__eq, okc_shape__X__ok__eq]
  | prod471 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [ishape_ok_eq] at *
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_173, pinstr.b253_173, hc6, h1, ishape_ok_eq, okc_dim___ok__eq, okc_shape__X__ok__eq]
  | prod472 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_174, pinstr.b253_174, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq]
  | prod473 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_177, pinstr.b253_177, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq]
  | prod474 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_vbinop__inst0_MUL_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_181, pinstr.b253_181, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_vbinop__inst0_MUL_ok__eq]
  | prod475 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_vbinop__inst0_MIN_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_182, pinstr.b253_182, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_vbinop__inst0_MIN_ok__eq]
  | prod476 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_vbinop__inst0_MIN_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_183, pinstr.b253_183, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_vbinop__inst0_MIN_ok__eq]
  | prod477 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_vbinop__inst0_MAX_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_184, pinstr.b253_184, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_vbinop__inst0_MAX_ok__eq]
  | prod478 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_vbinop__inst0_MAX_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_185, pinstr.b253_185, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_vbinop__inst0_MAX_ok__eq]
  | prod479 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [ishape_ok_eq] at *
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_vextbinop___inst0_DOTS_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_186, pinstr.b253_186, hc6, h1, ishape_ok_eq, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_vextbinop___inst0_DOTS_ok__eq]
  | prod480 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [ishape_ok_eq] at *
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_vextbinop___inst0_EXTMUL_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_188, pinstr.b253_188, hc6, h1, ishape_ok_eq, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_vextbinop___inst0_EXTMUL_ok__eq]
  | prod481 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [ishape_ok_eq] at *
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_vextbinop___inst0_EXTMUL_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_189, pinstr.b253_189, hc6, h1, ishape_ok_eq, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_vextbinop___inst0_EXTMUL_ok__eq]
  | prod482 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [ishape_ok_eq] at *
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_vextbinop___inst0_EXTMUL_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_190, pinstr.b253_190, hc6, h1, ishape_ok_eq, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_vextbinop___inst0_EXTMUL_ok__eq]
  | prod483 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [ishape_ok_eq] at *
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_vextbinop___inst0_EXTMUL_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_191, pinstr.b253_191, hc6, h1, ishape_ok_eq, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_vextbinop___inst0_EXTMUL_ok__eq]
  | prod484 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [ishape_ok_eq] at *
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_vextternop___inst0_RELAXED_DOT_ADDS_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_275, pinstr.b253_275, hc6, h1, ishape_ok_eq, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_vextternop___inst0_RELAXED_DOT_ADDS_ok__eq]
  | prod485 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_192, pinstr.b253_192, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq]
  | prod486 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_193, pinstr.b253_193, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq]
  | prod487 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_195, pinstr.b253_195, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq]
  | prod488 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [ishape_ok_eq] at *
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_196, pinstr.b253_196, hc6, h1, ishape_ok_eq, okc_dim___ok__eq, okc_shape__X__ok__eq]
  | prod489 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_vcvtop___inst0_EXTEND_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_199, pinstr.b253_199, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_vcvtop___inst0_EXTEND_ok__eq]
  | prod490 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_vcvtop___inst0_EXTEND_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_200, pinstr.b253_200, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_vcvtop___inst0_EXTEND_ok__eq]
  | prod491 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_vcvtop___inst0_EXTEND_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_201, pinstr.b253_201, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_vcvtop___inst0_EXTEND_ok__eq]
  | prod492 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_vcvtop___inst0_EXTEND_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_202, pinstr.b253_202, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_vcvtop___inst0_EXTEND_ok__eq]
  | prod493 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [ishape_ok_eq] at *
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_203, pinstr.b253_203, hc6, h1, ishape_ok_eq, okc_dim___ok__eq, okc_shape__X__ok__eq]
  | prod494 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [ishape_ok_eq] at *
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_204, pinstr.b253_204, hc6, h1, ishape_ok_eq, okc_dim___ok__eq, okc_shape__X__ok__eq]
  | prod495 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [ishape_ok_eq] at *
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_205, pinstr.b253_205, hc6, h1, ishape_ok_eq, okc_dim___ok__eq, okc_shape__X__ok__eq]
  | prod496 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_206, pinstr.b253_206, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq]
  | prod497 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_209, pinstr.b253_209, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq]
  | prod498 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_vbinop__inst0_MUL_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_213, pinstr.b253_213, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_vbinop__inst0_MUL_ok__eq]
  | prod499 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_214, pinstr.b253_214, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq]
  | prod500 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_215, pinstr.b253_215, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq]
  | prod501 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_vrelop__inst0_LT_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_216, pinstr.b253_216, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_vrelop__inst0_LT_ok__eq]
  | prod502 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_vrelop__inst0_GT_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_217, pinstr.b253_217, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_vrelop__inst0_GT_ok__eq]
  | prod503 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_vrelop__inst0_LE_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_218, pinstr.b253_218, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_vrelop__inst0_LE_ok__eq]
  | prod504 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_vrelop__inst0_GE_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_219, pinstr.b253_219, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_vrelop__inst0_GE_ok__eq]
  | prod505 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [ishape_ok_eq] at *
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_vextbinop___inst0_EXTMUL_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_220, pinstr.b253_220, hc6, h1, ishape_ok_eq, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_vextbinop___inst0_EXTMUL_ok__eq]
  | prod506 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [ishape_ok_eq] at *
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_vextbinop___inst0_EXTMUL_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_221, pinstr.b253_221, hc6, h1, ishape_ok_eq, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_vextbinop___inst0_EXTMUL_ok__eq]
  | prod507 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [ishape_ok_eq] at *
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_vextbinop___inst0_EXTMUL_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_222, pinstr.b253_222, hc6, h1, ishape_ok_eq, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_vextbinop___inst0_EXTMUL_ok__eq]
  | prod508 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [ishape_ok_eq] at *
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_vextbinop___inst0_EXTMUL_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_223, pinstr.b253_223, hc6, h1, ishape_ok_eq, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_vextbinop___inst0_EXTMUL_ok__eq]
  | prod509 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_103, pinstr.b253_103, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq]
  | prod510 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_104, pinstr.b253_104, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq]
  | prod511 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_105, pinstr.b253_105, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq]
  | prod512 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_106, pinstr.b253_106, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq]
  | prod513 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_224, pinstr.b253_224, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq]
  | prod514 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_225, pinstr.b253_225, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq]
  | prod515 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_227, pinstr.b253_227, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq]
  | prod516 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_228, pinstr.b253_228, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq]
  | prod517 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_229, pinstr.b253_229, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq]
  | prod518 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_230, pinstr.b253_230, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq]
  | prod519 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_231, pinstr.b253_231, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq]
  | prod520 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_232, pinstr.b253_232, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq]
  | prod521 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_233, pinstr.b253_233, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq]
  | prod522 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_234, pinstr.b253_234, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq]
  | prod523 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_235, pinstr.b253_235, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq]
  | prod524 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_269, pinstr.b253_269, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq]
  | prod525 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_270, pinstr.b253_270, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq]
  | prod526 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_261, pinstr.b253_261, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq]
  | prod527 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_262, pinstr.b253_262, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq]
  | prod528 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_116, pinstr.b253_116, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq]
  | prod529 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_117, pinstr.b253_117, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq]
  | prod530 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_122, pinstr.b253_122, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq]
  | prod531 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_148, pinstr.b253_148, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq]
  | prod532 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_236, pinstr.b253_236, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq]
  | prod533 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_237, pinstr.b253_237, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq]
  | prod534 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_239, pinstr.b253_239, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq]
  | prod535 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_240, pinstr.b253_240, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq]
  | prod536 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_241, pinstr.b253_241, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq]
  | prod537 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_242, pinstr.b253_242, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq]
  | prod538 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_243, pinstr.b253_243, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq]
  | prod539 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_244, pinstr.b253_244, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq]
  | prod540 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_245, pinstr.b253_245, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq]
  | prod541 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_246, pinstr.b253_246, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq]
  | prod542 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_247, pinstr.b253_247, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq]
  | prod543 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_271, pinstr.b253_271, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq]
  | prod544 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_272, pinstr.b253_272, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq]
  | prod545 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_263, pinstr.b253_263, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq]
  | prod546 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_264, pinstr.b253_264, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq]
  | prod547 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_265, pinstr.b253_265, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq]
  | prod548 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_266, pinstr.b253_266, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq]
  | prod549 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_267, pinstr.b253_267, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq]
  | prod550 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_268, pinstr.b253_268, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq]
  | prod551 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_vcvtop___inst3_DEMOTE_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_94, pinstr.b253_94, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_vcvtop___inst3_DEMOTE_ok__eq]
  | prod552 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_vcvtop___inst3_PROMOTELOW_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_95, pinstr.b253_95, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_vcvtop___inst3_PROMOTELOW_ok__eq]
  | prod553 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_vcvtop___inst2_TRUNC_SAT_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_248, pinstr.b253_248, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_vcvtop___inst2_TRUNC_SAT_ok__eq]
  | prod554 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_vcvtop___inst2_TRUNC_SAT_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_249, pinstr.b253_249, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_vcvtop___inst2_TRUNC_SAT_ok__eq]
  | prod555 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_vcvtop___inst1_CONVERT_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_250, pinstr.b253_250, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_vcvtop___inst1_CONVERT_ok__eq]
  | prod556 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_vcvtop___inst1_CONVERT_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_251, pinstr.b253_251, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_vcvtop___inst1_CONVERT_ok__eq]
  | prod557 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_vcvtop___inst2_TRUNC_SAT_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_252, pinstr.b253_252, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_vcvtop___inst2_TRUNC_SAT_ok__eq]
  | prod558 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_vcvtop___inst2_TRUNC_SAT_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_253, pinstr.b253_253, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_vcvtop___inst2_TRUNC_SAT_ok__eq]
  | prod559 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_vcvtop___inst1_CONVERT_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_254, pinstr.b253_254, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_vcvtop___inst1_CONVERT_ok__eq]
  | prod560 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_vcvtop___inst1_CONVERT_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_255, pinstr.b253_255, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_vcvtop___inst1_CONVERT_ok__eq]
  | prod561 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_vcvtop___inst2_RELAXED_TRUNC_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_257, pinstr.b253_257, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_vcvtop___inst2_RELAXED_TRUNC_ok__eq]
  | prod562 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_vcvtop___inst2_RELAXED_TRUNC_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_258, pinstr.b253_258, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_vcvtop___inst2_RELAXED_TRUNC_ok__eq]
  | prod563 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_vcvtop___inst2_RELAXED_TRUNC_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_259, pinstr.b253_259, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_vcvtop___inst2_RELAXED_TRUNC_ok__eq]
  | prod564 h1 h2 h3 h4 h5 h6 h7  =>
    intro r f hf
    simp only [bind_some_eq] at h6
    destr
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega⟩
    try simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at hf
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    have hc6 := cons_Bu32 h7
    try simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at hc6
    try simp only [okc_dim___ok__eq] at *
    try simp only [okc_shape__X__ok__eq] at *
    try simp only [okc_vcvtop___inst2_RELAXED_TRUNC_ok__eq] at *
    simp (disch := first | rfl | omega) only [pinstr_253, pinstr.d253_260, pinstr.b253_260, hc6, h1, okc_dim___ok__eq, okc_shape__X__ok__eq, okc_vcvtop___inst2_RELAXED_TRUNC_ok__eq]

end

end Jeongbon.Decode
