import Jeongbon.Valid.Deq

/-! # 생성자 검사의 계산되는 쌍둥이 (gen/okcgen.py가 생성, 무신뢰) -/

namespace Jeongbon.Decode
open Jeongbon.Wasm

noncomputable section

def okc_bit___ok_ (i : Nat) : Option (bit) :=
  if (((decide (i = (0 : Nat)) || decide (i = (1 : Nat)))) = true) then some (@bit.«%» (i)) else none

theorem okc_bit___ok__eq : @bit.«%».ok? = okc_bit___ok_ := by
  funext i
  unfold bit.«%».ok? okc_bit___ok_
  first
    | rfl
    | (congr; done)
    | (congr; funext _; congr; done)
    | (congr; funext _; congr; funext _; congr; done)

def okc_byte___ok_ (i : Nat) : Option (byte) :=
  if (((decide (i ≥ (0 : Nat)) && decide (i ≤ (255 : Nat)))) = true) then some (@byte.«%» (i)) else none

theorem okc_byte___ok__eq : @byte.«%».ok? = okc_byte___ok_ := by
  funext i
  unfold byte.«%».ok? okc_byte___ok_
  first
    | rfl
    | (congr; done)
    | (congr; funext _; congr; done)
    | (congr; funext _; congr; funext _; congr; done)

def okc_char___ok_ (i : Nat) : Option (char) :=
  if ((((decide (i ≥ (0 : Nat)) && decide (i ≤ (55295 : Nat))) || (decide (i ≥ (57344 : Nat)) && decide (i ≤ (1114111 : Nat))))) = true) then some (@char.«%» (i)) else none

theorem okc_char___ok__eq : @char.«%».ok? = okc_char___ok_ := by
  funext i
  unfold char.«%».ok? okc_char___ok_
  first
    | rfl
    | (congr; done)
    | (congr; funext _; congr; done)
    | (congr; funext _; congr; funext _; congr; done)

def okc_cvtop___inst0_EXTEND_ok_ (Inn_1 : Inn) (Inn_2 : Inn) (a : sx) : Option (cvtop__.inst0 (Inn_1) (Inn_2)) :=
  if ((decide («$sizenn1» (Inn.to_numtype (Inn_1)) < «$sizenn2» (Inn.to_numtype (Inn_2)))) = true) then some (@cvtop__.inst0.EXTEND (Inn_1) (Inn_2) (a)) else none

theorem okc_cvtop___inst0_EXTEND_ok__eq : @cvtop__.inst0.EXTEND.ok? = okc_cvtop___inst0_EXTEND_ok_ := by
  funext Inn_1 Inn_2 a
  unfold cvtop__.inst0.EXTEND.ok? okc_cvtop___inst0_EXTEND_ok_
  first
    | rfl
    | (congr; done)
    | (congr; funext _; congr; done)
    | (congr; funext _; congr; funext _; congr; done)

def okc_cvtop___inst0_WRAP_ok_ (Inn_1 : Inn) (Inn_2 : Inn) : Option (cvtop__.inst0 (Inn_1) (Inn_2)) :=
  if ((decide («$sizenn1» (Inn.to_numtype (Inn_1)) > «$sizenn2» (Inn.to_numtype (Inn_2)))) = true) then some (@cvtop__.inst0.WRAP (Inn_1) (Inn_2)) else none

theorem okc_cvtop___inst0_WRAP_ok__eq : @cvtop__.inst0.WRAP.ok? = okc_cvtop___inst0_WRAP_ok_ := by
  funext Inn_1 Inn_2
  unfold cvtop__.inst0.WRAP.ok? okc_cvtop___inst0_WRAP_ok_
  first
    | rfl
    | (congr; done)
    | (congr; funext _; congr; done)
    | (congr; funext _; congr; funext _; congr; done)

def okc_cvtop___inst1_REINTERPRET_ok_ (Inn_1 : Inn) (Fnn_2 : Fnn) : Option (cvtop__.inst1 (Inn_1) (Fnn_2)) :=
  if ((decide («$sizenn1» (Inn.to_numtype (Inn_1)) = «$sizenn2» (Fnn.to_numtype (Fnn_2)))) = true) then some (@cvtop__.inst1.REINTERPRET (Inn_1) (Fnn_2)) else none

theorem okc_cvtop___inst1_REINTERPRET_ok__eq : @cvtop__.inst1.REINTERPRET.ok? = okc_cvtop___inst1_REINTERPRET_ok_ := by
  funext Inn_1 Fnn_2
  unfold cvtop__.inst1.REINTERPRET.ok? okc_cvtop___inst1_REINTERPRET_ok_
  first
    | rfl
    | (congr; done)
    | (congr; funext _; congr; done)
    | (congr; funext _; congr; funext _; congr; done)

def okc_cvtop___inst2_REINTERPRET_ok_ (Fnn_1 : Fnn) (Inn_2 : Inn) : Option (cvtop__.inst2 (Fnn_1) (Inn_2)) :=
  if ((decide («$sizenn1» (Fnn.to_numtype (Fnn_1)) = «$sizenn2» (Inn.to_numtype (Inn_2)))) = true) then some (@cvtop__.inst2.REINTERPRET (Fnn_1) (Inn_2)) else none

theorem okc_cvtop___inst2_REINTERPRET_ok__eq : @cvtop__.inst2.REINTERPRET.ok? = okc_cvtop___inst2_REINTERPRET_ok_ := by
  funext Fnn_1 Inn_2
  unfold cvtop__.inst2.REINTERPRET.ok? okc_cvtop___inst2_REINTERPRET_ok_
  first
    | rfl
    | (congr; done)
    | (congr; funext _; congr; done)
    | (congr; funext _; congr; funext _; congr; done)

def okc_cvtop___inst3_DEMOTE_ok_ (Fnn_1 : Fnn) (Fnn_2 : Fnn) : Option (cvtop__.inst3 (Fnn_1) (Fnn_2)) :=
  if ((decide («$sizenn1» (Fnn.to_numtype (Fnn_1)) > «$sizenn2» (Fnn.to_numtype (Fnn_2)))) = true) then some (@cvtop__.inst3.DEMOTE (Fnn_1) (Fnn_2)) else none

theorem okc_cvtop___inst3_DEMOTE_ok__eq : @cvtop__.inst3.DEMOTE.ok? = okc_cvtop___inst3_DEMOTE_ok_ := by
  funext Fnn_1 Fnn_2
  unfold cvtop__.inst3.DEMOTE.ok? okc_cvtop___inst3_DEMOTE_ok_
  first
    | rfl
    | (congr; done)
    | (congr; funext _; congr; done)
    | (congr; funext _; congr; funext _; congr; done)

def okc_cvtop___inst3_PROMOTE_ok_ (Fnn_1 : Fnn) (Fnn_2 : Fnn) : Option (cvtop__.inst3 (Fnn_1) (Fnn_2)) :=
  if ((decide («$sizenn1» (Fnn.to_numtype (Fnn_1)) < «$sizenn2» (Fnn.to_numtype (Fnn_2)))) = true) then some (@cvtop__.inst3.PROMOTE (Fnn_1) (Fnn_2)) else none

theorem okc_cvtop___inst3_PROMOTE_ok__eq : @cvtop__.inst3.PROMOTE.ok? = okc_cvtop___inst3_PROMOTE_ok_ := by
  funext Fnn_1 Fnn_2
  unfold cvtop__.inst3.PROMOTE.ok? okc_cvtop___inst3_PROMOTE_ok_
  first
    | rfl
    | (congr; done)
    | (congr; funext _; congr; done)
    | (congr; funext _; congr; funext _; congr; done)

def okc_dim___ok_ (i : Nat) : Option (dim) :=
  if ((((((decide (i = (1 : Nat)) || decide (i = (2 : Nat))) || decide (i = (4 : Nat))) || decide (i = (8 : Nat))) || decide (i = (16 : Nat)))) = true) then some (@dim.«%» (i)) else none

theorem okc_dim___ok__eq : @dim.«%».ok? = okc_dim___ok_ := by
  funext i
  unfold dim.«%».ok? okc_dim___ok_
  first
    | rfl
    | (congr; done)
    | (congr; funext _; congr; done)
    | (congr; funext _; congr; funext _; congr; done)

def okc_fNmag_NAN_ok_ (N' : N) (m' : m) : Option (fNmag (N')) :=
  if ((((((«$M» (N')) >>= fun v160 => some (((2 : Nat) ^ v160))) >>= fun v161 => some (v161)) >>= fun v162 => some (decide (m' < v162))) >>= fun v163 => some ((decide ((1 : Nat) ≤ m') && v163))) = some true) then some (@fNmag.NAN (N') (m')) else none

theorem okc_fNmag_NAN_ok__eq : @fNmag.NAN.ok? = okc_fNmag_NAN_ok_ := by
  funext N' m'
  unfold fNmag.NAN.ok? okc_fNmag_NAN_ok_
  first
    | rfl
    | (congr; done)
    | (congr; funext _; congr; done)
    | (congr; funext _; congr; funext _; congr; done)

def okc_fNmag_NORM_ok_ (N' : N) (m' : m) (exp' : exp) : Option (fNmag (N')) :=
  if ((((((«$M» (N')) >>= fun v143 => some (((2 : Nat) ^ v143))) >>= fun v144 => some (v144)) >>= fun v145 => some (decide (m' < v145))) >>= fun v146 => (((((((((«$E» (N')) >>= fun v134 => some (((v134 : Nat) : Int))) >>= fun v135 => some ((v135 - (((1 : Nat) : Nat) : Int)))) >>= fun v136 => intToNat (v136)) >>= fun v137 => some (((2 : Nat) ^ v137))) >>= fun v138 => some (((v138 : Nat) : Int))) >>= fun v139 => some (((((2 : Nat) : Nat) : Int) - v139))) >>= fun v140 => some (decide (v140 ≤ exp'))) >>= fun v141 => (((((((((«$E» (N')) >>= fun v126 => some (((v126 : Nat) : Int))) >>= fun v127 => some ((v127 - (((1 : Nat) : Nat) : Int)))) >>= fun v128 => intToNat (v128)) >>= fun v129 => some (((2 : Nat) ^ v129))) >>= fun v130 => some (((v130 : Nat) : Int))) >>= fun v131 => some ((v131 - (((1 : Nat) : Nat) : Int)))) >>= fun v132 => some (v132)) >>= fun v133 => some (decide (exp' ≤ v133))) >>= fun v142 => some ((v141 && v142))) >>= fun v147 => some ((v146 && v147))) = some true) then some (@fNmag.NORM (N') (m') (exp')) else none

theorem okc_fNmag_NORM_ok__eq : @fNmag.NORM.ok? = okc_fNmag_NORM_ok_ := by
  funext N' m' exp'
  unfold fNmag.NORM.ok? okc_fNmag_NORM_ok_
  first
    | rfl
    | (congr; done)
    | (congr; funext _; congr; done)
    | (congr; funext _; congr; funext _; congr; done)

def okc_instr_VNARROW_ok_ (ishape_1 : ishape) (ishape_2 : ishape) (sx' : sx) : Option (instr) :=
  if (((decide («$lsize» («$lanetype» (((match ishape_2 with | ishape.«%» x0 => x0)))) = ((2 : Nat) * «$lsize» («$lanetype» (((match ishape_1 with | ishape.«%» x0 => x0)))))) && decide (((2 : Nat) * «$lsize» («$lanetype» (((match ishape_1 with | ishape.«%» x0 => x0))))) ≤ (32 : Nat)))) = true) then some (@instr.VNARROW (ishape_1) (ishape_2) (sx')) else none

theorem okc_instr_VNARROW_ok__eq : @instr.VNARROW.ok? = okc_instr_VNARROW_ok_ := by
  funext ishape_1 ishape_2 sx'
  unfold instr.VNARROW.ok? okc_instr_VNARROW_ok_
  first
    | rfl
    | (congr; done)
    | (congr; funext _; congr; done)
    | (congr; funext _; congr; funext _; congr; done)

def okc_list___ok_ (X : Type) («X*» : List (X)) : Option (list (X)) :=
  if ((decide (List.length («X*») < ((2 : Nat) ^ (32 : Nat)))) = true) then some (@list.«%» (X) («X*»)) else none

theorem okc_list___ok__eq : @list.«%».ok? = okc_list___ok_ := by
  funext X «X*»
  unfold list.«%».ok? okc_list___ok_
  first
    | rfl
    | (congr; done)
    | (congr; funext _; congr; done)
    | (congr; funext _; congr; funext _; congr; done)

def okc_loadop__inst0_____ok_ (Inn' : Inn) (sz' : sz) (sx' : sx) : Option (loadop_.inst0 (Inn')) :=
  if ((decide (((match sz' with | sz.«%» x0 => x0)) < «$sizenn» (Inn.to_numtype (Inn')))) = true) then some (@loadop_.inst0.«%_%» (Inn') (sz') (sx')) else none

theorem okc_loadop__inst0_____ok__eq : @loadop_.inst0.«%_%».ok? = okc_loadop__inst0_____ok_ := by
  funext Inn' sz' sx'
  unfold loadop_.inst0.«%_%».ok? okc_loadop__inst0_____ok_
  first
    | rfl
    | (congr; done)
    | (congr; funext _; congr; done)
    | (congr; funext _; congr; funext _; congr; done)

def okc_name___ok_ («char*» : List (char)) : Option (name) :=
  if ((((«$utf8» («char*»)) >>= fun v251 => some (List.length (v251))) >>= fun v252 => some (decide (v252 < ((2 : Nat) ^ (32 : Nat))))) = some true) then some (@name.«%» («char*»)) else none

theorem okc_name___ok__eq : @name.«%».ok? = okc_name___ok_ := by
  funext «char*»
  unfold name.«%».ok? okc_name___ok_
  first
    | rfl
    | (congr; done)
    | (congr; funext _; congr; done)
    | (congr; funext _; congr; funext _; congr; done)

def okc_relaxed2___ok_ (i : Nat) : Option (relaxed2) :=
  if (((decide (i = (0 : Nat)) || decide (i = (1 : Nat)))) = true) then some (@relaxed2.«%» (i)) else none

theorem okc_relaxed2___ok__eq : @relaxed2.«%».ok? = okc_relaxed2___ok_ := by
  funext i
  unfold relaxed2.«%».ok? okc_relaxed2___ok_
  first
    | rfl
    | (congr; done)
    | (congr; funext _; congr; done)
    | (congr; funext _; congr; funext _; congr; done)

def okc_relaxed4___ok_ (i : Nat) : Option (relaxed4) :=
  if (((((decide (i = (0 : Nat)) || decide (i = (1 : Nat))) || decide (i = (2 : Nat))) || decide (i = (3 : Nat)))) = true) then some (@relaxed4.«%» (i)) else none

theorem okc_relaxed4___ok__eq : @relaxed4.«%».ok? = okc_relaxed4___ok_ := by
  funext i
  unfold relaxed4.«%».ok? okc_relaxed4___ok_
  first
    | rfl
    | (congr; done)
    | (congr; funext _; congr; done)
    | (congr; funext _; congr; funext _; congr; done)

def okc_sN___ok_ (N' : N) (i : Int) : Option (sN (N')) :=
  if ((((((((((intToNat ((((N' : Nat) : Int) - (((1 : Nat) : Nat) : Int)))) >>= fun v97 => some (((2 : Nat) ^ v97))) >>= fun v98 => some (((v98 : Nat) : Int))) >>= fun v99 => some ((-(v99)))) >>= fun v100 => some (v100)) >>= fun v101 => some (decide (i ≥ v101))) >>= fun v102 => some ((v102 && decide (i ≤ (-((((1 : Nat) : Nat) : Int))))))) >>= fun v103 => some ((v103 || decide (i = (((0 : Nat) : Nat) : Int))))) >>= fun v104 => ((((((((intToNat ((((N' : Nat) : Int) - (((1 : Nat) : Nat) : Int)))) >>= fun v90 => some (((2 : Nat) ^ v90))) >>= fun v91 => some (((v91 : Nat) : Int))) >>= fun v92 => some (v92)) >>= fun v93 => some ((v93 - (((1 : Nat) : Nat) : Int)))) >>= fun v94 => some (v94)) >>= fun v95 => some (decide (i ≤ v95))) >>= fun v96 => some ((decide (i ≥ (((1 : Nat) : Nat) : Int)) && v96))) >>= fun v105 => some ((v104 || v105))) = some true) then some (@sN.«%» (N') (i)) else none

theorem okc_sN___ok__eq : @sN.«%».ok? = okc_sN___ok_ := by
  funext N' i
  unfold sN.«%».ok? okc_sN___ok_
  first
    | rfl
    | (congr; done)
    | (congr; funext _; congr; done)
    | (congr; funext _; congr; funext _; congr; done)

def okc_shape__X__ok_ (lanetype' : lanetype) (dim' : dim) : Option (shape) :=
  if ((decide ((«$lsize» (lanetype') * ((match dim' with | dim.«%» x0 => x0))) = (128 : Nat))) = true) then some (@shape.«%X%» (lanetype') (dim')) else none

theorem okc_shape__X__ok__eq : @shape.«%X%».ok? = okc_shape__X__ok_ := by
  funext lanetype' dim'
  unfold shape.«%X%».ok? okc_shape__X__ok_
  first
    | rfl
    | (congr; done)
    | (congr; funext _; congr; done)
    | (congr; funext _; congr; funext _; congr; done)

def okc_storeop__inst0___ok_ (Inn' : Inn) (sz' : sz) : Option (storeop_.inst0 (Inn')) :=
  if ((decide (((match sz' with | sz.«%» x0 => x0)) < «$sizenn» (Inn.to_numtype (Inn')))) = true) then some (@storeop_.inst0.«%» (Inn') (sz')) else none

theorem okc_storeop__inst0___ok__eq : @storeop_.inst0.«%».ok? = okc_storeop__inst0___ok_ := by
  funext Inn' sz'
  unfold storeop_.inst0.«%».ok? okc_storeop__inst0___ok_
  first
    | rfl
    | (congr; done)
    | (congr; funext _; congr; done)
    | (congr; funext _; congr; funext _; congr; done)

def okc_sz___ok_ (i : Nat) : Option (sz) :=
  if (((((decide (i = (8 : Nat)) || decide (i = (16 : Nat))) || decide (i = (32 : Nat))) || decide (i = (64 : Nat)))) = true) then some (@sz.«%» (i)) else none

theorem okc_sz___ok__eq : @sz.«%».ok? = okc_sz___ok_ := by
  funext i
  unfold sz.«%».ok? okc_sz___ok_
  first
    | rfl
    | (congr; done)
    | (congr; funext _; congr; done)
    | (congr; funext _; congr; funext _; congr; done)

def okc_uN___ok_ (N' : N) (i : Nat) : Option (uN (N')) :=
  if (((((intToNat ((((((2 : Nat) ^ N') : Nat) : Int) - (((1 : Nat) : Nat) : Int)))) >>= fun v84 => some (v84)) >>= fun v85 => some (decide (i ≤ v85))) >>= fun v86 => some ((decide (i ≥ (0 : Nat)) && v86))) = some true) then some (@uN.«%» (N') (i)) else none

theorem okc_uN___ok__eq : @uN.«%».ok? = okc_uN___ok_ := by
  funext N' i
  unfold uN.«%».ok? okc_uN___ok_
  first
    | rfl
    | (congr; done)
    | (congr; funext _; congr; done)
    | (congr; funext _; congr; funext _; congr; done)

def okc_unop__inst0_EXTEND_ok_ (Inn' : Inn) (sz' : sz) : Option (unop_.inst0 (Inn')) :=
  if ((decide (((match sz' with | sz.«%» x0 => x0)) < «$sizenn» (Inn.to_numtype (Inn')))) = true) then some (@unop_.inst0.EXTEND (Inn') (sz')) else none

theorem okc_unop__inst0_EXTEND_ok__eq : @unop_.inst0.EXTEND.ok? = okc_unop__inst0_EXTEND_ok_ := by
  funext Inn' sz'
  unfold unop_.inst0.EXTEND.ok? okc_unop__inst0_EXTEND_ok_
  first
    | rfl
    | (congr; done)
    | (congr; funext _; congr; done)
    | (congr; funext _; congr; funext _; congr; done)

def okc_vbinop__inst0_ADD_SAT_ok_ (Jnn' : Jnn) (M' : M) (a : sx) : Option (vbinop_.inst0 (Jnn') (M')) :=
  if ((decide («$lsizenn» (Jnn.to_lanetype (Jnn')) ≤ (16 : Nat))) = true) then some (@vbinop_.inst0.ADD_SAT (Jnn') (M') (a)) else none

theorem okc_vbinop__inst0_ADD_SAT_ok__eq : @vbinop_.inst0.ADD_SAT.ok? = okc_vbinop__inst0_ADD_SAT_ok_ := by
  funext Jnn' M' a
  unfold vbinop_.inst0.ADD_SAT.ok? okc_vbinop__inst0_ADD_SAT_ok_
  first
    | rfl
    | (congr; done)
    | (congr; funext _; congr; done)
    | (congr; funext _; congr; funext _; congr; done)

def okc_vbinop__inst0_AVGRU_ok_ (Jnn' : Jnn) (M' : M) : Option (vbinop_.inst0 (Jnn') (M')) :=
  if ((decide («$lsizenn» (Jnn.to_lanetype (Jnn')) ≤ (16 : Nat))) = true) then some (@vbinop_.inst0.AVGRU (Jnn') (M')) else none

theorem okc_vbinop__inst0_AVGRU_ok__eq : @vbinop_.inst0.AVGRU.ok? = okc_vbinop__inst0_AVGRU_ok_ := by
  funext Jnn' M'
  unfold vbinop_.inst0.AVGRU.ok? okc_vbinop__inst0_AVGRU_ok_
  first
    | rfl
    | (congr; done)
    | (congr; funext _; congr; done)
    | (congr; funext _; congr; funext _; congr; done)

def okc_vbinop__inst0_MAX_ok_ (Jnn' : Jnn) (M' : M) (a : sx) : Option (vbinop_.inst0 (Jnn') (M')) :=
  if ((decide («$lsizenn» (Jnn.to_lanetype (Jnn')) ≤ (32 : Nat))) = true) then some (@vbinop_.inst0.MAX (Jnn') (M') (a)) else none

theorem okc_vbinop__inst0_MAX_ok__eq : @vbinop_.inst0.MAX.ok? = okc_vbinop__inst0_MAX_ok_ := by
  funext Jnn' M' a
  unfold vbinop_.inst0.MAX.ok? okc_vbinop__inst0_MAX_ok_
  first
    | rfl
    | (congr; done)
    | (congr; funext _; congr; done)
    | (congr; funext _; congr; funext _; congr; done)

def okc_vbinop__inst0_MIN_ok_ (Jnn' : Jnn) (M' : M) (a : sx) : Option (vbinop_.inst0 (Jnn') (M')) :=
  if ((decide («$lsizenn» (Jnn.to_lanetype (Jnn')) ≤ (32 : Nat))) = true) then some (@vbinop_.inst0.MIN (Jnn') (M') (a)) else none

theorem okc_vbinop__inst0_MIN_ok__eq : @vbinop_.inst0.MIN.ok? = okc_vbinop__inst0_MIN_ok_ := by
  funext Jnn' M' a
  unfold vbinop_.inst0.MIN.ok? okc_vbinop__inst0_MIN_ok_
  first
    | rfl
    | (congr; done)
    | (congr; funext _; congr; done)
    | (congr; funext _; congr; funext _; congr; done)

def okc_vbinop__inst0_MUL_ok_ (Jnn' : Jnn) (M' : M) : Option (vbinop_.inst0 (Jnn') (M')) :=
  if ((decide («$lsizenn» (Jnn.to_lanetype (Jnn')) ≥ (16 : Nat))) = true) then some (@vbinop_.inst0.MUL (Jnn') (M')) else none

theorem okc_vbinop__inst0_MUL_ok__eq : @vbinop_.inst0.MUL.ok? = okc_vbinop__inst0_MUL_ok_ := by
  funext Jnn' M'
  unfold vbinop_.inst0.MUL.ok? okc_vbinop__inst0_MUL_ok_
  first
    | rfl
    | (congr; done)
    | (congr; funext _; congr; done)
    | (congr; funext _; congr; funext _; congr; done)

def okc_vbinop__inst0_Q15MULR_SATS_ok_ (Jnn' : Jnn) (M' : M) : Option (vbinop_.inst0 (Jnn') (M')) :=
  if ((decide («$lsizenn» (Jnn.to_lanetype (Jnn')) = (16 : Nat))) = true) then some (@vbinop_.inst0.Q15MULR_SATS (Jnn') (M')) else none

theorem okc_vbinop__inst0_Q15MULR_SATS_ok__eq : @vbinop_.inst0.Q15MULR_SATS.ok? = okc_vbinop__inst0_Q15MULR_SATS_ok_ := by
  funext Jnn' M'
  unfold vbinop_.inst0.Q15MULR_SATS.ok? okc_vbinop__inst0_Q15MULR_SATS_ok_
  first
    | rfl
    | (congr; done)
    | (congr; funext _; congr; done)
    | (congr; funext _; congr; funext _; congr; done)

def okc_vbinop__inst0_RELAXED_Q15MULRS_ok_ (Jnn' : Jnn) (M' : M) : Option (vbinop_.inst0 (Jnn') (M')) :=
  if ((decide («$lsizenn» (Jnn.to_lanetype (Jnn')) = (16 : Nat))) = true) then some (@vbinop_.inst0.RELAXED_Q15MULRS (Jnn') (M')) else none

theorem okc_vbinop__inst0_RELAXED_Q15MULRS_ok__eq : @vbinop_.inst0.RELAXED_Q15MULRS.ok? = okc_vbinop__inst0_RELAXED_Q15MULRS_ok_ := by
  funext Jnn' M'
  unfold vbinop_.inst0.RELAXED_Q15MULRS.ok? okc_vbinop__inst0_RELAXED_Q15MULRS_ok_
  first
    | rfl
    | (congr; done)
    | (congr; funext _; congr; done)
    | (congr; funext _; congr; funext _; congr; done)

def okc_vbinop__inst0_SUB_SAT_ok_ (Jnn' : Jnn) (M' : M) (a : sx) : Option (vbinop_.inst0 (Jnn') (M')) :=
  if ((decide («$lsizenn» (Jnn.to_lanetype (Jnn')) ≤ (16 : Nat))) = true) then some (@vbinop_.inst0.SUB_SAT (Jnn') (M') (a)) else none

theorem okc_vbinop__inst0_SUB_SAT_ok__eq : @vbinop_.inst0.SUB_SAT.ok? = okc_vbinop__inst0_SUB_SAT_ok_ := by
  funext Jnn' M' a
  unfold vbinop_.inst0.SUB_SAT.ok? okc_vbinop__inst0_SUB_SAT_ok_
  first
    | rfl
    | (congr; done)
    | (congr; funext _; congr; done)
    | (congr; funext _; congr; funext _; congr; done)

def okc_vcvtop___inst0_EXTEND_ok_ (Jnn_1 : Jnn) (M_1 : M) (Jnn_2 : Jnn) (M_2 : M) (half' : half) (sx' : sx) : Option (vcvtop__.inst0 (Jnn_1) (M_1) (Jnn_2) (M_2)) :=
  if ((decide («$lsizenn2» (Jnn.to_lanetype (Jnn_2)) = ((2 : Nat) * «$lsizenn1» (Jnn.to_lanetype (Jnn_1))))) = true) then some (@vcvtop__.inst0.EXTEND (Jnn_1) (M_1) (Jnn_2) (M_2) (half') (sx')) else none

theorem okc_vcvtop___inst0_EXTEND_ok__eq : @vcvtop__.inst0.EXTEND.ok? = okc_vcvtop___inst0_EXTEND_ok_ := by
  funext Jnn_1 M_1 Jnn_2 M_2 half' sx'
  unfold vcvtop__.inst0.EXTEND.ok? okc_vcvtop___inst0_EXTEND_ok_
  first
    | rfl
    | (congr; done)
    | (congr; funext _; congr; done)
    | (congr; funext _; congr; funext _; congr; done)

def okc_vcvtop___inst1_CONVERT_ok_ (Jnn_1 : Jnn) (M_1 : M) (Fnn_2 : Fnn) (M_2 : M) («half?» : Option (half)) (sx' : sx) : Option (vcvtop__.inst1 (Jnn_1) (M_1) (Fnn_2) (M_2)) :=
  if (((((decide («$sizenn2» (Fnn.to_numtype (Fnn_2)) = «$lsizenn1» (Jnn.to_lanetype (Jnn_1))) && decide («$lsizenn1» (Jnn.to_lanetype (Jnn_1)) = (32 : Nat))) && decide («half?» = none)) || (decide («$sizenn2» (Fnn.to_numtype (Fnn_2)) = ((2 : Nat) * «$lsizenn1» (Jnn.to_lanetype (Jnn_1)))) && decide («half?» = some (@half.LOW))))) = true) then some (@vcvtop__.inst1.CONVERT (Jnn_1) (M_1) (Fnn_2) (M_2) («half?») (sx')) else none

theorem okc_vcvtop___inst1_CONVERT_ok__eq : @vcvtop__.inst1.CONVERT.ok? = okc_vcvtop___inst1_CONVERT_ok_ := by
  funext Jnn_1 M_1 Fnn_2 M_2
  unfold vcvtop__.inst1.CONVERT.ok? okc_vcvtop___inst1_CONVERT_ok_
  first
    | rfl
    | (congr; done)
    | (congr; funext _; congr; done)
    | (congr; funext _; congr; funext _; congr; done)

def okc_vcvtop___inst2_RELAXED_TRUNC_ok_ (Fnn_1 : Fnn) (M_1 : M) (Inn_2 : Inn) (M_2 : M) (sx' : sx) («zero?» : Option (zero)) : Option (vcvtop__.inst2 (Fnn_1) (M_1) (Inn_2) (M_2)) :=
  if (((((decide («$sizenn1» (Fnn.to_numtype (Fnn_1)) = «$lsizenn2» (Inn.to_lanetype (Inn_2))) && decide («$lsizenn2» (Inn.to_lanetype (Inn_2)) = (32 : Nat))) && decide («zero?» = none)) || (decide («$sizenn1» (Fnn.to_numtype (Fnn_1)) = ((2 : Nat) * «$lsizenn2» (Inn.to_lanetype (Inn_2)))) && decide («zero?» = some (@zero.ZERO))))) = true) then some (@vcvtop__.inst2.RELAXED_TRUNC (Fnn_1) (M_1) (Inn_2) (M_2) (sx') («zero?»)) else none

theorem okc_vcvtop___inst2_RELAXED_TRUNC_ok__eq : @vcvtop__.inst2.RELAXED_TRUNC.ok? = okc_vcvtop___inst2_RELAXED_TRUNC_ok_ := by
  funext Fnn_1 M_1 Inn_2 M_2 sx'
  unfold vcvtop__.inst2.RELAXED_TRUNC.ok? okc_vcvtop___inst2_RELAXED_TRUNC_ok_
  first
    | rfl
    | (congr; done)
    | (congr; funext _; congr; done)
    | (congr; funext _; congr; funext _; congr; done)

def okc_vcvtop___inst2_TRUNC_SAT_ok_ (Fnn_1 : Fnn) (M_1 : M) (Inn_2 : Inn) (M_2 : M) (sx' : sx) («zero?» : Option (zero)) : Option (vcvtop__.inst2 (Fnn_1) (M_1) (Inn_2) (M_2)) :=
  if (((((decide («$sizenn1» (Fnn.to_numtype (Fnn_1)) = «$lsizenn2» (Inn.to_lanetype (Inn_2))) && decide («$lsizenn2» (Inn.to_lanetype (Inn_2)) = (32 : Nat))) && decide («zero?» = none)) || (decide («$sizenn1» (Fnn.to_numtype (Fnn_1)) = ((2 : Nat) * «$lsizenn2» (Inn.to_lanetype (Inn_2)))) && decide («zero?» = some (@zero.ZERO))))) = true) then some (@vcvtop__.inst2.TRUNC_SAT (Fnn_1) (M_1) (Inn_2) (M_2) (sx') («zero?»)) else none

theorem okc_vcvtop___inst2_TRUNC_SAT_ok__eq : @vcvtop__.inst2.TRUNC_SAT.ok? = okc_vcvtop___inst2_TRUNC_SAT_ok_ := by
  funext Fnn_1 M_1 Inn_2 M_2 sx'
  unfold vcvtop__.inst2.TRUNC_SAT.ok? okc_vcvtop___inst2_TRUNC_SAT_ok_
  first
    | rfl
    | (congr; done)
    | (congr; funext _; congr; done)
    | (congr; funext _; congr; funext _; congr; done)

def okc_vcvtop___inst3_DEMOTE_ok_ (Fnn_1 : Fnn) (M_1 : M) (Fnn_2 : Fnn) (M_2 : M) (a : zero) : Option (vcvtop__.inst3 (Fnn_1) (M_1) (Fnn_2) (M_2)) :=
  if ((decide («$sizenn1» (Fnn.to_numtype (Fnn_1)) = ((2 : Nat) * «$sizenn2» (Fnn.to_numtype (Fnn_2))))) = true) then some (@vcvtop__.inst3.DEMOTE (Fnn_1) (M_1) (Fnn_2) (M_2) (a)) else none

theorem okc_vcvtop___inst3_DEMOTE_ok__eq : @vcvtop__.inst3.DEMOTE.ok? = okc_vcvtop___inst3_DEMOTE_ok_ := by
  funext Fnn_1 M_1 Fnn_2 M_2 a
  unfold vcvtop__.inst3.DEMOTE.ok? okc_vcvtop___inst3_DEMOTE_ok_
  first
    | rfl
    | (congr; done)
    | (congr; funext _; congr; done)
    | (congr; funext _; congr; funext _; congr; done)

def okc_vcvtop___inst3_PROMOTELOW_ok_ (Fnn_1 : Fnn) (M_1 : M) (Fnn_2 : Fnn) (M_2 : M) : Option (vcvtop__.inst3 (Fnn_1) (M_1) (Fnn_2) (M_2)) :=
  if ((decide (((2 : Nat) * «$sizenn1» (Fnn.to_numtype (Fnn_1))) = «$sizenn2» (Fnn.to_numtype (Fnn_2)))) = true) then some (@vcvtop__.inst3.PROMOTELOW (Fnn_1) (M_1) (Fnn_2) (M_2)) else none

theorem okc_vcvtop___inst3_PROMOTELOW_ok__eq : @vcvtop__.inst3.PROMOTELOW.ok? = okc_vcvtop___inst3_PROMOTELOW_ok_ := by
  funext Fnn_1 M_1 Fnn_2 M_2
  unfold vcvtop__.inst3.PROMOTELOW.ok? okc_vcvtop___inst3_PROMOTELOW_ok_
  first
    | rfl
    | (congr; done)
    | (congr; funext _; congr; done)
    | (congr; funext _; congr; funext _; congr; done)

def okc_vextbinop___inst0_DOTS_ok_ (Jnn_1 : Jnn) (M_1 : M) (Jnn_2 : Jnn) (M_2 : M) : Option (vextbinop__.inst0 (Jnn_1) (M_1) (Jnn_2) (M_2)) :=
  if (((decide (((2 : Nat) * «$lsizenn1» (Jnn.to_lanetype (Jnn_1))) = «$lsizenn2» (Jnn.to_lanetype (Jnn_2))) && decide («$lsizenn2» (Jnn.to_lanetype (Jnn_2)) = (32 : Nat)))) = true) then some (@vextbinop__.inst0.DOTS (Jnn_1) (M_1) (Jnn_2) (M_2)) else none

theorem okc_vextbinop___inst0_DOTS_ok__eq : @vextbinop__.inst0.DOTS.ok? = okc_vextbinop___inst0_DOTS_ok_ := by
  funext Jnn_1 M_1 Jnn_2 M_2
  unfold vextbinop__.inst0.DOTS.ok? okc_vextbinop___inst0_DOTS_ok_
  first
    | rfl
    | (congr; done)
    | (congr; funext _; congr; done)
    | (congr; funext _; congr; funext _; congr; done)

def okc_vextbinop___inst0_EXTMUL_ok_ (Jnn_1 : Jnn) (M_1 : M) (Jnn_2 : Jnn) (M_2 : M) (half' : half) (sx' : sx) : Option (vextbinop__.inst0 (Jnn_1) (M_1) (Jnn_2) (M_2)) :=
  if (((decide (((2 : Nat) * «$lsizenn1» (Jnn.to_lanetype (Jnn_1))) = «$lsizenn2» (Jnn.to_lanetype (Jnn_2))) && decide («$lsizenn2» (Jnn.to_lanetype (Jnn_2)) ≥ (16 : Nat)))) = true) then some (@vextbinop__.inst0.EXTMUL (Jnn_1) (M_1) (Jnn_2) (M_2) (half') (sx')) else none

theorem okc_vextbinop___inst0_EXTMUL_ok__eq : @vextbinop__.inst0.EXTMUL.ok? = okc_vextbinop___inst0_EXTMUL_ok_ := by
  funext Jnn_1 M_1 Jnn_2 M_2 half' sx'
  unfold vextbinop__.inst0.EXTMUL.ok? okc_vextbinop___inst0_EXTMUL_ok_
  first
    | rfl
    | (congr; done)
    | (congr; funext _; congr; done)
    | (congr; funext _; congr; funext _; congr; done)

def okc_vextbinop___inst0_RELAXED_DOTS_ok_ (Jnn_1 : Jnn) (M_1 : M) (Jnn_2 : Jnn) (M_2 : M) : Option (vextbinop__.inst0 (Jnn_1) (M_1) (Jnn_2) (M_2)) :=
  if (((decide (((2 : Nat) * «$lsizenn1» (Jnn.to_lanetype (Jnn_1))) = «$lsizenn2» (Jnn.to_lanetype (Jnn_2))) && decide («$lsizenn2» (Jnn.to_lanetype (Jnn_2)) = (16 : Nat)))) = true) then some (@vextbinop__.inst0.RELAXED_DOTS (Jnn_1) (M_1) (Jnn_2) (M_2)) else none

theorem okc_vextbinop___inst0_RELAXED_DOTS_ok__eq : @vextbinop__.inst0.RELAXED_DOTS.ok? = okc_vextbinop___inst0_RELAXED_DOTS_ok_ := by
  funext Jnn_1 M_1 Jnn_2 M_2
  unfold vextbinop__.inst0.RELAXED_DOTS.ok? okc_vextbinop___inst0_RELAXED_DOTS_ok_
  first
    | rfl
    | (congr; done)
    | (congr; funext _; congr; done)
    | (congr; funext _; congr; funext _; congr; done)

def okc_vextternop___inst0_RELAXED_DOT_ADDS_ok_ (Jnn_1 : Jnn) (M_1 : M) (Jnn_2 : Jnn) (M_2 : M) : Option (vextternop__.inst0 (Jnn_1) (M_1) (Jnn_2) (M_2)) :=
  if (((decide (((4 : Nat) * «$lsizenn1» (Jnn.to_lanetype (Jnn_1))) = «$lsizenn2» (Jnn.to_lanetype (Jnn_2))) && decide («$lsizenn2» (Jnn.to_lanetype (Jnn_2)) = (32 : Nat)))) = true) then some (@vextternop__.inst0.RELAXED_DOT_ADDS (Jnn_1) (M_1) (Jnn_2) (M_2)) else none

theorem okc_vextternop___inst0_RELAXED_DOT_ADDS_ok__eq : @vextternop__.inst0.RELAXED_DOT_ADDS.ok? = okc_vextternop___inst0_RELAXED_DOT_ADDS_ok_ := by
  funext Jnn_1 M_1 Jnn_2 M_2
  unfold vextternop__.inst0.RELAXED_DOT_ADDS.ok? okc_vextternop___inst0_RELAXED_DOT_ADDS_ok_
  first
    | rfl
    | (congr; done)
    | (congr; funext _; congr; done)
    | (congr; funext _; congr; funext _; congr; done)

def okc_vextunop___inst0_EXTADD_PAIRWISE_ok_ (Jnn_1 : Jnn) (M_1 : M) (Jnn_2 : Jnn) (M_2 : M) (a : sx) : Option (vextunop__.inst0 (Jnn_1) (M_1) (Jnn_2) (M_2)) :=
  if (((decide ((16 : Nat) ≤ ((2 : Nat) * «$lsizenn1» (Jnn.to_lanetype (Jnn_1)))) && (decide (((2 : Nat) * «$lsizenn1» (Jnn.to_lanetype (Jnn_1))) = «$lsizenn2» (Jnn.to_lanetype (Jnn_2))) && decide («$lsizenn2» (Jnn.to_lanetype (Jnn_2)) ≤ (32 : Nat))))) = true) then some (@vextunop__.inst0.EXTADD_PAIRWISE (Jnn_1) (M_1) (Jnn_2) (M_2) (a)) else none

theorem okc_vextunop___inst0_EXTADD_PAIRWISE_ok__eq : @vextunop__.inst0.EXTADD_PAIRWISE.ok? = okc_vextunop___inst0_EXTADD_PAIRWISE_ok_ := by
  funext Jnn_1 M_1 Jnn_2 M_2 a
  unfold vextunop__.inst0.EXTADD_PAIRWISE.ok? okc_vextunop___inst0_EXTADD_PAIRWISE_ok_
  first
    | rfl
    | (congr; done)
    | (congr; funext _; congr; done)
    | (congr; funext _; congr; funext _; congr; done)

def okc_vloadop__ZERO_ok_ (vectype' : vectype) (sz' : sz) : Option (vloadop_ (vectype')) :=
  if ((decide (((match sz' with | sz.«%» x0 => x0)) ≥ (32 : Nat))) = true) then some (@vloadop_.ZERO (vectype') (sz')) else none

theorem okc_vloadop__ZERO_ok__eq : @vloadop_.ZERO.ok? = okc_vloadop__ZERO_ok_ := by
  funext vectype' sz'
  unfold vloadop_.ZERO.ok? okc_vloadop__ZERO_ok_
  first
    | rfl
    | (congr; done)
    | (congr; funext _; congr; done)
    | (congr; funext _; congr; funext _; congr; done)

def okc_vloadop__SHAPE_X____ok_ (vectype' : vectype) (sz' : sz) (M' : M) (sx' : sx) : Option (vloadop_ (vectype')) :=
  if (((((ratDiv (((«$vsize» (vectype') : Nat) : Rat)) ((((2 : Nat) : Nat) : Rat))) >>= fun v1199 => some (v1199)) >>= fun v1200 => some (decide ((((((match sz' with | sz.«%» x0 => x0)) * ((match M' with | dim.«%» x0 => x0))) : Nat) : Rat) = v1200))) >>= fun v1201 => some ((v1201 && decide (((match M' with | dim.«%» x0 => x0)) > (1 : Nat))))) = some true) then some (@vloadop_.«SHAPE%X%_%» (vectype') (sz') (M') (sx')) else none

theorem okc_vloadop__SHAPE_X____ok__eq : @vloadop_.«SHAPE%X%_%».ok? = okc_vloadop__SHAPE_X____ok_ := by
  funext vectype' sz' M' sx'
  unfold vloadop_.«SHAPE%X%_%».ok? okc_vloadop__SHAPE_X____ok_
  first
    | rfl
    | (congr; done)
    | (congr; funext _; congr; done)
    | (congr; funext _; congr; funext _; congr; done)

def okc_vrelop__inst0_GE_ok_ (Jnn' : Jnn) (M' : M) (sx' : sx) : Option (vrelop_.inst0 (Jnn') (M')) :=
  if (((decide («$lsizenn» (Jnn.to_lanetype (Jnn')) ≠ (64 : Nat)) || decide (sx' = @sx.S))) = true) then some (@vrelop_.inst0.GE (Jnn') (M') (sx')) else none

theorem okc_vrelop__inst0_GE_ok__eq : @vrelop_.inst0.GE.ok? = okc_vrelop__inst0_GE_ok_ := by
  funext Jnn' M' sx'
  unfold vrelop_.inst0.GE.ok? okc_vrelop__inst0_GE_ok_
  first
    | rfl
    | (congr; done)
    | (congr; funext _; congr; done)
    | (congr; funext _; congr; funext _; congr; done)

def okc_vrelop__inst0_GT_ok_ (Jnn' : Jnn) (M' : M) (sx' : sx) : Option (vrelop_.inst0 (Jnn') (M')) :=
  if (((decide («$lsizenn» (Jnn.to_lanetype (Jnn')) ≠ (64 : Nat)) || decide (sx' = @sx.S))) = true) then some (@vrelop_.inst0.GT (Jnn') (M') (sx')) else none

theorem okc_vrelop__inst0_GT_ok__eq : @vrelop_.inst0.GT.ok? = okc_vrelop__inst0_GT_ok_ := by
  funext Jnn' M' sx'
  unfold vrelop_.inst0.GT.ok? okc_vrelop__inst0_GT_ok_
  first
    | rfl
    | (congr; done)
    | (congr; funext _; congr; done)
    | (congr; funext _; congr; funext _; congr; done)

def okc_vrelop__inst0_LE_ok_ (Jnn' : Jnn) (M' : M) (sx' : sx) : Option (vrelop_.inst0 (Jnn') (M')) :=
  if (((decide («$lsizenn» (Jnn.to_lanetype (Jnn')) ≠ (64 : Nat)) || decide (sx' = @sx.S))) = true) then some (@vrelop_.inst0.LE (Jnn') (M') (sx')) else none

theorem okc_vrelop__inst0_LE_ok__eq : @vrelop_.inst0.LE.ok? = okc_vrelop__inst0_LE_ok_ := by
  funext Jnn' M' sx'
  unfold vrelop_.inst0.LE.ok? okc_vrelop__inst0_LE_ok_
  first
    | rfl
    | (congr; done)
    | (congr; funext _; congr; done)
    | (congr; funext _; congr; funext _; congr; done)

def okc_vrelop__inst0_LT_ok_ (Jnn' : Jnn) (M' : M) (sx' : sx) : Option (vrelop_.inst0 (Jnn') (M')) :=
  if (((decide («$lsizenn» (Jnn.to_lanetype (Jnn')) ≠ (64 : Nat)) || decide (sx' = @sx.S))) = true) then some (@vrelop_.inst0.LT (Jnn') (M') (sx')) else none

theorem okc_vrelop__inst0_LT_ok__eq : @vrelop_.inst0.LT.ok? = okc_vrelop__inst0_LT_ok_ := by
  funext Jnn' M' sx'
  unfold vrelop_.inst0.LT.ok? okc_vrelop__inst0_LT_ok_
  first
    | rfl
    | (congr; done)
    | (congr; funext _; congr; done)
    | (congr; funext _; congr; funext _; congr; done)

def okc_vunop__inst0_POPCNT_ok_ (Jnn' : Jnn) (M' : M) : Option (vunop_.inst0 (Jnn') (M')) :=
  if ((decide («$lsizenn» (Jnn.to_lanetype (Jnn')) = (8 : Nat))) = true) then some (@vunop_.inst0.POPCNT (Jnn') (M')) else none

theorem okc_vunop__inst0_POPCNT_ok__eq : @vunop_.inst0.POPCNT.ok? = okc_vunop__inst0_POPCNT_ok_ := by
  funext Jnn' M'
  unfold vunop_.inst0.POPCNT.ok? okc_vunop__inst0_POPCNT_ok_
  first
    | rfl
    | (congr; done)
    | (congr; funext _; congr; done)
    | (congr; funext _; congr; funext _; congr; done)

end
end Jeongbon.Decode
