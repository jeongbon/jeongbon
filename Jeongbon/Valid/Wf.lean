import Jeongbon.Valid.Utf8

set_option match.ignoreUnusedAlts true
set_option maxHeartbeats 2000000

/-! # 적격성 판정 (gen/wfgen.py가 생성, 무신뢰) -/

namespace Jeongbon.Valid
open Jeongbon.Wasm

noncomputable section

theorem andT {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by simpa using h

theorem allL {α : Type} {xs : List α} {B : α → Bool} {Q : α → Prop} (hB : ∀ v, B v = true → Q v)
    (h : xs.all B = true) : ∀ v ∈ xs, Q v := fun v hv => hB v (List.all_eq_true.mp h v hv)

def optB {α : Type} (o : Option α) (B : α → Bool) : Bool := match o with | some v => B v | none => true

theorem optAll {α : Type} {o : Option α} {B : α → Bool} {Q : α → Prop} (hB : ∀ v, B v = true → Q v)
    (h : optB o B = true) : ∀ v, o = some v → Q v := by
  intro v e; subst e; exact hB v h

/-- 명세의 `decide`는 고전 판정을 쓴다. 계산 가능한 판정으로 바꾼다. -/
theorem decide_to_cls {p : Prop} (i : Decidable p) : @decide p i = @decide p (Classical.propDecidable p) := by
  rw [Subsingleton.elim i (Classical.propDecidable p)]

def isJnn : lanetype → Bool
  | .I32 | .I64 | .I8 | .I16 => true
  | _ => false

theorem isJnn_sound {l : lanetype} (h : isJnn l = true) : ∃ J, l = Jnn.to_lanetype J := by
  cases l <;> simp [isJnn] at h
  · exact ⟨.I32, rfl⟩
  · exact ⟨.I64, rfl⟩
  · exact ⟨.I8, rfl⟩
  · exact ⟨.I16, rfl⟩

def wfB_bit  : bit → Bool
  | @bit.«%» i => decide (((decide (i = (0 : Nat)) || decide (i = (1 : Nat)))) = true)

theorem wfB_bit_sound  : ∀ {x : bit}, wfB_bit  x = true → bit.wf  x
  | @bit.«%» i, h => by
    simp only [wfB_bit] at h
    have h0 := h
    exact bit.wf.«%» (by have hh := of_decide_eq_true h0; (try simp only [decide_to_cls] at hh ⊢); exact hh)

def wfB_byte  : byte → Bool
  | @byte.«%» i => decide (((decide (i ≥ (0 : Nat)) && decide (i ≤ (255 : Nat)))) = true)

theorem wfB_byte_sound  : ∀ {x : byte}, wfB_byte  x = true → byte.wf  x
  | @byte.«%» i, h => by
    simp only [wfB_byte] at h
    have h0 := h
    exact byte.wf.«%» (by have hh := of_decide_eq_true h0; (try simp only [decide_to_cls] at hh ⊢); exact hh)

def wfB_uN (N' : N) : uN (N') → Bool
  | @uN.«%» _ i => decide (((((intToNat ((((((2 : Nat) ^ N') : Nat) : Int) - (((1 : Nat) : Nat) : Int)))) >>= fun v87 => some (v87)) >>= fun v88 => some (decide (i ≤ v88))) >>= fun v89 => some ((decide (i ≥ (0 : Nat)) && v89))) = some true)

theorem wfB_uN_sound {N' : N} : ∀ {x : uN (N')}, wfB_uN N' x = true → uN.wf N' x
  | @uN.«%» _ i, h => by
    simp only [wfB_uN] at h
    have h0 := h
    exact uN.wf.«%» (by have hh := of_decide_eq_true h0; (try simp only [decide_to_cls] at hh ⊢); exact hh)

def wfB_sN (N' : N) : sN (N') → Bool
  | @sN.«%» _ i => decide ((((((((((intToNat ((((N' : Nat) : Int) - (((1 : Nat) : Nat) : Int)))) >>= fun v113 => some (((2 : Nat) ^ v113))) >>= fun v114 => some (((v114 : Nat) : Int))) >>= fun v115 => some ((-(v115)))) >>= fun v116 => some (v116)) >>= fun v117 => some (decide (i ≥ v117))) >>= fun v118 => some ((v118 && decide (i ≤ (-((((1 : Nat) : Nat) : Int))))))) >>= fun v119 => some ((v119 || decide (i = (((0 : Nat) : Nat) : Int))))) >>= fun v120 => ((((((((intToNat ((((N' : Nat) : Int) - (((1 : Nat) : Nat) : Int)))) >>= fun v106 => some (((2 : Nat) ^ v106))) >>= fun v107 => some (((v107 : Nat) : Int))) >>= fun v108 => some (v108)) >>= fun v109 => some ((v109 - (((1 : Nat) : Nat) : Int)))) >>= fun v110 => some (v110)) >>= fun v111 => some (decide (i ≤ v111))) >>= fun v112 => some ((decide (i ≥ (((1 : Nat) : Nat) : Int)) && v112))) >>= fun v121 => some ((v120 || v121))) = some true)

theorem wfB_sN_sound {N' : N} : ∀ {x : sN (N')}, wfB_sN N' x = true → sN.wf N' x
  | @sN.«%» _ i, h => by
    simp only [wfB_sN] at h
    have h0 := h
    exact sN.wf.«%» (by have hh := of_decide_eq_true h0; (try simp only [decide_to_cls] at hh ⊢); exact hh)

def wfB_iN (N' : N) (x : iN (N')) : Bool := (wfB_uN (N') (x))

theorem wfB_iN_sound {N' : N} {x : iN (N')} (h : wfB_iN N' x = true) : iN.wf N' x := by
  unfold wfB_iN at h
  exact (wfB_uN_sound h)

def wfB_u8  (x : u8) : Bool := (wfB_uN ((8 : Nat)) (x))

theorem wfB_u8_sound  {x : u8} (h : wfB_u8  x = true) : u8.wf  x := by
  unfold wfB_u8 at h
  exact (wfB_uN_sound h)

def wfB_u16  (x : u16) : Bool := (wfB_uN ((16 : Nat)) (x))

theorem wfB_u16_sound  {x : u16} (h : wfB_u16  x = true) : u16.wf  x := by
  unfold wfB_u16 at h
  exact (wfB_uN_sound h)

def wfB_u31  (x : u31) : Bool := (wfB_uN ((31 : Nat)) (x))

theorem wfB_u31_sound  {x : u31} (h : wfB_u31  x = true) : u31.wf  x := by
  unfold wfB_u31 at h
  exact (wfB_uN_sound h)

def wfB_u32  (x : u32) : Bool := (wfB_uN ((32 : Nat)) (x))

theorem wfB_u32_sound  {x : u32} (h : wfB_u32  x = true) : u32.wf  x := by
  unfold wfB_u32 at h
  exact (wfB_uN_sound h)

def wfB_u64  (x : u64) : Bool := (wfB_uN ((64 : Nat)) (x))

theorem wfB_u64_sound  {x : u64} (h : wfB_u64  x = true) : u64.wf  x := by
  unfold wfB_u64 at h
  exact (wfB_uN_sound h)

def wfB_s33  (x : s33) : Bool := (wfB_sN ((33 : Nat)) (x))

theorem wfB_s33_sound  {x : s33} (h : wfB_s33  x = true) : s33.wf  x := by
  unfold wfB_s33 at h
  exact (wfB_sN_sound h)

def wfB_i32  (x : i32) : Bool := (wfB_iN ((32 : Nat)) (x))

theorem wfB_i32_sound  {x : i32} (h : wfB_i32  x = true) : i32.wf  x := by
  unfold wfB_i32 at h
  exact (wfB_iN_sound h)

def wfB_i64  (x : i64) : Bool := (wfB_iN ((64 : Nat)) (x))

theorem wfB_i64_sound  {x : i64} (h : wfB_i64  x = true) : i64.wf  x := by
  unfold wfB_i64 at h
  exact (wfB_iN_sound h)

def wfB_i128  (x : i128) : Bool := (wfB_iN ((128 : Nat)) (x))

theorem wfB_i128_sound  {x : i128} (h : wfB_i128  x = true) : i128.wf  x := by
  unfold wfB_i128 at h
  exact (wfB_iN_sound h)

def wfB_fNmag (N' : N) : fNmag (N') → Bool
  | @fNmag.NORM _ m' exp' => decide ((((((«$M» (N')) >>= fun v181 => some (((2 : Nat) ^ v181))) >>= fun v182 => some (v182)) >>= fun v183 => some (decide (m' < v183))) >>= fun v184 => (((((((((«$E» (N')) >>= fun v172 => some (((v172 : Nat) : Int))) >>= fun v173 => some ((v173 - (((1 : Nat) : Nat) : Int)))) >>= fun v174 => intToNat (v174)) >>= fun v175 => some (((2 : Nat) ^ v175))) >>= fun v176 => some (((v176 : Nat) : Int))) >>= fun v177 => some (((((2 : Nat) : Nat) : Int) - v177))) >>= fun v178 => some (decide (v178 ≤ exp'))) >>= fun v179 => (((((((((«$E» (N')) >>= fun v164 => some (((v164 : Nat) : Int))) >>= fun v165 => some ((v165 - (((1 : Nat) : Nat) : Int)))) >>= fun v166 => intToNat (v166)) >>= fun v167 => some (((2 : Nat) ^ v167))) >>= fun v168 => some (((v168 : Nat) : Int))) >>= fun v169 => some ((v169 - (((1 : Nat) : Nat) : Int)))) >>= fun v170 => some (v170)) >>= fun v171 => some (decide (exp' ≤ v171))) >>= fun v180 => some ((v179 && v180))) >>= fun v185 => some ((v184 && v185))) = some true)
  | @fNmag.SUBNORM _ m' => (match (((«$E» N') >>= fun e => intToNat (((e : Nat) : Int) - 1)) >>= fun k => some ((((2 : Nat) : Nat) : Int) - (((2 ^ k : Nat) : Nat) : Int))) with | some c => decide (((((((«$M» (N')) >>= fun v193 => some (((2 : Nat) ^ v193))) >>= fun v194 => some (v194)) >>= fun v195 => some (decide (m' < v195))) >>= fun v196 => ((((((((«$E» (N')) >>= fun v186 => some (((v186 : Nat) : Int))) >>= fun v187 => some ((v187 - (((1 : Nat) : Nat) : Int)))) >>= fun v188 => intToNat (v188)) >>= fun v189 => some (((2 : Nat) ^ v189))) >>= fun v190 => some (((v190 : Nat) : Int))) >>= fun v191 => some (((((2 : Nat) : Nat) : Int) - v191))) >>= fun v192 => some (decide (v192 = c))) >>= fun v197 => some ((v196 && v197))) = some true)) | none => false)
  | @fNmag.INF _ => true
  | @fNmag.NAN _ m' => decide ((((((«$M» (N')) >>= fun v198 => some (((2 : Nat) ^ v198))) >>= fun v199 => some (v199)) >>= fun v200 => some (decide (m' < v200))) >>= fun v201 => some ((decide ((1 : Nat) ≤ m') && v201))) = some true)

theorem wfB_fNmag_sound {N' : N} : ∀ {x : fNmag (N')}, wfB_fNmag N' x = true → fNmag.wf N' x
  | @fNmag.NORM _ m' exp', h => by
    simp only [wfB_fNmag] at h
    have h0 := h
    exact fNmag.wf.NORM (by have hh := of_decide_eq_true h0; (try simp only [decide_to_cls] at hh ⊢); exact hh)
  | @fNmag.SUBNORM _ m', h => by
    simp only [wfB_fNmag] at h
    have h0 := h
    exact fNmag.wf.SUBNORM (by revert h0; split <;> intro h0 <;> first | exact absurd h0 Bool.false_ne_true | exact ⟨_, of_decide_eq_true h0⟩)
  | @fNmag.INF _, h => by
    simp only [wfB_fNmag] at h
    exact fNmag.wf.INF 
  | @fNmag.NAN _ m', h => by
    simp only [wfB_fNmag] at h
    have h0 := h
    exact fNmag.wf.NAN (by have hh := of_decide_eq_true h0; (try simp only [decide_to_cls] at hh ⊢); exact hh)

def wfB_fN (N' : N) : fN (N') → Bool
  | @fN.POS _ a => (wfB_fNmag (N') (a))
  | @fN.NEG _ a => (wfB_fNmag (N') (a))

theorem wfB_fN_sound {N' : N} : ∀ {x : fN (N')}, wfB_fN N' x = true → fN.wf N' x
  | @fN.POS _ a, h => by
    simp only [wfB_fN] at h
    have h0 := h
    exact fN.wf.POS (wfB_fNmag_sound h0)
  | @fN.NEG _ a, h => by
    simp only [wfB_fN] at h
    have h0 := h
    exact fN.wf.NEG (wfB_fNmag_sound h0)

def wfB_f32  (x : f32) : Bool := (wfB_fN ((32 : Nat)) (x))

theorem wfB_f32_sound  {x : f32} (h : wfB_f32  x = true) : f32.wf  x := by
  unfold wfB_f32 at h
  exact (wfB_fN_sound h)

def wfB_f64  (x : f64) : Bool := (wfB_fN ((64 : Nat)) (x))

theorem wfB_f64_sound  {x : f64} (h : wfB_f64  x = true) : f64.wf  x := by
  unfold wfB_f64 at h
  exact (wfB_fN_sound h)

def wfB_vN (N' : N) (x : vN (N')) : Bool := (wfB_uN (N') (x))

theorem wfB_vN_sound {N' : N} {x : vN (N')} (h : wfB_vN N' x = true) : vN.wf N' x := by
  unfold wfB_vN at h
  exact (wfB_uN_sound h)

def wfB_v128  (x : v128) : Bool := (wfB_vN ((128 : Nat)) (x))

theorem wfB_v128_sound  {x : v128} (h : wfB_v128  x = true) : v128.wf  x := by
  unfold wfB_v128 at h
  exact (wfB_vN_sound h)

def wfB_list (X : Type) : list (X) → Bool
  | @list.«%» _ «X*» => decide ((decide (List.length («X*») < ((2 : Nat) ^ (32 : Nat)))) = true)

theorem wfB_list_sound {X : Type} : ∀ {x : list (X)}, wfB_list X x = true → list.wf X x
  | @list.«%» _ «X*», h => by
    simp only [wfB_list] at h
    have h0 := h
    exact list.wf.«%» (by have hh := of_decide_eq_true h0; (try simp only [decide_to_cls] at hh ⊢); exact hh)

def wfB_char  : char → Bool
  | @char.«%» i => decide ((((decide (i ≥ (0 : Nat)) && decide (i ≤ (55295 : Nat))) || (decide (i ≥ (57344 : Nat)) && decide (i ≤ (1114111 : Nat))))) = true)

theorem wfB_char_sound  : ∀ {x : char}, wfB_char  x = true → char.wf  x
  | @char.«%» i, h => by
    simp only [wfB_char] at h
    have h0 := h
    exact char.wf.«%» (by have hh := of_decide_eq_true h0; (try simp only [decide_to_cls] at hh ⊢); exact hh)

def wfB_name  : name → Bool
  | @name.«%» «char*» => «char*».all wfB_char && decide ((«char*».map utf8Len).sum < 2 ^ 32)

theorem wfB_name_sound  : ∀ {x : name}, wfB_name  x = true → name.wf  x
  | @name.«%» «char*», h => by
    simp only [wfB_name] at h
    obtain ⟨h0, h1⟩ := andT h
    have hall := allL (fun v hv => wfB_char_sound hv) h0
    refine name.wf.«%» hall ?_
    rw [utf8_len hall]
    simpa using of_decide_eq_true h1

def wfB_idx  (x : idx) : Bool := (wfB_u32 (x))

theorem wfB_idx_sound  {x : idx} (h : wfB_idx  x = true) : idx.wf  x := by
  unfold wfB_idx at h
  exact (wfB_u32_sound h)

def wfB_laneidx  (x : laneidx) : Bool := (wfB_u8 (x))

theorem wfB_laneidx_sound  {x : laneidx} (h : wfB_laneidx  x = true) : laneidx.wf  x := by
  unfold wfB_laneidx at h
  exact (wfB_u8_sound h)

def wfB_typeidx  (x : typeidx) : Bool := (wfB_idx (x))

theorem wfB_typeidx_sound  {x : typeidx} (h : wfB_typeidx  x = true) : typeidx.wf  x := by
  unfold wfB_typeidx at h
  exact (wfB_idx_sound h)

def wfB_funcidx  (x : funcidx) : Bool := (wfB_idx (x))

theorem wfB_funcidx_sound  {x : funcidx} (h : wfB_funcidx  x = true) : funcidx.wf  x := by
  unfold wfB_funcidx at h
  exact (wfB_idx_sound h)

def wfB_globalidx  (x : globalidx) : Bool := (wfB_idx (x))

theorem wfB_globalidx_sound  {x : globalidx} (h : wfB_globalidx  x = true) : globalidx.wf  x := by
  unfold wfB_globalidx at h
  exact (wfB_idx_sound h)

def wfB_tableidx  (x : tableidx) : Bool := (wfB_idx (x))

theorem wfB_tableidx_sound  {x : tableidx} (h : wfB_tableidx  x = true) : tableidx.wf  x := by
  unfold wfB_tableidx at h
  exact (wfB_idx_sound h)

def wfB_memidx  (x : memidx) : Bool := (wfB_idx (x))

theorem wfB_memidx_sound  {x : memidx} (h : wfB_memidx  x = true) : memidx.wf  x := by
  unfold wfB_memidx at h
  exact (wfB_idx_sound h)

def wfB_tagidx  (x : tagidx) : Bool := (wfB_idx (x))

theorem wfB_tagidx_sound  {x : tagidx} (h : wfB_tagidx  x = true) : tagidx.wf  x := by
  unfold wfB_tagidx at h
  exact (wfB_idx_sound h)

def wfB_elemidx  (x : elemidx) : Bool := (wfB_idx (x))

theorem wfB_elemidx_sound  {x : elemidx} (h : wfB_elemidx  x = true) : elemidx.wf  x := by
  unfold wfB_elemidx at h
  exact (wfB_idx_sound h)

def wfB_dataidx  (x : dataidx) : Bool := (wfB_idx (x))

theorem wfB_dataidx_sound  {x : dataidx} (h : wfB_dataidx  x = true) : dataidx.wf  x := by
  unfold wfB_dataidx at h
  exact (wfB_idx_sound h)

def wfB_labelidx  (x : labelidx) : Bool := (wfB_idx (x))

theorem wfB_labelidx_sound  {x : labelidx} (h : wfB_labelidx  x = true) : labelidx.wf  x := by
  unfold wfB_labelidx at h
  exact (wfB_idx_sound h)

def wfB_localidx  (x : localidx) : Bool := (wfB_idx (x))

theorem wfB_localidx_sound  {x : localidx} (h : wfB_localidx  x = true) : localidx.wf  x := by
  unfold wfB_localidx at h
  exact (wfB_idx_sound h)

def wfB_fieldidx  (x : fieldidx) : Bool := (wfB_idx (x))

theorem wfB_fieldidx_sound  {x : fieldidx} (h : wfB_fieldidx  x = true) : fieldidx.wf  x := by
  unfold wfB_fieldidx at h
  exact (wfB_idx_sound h)

def wfB_externidx  : externidx → Bool
  | @externidx.FUNC a => (wfB_funcidx (a))
  | @externidx.GLOBAL a => (wfB_globalidx (a))
  | @externidx.TABLE a => (wfB_tableidx (a))
  | @externidx.MEM a => (wfB_memidx (a))
  | @externidx.TAG a => (wfB_tagidx (a))

theorem wfB_externidx_sound  : ∀ {x : externidx}, wfB_externidx  x = true → externidx.wf  x
  | @externidx.FUNC a, h => by
    simp only [wfB_externidx] at h
    have h0 := h
    exact externidx.wf.FUNC (wfB_funcidx_sound h0)
  | @externidx.GLOBAL a, h => by
    simp only [wfB_externidx] at h
    have h0 := h
    exact externidx.wf.GLOBAL (wfB_globalidx_sound h0)
  | @externidx.TABLE a, h => by
    simp only [wfB_externidx] at h
    have h0 := h
    exact externidx.wf.TABLE (wfB_tableidx_sound h0)
  | @externidx.MEM a, h => by
    simp only [wfB_externidx] at h
    have h0 := h
    exact externidx.wf.MEM (wfB_memidx_sound h0)
  | @externidx.TAG a, h => by
    simp only [wfB_externidx] at h
    have h0 := h
    exact externidx.wf.TAG (wfB_tagidx_sound h0)

def wfB_free  : free → Bool
  | @free.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 => ((f0).all (fun v331 => (wfB_typeidx (v331))) && ((f1).all (fun v332 => (wfB_funcidx (v332))) && ((f2).all (fun v333 => (wfB_globalidx (v333))) && ((f3).all (fun v334 => (wfB_tableidx (v334))) && ((f4).all (fun v335 => (wfB_memidx (v335))) && ((f5).all (fun v336 => (wfB_elemidx (v336))) && ((f6).all (fun v337 => (wfB_dataidx (v337))) && ((f7).all (fun v338 => (wfB_localidx (v338))) && ((f8).all (fun v339 => (wfB_labelidx (v339))) && (f9).all (fun v340 => (wfB_tagidx (v340))))))))))))

theorem wfB_free_sound  : ∀ {x : free}, wfB_free  x = true → free.wf  x
  | @free.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9, h => by
    simp only [wfB_free] at h
    obtain ⟨h0, h⟩ := andT h
    obtain ⟨h1, h⟩ := andT h
    obtain ⟨h2, h⟩ := andT h
    obtain ⟨h3, h⟩ := andT h
    obtain ⟨h4, h⟩ := andT h
    obtain ⟨h5, h⟩ := andT h
    obtain ⟨h6, h⟩ := andT h
    obtain ⟨h7, h⟩ := andT h
    obtain ⟨h8, h⟩ := andT h
    have h9 := h
    exact free.wf.mk (allL (fun v331 hv2 => (wfB_typeidx_sound hv2)) h0) (allL (fun v332 hv2 => (wfB_funcidx_sound hv2)) h1) (allL (fun v333 hv2 => (wfB_globalidx_sound hv2)) h2) (allL (fun v334 hv2 => (wfB_tableidx_sound hv2)) h3) (allL (fun v335 hv2 => (wfB_memidx_sound hv2)) h4) (allL (fun v336 hv2 => (wfB_elemidx_sound hv2)) h5) (allL (fun v337 hv2 => (wfB_dataidx_sound hv2)) h6) (allL (fun v338 hv2 => (wfB_localidx_sound hv2)) h7) (allL (fun v339 hv2 => (wfB_labelidx_sound hv2)) h8) (allL (fun v340 hv2 => (wfB_tagidx_sound hv2)) h9)

mutual
def wfB_typeuse  : typeuse → Bool
  | @typeuse._IDX a => (wfB_typeidx (a))
  | @typeuse._DEF rectype' n' => (wfB_rectype (rectype'))
  | @typeuse.REC a => true
termination_by structural x => x

def wfB_heaptype  : heaptype → Bool
  | @heaptype.ANY => true
  | @heaptype.EQ => true
  | @heaptype.I31 => true
  | @heaptype.STRUCT => true
  | @heaptype.ARRAY => true
  | @heaptype.NONE => true
  | @heaptype.FUNC => true
  | @heaptype.NOFUNC => true
  | @heaptype.EXN => true
  | @heaptype.NOEXN => true
  | @heaptype.EXTERN => true
  | @heaptype.NOEXTERN => true
  | @heaptype.BOT => true
  | @heaptype._IDX a => (wfB_typeidx (a))
  | @heaptype._DEF rectype' n' => (wfB_rectype (rectype'))
  | @heaptype.REC a => true
termination_by structural x => x

def wfB_valtype  : valtype → Bool
  | @valtype.I32 => true
  | @valtype.I64 => true
  | @valtype.F32 => true
  | @valtype.F64 => true
  | @valtype.V128 => true
  | @valtype.REF «null?» heaptype' => (wfB_heaptype (heaptype'))
  | @valtype.BOT => true
termination_by structural x => x

def wfB_storagetype  : storagetype → Bool
  | @storagetype.I32 => true
  | @storagetype.I64 => true
  | @storagetype.F32 => true
  | @storagetype.F64 => true
  | @storagetype.V128 => true
  | @storagetype.REF «null?» heaptype' => (wfB_heaptype (heaptype'))
  | @storagetype.BOT => true
  | @storagetype.I8 => true
  | @storagetype.I16 => true
termination_by structural x => x

def wfB_fieldtype  : fieldtype → Bool
  | @fieldtype.«%%» «mut?» storagetype' => (wfB_storagetype (storagetype'))
termination_by structural x => x

def wfB_comptype  : comptype → Bool
  | @comptype.STRUCT a => (wfB_list (fieldtype) (a))
  | @comptype.ARRAY a => (wfB_fieldtype (a))
  | @comptype.«FUNC%->%» resulttype' resulttype'' => ((wfB_list (valtype) (resulttype')) && (wfB_list (valtype) (resulttype'')))
termination_by structural x => x

def wfB_subtype  : subtype → Bool
  | @subtype.SUB «final?» «typeuse*» comptype' => ((wfB_typeuse_list «typeuse*») && (wfB_comptype (comptype')))
termination_by structural x => x

def wfB_rectype  : rectype → Bool
  | @rectype.REC a => (wfB_list (subtype) (a))
termination_by structural x => x

def wfB_typeuse_list : List typeuse → Bool
  | [] => true
  | x :: xs => wfB_typeuse x && wfB_typeuse_list xs
termination_by structural x => x

end

mutual
theorem wfB_typeuse_sound  : ∀ {x : typeuse}, wfB_typeuse  x = true → typeuse.wf  x
  | @typeuse._IDX a, h => by
    simp only [wfB_typeuse] at h
    have h0 := h
    exact typeuse.wf._IDX (wfB_typeidx_sound h0)
  | @typeuse._DEF rectype' n', h => by
    simp only [wfB_typeuse] at h
    have h0 := h
    exact typeuse.wf._DEF (wfB_rectype_sound h0)
  | @typeuse.REC a, h => by
    simp only [wfB_typeuse] at h
    exact typeuse.wf.REC 
termination_by structural x => x

theorem wfB_heaptype_sound  : ∀ {x : heaptype}, wfB_heaptype  x = true → heaptype.wf  x
  | @heaptype.ANY, h => by
    simp only [wfB_heaptype] at h
    exact heaptype.wf.ANY 
  | @heaptype.EQ, h => by
    simp only [wfB_heaptype] at h
    exact heaptype.wf.EQ 
  | @heaptype.I31, h => by
    simp only [wfB_heaptype] at h
    exact heaptype.wf.I31 
  | @heaptype.STRUCT, h => by
    simp only [wfB_heaptype] at h
    exact heaptype.wf.STRUCT 
  | @heaptype.ARRAY, h => by
    simp only [wfB_heaptype] at h
    exact heaptype.wf.ARRAY 
  | @heaptype.NONE, h => by
    simp only [wfB_heaptype] at h
    exact heaptype.wf.NONE 
  | @heaptype.FUNC, h => by
    simp only [wfB_heaptype] at h
    exact heaptype.wf.FUNC 
  | @heaptype.NOFUNC, h => by
    simp only [wfB_heaptype] at h
    exact heaptype.wf.NOFUNC 
  | @heaptype.EXN, h => by
    simp only [wfB_heaptype] at h
    exact heaptype.wf.EXN 
  | @heaptype.NOEXN, h => by
    simp only [wfB_heaptype] at h
    exact heaptype.wf.NOEXN 
  | @heaptype.EXTERN, h => by
    simp only [wfB_heaptype] at h
    exact heaptype.wf.EXTERN 
  | @heaptype.NOEXTERN, h => by
    simp only [wfB_heaptype] at h
    exact heaptype.wf.NOEXTERN 
  | @heaptype.BOT, h => by
    simp only [wfB_heaptype] at h
    exact heaptype.wf.BOT 
  | @heaptype._IDX a, h => by
    simp only [wfB_heaptype] at h
    have h0 := h
    exact heaptype.wf._IDX (wfB_typeidx_sound h0)
  | @heaptype._DEF rectype' n', h => by
    simp only [wfB_heaptype] at h
    have h0 := h
    exact heaptype.wf._DEF (wfB_rectype_sound h0)
  | @heaptype.REC a, h => by
    simp only [wfB_heaptype] at h
    exact heaptype.wf.REC 
termination_by structural x => x

theorem wfB_valtype_sound  : ∀ {x : valtype}, wfB_valtype  x = true → valtype.wf  x
  | @valtype.I32, h => by
    simp only [wfB_valtype] at h
    exact valtype.wf.I32 
  | @valtype.I64, h => by
    simp only [wfB_valtype] at h
    exact valtype.wf.I64 
  | @valtype.F32, h => by
    simp only [wfB_valtype] at h
    exact valtype.wf.F32 
  | @valtype.F64, h => by
    simp only [wfB_valtype] at h
    exact valtype.wf.F64 
  | @valtype.V128, h => by
    simp only [wfB_valtype] at h
    exact valtype.wf.V128 
  | @valtype.REF «null?» heaptype', h => by
    simp only [wfB_valtype] at h
    have h0 := h
    exact valtype.wf.REF (wfB_heaptype_sound h0)
  | @valtype.BOT, h => by
    simp only [wfB_valtype] at h
    exact valtype.wf.BOT 
termination_by structural x => x

theorem wfB_storagetype_sound  : ∀ {x : storagetype}, wfB_storagetype  x = true → storagetype.wf  x
  | @storagetype.I32, h => by
    simp only [wfB_storagetype] at h
    exact storagetype.wf.I32 
  | @storagetype.I64, h => by
    simp only [wfB_storagetype] at h
    exact storagetype.wf.I64 
  | @storagetype.F32, h => by
    simp only [wfB_storagetype] at h
    exact storagetype.wf.F32 
  | @storagetype.F64, h => by
    simp only [wfB_storagetype] at h
    exact storagetype.wf.F64 
  | @storagetype.V128, h => by
    simp only [wfB_storagetype] at h
    exact storagetype.wf.V128 
  | @storagetype.REF «null?» heaptype', h => by
    simp only [wfB_storagetype] at h
    have h0 := h
    exact storagetype.wf.REF (wfB_heaptype_sound h0)
  | @storagetype.BOT, h => by
    simp only [wfB_storagetype] at h
    exact storagetype.wf.BOT 
  | @storagetype.I8, h => by
    simp only [wfB_storagetype] at h
    exact storagetype.wf.I8 
  | @storagetype.I16, h => by
    simp only [wfB_storagetype] at h
    exact storagetype.wf.I16 
termination_by structural x => x

theorem wfB_fieldtype_sound  : ∀ {x : fieldtype}, wfB_fieldtype  x = true → fieldtype.wf  x
  | @fieldtype.«%%» «mut?» storagetype', h => by
    simp only [wfB_fieldtype] at h
    have h0 := h
    exact fieldtype.wf.«%%» (wfB_storagetype_sound h0)
termination_by structural x => x

theorem wfB_comptype_sound  : ∀ {x : comptype}, wfB_comptype  x = true → comptype.wf  x
  | @comptype.STRUCT a, h => by
    simp only [wfB_comptype] at h
    have h0 := h
    exact comptype.wf.STRUCT (wfB_list_sound h0)
  | @comptype.ARRAY a, h => by
    simp only [wfB_comptype] at h
    have h0 := h
    exact comptype.wf.ARRAY (wfB_fieldtype_sound h0)
  | @comptype.«FUNC%->%» resulttype' resulttype'', h => by
    simp only [wfB_comptype] at h
    obtain ⟨h0, h⟩ := andT h
    have h1 := h
    exact comptype.wf.«FUNC%->%» (wfB_list_sound h0) (wfB_list_sound h1)
termination_by structural x => x

theorem wfB_subtype_sound  : ∀ {x : subtype}, wfB_subtype  x = true → subtype.wf  x
  | @subtype.SUB «final?» «typeuse*» comptype', h => by
    simp only [wfB_subtype] at h
    obtain ⟨h0, h⟩ := andT h
    have h1 := h
    exact subtype.wf.SUB (wfB_typeuse_list_sound h0) (wfB_comptype_sound h1)
termination_by structural x => x

theorem wfB_rectype_sound  : ∀ {x : rectype}, wfB_rectype  x = true → rectype.wf  x
  | @rectype.REC a, h => by
    simp only [wfB_rectype] at h
    have h0 := h
    exact rectype.wf.REC (wfB_list_sound h0)
termination_by structural x => x

theorem wfB_typeuse_list_sound : ∀ {xs : List typeuse}, wfB_typeuse_list xs = true → ∀ v ∈ xs, typeuse.wf v
  | [], _ => by intro v hv; simp at hv
  | x :: xs, h => by
    rw [wfB_typeuse_list] at h
    obtain ⟨h1, h2⟩ := andT h
    have ih1 := wfB_typeuse_sound h1
    have ih2 := wfB_typeuse_list_sound h2
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact ih1
    · exact ih2 v hv
termination_by structural xs => xs

end

def wfB_resulttype  (x : resulttype) : Bool := (wfB_list (valtype) (x))

theorem wfB_resulttype_sound  {x : resulttype} (h : wfB_resulttype  x = true) : resulttype.wf  x := by
  unfold wfB_resulttype at h
  exact (wfB_list_sound h)

def wfB_deftype  : deftype → Bool
  | @deftype._DEF rectype' n' => (wfB_rectype (rectype'))

theorem wfB_deftype_sound  : ∀ {x : deftype}, wfB_deftype  x = true → deftype.wf  x
  | @deftype._DEF rectype' n', h => by
    simp only [wfB_deftype] at h
    have h0 := h
    exact deftype.wf._DEF (wfB_rectype_sound h0)

def wfB_typevar  : typevar → Bool
  | @typevar._IDX a => (wfB_typeidx (a))
  | @typevar.REC a => true

theorem wfB_typevar_sound  : ∀ {x : typevar}, wfB_typevar  x = true → typevar.wf  x
  | @typevar._IDX a, h => by
    simp only [wfB_typevar] at h
    have h0 := h
    exact typevar.wf._IDX (wfB_typeidx_sound h0)
  | @typevar.REC a, h => by
    simp only [wfB_typevar] at h
    exact typevar.wf.REC 

def wfB_reftype  : reftype → Bool
  | @reftype.REF «null?» heaptype' => (wfB_heaptype (heaptype'))

theorem wfB_reftype_sound  : ∀ {x : reftype}, wfB_reftype  x = true → reftype.wf  x
  | @reftype.REF «null?» heaptype', h => by
    simp only [wfB_reftype] at h
    have h0 := h
    exact reftype.wf.REF (wfB_heaptype_sound h0)

def wfB_limits  : limits → Bool
  | @limits.«[%..%]» u64' «u64?» => ((wfB_u64 (u64')) && (optB «u64?» (fun v344 => (wfB_u64 (v344)))))

theorem wfB_limits_sound  : ∀ {x : limits}, wfB_limits  x = true → limits.wf  x
  | @limits.«[%..%]» u64' «u64?», h => by
    simp only [wfB_limits] at h
    obtain ⟨h0, h⟩ := andT h
    have h1 := h
    exact limits.wf.«[%..%]» (wfB_u64_sound h0) (optAll (fun v344 ho2 => (wfB_u64_sound ho2)) h1)

def wfB_tagtype  (x : tagtype) : Bool := (wfB_typeuse (x))

theorem wfB_tagtype_sound  {x : tagtype} (h : wfB_tagtype  x = true) : tagtype.wf  x := by
  unfold wfB_tagtype at h
  exact (wfB_typeuse_sound h)

def wfB_globaltype  : globaltype → Bool
  | @globaltype.«%%» «mut?» valtype' => (wfB_valtype (valtype'))

theorem wfB_globaltype_sound  : ∀ {x : globaltype}, wfB_globaltype  x = true → globaltype.wf  x
  | @globaltype.«%%» «mut?» valtype', h => by
    simp only [wfB_globaltype] at h
    have h0 := h
    exact globaltype.wf.«%%» (wfB_valtype_sound h0)

def wfB_memtype  : memtype → Bool
  | @memtype.«%%PAGE%» addrtype' limits' share' => (wfB_limits (limits'))

theorem wfB_memtype_sound  : ∀ {x : memtype}, wfB_memtype  x = true → memtype.wf  x
  | @memtype.«%%PAGE%» addrtype' limits' share', h => by
    simp only [wfB_memtype] at h
    have h0 := h
    exact memtype.wf.«%%PAGE%» (wfB_limits_sound h0)

def wfB_tabletype  : tabletype → Bool
  | @tabletype.«%%%» addrtype' limits' reftype' => ((wfB_limits (limits')) && (wfB_reftype (reftype')))

theorem wfB_tabletype_sound  : ∀ {x : tabletype}, wfB_tabletype  x = true → tabletype.wf  x
  | @tabletype.«%%%» addrtype' limits' reftype', h => by
    simp only [wfB_tabletype] at h
    obtain ⟨h0, h⟩ := andT h
    have h1 := h
    exact tabletype.wf.«%%%» (wfB_limits_sound h0) (wfB_reftype_sound h1)

def wfB_elemtype  (x : elemtype) : Bool := (wfB_reftype (x))

theorem wfB_elemtype_sound  {x : elemtype} (h : wfB_elemtype  x = true) : elemtype.wf  x := by
  unfold wfB_elemtype at h
  exact (wfB_reftype_sound h)

def wfB_externtype  : externtype → Bool
  | @externtype.TAG a => (wfB_tagtype (a))
  | @externtype.GLOBAL a => (wfB_globaltype (a))
  | @externtype.MEM a => (wfB_memtype (a))
  | @externtype.TABLE a => (wfB_tabletype (a))
  | @externtype.FUNC a => (wfB_typeuse (a))

theorem wfB_externtype_sound  : ∀ {x : externtype}, wfB_externtype  x = true → externtype.wf  x
  | @externtype.TAG a, h => by
    simp only [wfB_externtype] at h
    have h0 := h
    exact externtype.wf.TAG (wfB_tagtype_sound h0)
  | @externtype.GLOBAL a, h => by
    simp only [wfB_externtype] at h
    have h0 := h
    exact externtype.wf.GLOBAL (wfB_globaltype_sound h0)
  | @externtype.MEM a, h => by
    simp only [wfB_externtype] at h
    have h0 := h
    exact externtype.wf.MEM (wfB_memtype_sound h0)
  | @externtype.TABLE a, h => by
    simp only [wfB_externtype] at h
    have h0 := h
    exact externtype.wf.TABLE (wfB_tabletype_sound h0)
  | @externtype.FUNC a, h => by
    simp only [wfB_externtype] at h
    have h0 := h
    exact externtype.wf.FUNC (wfB_typeuse_sound h0)

def wfB_moduletype  : moduletype → Bool
  | @moduletype.«%->%» «externtype*» «externtype*'» => ((«externtype*»).all (fun v345 => (wfB_externtype (v345))) && («externtype*'»).all (fun v346 => (wfB_externtype (v346))))

theorem wfB_moduletype_sound  : ∀ {x : moduletype}, wfB_moduletype  x = true → moduletype.wf  x
  | @moduletype.«%->%» «externtype*» «externtype*'», h => by
    simp only [wfB_moduletype] at h
    obtain ⟨h0, h⟩ := andT h
    have h1 := h
    exact moduletype.wf.«%->%» (allL (fun v345 hv2 => (wfB_externtype_sound hv2)) h0) (allL (fun v346 hv2 => (wfB_externtype_sound hv2)) h1)

def wfB_num_ (numtype' : numtype) (v : num_ (numtype')) : Bool :=
  match numtype', v with
  | numtype.I32, v => let Inn' := Inn.I32; (wfB_iN («$sizenn» (Inn.to_numtype (Inn'))) (v))
  | numtype.I64, v => let Inn' := Inn.I64; (wfB_iN («$sizenn» (Inn.to_numtype (Inn'))) (v))
  | numtype.F32, v => let Fnn' := Fnn.F32; (wfB_fN («$sizenn» (Fnn.to_numtype (Fnn'))) (v))
  | numtype.F64, v => let Fnn' := Fnn.F64; (wfB_fN («$sizenn» (Fnn.to_numtype (Fnn'))) (v))
  | _, _ => true

theorem wfB_num__sound {numtype' : numtype} {v : num_ (numtype')} (h : wfB_num_ numtype' v = true) : num_.wf numtype' v := by
  unfold wfB_num_ at h
  unfold num_.wf
  split <;> (try dsimp only at h ⊢) <;> first | exact True.intro | exact (wfB_fN_sound h) | exact (wfB_iN_sound h)

def wfB_pack_ (Pnn' : Pnn) (x : pack_ (Pnn')) : Bool := (wfB_iN («$psizenn» (Pnn')) (x))

theorem wfB_pack__sound {Pnn' : Pnn} {x : pack_ (Pnn')} (h : wfB_pack_ Pnn' x = true) : pack_.wf Pnn' x := by
  unfold wfB_pack_ at h
  exact (wfB_iN_sound h)

def wfB_lane_ (lanetype' : lanetype) (v : lane_ (lanetype')) : Bool :=
  match lanetype', v with
  | lanetype.I32, v => let Jnn' := Jnn.I32; (wfB_iN («$lsizenn» (Jnn.to_lanetype (Jnn'))) (v))
  | lanetype.I64, v => let Jnn' := Jnn.I64; (wfB_iN («$lsizenn» (Jnn.to_lanetype (Jnn'))) (v))
  | lanetype.I8, v => let Jnn' := Jnn.I8; (wfB_iN («$lsizenn» (Jnn.to_lanetype (Jnn'))) (v))
  | lanetype.I16, v => let Jnn' := Jnn.I16; (wfB_iN («$lsizenn» (Jnn.to_lanetype (Jnn'))) (v))
  | lanetype.F32, v => let Fnn' := Fnn.F32; (wfB_fN («$sizenn» (Fnn.to_numtype (Fnn'))) (v))
  | lanetype.F64, v => let Fnn' := Fnn.F64; (wfB_fN («$sizenn» (Fnn.to_numtype (Fnn'))) (v))
  | _, _ => true

theorem wfB_lane__sound {lanetype' : lanetype} {v : lane_ (lanetype')} (h : wfB_lane_ lanetype' v = true) : lane_.wf lanetype' v := by
  unfold wfB_lane_ at h
  unfold lane_.wf
  split <;> (try dsimp only at h ⊢) <;> first | exact True.intro | exact (wfB_fN_sound h) | exact (wfB_iN_sound h)

def wfB_vec_ (Vnn' : Vnn) (x : vec_ (Vnn')) : Bool := (wfB_vN («$vsizenn» (Vnn.to_vectype (Vnn'))) (x))

theorem wfB_vec__sound {Vnn' : Vnn} {x : vec_ (Vnn')} (h : wfB_vec_ Vnn' x = true) : vec_.wf Vnn' x := by
  unfold wfB_vec_ at h
  exact (wfB_vN_sound h)

def wfB_lit_ (storagetype' : storagetype) (v : lit_ (storagetype')) : Bool :=
  match storagetype', v with
  | storagetype.I32, v => let numtype' := numtype.I32; (wfB_num_ (numtype') (v))
  | storagetype.I64, v => let numtype' := numtype.I64; (wfB_num_ (numtype') (v))
  | storagetype.F32, v => let numtype' := numtype.F32; (wfB_num_ (numtype') (v))
  | storagetype.F64, v => let numtype' := numtype.F64; (wfB_num_ (numtype') (v))
  | storagetype.V128, v => let vectype' := vectype.V128; (wfB_vec_ (vectype.to_Vnn (vectype')) (v))
  | storagetype.I8, v => let packtype' := packtype.I8; (wfB_pack_ (packtype') (v))
  | storagetype.I16, v => let packtype' := packtype.I16; (wfB_pack_ (packtype') (v))
  | _, _ => true

theorem wfB_lit__sound {storagetype' : storagetype} {v : lit_ (storagetype')} (h : wfB_lit_ storagetype' v = true) : lit_.wf storagetype' v := by
  unfold wfB_lit_ at h
  unfold lit_.wf
  split <;> (try dsimp only at h ⊢) <;> first | exact True.intro | exact (wfB_num__sound h) | exact (wfB_pack__sound h) | exact (wfB_vec__sound h)

def wfB_sz  : sz → Bool
  | @sz.«%» i => decide (((((decide (i = (8 : Nat)) || decide (i = (16 : Nat))) || decide (i = (32 : Nat))) || decide (i = (64 : Nat)))) = true)

theorem wfB_sz_sound  : ∀ {x : sz}, wfB_sz  x = true → sz.wf  x
  | @sz.«%» i, h => by
    simp only [wfB_sz] at h
    have h0 := h
    exact sz.wf.«%» (by have hh := of_decide_eq_true h0; (try simp only [decide_to_cls] at hh ⊢); exact hh)

def wfB_unop__inst0 (Inn' : Inn) : unop_.inst0 (Inn') → Bool
  | @unop_.inst0.CLZ _ => true
  | @unop_.inst0.CTZ _ => true
  | @unop_.inst0.POPCNT _ => true
  | @unop_.inst0.EXTEND _ sz' => ((wfB_sz (sz')) && decide ((decide (((match sz' with | sz.«%» x0 => x0)) < «$sizenn» (Inn.to_numtype (Inn')))) = true))

theorem wfB_unop__inst0_sound {Inn' : Inn} : ∀ {x : unop_.inst0 (Inn')}, wfB_unop__inst0 Inn' x = true → unop_.inst0.wf Inn' x
  | @unop_.inst0.CLZ _, h => by
    simp only [wfB_unop__inst0] at h
    exact unop_.inst0.wf.CLZ 
  | @unop_.inst0.CTZ _, h => by
    simp only [wfB_unop__inst0] at h
    exact unop_.inst0.wf.CTZ 
  | @unop_.inst0.POPCNT _, h => by
    simp only [wfB_unop__inst0] at h
    exact unop_.inst0.wf.POPCNT 
  | @unop_.inst0.EXTEND _ sz', h => by
    simp only [wfB_unop__inst0] at h
    obtain ⟨h0, h⟩ := andT h
    have h1 := h
    exact unop_.inst0.wf.EXTEND (wfB_sz_sound h0) (by have hh := of_decide_eq_true h1; (try simp only [decide_to_cls] at hh ⊢); exact hh)

def wfB_unop_ (numtype' : numtype) (v : unop_ (numtype')) : Bool :=
  match numtype', v with
  | numtype.I32, v => let Inn' := Inn.I32; (wfB_unop__inst0 (Inn') (v))
  | numtype.I64, v => let Inn' := Inn.I64; (wfB_unop__inst0 (Inn') (v))
  | numtype.F32, v => true
  | numtype.F64, v => true
  | _, _ => true

theorem wfB_unop__sound {numtype' : numtype} {v : unop_ (numtype')} (h : wfB_unop_ numtype' v = true) : unop_.wf numtype' v := by
  unfold wfB_unop_ at h
  unfold unop_.wf
  split <;> (try dsimp only at h ⊢) <;> first | exact True.intro | exact (wfB_unop__inst0_sound h)

def wfB_cvtop___inst0 (Inn_1 : Inn) (Inn_2 : Inn) : cvtop__.inst0 (Inn_1) (Inn_2) → Bool
  | @cvtop__.inst0.EXTEND _ _ a => decide ((decide («$sizenn1» (Inn.to_numtype (Inn_1)) < «$sizenn2» (Inn.to_numtype (Inn_2)))) = true)
  | @cvtop__.inst0.WRAP _ _ => decide ((decide («$sizenn1» (Inn.to_numtype (Inn_1)) > «$sizenn2» (Inn.to_numtype (Inn_2)))) = true)

theorem wfB_cvtop___inst0_sound {Inn_1 : Inn} {Inn_2 : Inn} : ∀ {x : cvtop__.inst0 (Inn_1) (Inn_2)}, wfB_cvtop___inst0 Inn_1 Inn_2 x = true → cvtop__.inst0.wf Inn_1 Inn_2 x
  | @cvtop__.inst0.EXTEND _ _ a, h => by
    simp only [wfB_cvtop___inst0] at h
    have h0 := h
    exact cvtop__.inst0.wf.EXTEND (by have hh := of_decide_eq_true h0; (try simp only [decide_to_cls] at hh ⊢); exact hh)
  | @cvtop__.inst0.WRAP _ _, h => by
    simp only [wfB_cvtop___inst0] at h
    have h0 := h
    exact cvtop__.inst0.wf.WRAP (by have hh := of_decide_eq_true h0; (try simp only [decide_to_cls] at hh ⊢); exact hh)

def wfB_cvtop___inst1 (Inn_1 : Inn) (Fnn_2 : Fnn) : cvtop__.inst1 (Inn_1) (Fnn_2) → Bool
  | @cvtop__.inst1.CONVERT _ _ a => true
  | @cvtop__.inst1.REINTERPRET _ _ => decide ((decide («$sizenn1» (Inn.to_numtype (Inn_1)) = «$sizenn2» (Fnn.to_numtype (Fnn_2)))) = true)

theorem wfB_cvtop___inst1_sound {Inn_1 : Inn} {Fnn_2 : Fnn} : ∀ {x : cvtop__.inst1 (Inn_1) (Fnn_2)}, wfB_cvtop___inst1 Inn_1 Fnn_2 x = true → cvtop__.inst1.wf Inn_1 Fnn_2 x
  | @cvtop__.inst1.CONVERT _ _ a, h => by
    simp only [wfB_cvtop___inst1] at h
    exact cvtop__.inst1.wf.CONVERT 
  | @cvtop__.inst1.REINTERPRET _ _, h => by
    simp only [wfB_cvtop___inst1] at h
    have h0 := h
    exact cvtop__.inst1.wf.REINTERPRET (by have hh := of_decide_eq_true h0; (try simp only [decide_to_cls] at hh ⊢); exact hh)

def wfB_cvtop___inst2 (Fnn_1 : Fnn) (Inn_2 : Inn) : cvtop__.inst2 (Fnn_1) (Inn_2) → Bool
  | @cvtop__.inst2.TRUNC _ _ a => true
  | @cvtop__.inst2.TRUNC_SAT _ _ a => true
  | @cvtop__.inst2.REINTERPRET _ _ => decide ((decide («$sizenn1» (Fnn.to_numtype (Fnn_1)) = «$sizenn2» (Inn.to_numtype (Inn_2)))) = true)

theorem wfB_cvtop___inst2_sound {Fnn_1 : Fnn} {Inn_2 : Inn} : ∀ {x : cvtop__.inst2 (Fnn_1) (Inn_2)}, wfB_cvtop___inst2 Fnn_1 Inn_2 x = true → cvtop__.inst2.wf Fnn_1 Inn_2 x
  | @cvtop__.inst2.TRUNC _ _ a, h => by
    simp only [wfB_cvtop___inst2] at h
    exact cvtop__.inst2.wf.TRUNC 
  | @cvtop__.inst2.TRUNC_SAT _ _ a, h => by
    simp only [wfB_cvtop___inst2] at h
    exact cvtop__.inst2.wf.TRUNC_SAT 
  | @cvtop__.inst2.REINTERPRET _ _, h => by
    simp only [wfB_cvtop___inst2] at h
    have h0 := h
    exact cvtop__.inst2.wf.REINTERPRET (by have hh := of_decide_eq_true h0; (try simp only [decide_to_cls] at hh ⊢); exact hh)

def wfB_cvtop___inst3 (Fnn_1 : Fnn) (Fnn_2 : Fnn) : cvtop__.inst3 (Fnn_1) (Fnn_2) → Bool
  | @cvtop__.inst3.PROMOTE _ _ => decide ((decide («$sizenn1» (Fnn.to_numtype (Fnn_1)) < «$sizenn2» (Fnn.to_numtype (Fnn_2)))) = true)
  | @cvtop__.inst3.DEMOTE _ _ => decide ((decide («$sizenn1» (Fnn.to_numtype (Fnn_1)) > «$sizenn2» (Fnn.to_numtype (Fnn_2)))) = true)

theorem wfB_cvtop___inst3_sound {Fnn_1 : Fnn} {Fnn_2 : Fnn} : ∀ {x : cvtop__.inst3 (Fnn_1) (Fnn_2)}, wfB_cvtop___inst3 Fnn_1 Fnn_2 x = true → cvtop__.inst3.wf Fnn_1 Fnn_2 x
  | @cvtop__.inst3.PROMOTE _ _, h => by
    simp only [wfB_cvtop___inst3] at h
    have h0 := h
    exact cvtop__.inst3.wf.PROMOTE (by have hh := of_decide_eq_true h0; (try simp only [decide_to_cls] at hh ⊢); exact hh)
  | @cvtop__.inst3.DEMOTE _ _, h => by
    simp only [wfB_cvtop___inst3] at h
    have h0 := h
    exact cvtop__.inst3.wf.DEMOTE (by have hh := of_decide_eq_true h0; (try simp only [decide_to_cls] at hh ⊢); exact hh)

def wfB_cvtop__ (numtype_1 : numtype) (numtype_2 : numtype) (v : cvtop__ (numtype_1) (numtype_2)) : Bool :=
  match numtype_1, numtype_2, v with
  | numtype.I32, numtype.I32, v => let Inn_1 := Inn.I32; let Inn_2 := Inn.I32; (wfB_cvtop___inst0 (Inn_1) (Inn_2) (v))
  | numtype.I32, numtype.I64, v => let Inn_1 := Inn.I32; let Inn_2 := Inn.I64; (wfB_cvtop___inst0 (Inn_1) (Inn_2) (v))
  | numtype.I64, numtype.I32, v => let Inn_1 := Inn.I64; let Inn_2 := Inn.I32; (wfB_cvtop___inst0 (Inn_1) (Inn_2) (v))
  | numtype.I64, numtype.I64, v => let Inn_1 := Inn.I64; let Inn_2 := Inn.I64; (wfB_cvtop___inst0 (Inn_1) (Inn_2) (v))
  | numtype.I32, numtype.F32, v => let Inn_1 := Inn.I32; let Fnn_2 := Fnn.F32; (wfB_cvtop___inst1 (Inn_1) (Fnn_2) (v))
  | numtype.I32, numtype.F64, v => let Inn_1 := Inn.I32; let Fnn_2 := Fnn.F64; (wfB_cvtop___inst1 (Inn_1) (Fnn_2) (v))
  | numtype.I64, numtype.F32, v => let Inn_1 := Inn.I64; let Fnn_2 := Fnn.F32; (wfB_cvtop___inst1 (Inn_1) (Fnn_2) (v))
  | numtype.I64, numtype.F64, v => let Inn_1 := Inn.I64; let Fnn_2 := Fnn.F64; (wfB_cvtop___inst1 (Inn_1) (Fnn_2) (v))
  | numtype.F32, numtype.I32, v => let Fnn_1 := Fnn.F32; let Inn_2 := Inn.I32; (wfB_cvtop___inst2 (Fnn_1) (Inn_2) (v))
  | numtype.F32, numtype.I64, v => let Fnn_1 := Fnn.F32; let Inn_2 := Inn.I64; (wfB_cvtop___inst2 (Fnn_1) (Inn_2) (v))
  | numtype.F64, numtype.I32, v => let Fnn_1 := Fnn.F64; let Inn_2 := Inn.I32; (wfB_cvtop___inst2 (Fnn_1) (Inn_2) (v))
  | numtype.F64, numtype.I64, v => let Fnn_1 := Fnn.F64; let Inn_2 := Inn.I64; (wfB_cvtop___inst2 (Fnn_1) (Inn_2) (v))
  | numtype.F32, numtype.F32, v => let Fnn_1 := Fnn.F32; let Fnn_2 := Fnn.F32; (wfB_cvtop___inst3 (Fnn_1) (Fnn_2) (v))
  | numtype.F32, numtype.F64, v => let Fnn_1 := Fnn.F32; let Fnn_2 := Fnn.F64; (wfB_cvtop___inst3 (Fnn_1) (Fnn_2) (v))
  | numtype.F64, numtype.F32, v => let Fnn_1 := Fnn.F64; let Fnn_2 := Fnn.F32; (wfB_cvtop___inst3 (Fnn_1) (Fnn_2) (v))
  | numtype.F64, numtype.F64, v => let Fnn_1 := Fnn.F64; let Fnn_2 := Fnn.F64; (wfB_cvtop___inst3 (Fnn_1) (Fnn_2) (v))
  | _, _, _ => true

theorem wfB_cvtop___sound {numtype_1 : numtype} {numtype_2 : numtype} {v : cvtop__ (numtype_1) (numtype_2)} (h : wfB_cvtop__ numtype_1 numtype_2 v = true) : cvtop__.wf numtype_1 numtype_2 v := by
  unfold wfB_cvtop__ at h
  unfold cvtop__.wf
  split <;> (try dsimp only at h ⊢) <;> first | exact True.intro | exact (wfB_cvtop___inst0_sound h) | exact (wfB_cvtop___inst1_sound h) | exact (wfB_cvtop___inst2_sound h) | exact (wfB_cvtop___inst3_sound h)

def wfB_dim  : dim → Bool
  | @dim.«%» i => decide ((((((decide (i = (1 : Nat)) || decide (i = (2 : Nat))) || decide (i = (4 : Nat))) || decide (i = (8 : Nat))) || decide (i = (16 : Nat)))) = true)

theorem wfB_dim_sound  : ∀ {x : dim}, wfB_dim  x = true → dim.wf  x
  | @dim.«%» i, h => by
    simp only [wfB_dim] at h
    have h0 := h
    exact dim.wf.«%» (by have hh := of_decide_eq_true h0; (try simp only [decide_to_cls] at hh ⊢); exact hh)

def wfB_shape  : shape → Bool
  | @shape.«%X%» lanetype' dim' => ((wfB_dim (dim')) && decide ((decide ((«$lsize» (lanetype') * ((match dim' with | dim.«%» x0 => x0))) = (128 : Nat))) = true))

theorem wfB_shape_sound  : ∀ {x : shape}, wfB_shape  x = true → shape.wf  x
  | @shape.«%X%» lanetype' dim', h => by
    simp only [wfB_shape] at h
    obtain ⟨h0, h⟩ := andT h
    have h1 := h
    exact shape.wf.«%X%» (wfB_dim_sound h0) (by have hh := of_decide_eq_true h1; (try simp only [decide_to_cls] at hh ⊢); exact hh)

def wfB_M  (x : M) : Bool := (wfB_dim (x))

theorem wfB_M_sound  {x : M} (h : wfB_M  x = true) : M.wf  x := by
  unfold wfB_M at h
  exact (wfB_dim_sound h)

def wfB_ishape  : ishape → Bool
  | @ishape.«%» shape' => ((wfB_shape (shape')) && (isJnn («$lanetype» (shape'))))

theorem wfB_ishape_sound  : ∀ {x : ishape}, wfB_ishape  x = true → ishape.wf  x
  | @ishape.«%» shape', h => by
    simp only [wfB_ishape] at h
    obtain ⟨h0, h⟩ := andT h
    have h1 := h
    exact ishape.wf.«%» (wfB_shape_sound h0) (match isJnn_sound h1 with | ⟨J, e⟩ => ⟨J, by have hh := decide_eq_true e; (try simp only [decide_to_cls] at hh ⊢); exact hh⟩)

def wfB_bshape  : bshape → Bool
  | @bshape.«%» shape' => ((wfB_shape (shape')) && decide ((decide («$lanetype» (shape') = @lanetype.I8)) = true))

theorem wfB_bshape_sound  : ∀ {x : bshape}, wfB_bshape  x = true → bshape.wf  x
  | @bshape.«%» shape', h => by
    simp only [wfB_bshape] at h
    obtain ⟨h0, h⟩ := andT h
    have h1 := h
    exact bshape.wf.«%» (wfB_shape_sound h0) (by have hh := of_decide_eq_true h1; (try simp only [decide_to_cls] at hh ⊢); exact hh)

def wfB_vunop__inst0 (Jnn' : Jnn) (M' : M) : vunop_.inst0 (Jnn') (M') → Bool
  | @vunop_.inst0.ABS _ _ => true
  | @vunop_.inst0.NEG _ _ => true
  | @vunop_.inst0.POPCNT _ _ => decide ((decide («$lsizenn» (Jnn.to_lanetype (Jnn')) = (8 : Nat))) = true)

theorem wfB_vunop__inst0_sound {Jnn' : Jnn} {M' : M} : ∀ {x : vunop_.inst0 (Jnn') (M')}, wfB_vunop__inst0 Jnn' M' x = true → vunop_.inst0.wf Jnn' M' x
  | @vunop_.inst0.ABS _ _, h => by
    simp only [wfB_vunop__inst0] at h
    exact vunop_.inst0.wf.ABS 
  | @vunop_.inst0.NEG _ _, h => by
    simp only [wfB_vunop__inst0] at h
    exact vunop_.inst0.wf.NEG 
  | @vunop_.inst0.POPCNT _ _, h => by
    simp only [wfB_vunop__inst0] at h
    have h0 := h
    exact vunop_.inst0.wf.POPCNT (by have hh := of_decide_eq_true h0; (try simp only [decide_to_cls] at hh ⊢); exact hh)

def wfB_vunop_ (shape' : shape) (v : vunop_ (shape')) : Bool :=
  match shape', v with
  | shape.«%X%» (lanetype.I32) (M'), v => let Jnn' := Jnn.I32; (wfB_vunop__inst0 (Jnn') (M') (v))
  | shape.«%X%» (lanetype.I64) (M'), v => let Jnn' := Jnn.I64; (wfB_vunop__inst0 (Jnn') (M') (v))
  | shape.«%X%» (lanetype.I8) (M'), v => let Jnn' := Jnn.I8; (wfB_vunop__inst0 (Jnn') (M') (v))
  | shape.«%X%» (lanetype.I16) (M'), v => let Jnn' := Jnn.I16; (wfB_vunop__inst0 (Jnn') (M') (v))
  | shape.«%X%» (lanetype.F32) (M'), v => true
  | shape.«%X%» (lanetype.F64) (M'), v => true
  | _, _ => true

theorem wfB_vunop__sound {shape' : shape} {v : vunop_ (shape')} (h : wfB_vunop_ shape' v = true) : vunop_.wf shape' v := by
  unfold wfB_vunop_ at h
  unfold vunop_.wf
  split <;> (try dsimp only at h ⊢) <;> first | exact True.intro | exact (wfB_vunop__inst0_sound h)

def wfB_vbinop__inst0 (Jnn' : Jnn) (M' : M) : vbinop_.inst0 (Jnn') (M') → Bool
  | @vbinop_.inst0.ADD _ _ => true
  | @vbinop_.inst0.SUB _ _ => true
  | @vbinop_.inst0.ADD_SAT _ _ a => decide ((decide («$lsizenn» (Jnn.to_lanetype (Jnn')) ≤ (16 : Nat))) = true)
  | @vbinop_.inst0.SUB_SAT _ _ a => decide ((decide («$lsizenn» (Jnn.to_lanetype (Jnn')) ≤ (16 : Nat))) = true)
  | @vbinop_.inst0.MUL _ _ => decide ((decide («$lsizenn» (Jnn.to_lanetype (Jnn')) ≥ (16 : Nat))) = true)
  | @vbinop_.inst0.AVGRU _ _ => decide ((decide («$lsizenn» (Jnn.to_lanetype (Jnn')) ≤ (16 : Nat))) = true)
  | @vbinop_.inst0.Q15MULR_SATS _ _ => decide ((decide («$lsizenn» (Jnn.to_lanetype (Jnn')) = (16 : Nat))) = true)
  | @vbinop_.inst0.RELAXED_Q15MULRS _ _ => decide ((decide («$lsizenn» (Jnn.to_lanetype (Jnn')) = (16 : Nat))) = true)
  | @vbinop_.inst0.MIN _ _ a => decide ((decide («$lsizenn» (Jnn.to_lanetype (Jnn')) ≤ (32 : Nat))) = true)
  | @vbinop_.inst0.MAX _ _ a => decide ((decide («$lsizenn» (Jnn.to_lanetype (Jnn')) ≤ (32 : Nat))) = true)

theorem wfB_vbinop__inst0_sound {Jnn' : Jnn} {M' : M} : ∀ {x : vbinop_.inst0 (Jnn') (M')}, wfB_vbinop__inst0 Jnn' M' x = true → vbinop_.inst0.wf Jnn' M' x
  | @vbinop_.inst0.ADD _ _, h => by
    simp only [wfB_vbinop__inst0] at h
    exact vbinop_.inst0.wf.ADD 
  | @vbinop_.inst0.SUB _ _, h => by
    simp only [wfB_vbinop__inst0] at h
    exact vbinop_.inst0.wf.SUB 
  | @vbinop_.inst0.ADD_SAT _ _ a, h => by
    simp only [wfB_vbinop__inst0] at h
    have h0 := h
    exact vbinop_.inst0.wf.ADD_SAT (by have hh := of_decide_eq_true h0; (try simp only [decide_to_cls] at hh ⊢); exact hh)
  | @vbinop_.inst0.SUB_SAT _ _ a, h => by
    simp only [wfB_vbinop__inst0] at h
    have h0 := h
    exact vbinop_.inst0.wf.SUB_SAT (by have hh := of_decide_eq_true h0; (try simp only [decide_to_cls] at hh ⊢); exact hh)
  | @vbinop_.inst0.MUL _ _, h => by
    simp only [wfB_vbinop__inst0] at h
    have h0 := h
    exact vbinop_.inst0.wf.MUL (by have hh := of_decide_eq_true h0; (try simp only [decide_to_cls] at hh ⊢); exact hh)
  | @vbinop_.inst0.AVGRU _ _, h => by
    simp only [wfB_vbinop__inst0] at h
    have h0 := h
    exact vbinop_.inst0.wf.AVGRU (by have hh := of_decide_eq_true h0; (try simp only [decide_to_cls] at hh ⊢); exact hh)
  | @vbinop_.inst0.Q15MULR_SATS _ _, h => by
    simp only [wfB_vbinop__inst0] at h
    have h0 := h
    exact vbinop_.inst0.wf.Q15MULR_SATS (by have hh := of_decide_eq_true h0; (try simp only [decide_to_cls] at hh ⊢); exact hh)
  | @vbinop_.inst0.RELAXED_Q15MULRS _ _, h => by
    simp only [wfB_vbinop__inst0] at h
    have h0 := h
    exact vbinop_.inst0.wf.RELAXED_Q15MULRS (by have hh := of_decide_eq_true h0; (try simp only [decide_to_cls] at hh ⊢); exact hh)
  | @vbinop_.inst0.MIN _ _ a, h => by
    simp only [wfB_vbinop__inst0] at h
    have h0 := h
    exact vbinop_.inst0.wf.MIN (by have hh := of_decide_eq_true h0; (try simp only [decide_to_cls] at hh ⊢); exact hh)
  | @vbinop_.inst0.MAX _ _ a, h => by
    simp only [wfB_vbinop__inst0] at h
    have h0 := h
    exact vbinop_.inst0.wf.MAX (by have hh := of_decide_eq_true h0; (try simp only [decide_to_cls] at hh ⊢); exact hh)

def wfB_vbinop_ (shape' : shape) (v : vbinop_ (shape')) : Bool :=
  match shape', v with
  | shape.«%X%» (lanetype.I32) (M'), v => let Jnn' := Jnn.I32; (wfB_vbinop__inst0 (Jnn') (M') (v))
  | shape.«%X%» (lanetype.I64) (M'), v => let Jnn' := Jnn.I64; (wfB_vbinop__inst0 (Jnn') (M') (v))
  | shape.«%X%» (lanetype.I8) (M'), v => let Jnn' := Jnn.I8; (wfB_vbinop__inst0 (Jnn') (M') (v))
  | shape.«%X%» (lanetype.I16) (M'), v => let Jnn' := Jnn.I16; (wfB_vbinop__inst0 (Jnn') (M') (v))
  | shape.«%X%» (lanetype.F32) (M'), v => true
  | shape.«%X%» (lanetype.F64) (M'), v => true
  | _, _ => true

theorem wfB_vbinop__sound {shape' : shape} {v : vbinop_ (shape')} (h : wfB_vbinop_ shape' v = true) : vbinop_.wf shape' v := by
  unfold wfB_vbinop_ at h
  unfold vbinop_.wf
  split <;> (try dsimp only at h ⊢) <;> first | exact True.intro | exact (wfB_vbinop__inst0_sound h)

def wfB_vrelop__inst0 (Jnn' : Jnn) (M' : M) : vrelop_.inst0 (Jnn') (M') → Bool
  | @vrelop_.inst0.EQ _ _ => true
  | @vrelop_.inst0.NE _ _ => true
  | @vrelop_.inst0.LT _ _ sx' => decide (((decide («$lsizenn» (Jnn.to_lanetype (Jnn')) ≠ (64 : Nat)) || decide (sx' = @sx.S))) = true)
  | @vrelop_.inst0.GT _ _ sx' => decide (((decide («$lsizenn» (Jnn.to_lanetype (Jnn')) ≠ (64 : Nat)) || decide (sx' = @sx.S))) = true)
  | @vrelop_.inst0.LE _ _ sx' => decide (((decide («$lsizenn» (Jnn.to_lanetype (Jnn')) ≠ (64 : Nat)) || decide (sx' = @sx.S))) = true)
  | @vrelop_.inst0.GE _ _ sx' => decide (((decide («$lsizenn» (Jnn.to_lanetype (Jnn')) ≠ (64 : Nat)) || decide (sx' = @sx.S))) = true)

theorem wfB_vrelop__inst0_sound {Jnn' : Jnn} {M' : M} : ∀ {x : vrelop_.inst0 (Jnn') (M')}, wfB_vrelop__inst0 Jnn' M' x = true → vrelop_.inst0.wf Jnn' M' x
  | @vrelop_.inst0.EQ _ _, h => by
    simp only [wfB_vrelop__inst0] at h
    exact vrelop_.inst0.wf.EQ 
  | @vrelop_.inst0.NE _ _, h => by
    simp only [wfB_vrelop__inst0] at h
    exact vrelop_.inst0.wf.NE 
  | @vrelop_.inst0.LT _ _ sx', h => by
    simp only [wfB_vrelop__inst0] at h
    have h0 := h
    exact vrelop_.inst0.wf.LT (by have hh := of_decide_eq_true h0; (try simp only [decide_to_cls] at hh ⊢); exact hh)
  | @vrelop_.inst0.GT _ _ sx', h => by
    simp only [wfB_vrelop__inst0] at h
    have h0 := h
    exact vrelop_.inst0.wf.GT (by have hh := of_decide_eq_true h0; (try simp only [decide_to_cls] at hh ⊢); exact hh)
  | @vrelop_.inst0.LE _ _ sx', h => by
    simp only [wfB_vrelop__inst0] at h
    have h0 := h
    exact vrelop_.inst0.wf.LE (by have hh := of_decide_eq_true h0; (try simp only [decide_to_cls] at hh ⊢); exact hh)
  | @vrelop_.inst0.GE _ _ sx', h => by
    simp only [wfB_vrelop__inst0] at h
    have h0 := h
    exact vrelop_.inst0.wf.GE (by have hh := of_decide_eq_true h0; (try simp only [decide_to_cls] at hh ⊢); exact hh)

def wfB_vrelop_ (shape' : shape) (v : vrelop_ (shape')) : Bool :=
  match shape', v with
  | shape.«%X%» (lanetype.I32) (M'), v => let Jnn' := Jnn.I32; (wfB_vrelop__inst0 (Jnn') (M') (v))
  | shape.«%X%» (lanetype.I64) (M'), v => let Jnn' := Jnn.I64; (wfB_vrelop__inst0 (Jnn') (M') (v))
  | shape.«%X%» (lanetype.I8) (M'), v => let Jnn' := Jnn.I8; (wfB_vrelop__inst0 (Jnn') (M') (v))
  | shape.«%X%» (lanetype.I16) (M'), v => let Jnn' := Jnn.I16; (wfB_vrelop__inst0 (Jnn') (M') (v))
  | shape.«%X%» (lanetype.F32) (M'), v => true
  | shape.«%X%» (lanetype.F64) (M'), v => true
  | _, _ => true

theorem wfB_vrelop__sound {shape' : shape} {v : vrelop_ (shape')} (h : wfB_vrelop_ shape' v = true) : vrelop_.wf shape' v := by
  unfold wfB_vrelop_ at h
  unfold vrelop_.wf
  split <;> (try dsimp only at h ⊢) <;> first | exact True.intro | exact (wfB_vrelop__inst0_sound h)

def wfB_vextunop___inst0 (Jnn_1 : Jnn) (M_1 : M) (Jnn_2 : Jnn) (M_2 : M) : vextunop__.inst0 (Jnn_1) (M_1) (Jnn_2) (M_2) → Bool
  | @vextunop__.inst0.EXTADD_PAIRWISE _ _ _ _ a => decide (((decide ((16 : Nat) ≤ ((2 : Nat) * «$lsizenn1» (Jnn.to_lanetype (Jnn_1)))) && (decide (((2 : Nat) * «$lsizenn1» (Jnn.to_lanetype (Jnn_1))) = «$lsizenn2» (Jnn.to_lanetype (Jnn_2))) && decide («$lsizenn2» (Jnn.to_lanetype (Jnn_2)) ≤ (32 : Nat))))) = true)

theorem wfB_vextunop___inst0_sound {Jnn_1 : Jnn} {M_1 : M} {Jnn_2 : Jnn} {M_2 : M} : ∀ {x : vextunop__.inst0 (Jnn_1) (M_1) (Jnn_2) (M_2)}, wfB_vextunop___inst0 Jnn_1 M_1 Jnn_2 M_2 x = true → vextunop__.inst0.wf Jnn_1 M_1 Jnn_2 M_2 x
  | @vextunop__.inst0.EXTADD_PAIRWISE _ _ _ _ a, h => by
    simp only [wfB_vextunop___inst0] at h
    have h0 := h
    exact vextunop__.inst0.wf.EXTADD_PAIRWISE (by have hh := of_decide_eq_true h0; (try simp only [decide_to_cls] at hh ⊢); exact hh)

def wfB_vextunop__ (ishape_1 : ishape) (ishape_2 : ishape) (v : vextunop__ (ishape_1) (ishape_2)) : Bool :=
  match ishape_1, ishape_2, v with
  | ishape.«%» (shape.«%X%» (lanetype.I32) (M_1)), ishape.«%» (shape.«%X%» (lanetype.I32) (M_2)), v => let Jnn_1 := Jnn.I32; let Jnn_2 := Jnn.I32; (wfB_vextunop___inst0 (Jnn_1) (M_1) (Jnn_2) (M_2) (v))
  | ishape.«%» (shape.«%X%» (lanetype.I32) (M_1)), ishape.«%» (shape.«%X%» (lanetype.I64) (M_2)), v => let Jnn_1 := Jnn.I32; let Jnn_2 := Jnn.I64; (wfB_vextunop___inst0 (Jnn_1) (M_1) (Jnn_2) (M_2) (v))
  | ishape.«%» (shape.«%X%» (lanetype.I32) (M_1)), ishape.«%» (shape.«%X%» (lanetype.I8) (M_2)), v => let Jnn_1 := Jnn.I32; let Jnn_2 := Jnn.I8; (wfB_vextunop___inst0 (Jnn_1) (M_1) (Jnn_2) (M_2) (v))
  | ishape.«%» (shape.«%X%» (lanetype.I32) (M_1)), ishape.«%» (shape.«%X%» (lanetype.I16) (M_2)), v => let Jnn_1 := Jnn.I32; let Jnn_2 := Jnn.I16; (wfB_vextunop___inst0 (Jnn_1) (M_1) (Jnn_2) (M_2) (v))
  | ishape.«%» (shape.«%X%» (lanetype.I64) (M_1)), ishape.«%» (shape.«%X%» (lanetype.I32) (M_2)), v => let Jnn_1 := Jnn.I64; let Jnn_2 := Jnn.I32; (wfB_vextunop___inst0 (Jnn_1) (M_1) (Jnn_2) (M_2) (v))
  | ishape.«%» (shape.«%X%» (lanetype.I64) (M_1)), ishape.«%» (shape.«%X%» (lanetype.I64) (M_2)), v => let Jnn_1 := Jnn.I64; let Jnn_2 := Jnn.I64; (wfB_vextunop___inst0 (Jnn_1) (M_1) (Jnn_2) (M_2) (v))
  | ishape.«%» (shape.«%X%» (lanetype.I64) (M_1)), ishape.«%» (shape.«%X%» (lanetype.I8) (M_2)), v => let Jnn_1 := Jnn.I64; let Jnn_2 := Jnn.I8; (wfB_vextunop___inst0 (Jnn_1) (M_1) (Jnn_2) (M_2) (v))
  | ishape.«%» (shape.«%X%» (lanetype.I64) (M_1)), ishape.«%» (shape.«%X%» (lanetype.I16) (M_2)), v => let Jnn_1 := Jnn.I64; let Jnn_2 := Jnn.I16; (wfB_vextunop___inst0 (Jnn_1) (M_1) (Jnn_2) (M_2) (v))
  | ishape.«%» (shape.«%X%» (lanetype.I8) (M_1)), ishape.«%» (shape.«%X%» (lanetype.I32) (M_2)), v => let Jnn_1 := Jnn.I8; let Jnn_2 := Jnn.I32; (wfB_vextunop___inst0 (Jnn_1) (M_1) (Jnn_2) (M_2) (v))
  | ishape.«%» (shape.«%X%» (lanetype.I8) (M_1)), ishape.«%» (shape.«%X%» (lanetype.I64) (M_2)), v => let Jnn_1 := Jnn.I8; let Jnn_2 := Jnn.I64; (wfB_vextunop___inst0 (Jnn_1) (M_1) (Jnn_2) (M_2) (v))
  | ishape.«%» (shape.«%X%» (lanetype.I8) (M_1)), ishape.«%» (shape.«%X%» (lanetype.I8) (M_2)), v => let Jnn_1 := Jnn.I8; let Jnn_2 := Jnn.I8; (wfB_vextunop___inst0 (Jnn_1) (M_1) (Jnn_2) (M_2) (v))
  | ishape.«%» (shape.«%X%» (lanetype.I8) (M_1)), ishape.«%» (shape.«%X%» (lanetype.I16) (M_2)), v => let Jnn_1 := Jnn.I8; let Jnn_2 := Jnn.I16; (wfB_vextunop___inst0 (Jnn_1) (M_1) (Jnn_2) (M_2) (v))
  | ishape.«%» (shape.«%X%» (lanetype.I16) (M_1)), ishape.«%» (shape.«%X%» (lanetype.I32) (M_2)), v => let Jnn_1 := Jnn.I16; let Jnn_2 := Jnn.I32; (wfB_vextunop___inst0 (Jnn_1) (M_1) (Jnn_2) (M_2) (v))
  | ishape.«%» (shape.«%X%» (lanetype.I16) (M_1)), ishape.«%» (shape.«%X%» (lanetype.I64) (M_2)), v => let Jnn_1 := Jnn.I16; let Jnn_2 := Jnn.I64; (wfB_vextunop___inst0 (Jnn_1) (M_1) (Jnn_2) (M_2) (v))
  | ishape.«%» (shape.«%X%» (lanetype.I16) (M_1)), ishape.«%» (shape.«%X%» (lanetype.I8) (M_2)), v => let Jnn_1 := Jnn.I16; let Jnn_2 := Jnn.I8; (wfB_vextunop___inst0 (Jnn_1) (M_1) (Jnn_2) (M_2) (v))
  | ishape.«%» (shape.«%X%» (lanetype.I16) (M_1)), ishape.«%» (shape.«%X%» (lanetype.I16) (M_2)), v => let Jnn_1 := Jnn.I16; let Jnn_2 := Jnn.I16; (wfB_vextunop___inst0 (Jnn_1) (M_1) (Jnn_2) (M_2) (v))
  | _, _, _ => true

theorem wfB_vextunop___sound {ishape_1 : ishape} {ishape_2 : ishape} {v : vextunop__ (ishape_1) (ishape_2)} (h : wfB_vextunop__ ishape_1 ishape_2 v = true) : vextunop__.wf ishape_1 ishape_2 v := by
  unfold wfB_vextunop__ at h
  unfold vextunop__.wf
  split <;> (try dsimp only at h ⊢) <;> first | exact True.intro | exact (wfB_vextunop___inst0_sound h)

def wfB_vextbinop___inst0 (Jnn_1 : Jnn) (M_1 : M) (Jnn_2 : Jnn) (M_2 : M) : vextbinop__.inst0 (Jnn_1) (M_1) (Jnn_2) (M_2) → Bool
  | @vextbinop__.inst0.EXTMUL _ _ _ _ half' sx' => decide (((decide (((2 : Nat) * «$lsizenn1» (Jnn.to_lanetype (Jnn_1))) = «$lsizenn2» (Jnn.to_lanetype (Jnn_2))) && decide («$lsizenn2» (Jnn.to_lanetype (Jnn_2)) ≥ (16 : Nat)))) = true)
  | @vextbinop__.inst0.DOTS _ _ _ _ => decide (((decide (((2 : Nat) * «$lsizenn1» (Jnn.to_lanetype (Jnn_1))) = «$lsizenn2» (Jnn.to_lanetype (Jnn_2))) && decide («$lsizenn2» (Jnn.to_lanetype (Jnn_2)) = (32 : Nat)))) = true)
  | @vextbinop__.inst0.RELAXED_DOTS _ _ _ _ => decide (((decide (((2 : Nat) * «$lsizenn1» (Jnn.to_lanetype (Jnn_1))) = «$lsizenn2» (Jnn.to_lanetype (Jnn_2))) && decide («$lsizenn2» (Jnn.to_lanetype (Jnn_2)) = (16 : Nat)))) = true)

theorem wfB_vextbinop___inst0_sound {Jnn_1 : Jnn} {M_1 : M} {Jnn_2 : Jnn} {M_2 : M} : ∀ {x : vextbinop__.inst0 (Jnn_1) (M_1) (Jnn_2) (M_2)}, wfB_vextbinop___inst0 Jnn_1 M_1 Jnn_2 M_2 x = true → vextbinop__.inst0.wf Jnn_1 M_1 Jnn_2 M_2 x
  | @vextbinop__.inst0.EXTMUL _ _ _ _ half' sx', h => by
    simp only [wfB_vextbinop___inst0] at h
    have h0 := h
    exact vextbinop__.inst0.wf.EXTMUL (by have hh := of_decide_eq_true h0; (try simp only [decide_to_cls] at hh ⊢); exact hh)
  | @vextbinop__.inst0.DOTS _ _ _ _, h => by
    simp only [wfB_vextbinop___inst0] at h
    have h0 := h
    exact vextbinop__.inst0.wf.DOTS (by have hh := of_decide_eq_true h0; (try simp only [decide_to_cls] at hh ⊢); exact hh)
  | @vextbinop__.inst0.RELAXED_DOTS _ _ _ _, h => by
    simp only [wfB_vextbinop___inst0] at h
    have h0 := h
    exact vextbinop__.inst0.wf.RELAXED_DOTS (by have hh := of_decide_eq_true h0; (try simp only [decide_to_cls] at hh ⊢); exact hh)

def wfB_vextbinop__ (ishape_1 : ishape) (ishape_2 : ishape) (v : vextbinop__ (ishape_1) (ishape_2)) : Bool :=
  match ishape_1, ishape_2, v with
  | ishape.«%» (shape.«%X%» (lanetype.I32) (M_1)), ishape.«%» (shape.«%X%» (lanetype.I32) (M_2)), v => let Jnn_1 := Jnn.I32; let Jnn_2 := Jnn.I32; (wfB_vextbinop___inst0 (Jnn_1) (M_1) (Jnn_2) (M_2) (v))
  | ishape.«%» (shape.«%X%» (lanetype.I32) (M_1)), ishape.«%» (shape.«%X%» (lanetype.I64) (M_2)), v => let Jnn_1 := Jnn.I32; let Jnn_2 := Jnn.I64; (wfB_vextbinop___inst0 (Jnn_1) (M_1) (Jnn_2) (M_2) (v))
  | ishape.«%» (shape.«%X%» (lanetype.I32) (M_1)), ishape.«%» (shape.«%X%» (lanetype.I8) (M_2)), v => let Jnn_1 := Jnn.I32; let Jnn_2 := Jnn.I8; (wfB_vextbinop___inst0 (Jnn_1) (M_1) (Jnn_2) (M_2) (v))
  | ishape.«%» (shape.«%X%» (lanetype.I32) (M_1)), ishape.«%» (shape.«%X%» (lanetype.I16) (M_2)), v => let Jnn_1 := Jnn.I32; let Jnn_2 := Jnn.I16; (wfB_vextbinop___inst0 (Jnn_1) (M_1) (Jnn_2) (M_2) (v))
  | ishape.«%» (shape.«%X%» (lanetype.I64) (M_1)), ishape.«%» (shape.«%X%» (lanetype.I32) (M_2)), v => let Jnn_1 := Jnn.I64; let Jnn_2 := Jnn.I32; (wfB_vextbinop___inst0 (Jnn_1) (M_1) (Jnn_2) (M_2) (v))
  | ishape.«%» (shape.«%X%» (lanetype.I64) (M_1)), ishape.«%» (shape.«%X%» (lanetype.I64) (M_2)), v => let Jnn_1 := Jnn.I64; let Jnn_2 := Jnn.I64; (wfB_vextbinop___inst0 (Jnn_1) (M_1) (Jnn_2) (M_2) (v))
  | ishape.«%» (shape.«%X%» (lanetype.I64) (M_1)), ishape.«%» (shape.«%X%» (lanetype.I8) (M_2)), v => let Jnn_1 := Jnn.I64; let Jnn_2 := Jnn.I8; (wfB_vextbinop___inst0 (Jnn_1) (M_1) (Jnn_2) (M_2) (v))
  | ishape.«%» (shape.«%X%» (lanetype.I64) (M_1)), ishape.«%» (shape.«%X%» (lanetype.I16) (M_2)), v => let Jnn_1 := Jnn.I64; let Jnn_2 := Jnn.I16; (wfB_vextbinop___inst0 (Jnn_1) (M_1) (Jnn_2) (M_2) (v))
  | ishape.«%» (shape.«%X%» (lanetype.I8) (M_1)), ishape.«%» (shape.«%X%» (lanetype.I32) (M_2)), v => let Jnn_1 := Jnn.I8; let Jnn_2 := Jnn.I32; (wfB_vextbinop___inst0 (Jnn_1) (M_1) (Jnn_2) (M_2) (v))
  | ishape.«%» (shape.«%X%» (lanetype.I8) (M_1)), ishape.«%» (shape.«%X%» (lanetype.I64) (M_2)), v => let Jnn_1 := Jnn.I8; let Jnn_2 := Jnn.I64; (wfB_vextbinop___inst0 (Jnn_1) (M_1) (Jnn_2) (M_2) (v))
  | ishape.«%» (shape.«%X%» (lanetype.I8) (M_1)), ishape.«%» (shape.«%X%» (lanetype.I8) (M_2)), v => let Jnn_1 := Jnn.I8; let Jnn_2 := Jnn.I8; (wfB_vextbinop___inst0 (Jnn_1) (M_1) (Jnn_2) (M_2) (v))
  | ishape.«%» (shape.«%X%» (lanetype.I8) (M_1)), ishape.«%» (shape.«%X%» (lanetype.I16) (M_2)), v => let Jnn_1 := Jnn.I8; let Jnn_2 := Jnn.I16; (wfB_vextbinop___inst0 (Jnn_1) (M_1) (Jnn_2) (M_2) (v))
  | ishape.«%» (shape.«%X%» (lanetype.I16) (M_1)), ishape.«%» (shape.«%X%» (lanetype.I32) (M_2)), v => let Jnn_1 := Jnn.I16; let Jnn_2 := Jnn.I32; (wfB_vextbinop___inst0 (Jnn_1) (M_1) (Jnn_2) (M_2) (v))
  | ishape.«%» (shape.«%X%» (lanetype.I16) (M_1)), ishape.«%» (shape.«%X%» (lanetype.I64) (M_2)), v => let Jnn_1 := Jnn.I16; let Jnn_2 := Jnn.I64; (wfB_vextbinop___inst0 (Jnn_1) (M_1) (Jnn_2) (M_2) (v))
  | ishape.«%» (shape.«%X%» (lanetype.I16) (M_1)), ishape.«%» (shape.«%X%» (lanetype.I8) (M_2)), v => let Jnn_1 := Jnn.I16; let Jnn_2 := Jnn.I8; (wfB_vextbinop___inst0 (Jnn_1) (M_1) (Jnn_2) (M_2) (v))
  | ishape.«%» (shape.«%X%» (lanetype.I16) (M_1)), ishape.«%» (shape.«%X%» (lanetype.I16) (M_2)), v => let Jnn_1 := Jnn.I16; let Jnn_2 := Jnn.I16; (wfB_vextbinop___inst0 (Jnn_1) (M_1) (Jnn_2) (M_2) (v))
  | _, _, _ => true

theorem wfB_vextbinop___sound {ishape_1 : ishape} {ishape_2 : ishape} {v : vextbinop__ (ishape_1) (ishape_2)} (h : wfB_vextbinop__ ishape_1 ishape_2 v = true) : vextbinop__.wf ishape_1 ishape_2 v := by
  unfold wfB_vextbinop__ at h
  unfold vextbinop__.wf
  split <;> (try dsimp only at h ⊢) <;> first | exact True.intro | exact (wfB_vextbinop___inst0_sound h)

def wfB_vextternop___inst0 (Jnn_1 : Jnn) (M_1 : M) (Jnn_2 : Jnn) (M_2 : M) : vextternop__.inst0 (Jnn_1) (M_1) (Jnn_2) (M_2) → Bool
  | @vextternop__.inst0.RELAXED_DOT_ADDS _ _ _ _ => decide (((decide (((4 : Nat) * «$lsizenn1» (Jnn.to_lanetype (Jnn_1))) = «$lsizenn2» (Jnn.to_lanetype (Jnn_2))) && decide («$lsizenn2» (Jnn.to_lanetype (Jnn_2)) = (32 : Nat)))) = true)

theorem wfB_vextternop___inst0_sound {Jnn_1 : Jnn} {M_1 : M} {Jnn_2 : Jnn} {M_2 : M} : ∀ {x : vextternop__.inst0 (Jnn_1) (M_1) (Jnn_2) (M_2)}, wfB_vextternop___inst0 Jnn_1 M_1 Jnn_2 M_2 x = true → vextternop__.inst0.wf Jnn_1 M_1 Jnn_2 M_2 x
  | @vextternop__.inst0.RELAXED_DOT_ADDS _ _ _ _, h => by
    simp only [wfB_vextternop___inst0] at h
    have h0 := h
    exact vextternop__.inst0.wf.RELAXED_DOT_ADDS (by have hh := of_decide_eq_true h0; (try simp only [decide_to_cls] at hh ⊢); exact hh)

def wfB_vextternop__ (ishape_1 : ishape) (ishape_2 : ishape) (v : vextternop__ (ishape_1) (ishape_2)) : Bool :=
  match ishape_1, ishape_2, v with
  | ishape.«%» (shape.«%X%» (lanetype.I32) (M_1)), ishape.«%» (shape.«%X%» (lanetype.I32) (M_2)), v => let Jnn_1 := Jnn.I32; let Jnn_2 := Jnn.I32; (wfB_vextternop___inst0 (Jnn_1) (M_1) (Jnn_2) (M_2) (v))
  | ishape.«%» (shape.«%X%» (lanetype.I32) (M_1)), ishape.«%» (shape.«%X%» (lanetype.I64) (M_2)), v => let Jnn_1 := Jnn.I32; let Jnn_2 := Jnn.I64; (wfB_vextternop___inst0 (Jnn_1) (M_1) (Jnn_2) (M_2) (v))
  | ishape.«%» (shape.«%X%» (lanetype.I32) (M_1)), ishape.«%» (shape.«%X%» (lanetype.I8) (M_2)), v => let Jnn_1 := Jnn.I32; let Jnn_2 := Jnn.I8; (wfB_vextternop___inst0 (Jnn_1) (M_1) (Jnn_2) (M_2) (v))
  | ishape.«%» (shape.«%X%» (lanetype.I32) (M_1)), ishape.«%» (shape.«%X%» (lanetype.I16) (M_2)), v => let Jnn_1 := Jnn.I32; let Jnn_2 := Jnn.I16; (wfB_vextternop___inst0 (Jnn_1) (M_1) (Jnn_2) (M_2) (v))
  | ishape.«%» (shape.«%X%» (lanetype.I64) (M_1)), ishape.«%» (shape.«%X%» (lanetype.I32) (M_2)), v => let Jnn_1 := Jnn.I64; let Jnn_2 := Jnn.I32; (wfB_vextternop___inst0 (Jnn_1) (M_1) (Jnn_2) (M_2) (v))
  | ishape.«%» (shape.«%X%» (lanetype.I64) (M_1)), ishape.«%» (shape.«%X%» (lanetype.I64) (M_2)), v => let Jnn_1 := Jnn.I64; let Jnn_2 := Jnn.I64; (wfB_vextternop___inst0 (Jnn_1) (M_1) (Jnn_2) (M_2) (v))
  | ishape.«%» (shape.«%X%» (lanetype.I64) (M_1)), ishape.«%» (shape.«%X%» (lanetype.I8) (M_2)), v => let Jnn_1 := Jnn.I64; let Jnn_2 := Jnn.I8; (wfB_vextternop___inst0 (Jnn_1) (M_1) (Jnn_2) (M_2) (v))
  | ishape.«%» (shape.«%X%» (lanetype.I64) (M_1)), ishape.«%» (shape.«%X%» (lanetype.I16) (M_2)), v => let Jnn_1 := Jnn.I64; let Jnn_2 := Jnn.I16; (wfB_vextternop___inst0 (Jnn_1) (M_1) (Jnn_2) (M_2) (v))
  | ishape.«%» (shape.«%X%» (lanetype.I8) (M_1)), ishape.«%» (shape.«%X%» (lanetype.I32) (M_2)), v => let Jnn_1 := Jnn.I8; let Jnn_2 := Jnn.I32; (wfB_vextternop___inst0 (Jnn_1) (M_1) (Jnn_2) (M_2) (v))
  | ishape.«%» (shape.«%X%» (lanetype.I8) (M_1)), ishape.«%» (shape.«%X%» (lanetype.I64) (M_2)), v => let Jnn_1 := Jnn.I8; let Jnn_2 := Jnn.I64; (wfB_vextternop___inst0 (Jnn_1) (M_1) (Jnn_2) (M_2) (v))
  | ishape.«%» (shape.«%X%» (lanetype.I8) (M_1)), ishape.«%» (shape.«%X%» (lanetype.I8) (M_2)), v => let Jnn_1 := Jnn.I8; let Jnn_2 := Jnn.I8; (wfB_vextternop___inst0 (Jnn_1) (M_1) (Jnn_2) (M_2) (v))
  | ishape.«%» (shape.«%X%» (lanetype.I8) (M_1)), ishape.«%» (shape.«%X%» (lanetype.I16) (M_2)), v => let Jnn_1 := Jnn.I8; let Jnn_2 := Jnn.I16; (wfB_vextternop___inst0 (Jnn_1) (M_1) (Jnn_2) (M_2) (v))
  | ishape.«%» (shape.«%X%» (lanetype.I16) (M_1)), ishape.«%» (shape.«%X%» (lanetype.I32) (M_2)), v => let Jnn_1 := Jnn.I16; let Jnn_2 := Jnn.I32; (wfB_vextternop___inst0 (Jnn_1) (M_1) (Jnn_2) (M_2) (v))
  | ishape.«%» (shape.«%X%» (lanetype.I16) (M_1)), ishape.«%» (shape.«%X%» (lanetype.I64) (M_2)), v => let Jnn_1 := Jnn.I16; let Jnn_2 := Jnn.I64; (wfB_vextternop___inst0 (Jnn_1) (M_1) (Jnn_2) (M_2) (v))
  | ishape.«%» (shape.«%X%» (lanetype.I16) (M_1)), ishape.«%» (shape.«%X%» (lanetype.I8) (M_2)), v => let Jnn_1 := Jnn.I16; let Jnn_2 := Jnn.I8; (wfB_vextternop___inst0 (Jnn_1) (M_1) (Jnn_2) (M_2) (v))
  | ishape.«%» (shape.«%X%» (lanetype.I16) (M_1)), ishape.«%» (shape.«%X%» (lanetype.I16) (M_2)), v => let Jnn_1 := Jnn.I16; let Jnn_2 := Jnn.I16; (wfB_vextternop___inst0 (Jnn_1) (M_1) (Jnn_2) (M_2) (v))
  | _, _, _ => true

theorem wfB_vextternop___sound {ishape_1 : ishape} {ishape_2 : ishape} {v : vextternop__ (ishape_1) (ishape_2)} (h : wfB_vextternop__ ishape_1 ishape_2 v = true) : vextternop__.wf ishape_1 ishape_2 v := by
  unfold wfB_vextternop__ at h
  unfold vextternop__.wf
  split <;> (try dsimp only at h ⊢) <;> first | exact True.intro | exact (wfB_vextternop___inst0_sound h)

def wfB_vcvtop___inst0 (Jnn_1 : Jnn) (M_1 : M) (Jnn_2 : Jnn) (M_2 : M) : vcvtop__.inst0 (Jnn_1) (M_1) (Jnn_2) (M_2) → Bool
  | @vcvtop__.inst0.EXTEND _ _ _ _ half' sx' => decide ((decide («$lsizenn2» (Jnn.to_lanetype (Jnn_2)) = ((2 : Nat) * «$lsizenn1» (Jnn.to_lanetype (Jnn_1))))) = true)

theorem wfB_vcvtop___inst0_sound {Jnn_1 : Jnn} {M_1 : M} {Jnn_2 : Jnn} {M_2 : M} : ∀ {x : vcvtop__.inst0 (Jnn_1) (M_1) (Jnn_2) (M_2)}, wfB_vcvtop___inst0 Jnn_1 M_1 Jnn_2 M_2 x = true → vcvtop__.inst0.wf Jnn_1 M_1 Jnn_2 M_2 x
  | @vcvtop__.inst0.EXTEND _ _ _ _ half' sx', h => by
    simp only [wfB_vcvtop___inst0] at h
    have h0 := h
    exact vcvtop__.inst0.wf.EXTEND (by have hh := of_decide_eq_true h0; (try simp only [decide_to_cls] at hh ⊢); exact hh)

def wfB_vcvtop___inst1 (Jnn_1 : Jnn) (M_1 : M) (Fnn_2 : Fnn) (M_2 : M) : vcvtop__.inst1 (Jnn_1) (M_1) (Fnn_2) (M_2) → Bool
  | @vcvtop__.inst1.CONVERT _ _ _ _ «half?» sx' => decide (((((decide («$sizenn2» (Fnn.to_numtype (Fnn_2)) = «$lsizenn1» (Jnn.to_lanetype (Jnn_1))) && decide («$lsizenn1» (Jnn.to_lanetype (Jnn_1)) = (32 : Nat))) && decide («half?» = none)) || (decide («$sizenn2» (Fnn.to_numtype (Fnn_2)) = ((2 : Nat) * «$lsizenn1» (Jnn.to_lanetype (Jnn_1)))) && decide («half?» = some (@half.LOW))))) = true)

theorem wfB_vcvtop___inst1_sound {Jnn_1 : Jnn} {M_1 : M} {Fnn_2 : Fnn} {M_2 : M} : ∀ {x : vcvtop__.inst1 (Jnn_1) (M_1) (Fnn_2) (M_2)}, wfB_vcvtop___inst1 Jnn_1 M_1 Fnn_2 M_2 x = true → vcvtop__.inst1.wf Jnn_1 M_1 Fnn_2 M_2 x
  | @vcvtop__.inst1.CONVERT _ _ _ _ «half?» sx', h => by
    simp only [wfB_vcvtop___inst1] at h
    have h0 := h
    exact vcvtop__.inst1.wf.CONVERT (by have hh := of_decide_eq_true h0; (try simp only [decide_to_cls] at hh ⊢); exact hh)

def wfB_vcvtop___inst2 (Fnn_1 : Fnn) (M_1 : M) (Inn_2 : Inn) (M_2 : M) : vcvtop__.inst2 (Fnn_1) (M_1) (Inn_2) (M_2) → Bool
  | @vcvtop__.inst2.TRUNC_SAT _ _ _ _ sx' «zero?» => decide (((((decide («$sizenn1» (Fnn.to_numtype (Fnn_1)) = «$lsizenn2» (Inn.to_lanetype (Inn_2))) && decide («$lsizenn2» (Inn.to_lanetype (Inn_2)) = (32 : Nat))) && decide («zero?» = none)) || (decide («$sizenn1» (Fnn.to_numtype (Fnn_1)) = ((2 : Nat) * «$lsizenn2» (Inn.to_lanetype (Inn_2)))) && decide («zero?» = some (@zero.ZERO))))) = true)
  | @vcvtop__.inst2.RELAXED_TRUNC _ _ _ _ sx' «zero?» => decide (((((decide («$sizenn1» (Fnn.to_numtype (Fnn_1)) = «$lsizenn2» (Inn.to_lanetype (Inn_2))) && decide («$lsizenn2» (Inn.to_lanetype (Inn_2)) = (32 : Nat))) && decide («zero?» = none)) || (decide («$sizenn1» (Fnn.to_numtype (Fnn_1)) = ((2 : Nat) * «$lsizenn2» (Inn.to_lanetype (Inn_2)))) && decide («zero?» = some (@zero.ZERO))))) = true)

theorem wfB_vcvtop___inst2_sound {Fnn_1 : Fnn} {M_1 : M} {Inn_2 : Inn} {M_2 : M} : ∀ {x : vcvtop__.inst2 (Fnn_1) (M_1) (Inn_2) (M_2)}, wfB_vcvtop___inst2 Fnn_1 M_1 Inn_2 M_2 x = true → vcvtop__.inst2.wf Fnn_1 M_1 Inn_2 M_2 x
  | @vcvtop__.inst2.TRUNC_SAT _ _ _ _ sx' «zero?», h => by
    simp only [wfB_vcvtop___inst2] at h
    have h0 := h
    exact vcvtop__.inst2.wf.TRUNC_SAT (by have hh := of_decide_eq_true h0; (try simp only [decide_to_cls] at hh ⊢); exact hh)
  | @vcvtop__.inst2.RELAXED_TRUNC _ _ _ _ sx' «zero?», h => by
    simp only [wfB_vcvtop___inst2] at h
    have h0 := h
    exact vcvtop__.inst2.wf.RELAXED_TRUNC (by have hh := of_decide_eq_true h0; (try simp only [decide_to_cls] at hh ⊢); exact hh)

def wfB_vcvtop___inst3 (Fnn_1 : Fnn) (M_1 : M) (Fnn_2 : Fnn) (M_2 : M) : vcvtop__.inst3 (Fnn_1) (M_1) (Fnn_2) (M_2) → Bool
  | @vcvtop__.inst3.DEMOTE _ _ _ _ a => decide ((decide («$sizenn1» (Fnn.to_numtype (Fnn_1)) = ((2 : Nat) * «$sizenn2» (Fnn.to_numtype (Fnn_2))))) = true)
  | @vcvtop__.inst3.PROMOTELOW _ _ _ _ => decide ((decide (((2 : Nat) * «$sizenn1» (Fnn.to_numtype (Fnn_1))) = «$sizenn2» (Fnn.to_numtype (Fnn_2)))) = true)

theorem wfB_vcvtop___inst3_sound {Fnn_1 : Fnn} {M_1 : M} {Fnn_2 : Fnn} {M_2 : M} : ∀ {x : vcvtop__.inst3 (Fnn_1) (M_1) (Fnn_2) (M_2)}, wfB_vcvtop___inst3 Fnn_1 M_1 Fnn_2 M_2 x = true → vcvtop__.inst3.wf Fnn_1 M_1 Fnn_2 M_2 x
  | @vcvtop__.inst3.DEMOTE _ _ _ _ a, h => by
    simp only [wfB_vcvtop___inst3] at h
    have h0 := h
    exact vcvtop__.inst3.wf.DEMOTE (by have hh := of_decide_eq_true h0; (try simp only [decide_to_cls] at hh ⊢); exact hh)
  | @vcvtop__.inst3.PROMOTELOW _ _ _ _, h => by
    simp only [wfB_vcvtop___inst3] at h
    have h0 := h
    exact vcvtop__.inst3.wf.PROMOTELOW (by have hh := of_decide_eq_true h0; (try simp only [decide_to_cls] at hh ⊢); exact hh)

def wfB_vcvtop__ (shape_1 : shape) (shape_2 : shape) (v : vcvtop__ (shape_1) (shape_2)) : Bool :=
  match shape_1, shape_2, v with
  | shape.«%X%» (lanetype.I32) (M_1), shape.«%X%» (lanetype.I32) (M_2), v => let Jnn_1 := Jnn.I32; let Jnn_2 := Jnn.I32; (wfB_vcvtop___inst0 (Jnn_1) (M_1) (Jnn_2) (M_2) (v))
  | shape.«%X%» (lanetype.I32) (M_1), shape.«%X%» (lanetype.I64) (M_2), v => let Jnn_1 := Jnn.I32; let Jnn_2 := Jnn.I64; (wfB_vcvtop___inst0 (Jnn_1) (M_1) (Jnn_2) (M_2) (v))
  | shape.«%X%» (lanetype.I32) (M_1), shape.«%X%» (lanetype.I8) (M_2), v => let Jnn_1 := Jnn.I32; let Jnn_2 := Jnn.I8; (wfB_vcvtop___inst0 (Jnn_1) (M_1) (Jnn_2) (M_2) (v))
  | shape.«%X%» (lanetype.I32) (M_1), shape.«%X%» (lanetype.I16) (M_2), v => let Jnn_1 := Jnn.I32; let Jnn_2 := Jnn.I16; (wfB_vcvtop___inst0 (Jnn_1) (M_1) (Jnn_2) (M_2) (v))
  | shape.«%X%» (lanetype.I64) (M_1), shape.«%X%» (lanetype.I32) (M_2), v => let Jnn_1 := Jnn.I64; let Jnn_2 := Jnn.I32; (wfB_vcvtop___inst0 (Jnn_1) (M_1) (Jnn_2) (M_2) (v))
  | shape.«%X%» (lanetype.I64) (M_1), shape.«%X%» (lanetype.I64) (M_2), v => let Jnn_1 := Jnn.I64; let Jnn_2 := Jnn.I64; (wfB_vcvtop___inst0 (Jnn_1) (M_1) (Jnn_2) (M_2) (v))
  | shape.«%X%» (lanetype.I64) (M_1), shape.«%X%» (lanetype.I8) (M_2), v => let Jnn_1 := Jnn.I64; let Jnn_2 := Jnn.I8; (wfB_vcvtop___inst0 (Jnn_1) (M_1) (Jnn_2) (M_2) (v))
  | shape.«%X%» (lanetype.I64) (M_1), shape.«%X%» (lanetype.I16) (M_2), v => let Jnn_1 := Jnn.I64; let Jnn_2 := Jnn.I16; (wfB_vcvtop___inst0 (Jnn_1) (M_1) (Jnn_2) (M_2) (v))
  | shape.«%X%» (lanetype.I8) (M_1), shape.«%X%» (lanetype.I32) (M_2), v => let Jnn_1 := Jnn.I8; let Jnn_2 := Jnn.I32; (wfB_vcvtop___inst0 (Jnn_1) (M_1) (Jnn_2) (M_2) (v))
  | shape.«%X%» (lanetype.I8) (M_1), shape.«%X%» (lanetype.I64) (M_2), v => let Jnn_1 := Jnn.I8; let Jnn_2 := Jnn.I64; (wfB_vcvtop___inst0 (Jnn_1) (M_1) (Jnn_2) (M_2) (v))
  | shape.«%X%» (lanetype.I8) (M_1), shape.«%X%» (lanetype.I8) (M_2), v => let Jnn_1 := Jnn.I8; let Jnn_2 := Jnn.I8; (wfB_vcvtop___inst0 (Jnn_1) (M_1) (Jnn_2) (M_2) (v))
  | shape.«%X%» (lanetype.I8) (M_1), shape.«%X%» (lanetype.I16) (M_2), v => let Jnn_1 := Jnn.I8; let Jnn_2 := Jnn.I16; (wfB_vcvtop___inst0 (Jnn_1) (M_1) (Jnn_2) (M_2) (v))
  | shape.«%X%» (lanetype.I16) (M_1), shape.«%X%» (lanetype.I32) (M_2), v => let Jnn_1 := Jnn.I16; let Jnn_2 := Jnn.I32; (wfB_vcvtop___inst0 (Jnn_1) (M_1) (Jnn_2) (M_2) (v))
  | shape.«%X%» (lanetype.I16) (M_1), shape.«%X%» (lanetype.I64) (M_2), v => let Jnn_1 := Jnn.I16; let Jnn_2 := Jnn.I64; (wfB_vcvtop___inst0 (Jnn_1) (M_1) (Jnn_2) (M_2) (v))
  | shape.«%X%» (lanetype.I16) (M_1), shape.«%X%» (lanetype.I8) (M_2), v => let Jnn_1 := Jnn.I16; let Jnn_2 := Jnn.I8; (wfB_vcvtop___inst0 (Jnn_1) (M_1) (Jnn_2) (M_2) (v))
  | shape.«%X%» (lanetype.I16) (M_1), shape.«%X%» (lanetype.I16) (M_2), v => let Jnn_1 := Jnn.I16; let Jnn_2 := Jnn.I16; (wfB_vcvtop___inst0 (Jnn_1) (M_1) (Jnn_2) (M_2) (v))
  | shape.«%X%» (lanetype.I32) (M_1), shape.«%X%» (lanetype.F32) (M_2), v => let Jnn_1 := Jnn.I32; let Fnn_2 := Fnn.F32; (wfB_vcvtop___inst1 (Jnn_1) (M_1) (Fnn_2) (M_2) (v))
  | shape.«%X%» (lanetype.I32) (M_1), shape.«%X%» (lanetype.F64) (M_2), v => let Jnn_1 := Jnn.I32; let Fnn_2 := Fnn.F64; (wfB_vcvtop___inst1 (Jnn_1) (M_1) (Fnn_2) (M_2) (v))
  | shape.«%X%» (lanetype.I64) (M_1), shape.«%X%» (lanetype.F32) (M_2), v => let Jnn_1 := Jnn.I64; let Fnn_2 := Fnn.F32; (wfB_vcvtop___inst1 (Jnn_1) (M_1) (Fnn_2) (M_2) (v))
  | shape.«%X%» (lanetype.I64) (M_1), shape.«%X%» (lanetype.F64) (M_2), v => let Jnn_1 := Jnn.I64; let Fnn_2 := Fnn.F64; (wfB_vcvtop___inst1 (Jnn_1) (M_1) (Fnn_2) (M_2) (v))
  | shape.«%X%» (lanetype.I8) (M_1), shape.«%X%» (lanetype.F32) (M_2), v => let Jnn_1 := Jnn.I8; let Fnn_2 := Fnn.F32; (wfB_vcvtop___inst1 (Jnn_1) (M_1) (Fnn_2) (M_2) (v))
  | shape.«%X%» (lanetype.I8) (M_1), shape.«%X%» (lanetype.F64) (M_2), v => let Jnn_1 := Jnn.I8; let Fnn_2 := Fnn.F64; (wfB_vcvtop___inst1 (Jnn_1) (M_1) (Fnn_2) (M_2) (v))
  | shape.«%X%» (lanetype.I16) (M_1), shape.«%X%» (lanetype.F32) (M_2), v => let Jnn_1 := Jnn.I16; let Fnn_2 := Fnn.F32; (wfB_vcvtop___inst1 (Jnn_1) (M_1) (Fnn_2) (M_2) (v))
  | shape.«%X%» (lanetype.I16) (M_1), shape.«%X%» (lanetype.F64) (M_2), v => let Jnn_1 := Jnn.I16; let Fnn_2 := Fnn.F64; (wfB_vcvtop___inst1 (Jnn_1) (M_1) (Fnn_2) (M_2) (v))
  | shape.«%X%» (lanetype.F32) (M_1), shape.«%X%» (lanetype.I32) (M_2), v => let Fnn_1 := Fnn.F32; let Inn_2 := Inn.I32; (wfB_vcvtop___inst2 (Fnn_1) (M_1) (Inn_2) (M_2) (v))
  | shape.«%X%» (lanetype.F32) (M_1), shape.«%X%» (lanetype.I64) (M_2), v => let Fnn_1 := Fnn.F32; let Inn_2 := Inn.I64; (wfB_vcvtop___inst2 (Fnn_1) (M_1) (Inn_2) (M_2) (v))
  | shape.«%X%» (lanetype.F64) (M_1), shape.«%X%» (lanetype.I32) (M_2), v => let Fnn_1 := Fnn.F64; let Inn_2 := Inn.I32; (wfB_vcvtop___inst2 (Fnn_1) (M_1) (Inn_2) (M_2) (v))
  | shape.«%X%» (lanetype.F64) (M_1), shape.«%X%» (lanetype.I64) (M_2), v => let Fnn_1 := Fnn.F64; let Inn_2 := Inn.I64; (wfB_vcvtop___inst2 (Fnn_1) (M_1) (Inn_2) (M_2) (v))
  | shape.«%X%» (lanetype.F32) (M_1), shape.«%X%» (lanetype.F32) (M_2), v => let Fnn_1 := Fnn.F32; let Fnn_2 := Fnn.F32; (wfB_vcvtop___inst3 (Fnn_1) (M_1) (Fnn_2) (M_2) (v))
  | shape.«%X%» (lanetype.F32) (M_1), shape.«%X%» (lanetype.F64) (M_2), v => let Fnn_1 := Fnn.F32; let Fnn_2 := Fnn.F64; (wfB_vcvtop___inst3 (Fnn_1) (M_1) (Fnn_2) (M_2) (v))
  | shape.«%X%» (lanetype.F64) (M_1), shape.«%X%» (lanetype.F32) (M_2), v => let Fnn_1 := Fnn.F64; let Fnn_2 := Fnn.F32; (wfB_vcvtop___inst3 (Fnn_1) (M_1) (Fnn_2) (M_2) (v))
  | shape.«%X%» (lanetype.F64) (M_1), shape.«%X%» (lanetype.F64) (M_2), v => let Fnn_1 := Fnn.F64; let Fnn_2 := Fnn.F64; (wfB_vcvtop___inst3 (Fnn_1) (M_1) (Fnn_2) (M_2) (v))
  | _, _, _ => true

theorem wfB_vcvtop___sound {shape_1 : shape} {shape_2 : shape} {v : vcvtop__ (shape_1) (shape_2)} (h : wfB_vcvtop__ shape_1 shape_2 v = true) : vcvtop__.wf shape_1 shape_2 v := by
  unfold wfB_vcvtop__ at h
  unfold vcvtop__.wf
  split <;> (try dsimp only at h ⊢) <;> first | exact True.intro | exact (wfB_vcvtop___inst0_sound h) | exact (wfB_vcvtop___inst1_sound h) | exact (wfB_vcvtop___inst2_sound h) | exact (wfB_vcvtop___inst3_sound h)

def wfB_memarg  : memarg → Bool
  | @memarg.mk f0 f1 => ((wfB_u32 (f0)) && (wfB_u64 (f1)))

theorem wfB_memarg_sound  : ∀ {x : memarg}, wfB_memarg  x = true → memarg.wf  x
  | @memarg.mk f0 f1, h => by
    simp only [wfB_memarg] at h
    obtain ⟨h0, h⟩ := andT h
    have h1 := h
    exact memarg.wf.mk (wfB_u32_sound h0) (wfB_u64_sound h1)

def wfB_loadop__inst0 (Inn' : Inn) : loadop_.inst0 (Inn') → Bool
  | @loadop_.inst0.«%_%» _ sz' sx' => ((wfB_sz (sz')) && decide ((decide (((match sz' with | sz.«%» x0 => x0)) < «$sizenn» (Inn.to_numtype (Inn')))) = true))

theorem wfB_loadop__inst0_sound {Inn' : Inn} : ∀ {x : loadop_.inst0 (Inn')}, wfB_loadop__inst0 Inn' x = true → loadop_.inst0.wf Inn' x
  | @loadop_.inst0.«%_%» _ sz' sx', h => by
    simp only [wfB_loadop__inst0] at h
    obtain ⟨h0, h⟩ := andT h
    have h1 := h
    exact loadop_.inst0.wf.«%_%» (wfB_sz_sound h0) (by have hh := of_decide_eq_true h1; (try simp only [decide_to_cls] at hh ⊢); exact hh)

def wfB_loadop_ (numtype' : numtype) (v : loadop_ (numtype')) : Bool :=
  match numtype', v with
  | numtype.I32, v => let Inn' := Inn.I32; (wfB_loadop__inst0 (Inn') (v))
  | numtype.I64, v => let Inn' := Inn.I64; (wfB_loadop__inst0 (Inn') (v))
  | _, _ => true

theorem wfB_loadop__sound {numtype' : numtype} {v : loadop_ (numtype')} (h : wfB_loadop_ numtype' v = true) : loadop_.wf numtype' v := by
  unfold wfB_loadop_ at h
  unfold loadop_.wf
  split <;> (try dsimp only at h ⊢) <;> first | exact True.intro | exact (wfB_loadop__inst0_sound h)

def wfB_storeop__inst0 (Inn' : Inn) : storeop_.inst0 (Inn') → Bool
  | @storeop_.inst0.«%» _ sz' => ((wfB_sz (sz')) && decide ((decide (((match sz' with | sz.«%» x0 => x0)) < «$sizenn» (Inn.to_numtype (Inn')))) = true))

theorem wfB_storeop__inst0_sound {Inn' : Inn} : ∀ {x : storeop_.inst0 (Inn')}, wfB_storeop__inst0 Inn' x = true → storeop_.inst0.wf Inn' x
  | @storeop_.inst0.«%» _ sz', h => by
    simp only [wfB_storeop__inst0] at h
    obtain ⟨h0, h⟩ := andT h
    have h1 := h
    exact storeop_.inst0.wf.«%» (wfB_sz_sound h0) (by have hh := of_decide_eq_true h1; (try simp only [decide_to_cls] at hh ⊢); exact hh)

def wfB_storeop_ (numtype' : numtype) (v : storeop_ (numtype')) : Bool :=
  match numtype', v with
  | numtype.I32, v => let Inn' := Inn.I32; (wfB_storeop__inst0 (Inn') (v))
  | numtype.I64, v => let Inn' := Inn.I64; (wfB_storeop__inst0 (Inn') (v))
  | _, _ => true

theorem wfB_storeop__sound {numtype' : numtype} {v : storeop_ (numtype')} (h : wfB_storeop_ numtype' v = true) : storeop_.wf numtype' v := by
  unfold wfB_storeop_ at h
  unfold storeop_.wf
  split <;> (try dsimp only at h ⊢) <;> first | exact True.intro | exact (wfB_storeop__inst0_sound h)

def wfB_vloadop_ (vectype' : vectype) : vloadop_ (vectype') → Bool
  | @vloadop_.«SHAPE%X%_%» _ sz' M' sx' => ((wfB_sz (sz')) && ((wfB_M (M')) && decide (((((ratDiv (((«$vsize» (vectype') : Nat) : Rat)) ((((2 : Nat) : Nat) : Rat))) >>= fun v1202 => some (v1202)) >>= fun v1203 => some (decide ((((((match sz' with | sz.«%» x0 => x0)) * ((match M' with | dim.«%» x0 => x0))) : Nat) : Rat) = v1203))) >>= fun v1204 => some ((v1204 && decide (((match M' with | dim.«%» x0 => x0)) > (1 : Nat))))) = some true)))
  | @vloadop_.SPLAT _ a => (wfB_sz (a))
  | @vloadop_.ZERO _ sz' => ((wfB_sz (sz')) && decide ((decide (((match sz' with | sz.«%» x0 => x0)) ≥ (32 : Nat))) = true))

theorem wfB_vloadop__sound {vectype' : vectype} : ∀ {x : vloadop_ (vectype')}, wfB_vloadop_ vectype' x = true → vloadop_.wf vectype' x
  | @vloadop_.«SHAPE%X%_%» _ sz' M' sx', h => by
    simp only [wfB_vloadop_] at h
    obtain ⟨h0, h⟩ := andT h
    obtain ⟨h1, h⟩ := andT h
    have h2 := h
    exact vloadop_.wf.«SHAPE%X%_%» (wfB_sz_sound h0) (wfB_M_sound h1) (by have hh := of_decide_eq_true h2; (try simp only [decide_to_cls] at hh ⊢); exact hh)
  | @vloadop_.SPLAT _ a, h => by
    simp only [wfB_vloadop_] at h
    have h0 := h
    exact vloadop_.wf.SPLAT (wfB_sz_sound h0)
  | @vloadop_.ZERO _ sz', h => by
    simp only [wfB_vloadop_] at h
    obtain ⟨h0, h⟩ := andT h
    have h1 := h
    exact vloadop_.wf.ZERO (wfB_sz_sound h0) (by have hh := of_decide_eq_true h1; (try simp only [decide_to_cls] at hh ⊢); exact hh)

def wfB_blocktype  : blocktype → Bool
  | @blocktype._RESULT a => (optB a (fun v1205 => (wfB_valtype (v1205))))
  | @blocktype._IDX a => (wfB_typeidx (a))

theorem wfB_blocktype_sound  : ∀ {x : blocktype}, wfB_blocktype  x = true → blocktype.wf  x
  | @blocktype._RESULT a, h => by
    simp only [wfB_blocktype] at h
    have h0 := h
    exact blocktype.wf._RESULT (optAll (fun v1205 ho2 => (wfB_valtype_sound ho2)) h0)
  | @blocktype._IDX a, h => by
    simp only [wfB_blocktype] at h
    have h0 := h
    exact blocktype.wf._IDX (wfB_typeidx_sound h0)

def wfB_catch  : «catch» → Bool
  | @«catch».CATCH tagidx' labelidx' => ((wfB_tagidx (tagidx')) && (wfB_labelidx (labelidx')))
  | @«catch».CATCH_REF tagidx' labelidx' => ((wfB_tagidx (tagidx')) && (wfB_labelidx (labelidx')))
  | @«catch».CATCH_ALL a => (wfB_labelidx (a))
  | @«catch».CATCH_ALL_REF a => (wfB_labelidx (a))

theorem wfB_catch_sound  : ∀ {x : «catch»}, wfB_catch  x = true → «catch».wf  x
  | @«catch».CATCH tagidx' labelidx', h => by
    simp only [wfB_catch] at h
    obtain ⟨h0, h⟩ := andT h
    have h1 := h
    exact «catch».wf.CATCH (wfB_tagidx_sound h0) (wfB_labelidx_sound h1)
  | @«catch».CATCH_REF tagidx' labelidx', h => by
    simp only [wfB_catch] at h
    obtain ⟨h0, h⟩ := andT h
    have h1 := h
    exact «catch».wf.CATCH_REF (wfB_tagidx_sound h0) (wfB_labelidx_sound h1)
  | @«catch».CATCH_ALL a, h => by
    simp only [wfB_catch] at h
    have h0 := h
    exact «catch».wf.CATCH_ALL (wfB_labelidx_sound h0)
  | @«catch».CATCH_ALL_REF a, h => by
    simp only [wfB_catch] at h
    have h0 := h
    exact «catch».wf.CATCH_ALL_REF (wfB_labelidx_sound h0)

def wfB_exportinst  : exportinst → Bool
  | @exportinst.mk f0 f1 => (wfB_name (f0))

theorem wfB_exportinst_sound  : ∀ {x : exportinst}, wfB_exportinst  x = true → exportinst.wf  x
  | @exportinst.mk f0 f1, h => by
    simp only [wfB_exportinst] at h
    have h0 := h
    exact exportinst.wf.mk (wfB_name_sound h0)

def wfB_moduleinst  : moduleinst → Bool
  | @moduleinst.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 => ((f0).all (fun v1206 => (wfB_deftype (v1206))) && (f8).all (fun v1207 => (wfB_exportinst (v1207))))

theorem wfB_moduleinst_sound  : ∀ {x : moduleinst}, wfB_moduleinst  x = true → moduleinst.wf  x
  | @moduleinst.mk f0 f1 f2 f3 f4 f5 f6 f7 f8, h => by
    simp only [wfB_moduleinst] at h
    obtain ⟨h0, h⟩ := andT h
    have h1 := h
    exact moduleinst.wf.mk (allL (fun v1206 hv2 => (wfB_deftype_sound hv2)) h0) (allL (fun v1207 hv2 => (wfB_exportinst_sound hv2)) h1)

def wfB_ref  : ref → Bool
  | @ref.«REF.I31_NUM» a => (wfB_u31 (a))
  | @ref.«REF.NULL_ADDR» => true
  | @ref.«REF.STRUCT_ADDR» a => true
  | @ref.«REF.ARRAY_ADDR» a => true
  | @ref.«REF.FUNC_ADDR» a => true
  | @ref.«REF.EXN_ADDR» a => true
  | @ref.«REF.HOST_ADDR» a => true
  | @ref.«REF.EXTERN» a => (wfB_ref (a))

theorem wfB_ref_sound  : ∀ {x : ref}, wfB_ref  x = true → ref.wf  x
  | @ref.«REF.I31_NUM» a, h => by
    simp only [wfB_ref] at h
    have h0 := h
    exact ref.wf.«REF.I31_NUM» (wfB_u31_sound h0)
  | @ref.«REF.NULL_ADDR», h => by
    simp only [wfB_ref] at h
    exact ref.wf.«REF.NULL_ADDR» 
  | @ref.«REF.STRUCT_ADDR» a, h => by
    simp only [wfB_ref] at h
    exact ref.wf.«REF.STRUCT_ADDR» 
  | @ref.«REF.ARRAY_ADDR» a, h => by
    simp only [wfB_ref] at h
    exact ref.wf.«REF.ARRAY_ADDR» 
  | @ref.«REF.FUNC_ADDR» a, h => by
    simp only [wfB_ref] at h
    exact ref.wf.«REF.FUNC_ADDR» 
  | @ref.«REF.EXN_ADDR» a, h => by
    simp only [wfB_ref] at h
    exact ref.wf.«REF.EXN_ADDR» 
  | @ref.«REF.HOST_ADDR» a, h => by
    simp only [wfB_ref] at h
    exact ref.wf.«REF.HOST_ADDR» 
  | @ref.«REF.EXTERN» a, h => by
    simp only [wfB_ref] at h
    have h0 := h
    exact ref.wf.«REF.EXTERN» (wfB_ref_sound h0)

def wfB_val  : val → Bool
  | @val.CONST numtype' a => (wfB_num_ (numtype') (a))
  | @val.VCONST vectype' a => (wfB_vec_ (vectype.to_Vnn (vectype')) (a))
  | @val.«REF.I31_NUM» a => (wfB_u31 (a))
  | @val.«REF.NULL_ADDR» => true
  | @val.«REF.STRUCT_ADDR» a => true
  | @val.«REF.ARRAY_ADDR» a => true
  | @val.«REF.FUNC_ADDR» a => true
  | @val.«REF.EXN_ADDR» a => true
  | @val.«REF.HOST_ADDR» a => true
  | @val.«REF.EXTERN» a => (wfB_ref (a))

theorem wfB_val_sound  : ∀ {x : val}, wfB_val  x = true → val.wf  x
  | @val.CONST numtype' a, h => by
    simp only [wfB_val] at h
    have h0 := h
    exact val.wf.CONST (wfB_num__sound h0)
  | @val.VCONST vectype' a, h => by
    simp only [wfB_val] at h
    have h0 := h
    exact val.wf.VCONST (wfB_vec__sound h0)
  | @val.«REF.I31_NUM» a, h => by
    simp only [wfB_val] at h
    have h0 := h
    exact val.wf.«REF.I31_NUM» (wfB_u31_sound h0)
  | @val.«REF.NULL_ADDR», h => by
    simp only [wfB_val] at h
    exact val.wf.«REF.NULL_ADDR» 
  | @val.«REF.STRUCT_ADDR» a, h => by
    simp only [wfB_val] at h
    exact val.wf.«REF.STRUCT_ADDR» 
  | @val.«REF.ARRAY_ADDR» a, h => by
    simp only [wfB_val] at h
    exact val.wf.«REF.ARRAY_ADDR» 
  | @val.«REF.FUNC_ADDR» a, h => by
    simp only [wfB_val] at h
    exact val.wf.«REF.FUNC_ADDR» 
  | @val.«REF.EXN_ADDR» a, h => by
    simp only [wfB_val] at h
    exact val.wf.«REF.EXN_ADDR» 
  | @val.«REF.HOST_ADDR» a, h => by
    simp only [wfB_val] at h
    exact val.wf.«REF.HOST_ADDR» 
  | @val.«REF.EXTERN» a, h => by
    simp only [wfB_val] at h
    have h0 := h
    exact val.wf.«REF.EXTERN» (wfB_ref_sound h0)

def wfB_frame  : frame → Bool
  | @frame.mk f0 f1 => ((f0).all (fun v1208 => (optB v1208 (fun v1209 => (wfB_val (v1209))))) && (wfB_moduleinst (f1)))

theorem wfB_frame_sound  : ∀ {x : frame}, wfB_frame  x = true → frame.wf  x
  | @frame.mk f0 f1, h => by
    simp only [wfB_frame] at h
    obtain ⟨h0, h⟩ := andT h
    have h1 := h
    exact frame.wf.mk (allL (fun v1208 hv2 => (optAll (fun v1209 ho3 => (wfB_val_sound ho3)) hv2)) h0) (wfB_moduleinst_sound h1)

mutual
def wfB_instr  : instr → Bool
  | @instr.NOP => true
  | @instr.UNREACHABLE => true
  | @instr.DROP => true
  | @instr.SELECT a => (optB a (fun v1210 => (v1210).all (fun v1211 => (wfB_valtype (v1211)))))
  | @instr.BLOCK blocktype' «instr*» => ((wfB_blocktype (blocktype')) && (wfB_instr_list «instr*»))
  | @instr.LOOP blocktype' «instr*» => ((wfB_blocktype (blocktype')) && (wfB_instr_list «instr*»))
  | @instr.«IF%%ELSE%» blocktype' «instr*» «instr*'» => ((wfB_blocktype (blocktype')) && ((wfB_instr_list «instr*») && (wfB_instr_list «instr*'»)))
  | @instr.BR a => (wfB_labelidx (a))
  | @instr.BR_IF a => (wfB_labelidx (a))
  | @instr.BR_TABLE «labelidx*» labelidx' => ((«labelidx*»).all (fun v1216 => (wfB_labelidx (v1216))) && (wfB_labelidx (labelidx')))
  | @instr.BR_ON_NULL a => (wfB_labelidx (a))
  | @instr.BR_ON_NON_NULL a => (wfB_labelidx (a))
  | @instr.BR_ON_CAST labelidx' reftype' reftype'' => ((wfB_labelidx (labelidx')) && ((wfB_reftype (reftype')) && (wfB_reftype (reftype''))))
  | @instr.BR_ON_CAST_FAIL labelidx' reftype' reftype'' => ((wfB_labelidx (labelidx')) && ((wfB_reftype (reftype')) && (wfB_reftype (reftype''))))
  | @instr.CALL a => (wfB_funcidx (a))
  | @instr.CALL_REF a => (wfB_typeuse (a))
  | @instr.CALL_INDIRECT tableidx' typeuse' => ((wfB_tableidx (tableidx')) && (wfB_typeuse (typeuse')))
  | @instr.RETURN => true
  | @instr.RETURN_CALL a => (wfB_funcidx (a))
  | @instr.RETURN_CALL_REF a => (wfB_typeuse (a))
  | @instr.RETURN_CALL_INDIRECT tableidx' typeuse' => ((wfB_tableidx (tableidx')) && (wfB_typeuse (typeuse')))
  | @instr.THROW a => (wfB_tagidx (a))
  | @instr.THROW_REF => true
  | @instr.TRY_TABLE blocktype' a «instr*» => ((wfB_blocktype (blocktype')) && ((wfB_list («catch») (a)) && (wfB_instr_list «instr*»)))
  | @instr.«LOCAL.GET» a => (wfB_localidx (a))
  | @instr.«LOCAL.SET» a => (wfB_localidx (a))
  | @instr.«LOCAL.TEE» a => (wfB_localidx (a))
  | @instr.«GLOBAL.GET» a => (wfB_globalidx (a))
  | @instr.«GLOBAL.SET» a => (wfB_globalidx (a))
  | @instr.«TABLE.GET» a => (wfB_tableidx (a))
  | @instr.«TABLE.SET» a => (wfB_tableidx (a))
  | @instr.«TABLE.SIZE» a => (wfB_tableidx (a))
  | @instr.«TABLE.GROW» a => (wfB_tableidx (a))
  | @instr.«TABLE.FILL» a => (wfB_tableidx (a))
  | @instr.«TABLE.COPY» tableidx' tableidx'' => ((wfB_tableidx (tableidx')) && (wfB_tableidx (tableidx'')))
  | @instr.«TABLE.INIT» tableidx' elemidx' => ((wfB_tableidx (tableidx')) && (wfB_elemidx (elemidx')))
  | @instr.«ELEM.DROP» a => (wfB_elemidx (a))
  | @instr.LOAD numtype' a memidx' memarg' => ((optB a (fun v1218 => (wfB_loadop_ (numtype') (v1218)))) && ((wfB_memidx (memidx')) && (wfB_memarg (memarg'))))
  | @instr.STORE numtype' a memidx' memarg' => ((optB a (fun v1219 => (wfB_storeop_ (numtype') (v1219)))) && ((wfB_memidx (memidx')) && (wfB_memarg (memarg'))))
  | @instr.VLOAD vectype' a memidx' memarg' => ((optB a (fun v1220 => (wfB_vloadop_ (vectype') (v1220)))) && ((wfB_memidx (memidx')) && (wfB_memarg (memarg'))))
  | @instr.VLOAD_LANE vectype' sz' memidx' memarg' laneidx' => ((wfB_sz (sz')) && ((wfB_memidx (memidx')) && ((wfB_memarg (memarg')) && (wfB_laneidx (laneidx')))))
  | @instr.VSTORE vectype' memidx' memarg' => ((wfB_memidx (memidx')) && (wfB_memarg (memarg')))
  | @instr.VSTORE_LANE vectype' sz' memidx' memarg' laneidx' => ((wfB_sz (sz')) && ((wfB_memidx (memidx')) && ((wfB_memarg (memarg')) && (wfB_laneidx (laneidx')))))
  | @instr.«MEMORY.SIZE» a => (wfB_memidx (a))
  | @instr.«MEMORY.GROW» a => (wfB_memidx (a))
  | @instr.«MEMORY.FILL» a => (wfB_memidx (a))
  | @instr.«MEMORY.COPY» memidx' memidx'' => ((wfB_memidx (memidx')) && (wfB_memidx (memidx'')))
  | @instr.«MEMORY.INIT» memidx' dataidx' => ((wfB_memidx (memidx')) && (wfB_dataidx (dataidx')))
  | @instr.«ATOMIC.LOAD» Inn' «sz?» memidx' memarg' => ((optB «sz?» (fun v1221 => (wfB_sz (v1221)))) && ((wfB_memidx (memidx')) && (wfB_memarg (memarg'))))
  | @instr.«ATOMIC.STORE» Inn' «sz?» memidx' memarg' => ((optB «sz?» (fun v1222 => (wfB_sz (v1222)))) && ((wfB_memidx (memidx')) && (wfB_memarg (memarg'))))
  | @instr.«ATOMIC.RMW» Inn' «sz?» atomicop' memidx' memarg' => ((optB «sz?» (fun v1223 => (wfB_sz (v1223)))) && ((wfB_memidx (memidx')) && (wfB_memarg (memarg'))))
  | @instr.«ATOMIC.CMPXCHG» Inn' «sz?» memidx' memarg' => ((optB «sz?» (fun v1224 => (wfB_sz (v1224)))) && ((wfB_memidx (memidx')) && (wfB_memarg (memarg'))))
  | @instr.«MEMORY.ATOMIC.NOTIFY» memidx' memarg' => ((wfB_memidx (memidx')) && (wfB_memarg (memarg')))
  | @instr.«MEMORY.ATOMIC.WAIT» Inn' memidx' memarg' => ((wfB_memidx (memidx')) && (wfB_memarg (memarg')))
  | @instr.«ATOMIC.FENCE» => true
  | @instr.«DATA.DROP» a => (wfB_dataidx (a))
  | @instr.«REF.NULL» a => (wfB_heaptype (a))
  | @instr.«REF.IS_NULL» => true
  | @instr.«REF.AS_NON_NULL» => true
  | @instr.«REF.EQ» => true
  | @instr.«REF.TEST» a => (wfB_reftype (a))
  | @instr.«REF.CAST» a => (wfB_reftype (a))
  | @instr.«REF.FUNC» a => (wfB_funcidx (a))
  | @instr.«REF.I31» => true
  | @instr.«I31.GET» a => true
  | @instr.«STRUCT.NEW» a => (wfB_typeidx (a))
  | @instr.«STRUCT.NEW_DEFAULT» a => (wfB_typeidx (a))
  | @instr.«STRUCT.GET» «sx?» typeidx' fieldidx' => ((wfB_typeidx (typeidx')) && (wfB_fieldidx (fieldidx')))
  | @instr.«STRUCT.SET» typeidx' fieldidx' => ((wfB_typeidx (typeidx')) && (wfB_fieldidx (fieldidx')))
  | @instr.«ARRAY.NEW» a => (wfB_typeidx (a))
  | @instr.«ARRAY.NEW_DEFAULT» a => (wfB_typeidx (a))
  | @instr.«ARRAY.NEW_FIXED» typeidx' u32' => ((wfB_typeidx (typeidx')) && (wfB_u32 (u32')))
  | @instr.«ARRAY.NEW_DATA» typeidx' dataidx' => ((wfB_typeidx (typeidx')) && (wfB_dataidx (dataidx')))
  | @instr.«ARRAY.NEW_ELEM» typeidx' elemidx' => ((wfB_typeidx (typeidx')) && (wfB_elemidx (elemidx')))
  | @instr.«ARRAY.GET» «sx?» typeidx' => (wfB_typeidx (typeidx'))
  | @instr.«ARRAY.SET» a => (wfB_typeidx (a))
  | @instr.«ARRAY.LEN» => true
  | @instr.«ARRAY.FILL» a => (wfB_typeidx (a))
  | @instr.«ARRAY.COPY» typeidx' typeidx'' => ((wfB_typeidx (typeidx')) && (wfB_typeidx (typeidx'')))
  | @instr.«ARRAY.INIT_DATA» typeidx' dataidx' => ((wfB_typeidx (typeidx')) && (wfB_dataidx (dataidx')))
  | @instr.«ARRAY.INIT_ELEM» typeidx' elemidx' => ((wfB_typeidx (typeidx')) && (wfB_elemidx (elemidx')))
  | @instr.«EXTERN.CONVERT_ANY» => true
  | @instr.«ANY.CONVERT_EXTERN» => true
  | @instr.CONST numtype' a => (wfB_num_ (numtype') (a))
  | @instr.UNOP numtype' a => (wfB_unop_ (numtype') (a))
  | @instr.BINOP numtype' a => true
  | @instr.TESTOP numtype' a => true
  | @instr.RELOP numtype' a => true
  | @instr.CVTOP numtype_1 numtype_2 a => (wfB_cvtop__ (numtype_2) (numtype_1) (a))
  | @instr.VCONST vectype' a => (wfB_vec_ (vectype.to_Vnn (vectype')) (a))
  | @instr.VVUNOP vectype' vvunop' => true
  | @instr.VVBINOP vectype' vvbinop' => true
  | @instr.VVTERNOP vectype' vvternop' => true
  | @instr.VVTESTOP vectype' vvtestop' => true
  | @instr.VUNOP shape' a => ((wfB_shape (shape')) && (wfB_vunop_ (shape') (a)))
  | @instr.VBINOP shape' a => ((wfB_shape (shape')) && (wfB_vbinop_ (shape') (a)))
  | @instr.VTERNOP shape' a => (wfB_shape (shape'))
  | @instr.VTESTOP shape' a => (wfB_shape (shape'))
  | @instr.VRELOP shape' a => ((wfB_shape (shape')) && (wfB_vrelop_ (shape') (a)))
  | @instr.VSHIFTOP ishape' a => (wfB_ishape (ishape'))
  | @instr.VBITMASK a => (wfB_ishape (a))
  | @instr.VSWIZZLOP bshape' a => (wfB_bshape (bshape'))
  | @instr.VSHUFFLE bshape' «laneidx*» => ((wfB_bshape (bshape')) && ((«laneidx*»).all (fun v1225 => (wfB_laneidx (v1225))) && decide ((((@dim.«%».ok? (List.length («laneidx*»)))) >>= fun _ => some (decide (@dim.«%» (List.length («laneidx*»)) = «$dim» (((match bshape' with | bshape.«%» x0 => x0)))))) = some true)))
  | @instr.VEXTUNOP ishape_1 ishape_2 a => ((wfB_ishape (ishape_1)) && ((wfB_ishape (ishape_2)) && (wfB_vextunop__ (ishape_2) (ishape_1) (a))))
  | @instr.VEXTBINOP ishape_1 ishape_2 a => ((wfB_ishape (ishape_1)) && ((wfB_ishape (ishape_2)) && (wfB_vextbinop__ (ishape_2) (ishape_1) (a))))
  | @instr.VEXTTERNOP ishape_1 ishape_2 a => ((wfB_ishape (ishape_1)) && ((wfB_ishape (ishape_2)) && (wfB_vextternop__ (ishape_2) (ishape_1) (a))))
  | @instr.VNARROW ishape_1 ishape_2 sx' => ((wfB_ishape (ishape_1)) && ((wfB_ishape (ishape_2)) && decide (((decide («$lsize» («$lanetype» (((match ishape_2 with | ishape.«%» x0 => x0)))) = ((2 : Nat) * «$lsize» («$lanetype» (((match ishape_1 with | ishape.«%» x0 => x0)))))) && decide (((2 : Nat) * «$lsize» («$lanetype» (((match ishape_1 with | ishape.«%» x0 => x0))))) ≤ (32 : Nat)))) = true)))
  | @instr.VCVTOP shape_1 shape_2 a => ((wfB_shape (shape_1)) && ((wfB_shape (shape_2)) && (wfB_vcvtop__ (shape_2) (shape_1) (a))))
  | @instr.VSPLAT a => (wfB_shape (a))
  | @instr.VEXTRACT_LANE shape' «sx?» laneidx' => ((wfB_shape (shape')) && ((wfB_laneidx (laneidx')) && decide ((decide (decide («sx?» ≠ none) = decide («$lanetype» (shape') ≠ numtype.to_lanetype («$lunpack» («$lanetype» (shape')))))) = true)))
  | @instr.VREPLACE_LANE shape' laneidx' => ((wfB_shape (shape')) && (wfB_laneidx (laneidx')))
  | @instr.«REF.I31_NUM» a => (wfB_u31 (a))
  | @instr.«REF.NULL_ADDR» => true
  | @instr.«REF.STRUCT_ADDR» a => true
  | @instr.«REF.ARRAY_ADDR» a => true
  | @instr.«REF.FUNC_ADDR» a => true
  | @instr.«REF.EXN_ADDR» a => true
  | @instr.«REF.HOST_ADDR» a => true
  | @instr.«REF.EXTERN» a => (wfB_ref (a))
  | @instr.«LABEL_%{%}%» n' «instr*» «instr*'» => ((wfB_instr_list «instr*») && (wfB_instr_list «instr*'»))
  | @instr.«FRAME_%{%}%» n' frame' «instr*» => ((wfB_frame (frame')) && (wfB_instr_list «instr*»))
  | @instr.«HANDLER_%{%}%» n' «catch*» «instr*» => ((«catch*»).all (fun v1229 => (wfB_catch (v1229))) && (wfB_instr_list «instr*»))
  | @instr.TRAP => true
termination_by structural x => x

def wfB_instr_list : List instr → Bool
  | [] => true
  | x :: xs => wfB_instr x && wfB_instr_list xs
termination_by structural x => x

end

mutual
theorem wfB_instr_sound  : ∀ {x : instr}, wfB_instr  x = true → instr.wf  x
  | @instr.NOP, h => by
    simp only [wfB_instr] at h
    exact instr.wf.NOP 
  | @instr.UNREACHABLE, h => by
    simp only [wfB_instr] at h
    exact instr.wf.UNREACHABLE 
  | @instr.DROP, h => by
    simp only [wfB_instr] at h
    exact instr.wf.DROP 
  | @instr.SELECT a, h => by
    simp only [wfB_instr] at h
    have h0 := h
    exact instr.wf.SELECT (optAll (fun v1210 ho2 => (allL (fun v1211 hv3 => (wfB_valtype_sound hv3)) ho2)) h0)
  | @instr.BLOCK blocktype' «instr*», h => by
    simp only [wfB_instr] at h
    obtain ⟨h0, h⟩ := andT h
    have h1 := h
    exact instr.wf.BLOCK (wfB_blocktype_sound h0) (wfB_instr_list_sound h1)
  | @instr.LOOP blocktype' «instr*», h => by
    simp only [wfB_instr] at h
    obtain ⟨h0, h⟩ := andT h
    have h1 := h
    exact instr.wf.LOOP (wfB_blocktype_sound h0) (wfB_instr_list_sound h1)
  | @instr.«IF%%ELSE%» blocktype' «instr*» «instr*'», h => by
    simp only [wfB_instr] at h
    obtain ⟨h0, h⟩ := andT h
    obtain ⟨h1, h⟩ := andT h
    have h2 := h
    exact instr.wf.«IF%%ELSE%» (wfB_blocktype_sound h0) (wfB_instr_list_sound h1) (wfB_instr_list_sound h2)
  | @instr.BR a, h => by
    simp only [wfB_instr] at h
    have h0 := h
    exact instr.wf.BR (wfB_labelidx_sound h0)
  | @instr.BR_IF a, h => by
    simp only [wfB_instr] at h
    have h0 := h
    exact instr.wf.BR_IF (wfB_labelidx_sound h0)
  | @instr.BR_TABLE «labelidx*» labelidx', h => by
    simp only [wfB_instr] at h
    obtain ⟨h0, h⟩ := andT h
    have h1 := h
    exact instr.wf.BR_TABLE (allL (fun v1216 hv2 => (wfB_labelidx_sound hv2)) h0) (wfB_labelidx_sound h1)
  | @instr.BR_ON_NULL a, h => by
    simp only [wfB_instr] at h
    have h0 := h
    exact instr.wf.BR_ON_NULL (wfB_labelidx_sound h0)
  | @instr.BR_ON_NON_NULL a, h => by
    simp only [wfB_instr] at h
    have h0 := h
    exact instr.wf.BR_ON_NON_NULL (wfB_labelidx_sound h0)
  | @instr.BR_ON_CAST labelidx' reftype' reftype'', h => by
    simp only [wfB_instr] at h
    obtain ⟨h0, h⟩ := andT h
    obtain ⟨h1, h⟩ := andT h
    have h2 := h
    exact instr.wf.BR_ON_CAST (wfB_labelidx_sound h0) (wfB_reftype_sound h1) (wfB_reftype_sound h2)
  | @instr.BR_ON_CAST_FAIL labelidx' reftype' reftype'', h => by
    simp only [wfB_instr] at h
    obtain ⟨h0, h⟩ := andT h
    obtain ⟨h1, h⟩ := andT h
    have h2 := h
    exact instr.wf.BR_ON_CAST_FAIL (wfB_labelidx_sound h0) (wfB_reftype_sound h1) (wfB_reftype_sound h2)
  | @instr.CALL a, h => by
    simp only [wfB_instr] at h
    have h0 := h
    exact instr.wf.CALL (wfB_funcidx_sound h0)
  | @instr.CALL_REF a, h => by
    simp only [wfB_instr] at h
    have h0 := h
    exact instr.wf.CALL_REF (wfB_typeuse_sound h0)
  | @instr.CALL_INDIRECT tableidx' typeuse', h => by
    simp only [wfB_instr] at h
    obtain ⟨h0, h⟩ := andT h
    have h1 := h
    exact instr.wf.CALL_INDIRECT (wfB_tableidx_sound h0) (wfB_typeuse_sound h1)
  | @instr.RETURN, h => by
    simp only [wfB_instr] at h
    exact instr.wf.RETURN 
  | @instr.RETURN_CALL a, h => by
    simp only [wfB_instr] at h
    have h0 := h
    exact instr.wf.RETURN_CALL (wfB_funcidx_sound h0)
  | @instr.RETURN_CALL_REF a, h => by
    simp only [wfB_instr] at h
    have h0 := h
    exact instr.wf.RETURN_CALL_REF (wfB_typeuse_sound h0)
  | @instr.RETURN_CALL_INDIRECT tableidx' typeuse', h => by
    simp only [wfB_instr] at h
    obtain ⟨h0, h⟩ := andT h
    have h1 := h
    exact instr.wf.RETURN_CALL_INDIRECT (wfB_tableidx_sound h0) (wfB_typeuse_sound h1)
  | @instr.THROW a, h => by
    simp only [wfB_instr] at h
    have h0 := h
    exact instr.wf.THROW (wfB_tagidx_sound h0)
  | @instr.THROW_REF, h => by
    simp only [wfB_instr] at h
    exact instr.wf.THROW_REF 
  | @instr.TRY_TABLE blocktype' a «instr*», h => by
    simp only [wfB_instr] at h
    obtain ⟨h0, h⟩ := andT h
    obtain ⟨h1, h⟩ := andT h
    have h2 := h
    exact instr.wf.TRY_TABLE (wfB_blocktype_sound h0) (wfB_list_sound h1) (wfB_instr_list_sound h2)
  | @instr.«LOCAL.GET» a, h => by
    simp only [wfB_instr] at h
    have h0 := h
    exact instr.wf.«LOCAL.GET» (wfB_localidx_sound h0)
  | @instr.«LOCAL.SET» a, h => by
    simp only [wfB_instr] at h
    have h0 := h
    exact instr.wf.«LOCAL.SET» (wfB_localidx_sound h0)
  | @instr.«LOCAL.TEE» a, h => by
    simp only [wfB_instr] at h
    have h0 := h
    exact instr.wf.«LOCAL.TEE» (wfB_localidx_sound h0)
  | @instr.«GLOBAL.GET» a, h => by
    simp only [wfB_instr] at h
    have h0 := h
    exact instr.wf.«GLOBAL.GET» (wfB_globalidx_sound h0)
  | @instr.«GLOBAL.SET» a, h => by
    simp only [wfB_instr] at h
    have h0 := h
    exact instr.wf.«GLOBAL.SET» (wfB_globalidx_sound h0)
  | @instr.«TABLE.GET» a, h => by
    simp only [wfB_instr] at h
    have h0 := h
    exact instr.wf.«TABLE.GET» (wfB_tableidx_sound h0)
  | @instr.«TABLE.SET» a, h => by
    simp only [wfB_instr] at h
    have h0 := h
    exact instr.wf.«TABLE.SET» (wfB_tableidx_sound h0)
  | @instr.«TABLE.SIZE» a, h => by
    simp only [wfB_instr] at h
    have h0 := h
    exact instr.wf.«TABLE.SIZE» (wfB_tableidx_sound h0)
  | @instr.«TABLE.GROW» a, h => by
    simp only [wfB_instr] at h
    have h0 := h
    exact instr.wf.«TABLE.GROW» (wfB_tableidx_sound h0)
  | @instr.«TABLE.FILL» a, h => by
    simp only [wfB_instr] at h
    have h0 := h
    exact instr.wf.«TABLE.FILL» (wfB_tableidx_sound h0)
  | @instr.«TABLE.COPY» tableidx' tableidx'', h => by
    simp only [wfB_instr] at h
    obtain ⟨h0, h⟩ := andT h
    have h1 := h
    exact instr.wf.«TABLE.COPY» (wfB_tableidx_sound h0) (wfB_tableidx_sound h1)
  | @instr.«TABLE.INIT» tableidx' elemidx', h => by
    simp only [wfB_instr] at h
    obtain ⟨h0, h⟩ := andT h
    have h1 := h
    exact instr.wf.«TABLE.INIT» (wfB_tableidx_sound h0) (wfB_elemidx_sound h1)
  | @instr.«ELEM.DROP» a, h => by
    simp only [wfB_instr] at h
    have h0 := h
    exact instr.wf.«ELEM.DROP» (wfB_elemidx_sound h0)
  | @instr.LOAD numtype' a memidx' memarg', h => by
    simp only [wfB_instr] at h
    obtain ⟨h0, h⟩ := andT h
    obtain ⟨h1, h⟩ := andT h
    have h2 := h
    exact instr.wf.LOAD (optAll (fun v1218 ho2 => (wfB_loadop__sound ho2)) h0) (wfB_memidx_sound h1) (wfB_memarg_sound h2)
  | @instr.STORE numtype' a memidx' memarg', h => by
    simp only [wfB_instr] at h
    obtain ⟨h0, h⟩ := andT h
    obtain ⟨h1, h⟩ := andT h
    have h2 := h
    exact instr.wf.STORE (optAll (fun v1219 ho2 => (wfB_storeop__sound ho2)) h0) (wfB_memidx_sound h1) (wfB_memarg_sound h2)
  | @instr.VLOAD vectype' a memidx' memarg', h => by
    simp only [wfB_instr] at h
    obtain ⟨h0, h⟩ := andT h
    obtain ⟨h1, h⟩ := andT h
    have h2 := h
    exact instr.wf.VLOAD (optAll (fun v1220 ho2 => (wfB_vloadop__sound ho2)) h0) (wfB_memidx_sound h1) (wfB_memarg_sound h2)
  | @instr.VLOAD_LANE vectype' sz' memidx' memarg' laneidx', h => by
    simp only [wfB_instr] at h
    obtain ⟨h0, h⟩ := andT h
    obtain ⟨h1, h⟩ := andT h
    obtain ⟨h2, h⟩ := andT h
    have h3 := h
    exact instr.wf.VLOAD_LANE (wfB_sz_sound h0) (wfB_memidx_sound h1) (wfB_memarg_sound h2) (wfB_laneidx_sound h3)
  | @instr.VSTORE vectype' memidx' memarg', h => by
    simp only [wfB_instr] at h
    obtain ⟨h0, h⟩ := andT h
    have h1 := h
    exact instr.wf.VSTORE (wfB_memidx_sound h0) (wfB_memarg_sound h1)
  | @instr.VSTORE_LANE vectype' sz' memidx' memarg' laneidx', h => by
    simp only [wfB_instr] at h
    obtain ⟨h0, h⟩ := andT h
    obtain ⟨h1, h⟩ := andT h
    obtain ⟨h2, h⟩ := andT h
    have h3 := h
    exact instr.wf.VSTORE_LANE (wfB_sz_sound h0) (wfB_memidx_sound h1) (wfB_memarg_sound h2) (wfB_laneidx_sound h3)
  | @instr.«MEMORY.SIZE» a, h => by
    simp only [wfB_instr] at h
    have h0 := h
    exact instr.wf.«MEMORY.SIZE» (wfB_memidx_sound h0)
  | @instr.«MEMORY.GROW» a, h => by
    simp only [wfB_instr] at h
    have h0 := h
    exact instr.wf.«MEMORY.GROW» (wfB_memidx_sound h0)
  | @instr.«MEMORY.FILL» a, h => by
    simp only [wfB_instr] at h
    have h0 := h
    exact instr.wf.«MEMORY.FILL» (wfB_memidx_sound h0)
  | @instr.«MEMORY.COPY» memidx' memidx'', h => by
    simp only [wfB_instr] at h
    obtain ⟨h0, h⟩ := andT h
    have h1 := h
    exact instr.wf.«MEMORY.COPY» (wfB_memidx_sound h0) (wfB_memidx_sound h1)
  | @instr.«MEMORY.INIT» memidx' dataidx', h => by
    simp only [wfB_instr] at h
    obtain ⟨h0, h⟩ := andT h
    have h1 := h
    exact instr.wf.«MEMORY.INIT» (wfB_memidx_sound h0) (wfB_dataidx_sound h1)
  | @instr.«ATOMIC.LOAD» Inn' «sz?» memidx' memarg', h => by
    simp only [wfB_instr] at h
    obtain ⟨h0, h⟩ := andT h
    obtain ⟨h1, h⟩ := andT h
    have h2 := h
    exact instr.wf.«ATOMIC.LOAD» (optAll (fun v1221 ho2 => (wfB_sz_sound ho2)) h0) (wfB_memidx_sound h1) (wfB_memarg_sound h2)
  | @instr.«ATOMIC.STORE» Inn' «sz?» memidx' memarg', h => by
    simp only [wfB_instr] at h
    obtain ⟨h0, h⟩ := andT h
    obtain ⟨h1, h⟩ := andT h
    have h2 := h
    exact instr.wf.«ATOMIC.STORE» (optAll (fun v1222 ho2 => (wfB_sz_sound ho2)) h0) (wfB_memidx_sound h1) (wfB_memarg_sound h2)
  | @instr.«ATOMIC.RMW» Inn' «sz?» atomicop' memidx' memarg', h => by
    simp only [wfB_instr] at h
    obtain ⟨h0, h⟩ := andT h
    obtain ⟨h1, h⟩ := andT h
    have h2 := h
    exact instr.wf.«ATOMIC.RMW» (optAll (fun v1223 ho2 => (wfB_sz_sound ho2)) h0) (wfB_memidx_sound h1) (wfB_memarg_sound h2)
  | @instr.«ATOMIC.CMPXCHG» Inn' «sz?» memidx' memarg', h => by
    simp only [wfB_instr] at h
    obtain ⟨h0, h⟩ := andT h
    obtain ⟨h1, h⟩ := andT h
    have h2 := h
    exact instr.wf.«ATOMIC.CMPXCHG» (optAll (fun v1224 ho2 => (wfB_sz_sound ho2)) h0) (wfB_memidx_sound h1) (wfB_memarg_sound h2)
  | @instr.«MEMORY.ATOMIC.NOTIFY» memidx' memarg', h => by
    simp only [wfB_instr] at h
    obtain ⟨h0, h⟩ := andT h
    have h1 := h
    exact instr.wf.«MEMORY.ATOMIC.NOTIFY» (wfB_memidx_sound h0) (wfB_memarg_sound h1)
  | @instr.«MEMORY.ATOMIC.WAIT» Inn' memidx' memarg', h => by
    simp only [wfB_instr] at h
    obtain ⟨h0, h⟩ := andT h
    have h1 := h
    exact instr.wf.«MEMORY.ATOMIC.WAIT» (wfB_memidx_sound h0) (wfB_memarg_sound h1)
  | @instr.«ATOMIC.FENCE», h => by
    simp only [wfB_instr] at h
    exact instr.wf.«ATOMIC.FENCE» 
  | @instr.«DATA.DROP» a, h => by
    simp only [wfB_instr] at h
    have h0 := h
    exact instr.wf.«DATA.DROP» (wfB_dataidx_sound h0)
  | @instr.«REF.NULL» a, h => by
    simp only [wfB_instr] at h
    have h0 := h
    exact instr.wf.«REF.NULL» (wfB_heaptype_sound h0)
  | @instr.«REF.IS_NULL», h => by
    simp only [wfB_instr] at h
    exact instr.wf.«REF.IS_NULL» 
  | @instr.«REF.AS_NON_NULL», h => by
    simp only [wfB_instr] at h
    exact instr.wf.«REF.AS_NON_NULL» 
  | @instr.«REF.EQ», h => by
    simp only [wfB_instr] at h
    exact instr.wf.«REF.EQ» 
  | @instr.«REF.TEST» a, h => by
    simp only [wfB_instr] at h
    have h0 := h
    exact instr.wf.«REF.TEST» (wfB_reftype_sound h0)
  | @instr.«REF.CAST» a, h => by
    simp only [wfB_instr] at h
    have h0 := h
    exact instr.wf.«REF.CAST» (wfB_reftype_sound h0)
  | @instr.«REF.FUNC» a, h => by
    simp only [wfB_instr] at h
    have h0 := h
    exact instr.wf.«REF.FUNC» (wfB_funcidx_sound h0)
  | @instr.«REF.I31», h => by
    simp only [wfB_instr] at h
    exact instr.wf.«REF.I31» 
  | @instr.«I31.GET» a, h => by
    simp only [wfB_instr] at h
    exact instr.wf.«I31.GET» 
  | @instr.«STRUCT.NEW» a, h => by
    simp only [wfB_instr] at h
    have h0 := h
    exact instr.wf.«STRUCT.NEW» (wfB_typeidx_sound h0)
  | @instr.«STRUCT.NEW_DEFAULT» a, h => by
    simp only [wfB_instr] at h
    have h0 := h
    exact instr.wf.«STRUCT.NEW_DEFAULT» (wfB_typeidx_sound h0)
  | @instr.«STRUCT.GET» «sx?» typeidx' fieldidx', h => by
    simp only [wfB_instr] at h
    obtain ⟨h0, h⟩ := andT h
    have h1 := h
    exact instr.wf.«STRUCT.GET» (wfB_typeidx_sound h0) (wfB_fieldidx_sound h1)
  | @instr.«STRUCT.SET» typeidx' fieldidx', h => by
    simp only [wfB_instr] at h
    obtain ⟨h0, h⟩ := andT h
    have h1 := h
    exact instr.wf.«STRUCT.SET» (wfB_typeidx_sound h0) (wfB_fieldidx_sound h1)
  | @instr.«ARRAY.NEW» a, h => by
    simp only [wfB_instr] at h
    have h0 := h
    exact instr.wf.«ARRAY.NEW» (wfB_typeidx_sound h0)
  | @instr.«ARRAY.NEW_DEFAULT» a, h => by
    simp only [wfB_instr] at h
    have h0 := h
    exact instr.wf.«ARRAY.NEW_DEFAULT» (wfB_typeidx_sound h0)
  | @instr.«ARRAY.NEW_FIXED» typeidx' u32', h => by
    simp only [wfB_instr] at h
    obtain ⟨h0, h⟩ := andT h
    have h1 := h
    exact instr.wf.«ARRAY.NEW_FIXED» (wfB_typeidx_sound h0) (wfB_u32_sound h1)
  | @instr.«ARRAY.NEW_DATA» typeidx' dataidx', h => by
    simp only [wfB_instr] at h
    obtain ⟨h0, h⟩ := andT h
    have h1 := h
    exact instr.wf.«ARRAY.NEW_DATA» (wfB_typeidx_sound h0) (wfB_dataidx_sound h1)
  | @instr.«ARRAY.NEW_ELEM» typeidx' elemidx', h => by
    simp only [wfB_instr] at h
    obtain ⟨h0, h⟩ := andT h
    have h1 := h
    exact instr.wf.«ARRAY.NEW_ELEM» (wfB_typeidx_sound h0) (wfB_elemidx_sound h1)
  | @instr.«ARRAY.GET» «sx?» typeidx', h => by
    simp only [wfB_instr] at h
    have h0 := h
    exact instr.wf.«ARRAY.GET» (wfB_typeidx_sound h0)
  | @instr.«ARRAY.SET» a, h => by
    simp only [wfB_instr] at h
    have h0 := h
    exact instr.wf.«ARRAY.SET» (wfB_typeidx_sound h0)
  | @instr.«ARRAY.LEN», h => by
    simp only [wfB_instr] at h
    exact instr.wf.«ARRAY.LEN» 
  | @instr.«ARRAY.FILL» a, h => by
    simp only [wfB_instr] at h
    have h0 := h
    exact instr.wf.«ARRAY.FILL» (wfB_typeidx_sound h0)
  | @instr.«ARRAY.COPY» typeidx' typeidx'', h => by
    simp only [wfB_instr] at h
    obtain ⟨h0, h⟩ := andT h
    have h1 := h
    exact instr.wf.«ARRAY.COPY» (wfB_typeidx_sound h0) (wfB_typeidx_sound h1)
  | @instr.«ARRAY.INIT_DATA» typeidx' dataidx', h => by
    simp only [wfB_instr] at h
    obtain ⟨h0, h⟩ := andT h
    have h1 := h
    exact instr.wf.«ARRAY.INIT_DATA» (wfB_typeidx_sound h0) (wfB_dataidx_sound h1)
  | @instr.«ARRAY.INIT_ELEM» typeidx' elemidx', h => by
    simp only [wfB_instr] at h
    obtain ⟨h0, h⟩ := andT h
    have h1 := h
    exact instr.wf.«ARRAY.INIT_ELEM» (wfB_typeidx_sound h0) (wfB_elemidx_sound h1)
  | @instr.«EXTERN.CONVERT_ANY», h => by
    simp only [wfB_instr] at h
    exact instr.wf.«EXTERN.CONVERT_ANY» 
  | @instr.«ANY.CONVERT_EXTERN», h => by
    simp only [wfB_instr] at h
    exact instr.wf.«ANY.CONVERT_EXTERN» 
  | @instr.CONST numtype' a, h => by
    simp only [wfB_instr] at h
    have h0 := h
    exact instr.wf.CONST (wfB_num__sound h0)
  | @instr.UNOP numtype' a, h => by
    simp only [wfB_instr] at h
    have h0 := h
    exact instr.wf.UNOP (wfB_unop__sound h0)
  | @instr.BINOP numtype' a, h => by
    simp only [wfB_instr] at h
    exact instr.wf.BINOP 
  | @instr.TESTOP numtype' a, h => by
    simp only [wfB_instr] at h
    exact instr.wf.TESTOP 
  | @instr.RELOP numtype' a, h => by
    simp only [wfB_instr] at h
    exact instr.wf.RELOP 
  | @instr.CVTOP numtype_1 numtype_2 a, h => by
    simp only [wfB_instr] at h
    have h0 := h
    exact instr.wf.CVTOP (wfB_cvtop___sound h0)
  | @instr.VCONST vectype' a, h => by
    simp only [wfB_instr] at h
    have h0 := h
    exact instr.wf.VCONST (wfB_vec__sound h0)
  | @instr.VVUNOP vectype' vvunop', h => by
    simp only [wfB_instr] at h
    exact instr.wf.VVUNOP 
  | @instr.VVBINOP vectype' vvbinop', h => by
    simp only [wfB_instr] at h
    exact instr.wf.VVBINOP 
  | @instr.VVTERNOP vectype' vvternop', h => by
    simp only [wfB_instr] at h
    exact instr.wf.VVTERNOP 
  | @instr.VVTESTOP vectype' vvtestop', h => by
    simp only [wfB_instr] at h
    exact instr.wf.VVTESTOP 
  | @instr.VUNOP shape' a, h => by
    simp only [wfB_instr] at h
    obtain ⟨h0, h⟩ := andT h
    have h1 := h
    exact instr.wf.VUNOP (wfB_shape_sound h0) (wfB_vunop__sound h1)
  | @instr.VBINOP shape' a, h => by
    simp only [wfB_instr] at h
    obtain ⟨h0, h⟩ := andT h
    have h1 := h
    exact instr.wf.VBINOP (wfB_shape_sound h0) (wfB_vbinop__sound h1)
  | @instr.VTERNOP shape' a, h => by
    simp only [wfB_instr] at h
    have h0 := h
    exact instr.wf.VTERNOP (wfB_shape_sound h0)
  | @instr.VTESTOP shape' a, h => by
    simp only [wfB_instr] at h
    have h0 := h
    exact instr.wf.VTESTOP (wfB_shape_sound h0)
  | @instr.VRELOP shape' a, h => by
    simp only [wfB_instr] at h
    obtain ⟨h0, h⟩ := andT h
    have h1 := h
    exact instr.wf.VRELOP (wfB_shape_sound h0) (wfB_vrelop__sound h1)
  | @instr.VSHIFTOP ishape' a, h => by
    simp only [wfB_instr] at h
    have h0 := h
    exact instr.wf.VSHIFTOP (wfB_ishape_sound h0)
  | @instr.VBITMASK a, h => by
    simp only [wfB_instr] at h
    have h0 := h
    exact instr.wf.VBITMASK (wfB_ishape_sound h0)
  | @instr.VSWIZZLOP bshape' a, h => by
    simp only [wfB_instr] at h
    have h0 := h
    exact instr.wf.VSWIZZLOP (wfB_bshape_sound h0)
  | @instr.VSHUFFLE bshape' «laneidx*», h => by
    simp only [wfB_instr] at h
    obtain ⟨h0, h⟩ := andT h
    obtain ⟨h1, h⟩ := andT h
    have h2 := h
    exact instr.wf.VSHUFFLE (wfB_bshape_sound h0) (allL (fun v1225 hv2 => (wfB_laneidx_sound hv2)) h1) (by have hh := of_decide_eq_true h2; (try simp only [decide_to_cls] at hh ⊢); exact hh)
  | @instr.VEXTUNOP ishape_1 ishape_2 a, h => by
    simp only [wfB_instr] at h
    obtain ⟨h0, h⟩ := andT h
    obtain ⟨h1, h⟩ := andT h
    have h2 := h
    exact instr.wf.VEXTUNOP (wfB_ishape_sound h0) (wfB_ishape_sound h1) (wfB_vextunop___sound h2)
  | @instr.VEXTBINOP ishape_1 ishape_2 a, h => by
    simp only [wfB_instr] at h
    obtain ⟨h0, h⟩ := andT h
    obtain ⟨h1, h⟩ := andT h
    have h2 := h
    exact instr.wf.VEXTBINOP (wfB_ishape_sound h0) (wfB_ishape_sound h1) (wfB_vextbinop___sound h2)
  | @instr.VEXTTERNOP ishape_1 ishape_2 a, h => by
    simp only [wfB_instr] at h
    obtain ⟨h0, h⟩ := andT h
    obtain ⟨h1, h⟩ := andT h
    have h2 := h
    exact instr.wf.VEXTTERNOP (wfB_ishape_sound h0) (wfB_ishape_sound h1) (wfB_vextternop___sound h2)
  | @instr.VNARROW ishape_1 ishape_2 sx', h => by
    simp only [wfB_instr] at h
    obtain ⟨h0, h⟩ := andT h
    obtain ⟨h1, h⟩ := andT h
    have h2 := h
    exact instr.wf.VNARROW (wfB_ishape_sound h0) (wfB_ishape_sound h1) (by have hh := of_decide_eq_true h2; (try simp only [decide_to_cls] at hh ⊢); exact hh)
  | @instr.VCVTOP shape_1 shape_2 a, h => by
    simp only [wfB_instr] at h
    obtain ⟨h0, h⟩ := andT h
    obtain ⟨h1, h⟩ := andT h
    have h2 := h
    exact instr.wf.VCVTOP (wfB_shape_sound h0) (wfB_shape_sound h1) (wfB_vcvtop___sound h2)
  | @instr.VSPLAT a, h => by
    simp only [wfB_instr] at h
    have h0 := h
    exact instr.wf.VSPLAT (wfB_shape_sound h0)
  | @instr.VEXTRACT_LANE shape' «sx?» laneidx', h => by
    simp only [wfB_instr] at h
    obtain ⟨h0, h⟩ := andT h
    obtain ⟨h1, h⟩ := andT h
    have h2 := h
    exact instr.wf.VEXTRACT_LANE (wfB_shape_sound h0) (wfB_laneidx_sound h1) (by have hh := of_decide_eq_true h2; (try simp only [decide_to_cls] at hh ⊢); exact hh)
  | @instr.VREPLACE_LANE shape' laneidx', h => by
    simp only [wfB_instr] at h
    obtain ⟨h0, h⟩ := andT h
    have h1 := h
    exact instr.wf.VREPLACE_LANE (wfB_shape_sound h0) (wfB_laneidx_sound h1)
  | @instr.«REF.I31_NUM» a, h => by
    simp only [wfB_instr] at h
    have h0 := h
    exact instr.wf.«REF.I31_NUM» (wfB_u31_sound h0)
  | @instr.«REF.NULL_ADDR», h => by
    simp only [wfB_instr] at h
    exact instr.wf.«REF.NULL_ADDR» 
  | @instr.«REF.STRUCT_ADDR» a, h => by
    simp only [wfB_instr] at h
    exact instr.wf.«REF.STRUCT_ADDR» 
  | @instr.«REF.ARRAY_ADDR» a, h => by
    simp only [wfB_instr] at h
    exact instr.wf.«REF.ARRAY_ADDR» 
  | @instr.«REF.FUNC_ADDR» a, h => by
    simp only [wfB_instr] at h
    exact instr.wf.«REF.FUNC_ADDR» 
  | @instr.«REF.EXN_ADDR» a, h => by
    simp only [wfB_instr] at h
    exact instr.wf.«REF.EXN_ADDR» 
  | @instr.«REF.HOST_ADDR» a, h => by
    simp only [wfB_instr] at h
    exact instr.wf.«REF.HOST_ADDR» 
  | @instr.«REF.EXTERN» a, h => by
    simp only [wfB_instr] at h
    have h0 := h
    exact instr.wf.«REF.EXTERN» (wfB_ref_sound h0)
  | @instr.«LABEL_%{%}%» n' «instr*» «instr*'», h => by
    simp only [wfB_instr] at h
    obtain ⟨h0, h⟩ := andT h
    have h1 := h
    exact instr.wf.«LABEL_%{%}%» (wfB_instr_list_sound h0) (wfB_instr_list_sound h1)
  | @instr.«FRAME_%{%}%» n' frame' «instr*», h => by
    simp only [wfB_instr] at h
    obtain ⟨h0, h⟩ := andT h
    have h1 := h
    exact instr.wf.«FRAME_%{%}%» (wfB_frame_sound h0) (wfB_instr_list_sound h1)
  | @instr.«HANDLER_%{%}%» n' «catch*» «instr*», h => by
    simp only [wfB_instr] at h
    obtain ⟨h0, h⟩ := andT h
    have h1 := h
    exact instr.wf.«HANDLER_%{%}%» (allL (fun v1229 hv2 => (wfB_catch_sound hv2)) h0) (wfB_instr_list_sound h1)
  | @instr.TRAP, h => by
    simp only [wfB_instr] at h
    exact instr.wf.TRAP 
termination_by structural x => x

theorem wfB_instr_list_sound : ∀ {xs : List instr}, wfB_instr_list xs = true → ∀ v ∈ xs, instr.wf v
  | [], _ => by intro v hv; simp at hv
  | x :: xs, h => by
    rw [wfB_instr_list] at h
    obtain ⟨h1, h2⟩ := andT h
    have ih1 := wfB_instr_sound h1
    have ih2 := wfB_instr_list_sound h2
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact ih1
    · exact ih2 v hv
termination_by structural xs => xs

end

def wfB_expr  (x : expr) : Bool := (x).all (fun v1231 => (wfB_instr (v1231)))

theorem wfB_expr_sound  {x : expr} (h : wfB_expr  x = true) : expr.wf  x := by
  unfold wfB_expr at h
  exact (allL (fun v1231 hv1 => (wfB_instr_sound hv1)) h)

def wfB_elemmode  : elemmode → Bool
  | @elemmode.ACTIVE tableidx' expr' => ((wfB_tableidx (tableidx')) && (wfB_expr (expr')))
  | @elemmode.PASSIVE => true
  | @elemmode.DECLARE => true

theorem wfB_elemmode_sound  : ∀ {x : elemmode}, wfB_elemmode  x = true → elemmode.wf  x
  | @elemmode.ACTIVE tableidx' expr', h => by
    simp only [wfB_elemmode] at h
    obtain ⟨h0, h⟩ := andT h
    have h1 := h
    exact elemmode.wf.ACTIVE (wfB_tableidx_sound h0) (wfB_expr_sound h1)
  | @elemmode.PASSIVE, h => by
    simp only [wfB_elemmode] at h
    exact elemmode.wf.PASSIVE 
  | @elemmode.DECLARE, h => by
    simp only [wfB_elemmode] at h
    exact elemmode.wf.DECLARE 

def wfB_datamode  : datamode → Bool
  | @datamode.ACTIVE memidx' expr' => ((wfB_memidx (memidx')) && (wfB_expr (expr')))
  | @datamode.PASSIVE => true

theorem wfB_datamode_sound  : ∀ {x : datamode}, wfB_datamode  x = true → datamode.wf  x
  | @datamode.ACTIVE memidx' expr', h => by
    simp only [wfB_datamode] at h
    obtain ⟨h0, h⟩ := andT h
    have h1 := h
    exact datamode.wf.ACTIVE (wfB_memidx_sound h0) (wfB_expr_sound h1)
  | @datamode.PASSIVE, h => by
    simp only [wfB_datamode] at h
    exact datamode.wf.PASSIVE 

def wfB_type  : type → Bool
  | @type.TYPE a => (wfB_rectype (a))

theorem wfB_type_sound  : ∀ {x : type}, wfB_type  x = true → type.wf  x
  | @type.TYPE a, h => by
    simp only [wfB_type] at h
    have h0 := h
    exact type.wf.TYPE (wfB_rectype_sound h0)

def wfB_tag  : tag → Bool
  | @tag.TAG a => (wfB_tagtype (a))

theorem wfB_tag_sound  : ∀ {x : tag}, wfB_tag  x = true → tag.wf  x
  | @tag.TAG a, h => by
    simp only [wfB_tag] at h
    have h0 := h
    exact tag.wf.TAG (wfB_tagtype_sound h0)

def wfB_global  : global → Bool
  | @global.GLOBAL globaltype' expr' => ((wfB_globaltype (globaltype')) && (wfB_expr (expr')))

theorem wfB_global_sound  : ∀ {x : global}, wfB_global  x = true → global.wf  x
  | @global.GLOBAL globaltype' expr', h => by
    simp only [wfB_global] at h
    obtain ⟨h0, h⟩ := andT h
    have h1 := h
    exact global.wf.GLOBAL (wfB_globaltype_sound h0) (wfB_expr_sound h1)

def wfB_mem  : mem → Bool
  | @mem.MEMORY a => (wfB_memtype (a))

theorem wfB_mem_sound  : ∀ {x : mem}, wfB_mem  x = true → mem.wf  x
  | @mem.MEMORY a, h => by
    simp only [wfB_mem] at h
    have h0 := h
    exact mem.wf.MEMORY (wfB_memtype_sound h0)

def wfB_table  : table → Bool
  | @table.TABLE tabletype' expr' => ((wfB_tabletype (tabletype')) && (wfB_expr (expr')))

theorem wfB_table_sound  : ∀ {x : table}, wfB_table  x = true → table.wf  x
  | @table.TABLE tabletype' expr', h => by
    simp only [wfB_table] at h
    obtain ⟨h0, h⟩ := andT h
    have h1 := h
    exact table.wf.TABLE (wfB_tabletype_sound h0) (wfB_expr_sound h1)

def wfB_data  : data → Bool
  | @data.DATA «byte*» datamode' => ((«byte*»).all (fun v1406 => (wfB_byte (v1406))) && (wfB_datamode (datamode')))

theorem wfB_data_sound  : ∀ {x : data}, wfB_data  x = true → data.wf  x
  | @data.DATA «byte*» datamode', h => by
    simp only [wfB_data] at h
    obtain ⟨h0, h⟩ := andT h
    have h1 := h
    exact data.wf.DATA (allL (fun v1406 hv2 => (wfB_byte_sound hv2)) h0) (wfB_datamode_sound h1)

def wfB_local  : «local» → Bool
  | @«local».LOCAL a => (wfB_valtype (a))

theorem wfB_local_sound  : ∀ {x : «local»}, wfB_local  x = true → «local».wf  x
  | @«local».LOCAL a, h => by
    simp only [wfB_local] at h
    have h0 := h
    exact «local».wf.LOCAL (wfB_valtype_sound h0)

def wfB_func  : func → Bool
  | @func.FUNC typeidx' «local*» expr' => ((wfB_typeidx (typeidx')) && ((«local*»).all (fun v1407 => (wfB_local (v1407))) && (wfB_expr (expr'))))

theorem wfB_func_sound  : ∀ {x : func}, wfB_func  x = true → func.wf  x
  | @func.FUNC typeidx' «local*» expr', h => by
    simp only [wfB_func] at h
    obtain ⟨h0, h⟩ := andT h
    obtain ⟨h1, h⟩ := andT h
    have h2 := h
    exact func.wf.FUNC (wfB_typeidx_sound h0) (allL (fun v1407 hv2 => (wfB_local_sound hv2)) h1) (wfB_expr_sound h2)

def wfB_elem  : elem → Bool
  | @elem.ELEM reftype' «expr*» elemmode' => ((wfB_reftype (reftype')) && ((«expr*»).all (fun v1408 => (wfB_expr (v1408))) && (wfB_elemmode (elemmode'))))

theorem wfB_elem_sound  : ∀ {x : elem}, wfB_elem  x = true → elem.wf  x
  | @elem.ELEM reftype' «expr*» elemmode', h => by
    simp only [wfB_elem] at h
    obtain ⟨h0, h⟩ := andT h
    obtain ⟨h1, h⟩ := andT h
    have h2 := h
    exact elem.wf.ELEM (wfB_reftype_sound h0) (allL (fun v1408 hv2 => (wfB_expr_sound hv2)) h1) (wfB_elemmode_sound h2)

def wfB_start  : start → Bool
  | @start.START a => (wfB_funcidx (a))

theorem wfB_start_sound  : ∀ {x : start}, wfB_start  x = true → start.wf  x
  | @start.START a, h => by
    simp only [wfB_start] at h
    have h0 := h
    exact start.wf.START (wfB_funcidx_sound h0)

def wfB_import  : «import» → Bool
  | @«import».IMPORT name' name'' externtype' => ((wfB_name (name')) && ((wfB_name (name'')) && (wfB_externtype (externtype'))))

theorem wfB_import_sound  : ∀ {x : «import»}, wfB_import  x = true → «import».wf  x
  | @«import».IMPORT name' name'' externtype', h => by
    simp only [wfB_import] at h
    obtain ⟨h0, h⟩ := andT h
    obtain ⟨h1, h⟩ := andT h
    have h2 := h
    exact «import».wf.IMPORT (wfB_name_sound h0) (wfB_name_sound h1) (wfB_externtype_sound h2)

def wfB_export  : «export» → Bool
  | @«export».EXPORT name' externidx' => ((wfB_name (name')) && (wfB_externidx (externidx')))

theorem wfB_export_sound  : ∀ {x : «export»}, wfB_export  x = true → «export».wf  x
  | @«export».EXPORT name' externidx', h => by
    simp only [wfB_export] at h
    obtain ⟨h0, h⟩ := andT h
    have h1 := h
    exact «export».wf.EXPORT (wfB_name_sound h0) (wfB_externidx_sound h1)

def wfB_module  : module → Bool
  | @module.MODULE a a' a'' a''' a'''' a''''' a'''''' a''''''' a'''''''' «start?» a''''''''' => ((wfB_list (type) (a)) && ((wfB_list («import») (a')) && ((wfB_list (tag) (a'')) && ((wfB_list (global) (a''')) && ((wfB_list (mem) (a'''')) && ((wfB_list (table) (a''''')) && ((wfB_list (func) (a'''''')) && ((wfB_list (data) (a''''''')) && ((wfB_list (elem) (a'''''''')) && ((optB «start?» (fun v1409 => (wfB_start (v1409)))) && (wfB_list («export») (a'''''''''))))))))))))

theorem wfB_module_sound  : ∀ {x : module}, wfB_module  x = true → module.wf  x
  | @module.MODULE a a' a'' a''' a'''' a''''' a'''''' a''''''' a'''''''' «start?» a''''''''', h => by
    simp only [wfB_module] at h
    obtain ⟨h0, h⟩ := andT h
    obtain ⟨h1, h⟩ := andT h
    obtain ⟨h2, h⟩ := andT h
    obtain ⟨h3, h⟩ := andT h
    obtain ⟨h4, h⟩ := andT h
    obtain ⟨h5, h⟩ := andT h
    obtain ⟨h6, h⟩ := andT h
    obtain ⟨h7, h⟩ := andT h
    obtain ⟨h8, h⟩ := andT h
    obtain ⟨h9, h⟩ := andT h
    have h10 := h
    exact module.wf.MODULE (wfB_list_sound h0) (wfB_list_sound h1) (wfB_list_sound h2) (wfB_list_sound h3) (wfB_list_sound h4) (wfB_list_sound h5) (wfB_list_sound h6) (wfB_list_sound h7) (wfB_list_sound h8) (optAll (fun v1409 ho2 => (wfB_start_sound ho2)) h9) (wfB_list_sound h10)

def wfB_localtype  : localtype → Bool
  | @localtype.«%%» init' valtype' => (wfB_valtype (valtype'))

theorem wfB_localtype_sound  : ∀ {x : localtype}, wfB_localtype  x = true → localtype.wf  x
  | @localtype.«%%» init' valtype', h => by
    simp only [wfB_localtype] at h
    have h0 := h
    exact localtype.wf.«%%» (wfB_valtype_sound h0)

def wfB_instrtype  : instrtype → Bool
  | @instrtype.«%->_%%» resulttype' «localidx*» resulttype'' => ((wfB_resulttype (resulttype')) && ((«localidx*»).all (fun v1563 => (wfB_localidx (v1563))) && (wfB_resulttype (resulttype''))))

theorem wfB_instrtype_sound  : ∀ {x : instrtype}, wfB_instrtype  x = true → instrtype.wf  x
  | @instrtype.«%->_%%» resulttype' «localidx*» resulttype'', h => by
    simp only [wfB_instrtype] at h
    obtain ⟨h0, h⟩ := andT h
    obtain ⟨h1, h⟩ := andT h
    have h2 := h
    exact instrtype.wf.«%->_%%» (wfB_resulttype_sound h0) (allL (fun v1563 hv2 => (wfB_localidx_sound hv2)) h1) (wfB_resulttype_sound h2)

def wfB_context  : context → Bool
  | @context.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 => ((f0).all (fun v1564 => (wfB_deftype (v1564))) && ((f1).all (fun v1565 => (wfB_tagtype (v1565))) && ((f2).all (fun v1566 => (wfB_globaltype (v1566))) && ((f3).all (fun v1567 => (wfB_memtype (v1567))) && ((f4).all (fun v1568 => (wfB_tabletype (v1568))) && ((f5).all (fun v1569 => (wfB_deftype (v1569))) && ((f7).all (fun v1570 => (wfB_elemtype (v1570))) && ((f8).all (fun v1571 => (wfB_localtype (v1571))) && ((f9).all (fun v1572 => (wfB_resulttype (v1572))) && ((optB f10 (fun v1573 => (wfB_resulttype (v1573)))) && ((f11).all (fun v1574 => (wfB_funcidx (v1574))) && (f12).all (fun v1575 => (wfB_subtype (v1575))))))))))))))

theorem wfB_context_sound  : ∀ {x : context}, wfB_context  x = true → context.wf  x
  | @context.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12, h => by
    simp only [wfB_context] at h
    obtain ⟨h0, h⟩ := andT h
    obtain ⟨h1, h⟩ := andT h
    obtain ⟨h2, h⟩ := andT h
    obtain ⟨h3, h⟩ := andT h
    obtain ⟨h4, h⟩ := andT h
    obtain ⟨h5, h⟩ := andT h
    obtain ⟨h6, h⟩ := andT h
    obtain ⟨h7, h⟩ := andT h
    obtain ⟨h8, h⟩ := andT h
    obtain ⟨h9, h⟩ := andT h
    obtain ⟨h10, h⟩ := andT h
    have h11 := h
    exact context.wf.mk (allL (fun v1564 hv2 => (wfB_deftype_sound hv2)) h0) (allL (fun v1565 hv2 => (wfB_tagtype_sound hv2)) h1) (allL (fun v1566 hv2 => (wfB_globaltype_sound hv2)) h2) (allL (fun v1567 hv2 => (wfB_memtype_sound hv2)) h3) (allL (fun v1568 hv2 => (wfB_tabletype_sound hv2)) h4) (allL (fun v1569 hv2 => (wfB_deftype_sound hv2)) h5) (allL (fun v1570 hv2 => (wfB_elemtype_sound hv2)) h6) (allL (fun v1571 hv2 => (wfB_localtype_sound hv2)) h7) (allL (fun v1572 hv2 => (wfB_resulttype_sound hv2)) h8) (optAll (fun v1573 ho2 => (wfB_resulttype_sound ho2)) h9) (allL (fun v1574 hv3 => (wfB_funcidx_sound hv3)) h10) (allL (fun v1575 hv3 => (wfB_subtype_sound hv3)) h11)

def wfB_oktypeidx  : oktypeidx → Bool
  | @oktypeidx.OK a => (wfB_typeidx (a))

theorem wfB_oktypeidx_sound  : ∀ {x : oktypeidx}, wfB_oktypeidx  x = true → oktypeidx.wf  x
  | @oktypeidx.OK a, h => by
    simp only [wfB_oktypeidx] at h
    have h0 := h
    exact oktypeidx.wf.OK (wfB_typeidx_sound h0)

def wfB_nonfuncs  : nonfuncs → Bool
  | @nonfuncs.«%%%%%» «global*» «mem*» «table*» «elem*» «export*» => ((«global*»).all (fun v7 => (wfB_global (v7))) && ((«mem*»).all (fun v8 => (wfB_mem (v8))) && ((«table*»).all (fun v9 => (wfB_table (v9))) && ((«elem*»).all (fun v10 => (wfB_elem (v10))) && («export*»).all (fun v11 => (wfB_export (v11)))))))

theorem wfB_nonfuncs_sound  : ∀ {x : nonfuncs}, wfB_nonfuncs  x = true → nonfuncs.wf  x
  | @nonfuncs.«%%%%%» «global*» «mem*» «table*» «elem*» «export*», h => by
    simp only [wfB_nonfuncs] at h
    obtain ⟨h0, h⟩ := andT h
    obtain ⟨h1, h⟩ := andT h
    obtain ⟨h2, h⟩ := andT h
    obtain ⟨h3, h⟩ := andT h
    have h4 := h
    exact nonfuncs.wf.«%%%%%» (allL (fun v7 hv2 => (wfB_global_sound hv2)) h0) (allL (fun v8 hv2 => (wfB_mem_sound hv2)) h1) (allL (fun v9 hv2 => (wfB_table_sound hv2)) h2) (allL (fun v10 hv2 => (wfB_elem_sound hv2)) h3) (allL (fun v11 hv2 => (wfB_export_sound hv2)) h4)

def wfB_relaxed2  : relaxed2 → Bool
  | @relaxed2.«%» i => decide (((decide (i = (0 : Nat)) || decide (i = (1 : Nat)))) = true)

theorem wfB_relaxed2_sound  : ∀ {x : relaxed2}, wfB_relaxed2  x = true → relaxed2.wf  x
  | @relaxed2.«%» i, h => by
    simp only [wfB_relaxed2] at h
    have h0 := h
    exact relaxed2.wf.«%» (by have hh := of_decide_eq_true h0; (try simp only [decide_to_cls] at hh ⊢); exact hh)

def wfB_relaxed4  : relaxed4 → Bool
  | @relaxed4.«%» i => decide (((((decide (i = (0 : Nat)) || decide (i = (1 : Nat))) || decide (i = (2 : Nat))) || decide (i = (3 : Nat)))) = true)

theorem wfB_relaxed4_sound  : ∀ {x : relaxed4}, wfB_relaxed4  x = true → relaxed4.wf  x
  | @relaxed4.«%» i, h => by
    simp only [wfB_relaxed4] at h
    have h0 := h
    exact relaxed4.wf.«%» (by have hh := of_decide_eq_true h0; (try simp only [decide_to_cls] at hh ⊢); exact hh)

def wfB_num  : num → Bool
  | @num.CONST numtype' a => (wfB_num_ (numtype') (a))

theorem wfB_num_sound  : ∀ {x : num}, wfB_num  x = true → num.wf  x
  | @num.CONST numtype' a, h => by
    simp only [wfB_num] at h
    have h0 := h
    exact num.wf.CONST (wfB_num__sound h0)

def wfB_vec  : vec → Bool
  | @vec.VCONST vectype' a => (wfB_vec_ (vectype.to_Vnn (vectype')) (a))

theorem wfB_vec_sound  : ∀ {x : vec}, wfB_vec  x = true → vec.wf  x
  | @vec.VCONST vectype' a, h => by
    simp only [wfB_vec] at h
    have h0 := h
    exact vec.wf.VCONST (wfB_vec__sound h0)

def wfB_result  : result → Bool
  | @result._VALS a => (a).all (fun v3495 => (wfB_val (v3495)))
  | @result.«(REF.EXN_ADDR%)THROW_REF» a => true
  | @result.TRAP => true

theorem wfB_result_sound  : ∀ {x : result}, wfB_result  x = true → result.wf  x
  | @result._VALS a, h => by
    simp only [wfB_result] at h
    have h0 := h
    exact result.wf._VALS (allL (fun v3495 hv2 => (wfB_val_sound hv2)) h0)
  | @result.«(REF.EXN_ADDR%)THROW_REF» a, h => by
    simp only [wfB_result] at h
    exact result.wf.«(REF.EXN_ADDR%)THROW_REF» 
  | @result.TRAP, h => by
    simp only [wfB_result] at h
    exact result.wf.TRAP 

def wfB_funccode  : funccode → Bool
  | @funccode.FUNC typeidx' «local*» expr' => ((wfB_typeidx (typeidx')) && ((«local*»).all (fun v3496 => (wfB_local (v3496))) && (wfB_expr (expr'))))
  | @funccode._HOSTFUNC a => true

theorem wfB_funccode_sound  : ∀ {x : funccode}, wfB_funccode  x = true → funccode.wf  x
  | @funccode.FUNC typeidx' «local*» expr', h => by
    simp only [wfB_funccode] at h
    obtain ⟨h0, h⟩ := andT h
    obtain ⟨h1, h⟩ := andT h
    have h2 := h
    exact funccode.wf.FUNC (wfB_typeidx_sound h0) (allL (fun v3496 hv2 => (wfB_local_sound hv2)) h1) (wfB_expr_sound h2)
  | @funccode._HOSTFUNC a, h => by
    simp only [wfB_funccode] at h
    exact funccode.wf._HOSTFUNC 

def wfB_taginst  : taginst → Bool
  | @taginst.mk f0 => (wfB_tagtype (f0))

theorem wfB_taginst_sound  : ∀ {x : taginst}, wfB_taginst  x = true → taginst.wf  x
  | @taginst.mk f0, h => by
    simp only [wfB_taginst] at h
    have h0 := h
    exact taginst.wf.mk (wfB_tagtype_sound h0)

def wfB_globalinst  : globalinst → Bool
  | @globalinst.mk f0 f1 => ((wfB_globaltype (f0)) && (wfB_val (f1)))

theorem wfB_globalinst_sound  : ∀ {x : globalinst}, wfB_globalinst  x = true → globalinst.wf  x
  | @globalinst.mk f0 f1, h => by
    simp only [wfB_globalinst] at h
    obtain ⟨h0, h⟩ := andT h
    have h1 := h
    exact globalinst.wf.mk (wfB_globaltype_sound h0) (wfB_val_sound h1)

def wfB_meminst  : meminst → Bool
  | @meminst.mk f0 f1 => ((wfB_memtype (f0)) && (f1).all (fun v3497 => (wfB_byte (v3497))))

theorem wfB_meminst_sound  : ∀ {x : meminst}, wfB_meminst  x = true → meminst.wf  x
  | @meminst.mk f0 f1, h => by
    simp only [wfB_meminst] at h
    obtain ⟨h0, h⟩ := andT h
    have h1 := h
    exact meminst.wf.mk (wfB_memtype_sound h0) (allL (fun v3497 hv2 => (wfB_byte_sound hv2)) h1)

def wfB_tableinst  : tableinst → Bool
  | @tableinst.mk f0 f1 => ((wfB_tabletype (f0)) && (f1).all (fun v3498 => (wfB_ref (v3498))))

theorem wfB_tableinst_sound  : ∀ {x : tableinst}, wfB_tableinst  x = true → tableinst.wf  x
  | @tableinst.mk f0 f1, h => by
    simp only [wfB_tableinst] at h
    obtain ⟨h0, h⟩ := andT h
    have h1 := h
    exact tableinst.wf.mk (wfB_tabletype_sound h0) (allL (fun v3498 hv2 => (wfB_ref_sound hv2)) h1)

def wfB_funcinst  : funcinst → Bool
  | @funcinst.mk f0 f1 f2 => ((wfB_deftype (f0)) && ((wfB_moduleinst (f1)) && (wfB_funccode (f2))))

theorem wfB_funcinst_sound  : ∀ {x : funcinst}, wfB_funcinst  x = true → funcinst.wf  x
  | @funcinst.mk f0 f1 f2, h => by
    simp only [wfB_funcinst] at h
    obtain ⟨h0, h⟩ := andT h
    obtain ⟨h1, h⟩ := andT h
    have h2 := h
    exact funcinst.wf.mk (wfB_deftype_sound h0) (wfB_moduleinst_sound h1) (wfB_funccode_sound h2)

def wfB_datainst  : datainst → Bool
  | @datainst.mk f0 => (f0).all (fun v3499 => (wfB_byte (v3499)))

theorem wfB_datainst_sound  : ∀ {x : datainst}, wfB_datainst  x = true → datainst.wf  x
  | @datainst.mk f0, h => by
    simp only [wfB_datainst] at h
    have h0 := h
    exact datainst.wf.mk (allL (fun v3499 hv2 => (wfB_byte_sound hv2)) h0)

def wfB_eleminst  : eleminst → Bool
  | @eleminst.mk f0 f1 => ((wfB_elemtype (f0)) && (f1).all (fun v3500 => (wfB_ref (v3500))))

theorem wfB_eleminst_sound  : ∀ {x : eleminst}, wfB_eleminst  x = true → eleminst.wf  x
  | @eleminst.mk f0 f1, h => by
    simp only [wfB_eleminst] at h
    obtain ⟨h0, h⟩ := andT h
    have h1 := h
    exact eleminst.wf.mk (wfB_elemtype_sound h0) (allL (fun v3500 hv2 => (wfB_ref_sound hv2)) h1)

def wfB_packval  : packval → Bool
  | @packval.PACK packtype' a => (wfB_iN («$psizenn» (packtype')) (a))

theorem wfB_packval_sound  : ∀ {x : packval}, wfB_packval  x = true → packval.wf  x
  | @packval.PACK packtype' a, h => by
    simp only [wfB_packval] at h
    have h0 := h
    exact packval.wf.PACK (wfB_iN_sound h0)

def wfB_fieldval  : fieldval → Bool
  | @fieldval.CONST numtype' a => (wfB_num_ (numtype') (a))
  | @fieldval.VCONST vectype' a => (wfB_vec_ (vectype.to_Vnn (vectype')) (a))
  | @fieldval.«REF.I31_NUM» a => (wfB_u31 (a))
  | @fieldval.«REF.NULL_ADDR» => true
  | @fieldval.«REF.STRUCT_ADDR» a => true
  | @fieldval.«REF.ARRAY_ADDR» a => true
  | @fieldval.«REF.FUNC_ADDR» a => true
  | @fieldval.«REF.EXN_ADDR» a => true
  | @fieldval.«REF.HOST_ADDR» a => true
  | @fieldval.«REF.EXTERN» a => (wfB_ref (a))
  | @fieldval.PACK packtype' a => (wfB_iN («$psizenn» (packtype')) (a))

theorem wfB_fieldval_sound  : ∀ {x : fieldval}, wfB_fieldval  x = true → fieldval.wf  x
  | @fieldval.CONST numtype' a, h => by
    simp only [wfB_fieldval] at h
    have h0 := h
    exact fieldval.wf.CONST (wfB_num__sound h0)
  | @fieldval.VCONST vectype' a, h => by
    simp only [wfB_fieldval] at h
    have h0 := h
    exact fieldval.wf.VCONST (wfB_vec__sound h0)
  | @fieldval.«REF.I31_NUM» a, h => by
    simp only [wfB_fieldval] at h
    have h0 := h
    exact fieldval.wf.«REF.I31_NUM» (wfB_u31_sound h0)
  | @fieldval.«REF.NULL_ADDR», h => by
    simp only [wfB_fieldval] at h
    exact fieldval.wf.«REF.NULL_ADDR» 
  | @fieldval.«REF.STRUCT_ADDR» a, h => by
    simp only [wfB_fieldval] at h
    exact fieldval.wf.«REF.STRUCT_ADDR» 
  | @fieldval.«REF.ARRAY_ADDR» a, h => by
    simp only [wfB_fieldval] at h
    exact fieldval.wf.«REF.ARRAY_ADDR» 
  | @fieldval.«REF.FUNC_ADDR» a, h => by
    simp only [wfB_fieldval] at h
    exact fieldval.wf.«REF.FUNC_ADDR» 
  | @fieldval.«REF.EXN_ADDR» a, h => by
    simp only [wfB_fieldval] at h
    exact fieldval.wf.«REF.EXN_ADDR» 
  | @fieldval.«REF.HOST_ADDR» a, h => by
    simp only [wfB_fieldval] at h
    exact fieldval.wf.«REF.HOST_ADDR» 
  | @fieldval.«REF.EXTERN» a, h => by
    simp only [wfB_fieldval] at h
    have h0 := h
    exact fieldval.wf.«REF.EXTERN» (wfB_ref_sound h0)
  | @fieldval.PACK packtype' a, h => by
    simp only [wfB_fieldval] at h
    have h0 := h
    exact fieldval.wf.PACK (wfB_iN_sound h0)

def wfB_structinst  : structinst → Bool
  | @structinst.mk f0 f1 => ((wfB_deftype (f0)) && (f1).all (fun v3501 => (wfB_fieldval (v3501))))

theorem wfB_structinst_sound  : ∀ {x : structinst}, wfB_structinst  x = true → structinst.wf  x
  | @structinst.mk f0 f1, h => by
    simp only [wfB_structinst] at h
    obtain ⟨h0, h⟩ := andT h
    have h1 := h
    exact structinst.wf.mk (wfB_deftype_sound h0) (allL (fun v3501 hv2 => (wfB_fieldval_sound hv2)) h1)

def wfB_arrayinst  : arrayinst → Bool
  | @arrayinst.mk f0 f1 => ((wfB_deftype (f0)) && (f1).all (fun v3502 => (wfB_fieldval (v3502))))

theorem wfB_arrayinst_sound  : ∀ {x : arrayinst}, wfB_arrayinst  x = true → arrayinst.wf  x
  | @arrayinst.mk f0 f1, h => by
    simp only [wfB_arrayinst] at h
    obtain ⟨h0, h⟩ := andT h
    have h1 := h
    exact arrayinst.wf.mk (wfB_deftype_sound h0) (allL (fun v3502 hv2 => (wfB_fieldval_sound hv2)) h1)

def wfB_exninst  : exninst → Bool
  | @exninst.mk f0 f1 => (f1).all (fun v3503 => (wfB_val (v3503)))

theorem wfB_exninst_sound  : ∀ {x : exninst}, wfB_exninst  x = true → exninst.wf  x
  | @exninst.mk f0 f1, h => by
    simp only [wfB_exninst] at h
    have h0 := h
    exact exninst.wf.mk (allL (fun v3503 hv2 => (wfB_val_sound hv2)) h0)

def wfB_store  : store → Bool
  | @store.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 => ((f0).all (fun v3504 => (wfB_taginst (v3504))) && ((f1).all (fun v3505 => (wfB_globalinst (v3505))) && ((f2).all (fun v3506 => (wfB_meminst (v3506))) && ((f3).all (fun v3507 => (wfB_tableinst (v3507))) && ((f4).all (fun v3508 => (wfB_funcinst (v3508))) && ((f5).all (fun v3509 => (wfB_datainst (v3509))) && ((f6).all (fun v3510 => (wfB_eleminst (v3510))) && ((f7).all (fun v3511 => (wfB_structinst (v3511))) && ((f8).all (fun v3512 => (wfB_arrayinst (v3512))) && (f9).all (fun v3513 => (wfB_exninst (v3513))))))))))))

theorem wfB_store_sound  : ∀ {x : store}, wfB_store  x = true → store.wf  x
  | @store.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9, h => by
    simp only [wfB_store] at h
    obtain ⟨h0, h⟩ := andT h
    obtain ⟨h1, h⟩ := andT h
    obtain ⟨h2, h⟩ := andT h
    obtain ⟨h3, h⟩ := andT h
    obtain ⟨h4, h⟩ := andT h
    obtain ⟨h5, h⟩ := andT h
    obtain ⟨h6, h⟩ := andT h
    obtain ⟨h7, h⟩ := andT h
    obtain ⟨h8, h⟩ := andT h
    have h9 := h
    exact store.wf.mk (allL (fun v3504 hv2 => (wfB_taginst_sound hv2)) h0) (allL (fun v3505 hv2 => (wfB_globalinst_sound hv2)) h1) (allL (fun v3506 hv2 => (wfB_meminst_sound hv2)) h2) (allL (fun v3507 hv2 => (wfB_tableinst_sound hv2)) h3) (allL (fun v3508 hv2 => (wfB_funcinst_sound hv2)) h4) (allL (fun v3509 hv2 => (wfB_datainst_sound hv2)) h5) (allL (fun v3510 hv2 => (wfB_eleminst_sound hv2)) h6) (allL (fun v3511 hv2 => (wfB_structinst_sound hv2)) h7) (allL (fun v3512 hv2 => (wfB_arrayinst_sound hv2)) h8) (allL (fun v3513 hv2 => (wfB_exninst_sound hv2)) h9)

def wfB_state  : state → Bool
  | @state.«%;%» store' frame' => ((wfB_store (store')) && (wfB_frame (frame')))

theorem wfB_state_sound  : ∀ {x : state}, wfB_state  x = true → state.wf  x
  | @state.«%;%» store' frame', h => by
    simp only [wfB_state] at h
    obtain ⟨h0, h⟩ := andT h
    have h1 := h
    exact state.wf.«%;%» (wfB_store_sound h0) (wfB_frame_sound h1)

def wfB_config  : config → Bool
  | @config.«%;%» state' «instr*» => ((wfB_state (state')) && («instr*»).all (fun v3514 => (wfB_instr (v3514))))

theorem wfB_config_sound  : ∀ {x : config}, wfB_config  x = true → config.wf  x
  | @config.«%;%» state' «instr*», h => by
    simp only [wfB_config] at h
    obtain ⟨h0, h⟩ := andT h
    have h1 := h
    exact config.wf.«%;%» (wfB_state_sound h0) (allL (fun v3514 hv2 => (wfB_instr_sound hv2)) h1)

def wfB_hostcallresult  : hostcallresult → Bool
  | @hostcallresult.RES store' result' => ((wfB_store (store')) && (wfB_result (result')))
  | @hostcallresult.BOT => true

theorem wfB_hostcallresult_sound  : ∀ {x : hostcallresult}, wfB_hostcallresult  x = true → hostcallresult.wf  x
  | @hostcallresult.RES store' result', h => by
    simp only [wfB_hostcallresult] at h
    obtain ⟨h0, h⟩ := andT h
    have h1 := h
    exact hostcallresult.wf.RES (wfB_store_sound h0) (wfB_result_sound h1)
  | @hostcallresult.BOT, h => by
    simp only [wfB_hostcallresult] at h
    exact hostcallresult.wf.BOT 

def wfB_memidxop  (x : memidxop) : Bool := ((wfB_memidx ((x).1)) && (wfB_memarg (x.2)))

theorem wfB_memidxop_sound  {x : memidxop} (h : wfB_memidxop  x = true) : memidxop.wf  x := by
  unfold wfB_memidxop at h
  exact (by obtain ⟨hc0, hr0⟩ := andT h; have hc1 := hr0; exact ⟨(wfB_memidx_sound hc0), (wfB_memarg_sound hc1)⟩)

def wfB_startopt  (x : startopt) : Bool := (x).all (fun v350 => (wfB_start (v350)))

theorem wfB_startopt_sound  {x : startopt} (h : wfB_startopt  x = true) : startopt.wf  x := by
  unfold wfB_startopt at h
  exact (allL (fun v350 hv1 => (wfB_start_sound hv1)) h)

def wfB_code  (x : code) : Bool := (((x).1).all (fun v351 => (wfB_local (v351))) && (wfB_expr (x.2)))

theorem wfB_code_sound  {x : code} (h : wfB_code  x = true) : code.wf  x := by
  unfold wfB_code at h
  exact (by obtain ⟨hc0, hr0⟩ := andT h; have hc1 := hr0; exact ⟨(allL (fun v351 hv3 => (wfB_local_sound hv3)) hc0), (wfB_expr_sound hc1)⟩)

def wfB_nopt  (x : nopt) : Bool := (x).all (fun v352 => (wfB_u32 (v352)))

theorem wfB_nopt_sound  {x : nopt} (h : wfB_nopt  x = true) : nopt.wf  x := by
  unfold wfB_nopt at h
  exact (allL (fun v352 hv1 => (wfB_u32_sound hv1)) h)

end

end Jeongbon.Valid
