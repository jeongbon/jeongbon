import Jeongbon.Valid.Wf

/-! # 타입의 자유 변수: 구조적 쌍둥이 (손으로 씀, 무신뢰, design.md 8.2 검사기 설계 2)

명세의 `$free_heaptype` … `$free_deftype` 묶음은 Lean이 정초 재귀(well-founded)로 컴파일했다
(`heaptype._DEF r n`을 `typeuse._DEF r n`, `deftype._DEF r n`으로 다시 싸서 넘기므로 구조적 재귀가
아니다). 커널은 정초 재귀를 계산하지 못한다. 여기서는 감싸지 않고 `r`로 바로 내려가는 구조적
재귀로 같은 함수를 쓰고, 명세와 같음을 보인다.
-/

namespace Jeongbon.Valid
open Jeongbon.Wasm

def fapp (a b : free) : free :=
  { TYPES := List.append a.TYPES b.TYPES, FUNCS := List.append a.FUNCS b.FUNCS,
    GLOBALS := List.append a.GLOBALS b.GLOBALS, TABLES := List.append a.TABLES b.TABLES,
    MEMS := List.append a.MEMS b.MEMS, ELEMS := List.append a.ELEMS b.ELEMS,
    DATAS := List.append a.DATAS b.DATAS, LOCALS := List.append a.LOCALS b.LOCALS,
    LABELS := List.append a.LABELS b.LABELS, TAGS := List.append a.TAGS b.TAGS }

def fempty : free :=
  { TYPES := [], FUNCS := [], GLOBALS := [], TABLES := [], MEMS := [], ELEMS := [], DATAS := [],
    LOCALS := [], LABELS := [], TAGS := [] }

mutual
def ftu : typeuse → free
  | ._IDX v => «$free_typevar» (._IDX v)
  | .REC v => «$free_typevar» (.REC v)
  | ._DEF r _ => frt r
def fht : heaptype → free
  | ._IDX v => «$free_typevar» (._IDX v)
  | .REC v => «$free_typevar» (.REC v)
  | ._DEF r _ => frt r
  | .ANY | .EQ | .I31 | .STRUCT | .ARRAY | .NONE | .FUNC | .NOFUNC | .EXN | .NOEXN | .EXTERN | .NOEXTERN | .BOT => fempty
def fvt : valtype → free
  | .REF _ h => fht h
  | .I32 | .I64 | .F32 | .F64 | .V128 | .BOT => fempty
def fst : storagetype → free
  | .REF _ h => fht h
  | .I32 | .I64 | .F32 | .F64 | .V128 | .BOT | .I8 | .I16 => fempty
def fft : fieldtype → free
  | .«%%» _ s => fst s
def fct : comptype → free
  | .STRUCT (.«%» l) => «$free_list» (fftL l)
  | .ARRAY f => fft f
  | .«FUNC%->%» (.«%» a) (.«%» b) => fapp («$free_list» (fvtL a)) («$free_list» (fvtL b))
def fsub : subtype → free
  | .SUB _ tus ct => fapp («$free_list» (ftuL tus)) (fct ct)
def frt : rectype → free
  | .REC (.«%» l) => «$free_list» (fsubL l)
def ftuL : List typeuse → List free
  | [] => []
  | x :: xs => ftu x :: ftuL xs
def fvtL : List valtype → List free
  | [] => []
  | x :: xs => fvt x :: fvtL xs
def fftL : List fieldtype → List free
  | [] => []
  | x :: xs => fft x :: fftL xs
def fsubL : List subtype → List free
  | [] => []
  | x :: xs => fsub x :: fsubL xs
end

theorem fabs (a : absheaptype) : «$free_absheaptype» a = fempty := by
  rw [«$free_absheaptype».eq_def]; rfl

mutual
theorem ftu_eq : ∀ x, ftu x = «$free_typeuse» x
  | ._IDX v => by rw [ftu, «$free_typeuse».eq_def]
  | .REC v => by rw [ftu, «$free_typeuse».eq_def]
  | ._DEF r n => by
    rw [ftu, «$free_typeuse».eq_def]; simp only []; rw [«$free_deftype».eq_def]; simp only []; rw [frt_eq r]
theorem fht_eq : ∀ x, fht x = «$free_heaptype» x
  | ._IDX v => by rw [fht, «$free_heaptype».eq_def]; simp only []; rw [«$free_typeuse».eq_def]
  | .REC v => by rw [fht, «$free_heaptype».eq_def]; simp only []; rw [«$free_typeuse».eq_def]
  | ._DEF r n => by
    rw [fht, «$free_heaptype».eq_def]; simp only []; rw [← ftu_eq (._DEF r n), ftu]
  | .ANY | .EQ | .I31 | .STRUCT | .ARRAY | .NONE | .FUNC | .NOFUNC | .EXN | .NOEXN | .EXTERN | .NOEXTERN | .BOT => by
    rw [fht, «$free_heaptype».eq_def]; simp only [fabs]
theorem fvt_eq : ∀ x, fvt x = «$free_valtype» x
  | .REF nl h => by rw [fvt, «$free_valtype».eq_def]; simp only []; rw [«$free_reftype».eq_def]; simp only []; rw [fht_eq h]
  | .I32 | .I64 | .F32 | .F64 => by rw [fvt, «$free_valtype».eq_def]; simp only []; rw [«$free_numtype».eq_def]; rfl
  | .V128 => by rw [fvt, «$free_valtype».eq_def]; simp only []; rw [«$free_vectype».eq_def]; rfl
  | .BOT => by rw [fvt, «$free_valtype».eq_def]; rfl
theorem fst_eq : ∀ x, fst x = «$free_storagetype» x
  | .REF nl h => by rw [fst, «$free_storagetype».eq_def]; simp only []; rw [← fvt_eq (.REF nl h), fvt]
  | .I32 => by rw [fst, «$free_storagetype».eq_def]; simp only []; rw [← fvt_eq .I32, fvt]
  | .I64 => by rw [fst, «$free_storagetype».eq_def]; simp only []; rw [← fvt_eq .I64, fvt]
  | .F32 => by rw [fst, «$free_storagetype».eq_def]; simp only []; rw [← fvt_eq .F32, fvt]
  | .F64 => by rw [fst, «$free_storagetype».eq_def]; simp only []; rw [← fvt_eq .F64, fvt]
  | .V128 => by rw [fst, «$free_storagetype».eq_def]; simp only []; rw [← fvt_eq .V128, fvt]
  | .BOT => by rw [fst, «$free_storagetype».eq_def]; simp only []; rw [← fvt_eq .BOT, fvt]
  | .I8 | .I16 => by rw [fst, «$free_storagetype».eq_def]; simp only []; rw [«$free_packtype».eq_def]; rfl
theorem fft_eq : ∀ x, fft x = «$free_fieldtype» x
  | .«%%» m s => by rw [fft, «$free_fieldtype».eq_def]; simp only []; rw [fst_eq s]
theorem fct_eq : ∀ x, fct x = «$free_comptype» x
  | .STRUCT (.«%» l) => by rw [fct, «$free_comptype».eq_def]; simp only []; rw [fftL_eq l]
  | .ARRAY f => by rw [fct, «$free_comptype».eq_def]; simp only []; rw [fft_eq f]
  | .«FUNC%->%» (.«%» a) (.«%» b) => by
    rw [fct, «$free_comptype».eq_def]; simp only []
    rw [«$free_resulttype».eq_def, «$free_resulttype».eq_def]; simp only []
    rw [fvtL_eq a, fvtL_eq b]; rfl
theorem fsub_eq : ∀ x, fsub x = «$free_subtype» x
  | .SUB fin tus ct => by rw [fsub, «$free_subtype».eq_def]; simp only []; rw [ftuL_eq tus, fct_eq ct]; rfl
theorem frt_eq : ∀ x, frt x = «$free_rectype» x
  | .REC (.«%» l) => by rw [frt, «$free_rectype».eq_def]; simp only []; rw [fsubL_eq l]
theorem ftuL_eq : ∀ l, ftuL l = List.map (fun typeuse' => «$free_typeuse» typeuse') l
  | [] => rfl
  | x :: xs => by rw [ftuL, ftu_eq x, ftuL_eq xs]; rfl
theorem fvtL_eq : ∀ l, fvtL l = List.map (fun valtype' => «$free_valtype» valtype') l
  | [] => rfl
  | x :: xs => by rw [fvtL, fvt_eq x, fvtL_eq xs]; rfl
theorem fftL_eq : ∀ l, fftL l = List.map (fun fieldtype' => «$free_fieldtype» fieldtype') l
  | [] => rfl
  | x :: xs => by rw [fftL, fft_eq x, fftL_eq xs]; rfl
theorem fsubL_eq : ∀ l, fsubL l = List.map (fun subtype' => «$free_subtype» subtype') l
  | [] => rfl
  | x :: xs => by rw [fsubL, fsub_eq x, fsubL_eq xs]; rfl
end

/-! ## 쌍둥이 이름 (`gen/fixgen.py`가 손 쌍둥이로 쓴다) -/

def «cfree_typeuse» := ftu
def «cfree_heaptype» := fht
def «cfree_valtype» := fvt
def «cfree_storagetype» := fst
def «cfree_fieldtype» := fft
def «cfree_comptype» := fct
def «cfree_subtype» := fsub
def «cfree_rectype» := frt
def «cfree_reftype» : reftype → free
  | .REF _ h => fht h
def «cfree_resulttype» : resulttype → free
  | .«%» l => «$free_list» (fvtL l)
def «cfree_deftype» : deftype → free
  | ._DEF r _ => frt r

theorem «cfree_typeuse».eq : «cfree_typeuse» = «$free_typeuse» := funext ftu_eq
theorem «cfree_heaptype».eq : «cfree_heaptype» = «$free_heaptype» := funext fht_eq
theorem «cfree_valtype».eq : «cfree_valtype» = «$free_valtype» := funext fvt_eq
theorem «cfree_storagetype».eq : «cfree_storagetype» = «$free_storagetype» := funext fst_eq
theorem «cfree_fieldtype».eq : «cfree_fieldtype» = «$free_fieldtype» := funext fft_eq
theorem «cfree_comptype».eq : «cfree_comptype» = «$free_comptype» := funext fct_eq
theorem «cfree_subtype».eq : «cfree_subtype» = «$free_subtype» := funext fsub_eq
theorem «cfree_rectype».eq : «cfree_rectype» = «$free_rectype» := funext frt_eq
theorem «cfree_reftype».eq : «cfree_reftype» = «$free_reftype» := by
  funext r; cases r with | REF nl h => rw [«cfree_reftype», «$free_reftype».eq_def]; simp only []; rw [fht_eq]
theorem «cfree_resulttype».eq : «cfree_resulttype» = «$free_resulttype» := by
  funext r; cases r with | «%» l => rw [«cfree_resulttype», «$free_resulttype».eq_def]; simp only []; rw [fvtL_eq]
theorem «cfree_deftype».eq : «cfree_deftype» = «$free_deftype» := by
  funext d; cases d with | _DEF r n => rw [«cfree_deftype», «$free_deftype».eq_def]; simp only []; rw [frt_eq]

/-! ## `$fzero`: `fNmag.SUBNORM.ok?`가 고전적 `∃`(지수 값) 판정을 쓴다. 32·64비트에서는 그 지수가
`2 - 2^(E-1)`로 정해지므로 값을 바로 낸다. -/

/-- 컴파일된 코드용(무신뢰 도구 전용): 32·64비트 밖은 없음 -/
def «cfzeroC» (N' : N) : Option (fN N') :=
  if N' = 32 ∨ N' = 64 then some (.POS (.SUBNORM 0)) else none

@[implemented_by «cfzeroC»]
def «cfzero» (N' : N) : Option (fN N') :=
  if N' = 32 ∨ N' = 64 then some (.POS (.SUBNORM 0)) else «$fzero» N'

theorem «cfzero».eq : «cfzero» = «$fzero» := by
  funext N'
  unfold «cfzero»
  by_cases h : N' = 32 ∨ N' = 64
  · rw [if_pos h]
    rcases h with rfl | rfl
    · unfold «$fzero» fNmag.SUBNORM.ok?
      simp only []; rw [if_pos ⟨-126, by simp [«$M», «$E», «$signif», «$expon», intToNat]⟩]; rfl
    · unfold «$fzero» fNmag.SUBNORM.ok?
      simp only []; rw [if_pos ⟨-1022, by simp [«$M», «$E», «$signif», «$expon», intToNat]⟩]; rfl
  · rw [if_neg h]

end Jeongbon.Valid
