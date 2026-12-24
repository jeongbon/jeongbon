import Jeongbon.Trusted.Wasm.Spec

/-! # 명세 타입의 같음 판정 (gen/deqgen.py가 생성, 무신뢰) -/

namespace Jeongbon.Wasm

deriving instance DecidableEq for bit
deriving instance DecidableEq for byte
deriving instance DecidableEq for uN
deriving instance DecidableEq for sN
deriving instance DecidableEq for fNmag
deriving instance DecidableEq for fN
deriving instance DecidableEq for list
deriving instance DecidableEq for char
deriving instance DecidableEq for name
deriving instance DecidableEq for externidx
deriving instance DecidableEq for free
deriving instance DecidableEq for null
deriving instance DecidableEq for addrtype
deriving instance DecidableEq for numtype
deriving instance DecidableEq for vectype
deriving instance DecidableEq for consttype
deriving instance DecidableEq for absheaptype
deriving instance DecidableEq for «mut»
deriving instance DecidableEq for final
mutual
def decEq_typeuse (a b : typeuse) : Decidable (a = b) := match a, b with
  | ._IDX x0, ._IDX y0 =>
    match decEq x0 y0 with
    | isFalse h => isFalse (fun e => h (typeuse._IDX.inj e))
    | isTrue h0 =>
      isTrue (by subst h0; rfl)
  | ._IDX x0, ._DEF y0 y1 => isFalse (fun e => typeuse.noConfusion e)
  | ._IDX x0, .REC y0 => isFalse (fun e => typeuse.noConfusion e)
  | ._DEF x0 x1, ._IDX y0 => isFalse (fun e => typeuse.noConfusion e)
  | ._DEF x0 x1, ._DEF y0 y1 =>
    match decEq_rectype x0 y0 with
    | isFalse h => isFalse (fun e => h (typeuse._DEF.inj e).1)
    | isTrue h0 =>
    match decEq x1 y1 with
    | isFalse h => isFalse (fun e => h (typeuse._DEF.inj e).2)
    | isTrue h1 =>
      isTrue (by subst h0 h1; rfl)
  | ._DEF x0 x1, .REC y0 => isFalse (fun e => typeuse.noConfusion e)
  | .REC x0, ._IDX y0 => isFalse (fun e => typeuse.noConfusion e)
  | .REC x0, ._DEF y0 y1 => isFalse (fun e => typeuse.noConfusion e)
  | .REC x0, .REC y0 =>
    match decEq x0 y0 with
    | isFalse h => isFalse (fun e => h (typeuse.REC.inj e))
    | isTrue h0 =>
      isTrue (by subst h0; rfl)
termination_by structural a

def decEq_heaptype (a b : heaptype) : Decidable (a = b) := match a, b with
  | .ANY, .ANY => isTrue rfl
  | .ANY, .EQ => isFalse (fun e => heaptype.noConfusion e)
  | .ANY, .I31 => isFalse (fun e => heaptype.noConfusion e)
  | .ANY, .STRUCT => isFalse (fun e => heaptype.noConfusion e)
  | .ANY, .ARRAY => isFalse (fun e => heaptype.noConfusion e)
  | .ANY, .NONE => isFalse (fun e => heaptype.noConfusion e)
  | .ANY, .FUNC => isFalse (fun e => heaptype.noConfusion e)
  | .ANY, .NOFUNC => isFalse (fun e => heaptype.noConfusion e)
  | .ANY, .EXN => isFalse (fun e => heaptype.noConfusion e)
  | .ANY, .NOEXN => isFalse (fun e => heaptype.noConfusion e)
  | .ANY, .EXTERN => isFalse (fun e => heaptype.noConfusion e)
  | .ANY, .NOEXTERN => isFalse (fun e => heaptype.noConfusion e)
  | .ANY, .BOT => isFalse (fun e => heaptype.noConfusion e)
  | .ANY, ._IDX y0 => isFalse (fun e => heaptype.noConfusion e)
  | .ANY, ._DEF y0 y1 => isFalse (fun e => heaptype.noConfusion e)
  | .ANY, .REC y0 => isFalse (fun e => heaptype.noConfusion e)
  | .EQ, .ANY => isFalse (fun e => heaptype.noConfusion e)
  | .EQ, .EQ => isTrue rfl
  | .EQ, .I31 => isFalse (fun e => heaptype.noConfusion e)
  | .EQ, .STRUCT => isFalse (fun e => heaptype.noConfusion e)
  | .EQ, .ARRAY => isFalse (fun e => heaptype.noConfusion e)
  | .EQ, .NONE => isFalse (fun e => heaptype.noConfusion e)
  | .EQ, .FUNC => isFalse (fun e => heaptype.noConfusion e)
  | .EQ, .NOFUNC => isFalse (fun e => heaptype.noConfusion e)
  | .EQ, .EXN => isFalse (fun e => heaptype.noConfusion e)
  | .EQ, .NOEXN => isFalse (fun e => heaptype.noConfusion e)
  | .EQ, .EXTERN => isFalse (fun e => heaptype.noConfusion e)
  | .EQ, .NOEXTERN => isFalse (fun e => heaptype.noConfusion e)
  | .EQ, .BOT => isFalse (fun e => heaptype.noConfusion e)
  | .EQ, ._IDX y0 => isFalse (fun e => heaptype.noConfusion e)
  | .EQ, ._DEF y0 y1 => isFalse (fun e => heaptype.noConfusion e)
  | .EQ, .REC y0 => isFalse (fun e => heaptype.noConfusion e)
  | .I31, .ANY => isFalse (fun e => heaptype.noConfusion e)
  | .I31, .EQ => isFalse (fun e => heaptype.noConfusion e)
  | .I31, .I31 => isTrue rfl
  | .I31, .STRUCT => isFalse (fun e => heaptype.noConfusion e)
  | .I31, .ARRAY => isFalse (fun e => heaptype.noConfusion e)
  | .I31, .NONE => isFalse (fun e => heaptype.noConfusion e)
  | .I31, .FUNC => isFalse (fun e => heaptype.noConfusion e)
  | .I31, .NOFUNC => isFalse (fun e => heaptype.noConfusion e)
  | .I31, .EXN => isFalse (fun e => heaptype.noConfusion e)
  | .I31, .NOEXN => isFalse (fun e => heaptype.noConfusion e)
  | .I31, .EXTERN => isFalse (fun e => heaptype.noConfusion e)
  | .I31, .NOEXTERN => isFalse (fun e => heaptype.noConfusion e)
  | .I31, .BOT => isFalse (fun e => heaptype.noConfusion e)
  | .I31, ._IDX y0 => isFalse (fun e => heaptype.noConfusion e)
  | .I31, ._DEF y0 y1 => isFalse (fun e => heaptype.noConfusion e)
  | .I31, .REC y0 => isFalse (fun e => heaptype.noConfusion e)
  | .STRUCT, .ANY => isFalse (fun e => heaptype.noConfusion e)
  | .STRUCT, .EQ => isFalse (fun e => heaptype.noConfusion e)
  | .STRUCT, .I31 => isFalse (fun e => heaptype.noConfusion e)
  | .STRUCT, .STRUCT => isTrue rfl
  | .STRUCT, .ARRAY => isFalse (fun e => heaptype.noConfusion e)
  | .STRUCT, .NONE => isFalse (fun e => heaptype.noConfusion e)
  | .STRUCT, .FUNC => isFalse (fun e => heaptype.noConfusion e)
  | .STRUCT, .NOFUNC => isFalse (fun e => heaptype.noConfusion e)
  | .STRUCT, .EXN => isFalse (fun e => heaptype.noConfusion e)
  | .STRUCT, .NOEXN => isFalse (fun e => heaptype.noConfusion e)
  | .STRUCT, .EXTERN => isFalse (fun e => heaptype.noConfusion e)
  | .STRUCT, .NOEXTERN => isFalse (fun e => heaptype.noConfusion e)
  | .STRUCT, .BOT => isFalse (fun e => heaptype.noConfusion e)
  | .STRUCT, ._IDX y0 => isFalse (fun e => heaptype.noConfusion e)
  | .STRUCT, ._DEF y0 y1 => isFalse (fun e => heaptype.noConfusion e)
  | .STRUCT, .REC y0 => isFalse (fun e => heaptype.noConfusion e)
  | .ARRAY, .ANY => isFalse (fun e => heaptype.noConfusion e)
  | .ARRAY, .EQ => isFalse (fun e => heaptype.noConfusion e)
  | .ARRAY, .I31 => isFalse (fun e => heaptype.noConfusion e)
  | .ARRAY, .STRUCT => isFalse (fun e => heaptype.noConfusion e)
  | .ARRAY, .ARRAY => isTrue rfl
  | .ARRAY, .NONE => isFalse (fun e => heaptype.noConfusion e)
  | .ARRAY, .FUNC => isFalse (fun e => heaptype.noConfusion e)
  | .ARRAY, .NOFUNC => isFalse (fun e => heaptype.noConfusion e)
  | .ARRAY, .EXN => isFalse (fun e => heaptype.noConfusion e)
  | .ARRAY, .NOEXN => isFalse (fun e => heaptype.noConfusion e)
  | .ARRAY, .EXTERN => isFalse (fun e => heaptype.noConfusion e)
  | .ARRAY, .NOEXTERN => isFalse (fun e => heaptype.noConfusion e)
  | .ARRAY, .BOT => isFalse (fun e => heaptype.noConfusion e)
  | .ARRAY, ._IDX y0 => isFalse (fun e => heaptype.noConfusion e)
  | .ARRAY, ._DEF y0 y1 => isFalse (fun e => heaptype.noConfusion e)
  | .ARRAY, .REC y0 => isFalse (fun e => heaptype.noConfusion e)
  | .NONE, .ANY => isFalse (fun e => heaptype.noConfusion e)
  | .NONE, .EQ => isFalse (fun e => heaptype.noConfusion e)
  | .NONE, .I31 => isFalse (fun e => heaptype.noConfusion e)
  | .NONE, .STRUCT => isFalse (fun e => heaptype.noConfusion e)
  | .NONE, .ARRAY => isFalse (fun e => heaptype.noConfusion e)
  | .NONE, .NONE => isTrue rfl
  | .NONE, .FUNC => isFalse (fun e => heaptype.noConfusion e)
  | .NONE, .NOFUNC => isFalse (fun e => heaptype.noConfusion e)
  | .NONE, .EXN => isFalse (fun e => heaptype.noConfusion e)
  | .NONE, .NOEXN => isFalse (fun e => heaptype.noConfusion e)
  | .NONE, .EXTERN => isFalse (fun e => heaptype.noConfusion e)
  | .NONE, .NOEXTERN => isFalse (fun e => heaptype.noConfusion e)
  | .NONE, .BOT => isFalse (fun e => heaptype.noConfusion e)
  | .NONE, ._IDX y0 => isFalse (fun e => heaptype.noConfusion e)
  | .NONE, ._DEF y0 y1 => isFalse (fun e => heaptype.noConfusion e)
  | .NONE, .REC y0 => isFalse (fun e => heaptype.noConfusion e)
  | .FUNC, .ANY => isFalse (fun e => heaptype.noConfusion e)
  | .FUNC, .EQ => isFalse (fun e => heaptype.noConfusion e)
  | .FUNC, .I31 => isFalse (fun e => heaptype.noConfusion e)
  | .FUNC, .STRUCT => isFalse (fun e => heaptype.noConfusion e)
  | .FUNC, .ARRAY => isFalse (fun e => heaptype.noConfusion e)
  | .FUNC, .NONE => isFalse (fun e => heaptype.noConfusion e)
  | .FUNC, .FUNC => isTrue rfl
  | .FUNC, .NOFUNC => isFalse (fun e => heaptype.noConfusion e)
  | .FUNC, .EXN => isFalse (fun e => heaptype.noConfusion e)
  | .FUNC, .NOEXN => isFalse (fun e => heaptype.noConfusion e)
  | .FUNC, .EXTERN => isFalse (fun e => heaptype.noConfusion e)
  | .FUNC, .NOEXTERN => isFalse (fun e => heaptype.noConfusion e)
  | .FUNC, .BOT => isFalse (fun e => heaptype.noConfusion e)
  | .FUNC, ._IDX y0 => isFalse (fun e => heaptype.noConfusion e)
  | .FUNC, ._DEF y0 y1 => isFalse (fun e => heaptype.noConfusion e)
  | .FUNC, .REC y0 => isFalse (fun e => heaptype.noConfusion e)
  | .NOFUNC, .ANY => isFalse (fun e => heaptype.noConfusion e)
  | .NOFUNC, .EQ => isFalse (fun e => heaptype.noConfusion e)
  | .NOFUNC, .I31 => isFalse (fun e => heaptype.noConfusion e)
  | .NOFUNC, .STRUCT => isFalse (fun e => heaptype.noConfusion e)
  | .NOFUNC, .ARRAY => isFalse (fun e => heaptype.noConfusion e)
  | .NOFUNC, .NONE => isFalse (fun e => heaptype.noConfusion e)
  | .NOFUNC, .FUNC => isFalse (fun e => heaptype.noConfusion e)
  | .NOFUNC, .NOFUNC => isTrue rfl
  | .NOFUNC, .EXN => isFalse (fun e => heaptype.noConfusion e)
  | .NOFUNC, .NOEXN => isFalse (fun e => heaptype.noConfusion e)
  | .NOFUNC, .EXTERN => isFalse (fun e => heaptype.noConfusion e)
  | .NOFUNC, .NOEXTERN => isFalse (fun e => heaptype.noConfusion e)
  | .NOFUNC, .BOT => isFalse (fun e => heaptype.noConfusion e)
  | .NOFUNC, ._IDX y0 => isFalse (fun e => heaptype.noConfusion e)
  | .NOFUNC, ._DEF y0 y1 => isFalse (fun e => heaptype.noConfusion e)
  | .NOFUNC, .REC y0 => isFalse (fun e => heaptype.noConfusion e)
  | .EXN, .ANY => isFalse (fun e => heaptype.noConfusion e)
  | .EXN, .EQ => isFalse (fun e => heaptype.noConfusion e)
  | .EXN, .I31 => isFalse (fun e => heaptype.noConfusion e)
  | .EXN, .STRUCT => isFalse (fun e => heaptype.noConfusion e)
  | .EXN, .ARRAY => isFalse (fun e => heaptype.noConfusion e)
  | .EXN, .NONE => isFalse (fun e => heaptype.noConfusion e)
  | .EXN, .FUNC => isFalse (fun e => heaptype.noConfusion e)
  | .EXN, .NOFUNC => isFalse (fun e => heaptype.noConfusion e)
  | .EXN, .EXN => isTrue rfl
  | .EXN, .NOEXN => isFalse (fun e => heaptype.noConfusion e)
  | .EXN, .EXTERN => isFalse (fun e => heaptype.noConfusion e)
  | .EXN, .NOEXTERN => isFalse (fun e => heaptype.noConfusion e)
  | .EXN, .BOT => isFalse (fun e => heaptype.noConfusion e)
  | .EXN, ._IDX y0 => isFalse (fun e => heaptype.noConfusion e)
  | .EXN, ._DEF y0 y1 => isFalse (fun e => heaptype.noConfusion e)
  | .EXN, .REC y0 => isFalse (fun e => heaptype.noConfusion e)
  | .NOEXN, .ANY => isFalse (fun e => heaptype.noConfusion e)
  | .NOEXN, .EQ => isFalse (fun e => heaptype.noConfusion e)
  | .NOEXN, .I31 => isFalse (fun e => heaptype.noConfusion e)
  | .NOEXN, .STRUCT => isFalse (fun e => heaptype.noConfusion e)
  | .NOEXN, .ARRAY => isFalse (fun e => heaptype.noConfusion e)
  | .NOEXN, .NONE => isFalse (fun e => heaptype.noConfusion e)
  | .NOEXN, .FUNC => isFalse (fun e => heaptype.noConfusion e)
  | .NOEXN, .NOFUNC => isFalse (fun e => heaptype.noConfusion e)
  | .NOEXN, .EXN => isFalse (fun e => heaptype.noConfusion e)
  | .NOEXN, .NOEXN => isTrue rfl
  | .NOEXN, .EXTERN => isFalse (fun e => heaptype.noConfusion e)
  | .NOEXN, .NOEXTERN => isFalse (fun e => heaptype.noConfusion e)
  | .NOEXN, .BOT => isFalse (fun e => heaptype.noConfusion e)
  | .NOEXN, ._IDX y0 => isFalse (fun e => heaptype.noConfusion e)
  | .NOEXN, ._DEF y0 y1 => isFalse (fun e => heaptype.noConfusion e)
  | .NOEXN, .REC y0 => isFalse (fun e => heaptype.noConfusion e)
  | .EXTERN, .ANY => isFalse (fun e => heaptype.noConfusion e)
  | .EXTERN, .EQ => isFalse (fun e => heaptype.noConfusion e)
  | .EXTERN, .I31 => isFalse (fun e => heaptype.noConfusion e)
  | .EXTERN, .STRUCT => isFalse (fun e => heaptype.noConfusion e)
  | .EXTERN, .ARRAY => isFalse (fun e => heaptype.noConfusion e)
  | .EXTERN, .NONE => isFalse (fun e => heaptype.noConfusion e)
  | .EXTERN, .FUNC => isFalse (fun e => heaptype.noConfusion e)
  | .EXTERN, .NOFUNC => isFalse (fun e => heaptype.noConfusion e)
  | .EXTERN, .EXN => isFalse (fun e => heaptype.noConfusion e)
  | .EXTERN, .NOEXN => isFalse (fun e => heaptype.noConfusion e)
  | .EXTERN, .EXTERN => isTrue rfl
  | .EXTERN, .NOEXTERN => isFalse (fun e => heaptype.noConfusion e)
  | .EXTERN, .BOT => isFalse (fun e => heaptype.noConfusion e)
  | .EXTERN, ._IDX y0 => isFalse (fun e => heaptype.noConfusion e)
  | .EXTERN, ._DEF y0 y1 => isFalse (fun e => heaptype.noConfusion e)
  | .EXTERN, .REC y0 => isFalse (fun e => heaptype.noConfusion e)
  | .NOEXTERN, .ANY => isFalse (fun e => heaptype.noConfusion e)
  | .NOEXTERN, .EQ => isFalse (fun e => heaptype.noConfusion e)
  | .NOEXTERN, .I31 => isFalse (fun e => heaptype.noConfusion e)
  | .NOEXTERN, .STRUCT => isFalse (fun e => heaptype.noConfusion e)
  | .NOEXTERN, .ARRAY => isFalse (fun e => heaptype.noConfusion e)
  | .NOEXTERN, .NONE => isFalse (fun e => heaptype.noConfusion e)
  | .NOEXTERN, .FUNC => isFalse (fun e => heaptype.noConfusion e)
  | .NOEXTERN, .NOFUNC => isFalse (fun e => heaptype.noConfusion e)
  | .NOEXTERN, .EXN => isFalse (fun e => heaptype.noConfusion e)
  | .NOEXTERN, .NOEXN => isFalse (fun e => heaptype.noConfusion e)
  | .NOEXTERN, .EXTERN => isFalse (fun e => heaptype.noConfusion e)
  | .NOEXTERN, .NOEXTERN => isTrue rfl
  | .NOEXTERN, .BOT => isFalse (fun e => heaptype.noConfusion e)
  | .NOEXTERN, ._IDX y0 => isFalse (fun e => heaptype.noConfusion e)
  | .NOEXTERN, ._DEF y0 y1 => isFalse (fun e => heaptype.noConfusion e)
  | .NOEXTERN, .REC y0 => isFalse (fun e => heaptype.noConfusion e)
  | .BOT, .ANY => isFalse (fun e => heaptype.noConfusion e)
  | .BOT, .EQ => isFalse (fun e => heaptype.noConfusion e)
  | .BOT, .I31 => isFalse (fun e => heaptype.noConfusion e)
  | .BOT, .STRUCT => isFalse (fun e => heaptype.noConfusion e)
  | .BOT, .ARRAY => isFalse (fun e => heaptype.noConfusion e)
  | .BOT, .NONE => isFalse (fun e => heaptype.noConfusion e)
  | .BOT, .FUNC => isFalse (fun e => heaptype.noConfusion e)
  | .BOT, .NOFUNC => isFalse (fun e => heaptype.noConfusion e)
  | .BOT, .EXN => isFalse (fun e => heaptype.noConfusion e)
  | .BOT, .NOEXN => isFalse (fun e => heaptype.noConfusion e)
  | .BOT, .EXTERN => isFalse (fun e => heaptype.noConfusion e)
  | .BOT, .NOEXTERN => isFalse (fun e => heaptype.noConfusion e)
  | .BOT, .BOT => isTrue rfl
  | .BOT, ._IDX y0 => isFalse (fun e => heaptype.noConfusion e)
  | .BOT, ._DEF y0 y1 => isFalse (fun e => heaptype.noConfusion e)
  | .BOT, .REC y0 => isFalse (fun e => heaptype.noConfusion e)
  | ._IDX x0, .ANY => isFalse (fun e => heaptype.noConfusion e)
  | ._IDX x0, .EQ => isFalse (fun e => heaptype.noConfusion e)
  | ._IDX x0, .I31 => isFalse (fun e => heaptype.noConfusion e)
  | ._IDX x0, .STRUCT => isFalse (fun e => heaptype.noConfusion e)
  | ._IDX x0, .ARRAY => isFalse (fun e => heaptype.noConfusion e)
  | ._IDX x0, .NONE => isFalse (fun e => heaptype.noConfusion e)
  | ._IDX x0, .FUNC => isFalse (fun e => heaptype.noConfusion e)
  | ._IDX x0, .NOFUNC => isFalse (fun e => heaptype.noConfusion e)
  | ._IDX x0, .EXN => isFalse (fun e => heaptype.noConfusion e)
  | ._IDX x0, .NOEXN => isFalse (fun e => heaptype.noConfusion e)
  | ._IDX x0, .EXTERN => isFalse (fun e => heaptype.noConfusion e)
  | ._IDX x0, .NOEXTERN => isFalse (fun e => heaptype.noConfusion e)
  | ._IDX x0, .BOT => isFalse (fun e => heaptype.noConfusion e)
  | ._IDX x0, ._IDX y0 =>
    match decEq x0 y0 with
    | isFalse h => isFalse (fun e => h (heaptype._IDX.inj e))
    | isTrue h0 =>
      isTrue (by subst h0; rfl)
  | ._IDX x0, ._DEF y0 y1 => isFalse (fun e => heaptype.noConfusion e)
  | ._IDX x0, .REC y0 => isFalse (fun e => heaptype.noConfusion e)
  | ._DEF x0 x1, .ANY => isFalse (fun e => heaptype.noConfusion e)
  | ._DEF x0 x1, .EQ => isFalse (fun e => heaptype.noConfusion e)
  | ._DEF x0 x1, .I31 => isFalse (fun e => heaptype.noConfusion e)
  | ._DEF x0 x1, .STRUCT => isFalse (fun e => heaptype.noConfusion e)
  | ._DEF x0 x1, .ARRAY => isFalse (fun e => heaptype.noConfusion e)
  | ._DEF x0 x1, .NONE => isFalse (fun e => heaptype.noConfusion e)
  | ._DEF x0 x1, .FUNC => isFalse (fun e => heaptype.noConfusion e)
  | ._DEF x0 x1, .NOFUNC => isFalse (fun e => heaptype.noConfusion e)
  | ._DEF x0 x1, .EXN => isFalse (fun e => heaptype.noConfusion e)
  | ._DEF x0 x1, .NOEXN => isFalse (fun e => heaptype.noConfusion e)
  | ._DEF x0 x1, .EXTERN => isFalse (fun e => heaptype.noConfusion e)
  | ._DEF x0 x1, .NOEXTERN => isFalse (fun e => heaptype.noConfusion e)
  | ._DEF x0 x1, .BOT => isFalse (fun e => heaptype.noConfusion e)
  | ._DEF x0 x1, ._IDX y0 => isFalse (fun e => heaptype.noConfusion e)
  | ._DEF x0 x1, ._DEF y0 y1 =>
    match decEq_rectype x0 y0 with
    | isFalse h => isFalse (fun e => h (heaptype._DEF.inj e).1)
    | isTrue h0 =>
    match decEq x1 y1 with
    | isFalse h => isFalse (fun e => h (heaptype._DEF.inj e).2)
    | isTrue h1 =>
      isTrue (by subst h0 h1; rfl)
  | ._DEF x0 x1, .REC y0 => isFalse (fun e => heaptype.noConfusion e)
  | .REC x0, .ANY => isFalse (fun e => heaptype.noConfusion e)
  | .REC x0, .EQ => isFalse (fun e => heaptype.noConfusion e)
  | .REC x0, .I31 => isFalse (fun e => heaptype.noConfusion e)
  | .REC x0, .STRUCT => isFalse (fun e => heaptype.noConfusion e)
  | .REC x0, .ARRAY => isFalse (fun e => heaptype.noConfusion e)
  | .REC x0, .NONE => isFalse (fun e => heaptype.noConfusion e)
  | .REC x0, .FUNC => isFalse (fun e => heaptype.noConfusion e)
  | .REC x0, .NOFUNC => isFalse (fun e => heaptype.noConfusion e)
  | .REC x0, .EXN => isFalse (fun e => heaptype.noConfusion e)
  | .REC x0, .NOEXN => isFalse (fun e => heaptype.noConfusion e)
  | .REC x0, .EXTERN => isFalse (fun e => heaptype.noConfusion e)
  | .REC x0, .NOEXTERN => isFalse (fun e => heaptype.noConfusion e)
  | .REC x0, .BOT => isFalse (fun e => heaptype.noConfusion e)
  | .REC x0, ._IDX y0 => isFalse (fun e => heaptype.noConfusion e)
  | .REC x0, ._DEF y0 y1 => isFalse (fun e => heaptype.noConfusion e)
  | .REC x0, .REC y0 =>
    match decEq x0 y0 with
    | isFalse h => isFalse (fun e => h (heaptype.REC.inj e))
    | isTrue h0 =>
      isTrue (by subst h0; rfl)
termination_by structural a

def decEq_valtype (a b : valtype) : Decidable (a = b) := match a, b with
  | .I32, .I32 => isTrue rfl
  | .I32, .I64 => isFalse (fun e => valtype.noConfusion e)
  | .I32, .F32 => isFalse (fun e => valtype.noConfusion e)
  | .I32, .F64 => isFalse (fun e => valtype.noConfusion e)
  | .I32, .V128 => isFalse (fun e => valtype.noConfusion e)
  | .I32, .REF y0 y1 => isFalse (fun e => valtype.noConfusion e)
  | .I32, .BOT => isFalse (fun e => valtype.noConfusion e)
  | .I64, .I32 => isFalse (fun e => valtype.noConfusion e)
  | .I64, .I64 => isTrue rfl
  | .I64, .F32 => isFalse (fun e => valtype.noConfusion e)
  | .I64, .F64 => isFalse (fun e => valtype.noConfusion e)
  | .I64, .V128 => isFalse (fun e => valtype.noConfusion e)
  | .I64, .REF y0 y1 => isFalse (fun e => valtype.noConfusion e)
  | .I64, .BOT => isFalse (fun e => valtype.noConfusion e)
  | .F32, .I32 => isFalse (fun e => valtype.noConfusion e)
  | .F32, .I64 => isFalse (fun e => valtype.noConfusion e)
  | .F32, .F32 => isTrue rfl
  | .F32, .F64 => isFalse (fun e => valtype.noConfusion e)
  | .F32, .V128 => isFalse (fun e => valtype.noConfusion e)
  | .F32, .REF y0 y1 => isFalse (fun e => valtype.noConfusion e)
  | .F32, .BOT => isFalse (fun e => valtype.noConfusion e)
  | .F64, .I32 => isFalse (fun e => valtype.noConfusion e)
  | .F64, .I64 => isFalse (fun e => valtype.noConfusion e)
  | .F64, .F32 => isFalse (fun e => valtype.noConfusion e)
  | .F64, .F64 => isTrue rfl
  | .F64, .V128 => isFalse (fun e => valtype.noConfusion e)
  | .F64, .REF y0 y1 => isFalse (fun e => valtype.noConfusion e)
  | .F64, .BOT => isFalse (fun e => valtype.noConfusion e)
  | .V128, .I32 => isFalse (fun e => valtype.noConfusion e)
  | .V128, .I64 => isFalse (fun e => valtype.noConfusion e)
  | .V128, .F32 => isFalse (fun e => valtype.noConfusion e)
  | .V128, .F64 => isFalse (fun e => valtype.noConfusion e)
  | .V128, .V128 => isTrue rfl
  | .V128, .REF y0 y1 => isFalse (fun e => valtype.noConfusion e)
  | .V128, .BOT => isFalse (fun e => valtype.noConfusion e)
  | .REF x0 x1, .I32 => isFalse (fun e => valtype.noConfusion e)
  | .REF x0 x1, .I64 => isFalse (fun e => valtype.noConfusion e)
  | .REF x0 x1, .F32 => isFalse (fun e => valtype.noConfusion e)
  | .REF x0 x1, .F64 => isFalse (fun e => valtype.noConfusion e)
  | .REF x0 x1, .V128 => isFalse (fun e => valtype.noConfusion e)
  | .REF x0 x1, .REF y0 y1 =>
    match decEq x0 y0 with
    | isFalse h => isFalse (fun e => h (valtype.REF.inj e).1)
    | isTrue h0 =>
    match decEq_heaptype x1 y1 with
    | isFalse h => isFalse (fun e => h (valtype.REF.inj e).2)
    | isTrue h1 =>
      isTrue (by subst h0 h1; rfl)
  | .REF x0 x1, .BOT => isFalse (fun e => valtype.noConfusion e)
  | .BOT, .I32 => isFalse (fun e => valtype.noConfusion e)
  | .BOT, .I64 => isFalse (fun e => valtype.noConfusion e)
  | .BOT, .F32 => isFalse (fun e => valtype.noConfusion e)
  | .BOT, .F64 => isFalse (fun e => valtype.noConfusion e)
  | .BOT, .V128 => isFalse (fun e => valtype.noConfusion e)
  | .BOT, .REF y0 y1 => isFalse (fun e => valtype.noConfusion e)
  | .BOT, .BOT => isTrue rfl
termination_by structural a

def decEq_storagetype (a b : storagetype) : Decidable (a = b) := match a, b with
  | .I32, .I32 => isTrue rfl
  | .I32, .I64 => isFalse (fun e => storagetype.noConfusion e)
  | .I32, .F32 => isFalse (fun e => storagetype.noConfusion e)
  | .I32, .F64 => isFalse (fun e => storagetype.noConfusion e)
  | .I32, .V128 => isFalse (fun e => storagetype.noConfusion e)
  | .I32, .REF y0 y1 => isFalse (fun e => storagetype.noConfusion e)
  | .I32, .BOT => isFalse (fun e => storagetype.noConfusion e)
  | .I32, .I8 => isFalse (fun e => storagetype.noConfusion e)
  | .I32, .I16 => isFalse (fun e => storagetype.noConfusion e)
  | .I64, .I32 => isFalse (fun e => storagetype.noConfusion e)
  | .I64, .I64 => isTrue rfl
  | .I64, .F32 => isFalse (fun e => storagetype.noConfusion e)
  | .I64, .F64 => isFalse (fun e => storagetype.noConfusion e)
  | .I64, .V128 => isFalse (fun e => storagetype.noConfusion e)
  | .I64, .REF y0 y1 => isFalse (fun e => storagetype.noConfusion e)
  | .I64, .BOT => isFalse (fun e => storagetype.noConfusion e)
  | .I64, .I8 => isFalse (fun e => storagetype.noConfusion e)
  | .I64, .I16 => isFalse (fun e => storagetype.noConfusion e)
  | .F32, .I32 => isFalse (fun e => storagetype.noConfusion e)
  | .F32, .I64 => isFalse (fun e => storagetype.noConfusion e)
  | .F32, .F32 => isTrue rfl
  | .F32, .F64 => isFalse (fun e => storagetype.noConfusion e)
  | .F32, .V128 => isFalse (fun e => storagetype.noConfusion e)
  | .F32, .REF y0 y1 => isFalse (fun e => storagetype.noConfusion e)
  | .F32, .BOT => isFalse (fun e => storagetype.noConfusion e)
  | .F32, .I8 => isFalse (fun e => storagetype.noConfusion e)
  | .F32, .I16 => isFalse (fun e => storagetype.noConfusion e)
  | .F64, .I32 => isFalse (fun e => storagetype.noConfusion e)
  | .F64, .I64 => isFalse (fun e => storagetype.noConfusion e)
  | .F64, .F32 => isFalse (fun e => storagetype.noConfusion e)
  | .F64, .F64 => isTrue rfl
  | .F64, .V128 => isFalse (fun e => storagetype.noConfusion e)
  | .F64, .REF y0 y1 => isFalse (fun e => storagetype.noConfusion e)
  | .F64, .BOT => isFalse (fun e => storagetype.noConfusion e)
  | .F64, .I8 => isFalse (fun e => storagetype.noConfusion e)
  | .F64, .I16 => isFalse (fun e => storagetype.noConfusion e)
  | .V128, .I32 => isFalse (fun e => storagetype.noConfusion e)
  | .V128, .I64 => isFalse (fun e => storagetype.noConfusion e)
  | .V128, .F32 => isFalse (fun e => storagetype.noConfusion e)
  | .V128, .F64 => isFalse (fun e => storagetype.noConfusion e)
  | .V128, .V128 => isTrue rfl
  | .V128, .REF y0 y1 => isFalse (fun e => storagetype.noConfusion e)
  | .V128, .BOT => isFalse (fun e => storagetype.noConfusion e)
  | .V128, .I8 => isFalse (fun e => storagetype.noConfusion e)
  | .V128, .I16 => isFalse (fun e => storagetype.noConfusion e)
  | .REF x0 x1, .I32 => isFalse (fun e => storagetype.noConfusion e)
  | .REF x0 x1, .I64 => isFalse (fun e => storagetype.noConfusion e)
  | .REF x0 x1, .F32 => isFalse (fun e => storagetype.noConfusion e)
  | .REF x0 x1, .F64 => isFalse (fun e => storagetype.noConfusion e)
  | .REF x0 x1, .V128 => isFalse (fun e => storagetype.noConfusion e)
  | .REF x0 x1, .REF y0 y1 =>
    match decEq x0 y0 with
    | isFalse h => isFalse (fun e => h (storagetype.REF.inj e).1)
    | isTrue h0 =>
    match decEq_heaptype x1 y1 with
    | isFalse h => isFalse (fun e => h (storagetype.REF.inj e).2)
    | isTrue h1 =>
      isTrue (by subst h0 h1; rfl)
  | .REF x0 x1, .BOT => isFalse (fun e => storagetype.noConfusion e)
  | .REF x0 x1, .I8 => isFalse (fun e => storagetype.noConfusion e)
  | .REF x0 x1, .I16 => isFalse (fun e => storagetype.noConfusion e)
  | .BOT, .I32 => isFalse (fun e => storagetype.noConfusion e)
  | .BOT, .I64 => isFalse (fun e => storagetype.noConfusion e)
  | .BOT, .F32 => isFalse (fun e => storagetype.noConfusion e)
  | .BOT, .F64 => isFalse (fun e => storagetype.noConfusion e)
  | .BOT, .V128 => isFalse (fun e => storagetype.noConfusion e)
  | .BOT, .REF y0 y1 => isFalse (fun e => storagetype.noConfusion e)
  | .BOT, .BOT => isTrue rfl
  | .BOT, .I8 => isFalse (fun e => storagetype.noConfusion e)
  | .BOT, .I16 => isFalse (fun e => storagetype.noConfusion e)
  | .I8, .I32 => isFalse (fun e => storagetype.noConfusion e)
  | .I8, .I64 => isFalse (fun e => storagetype.noConfusion e)
  | .I8, .F32 => isFalse (fun e => storagetype.noConfusion e)
  | .I8, .F64 => isFalse (fun e => storagetype.noConfusion e)
  | .I8, .V128 => isFalse (fun e => storagetype.noConfusion e)
  | .I8, .REF y0 y1 => isFalse (fun e => storagetype.noConfusion e)
  | .I8, .BOT => isFalse (fun e => storagetype.noConfusion e)
  | .I8, .I8 => isTrue rfl
  | .I8, .I16 => isFalse (fun e => storagetype.noConfusion e)
  | .I16, .I32 => isFalse (fun e => storagetype.noConfusion e)
  | .I16, .I64 => isFalse (fun e => storagetype.noConfusion e)
  | .I16, .F32 => isFalse (fun e => storagetype.noConfusion e)
  | .I16, .F64 => isFalse (fun e => storagetype.noConfusion e)
  | .I16, .V128 => isFalse (fun e => storagetype.noConfusion e)
  | .I16, .REF y0 y1 => isFalse (fun e => storagetype.noConfusion e)
  | .I16, .BOT => isFalse (fun e => storagetype.noConfusion e)
  | .I16, .I8 => isFalse (fun e => storagetype.noConfusion e)
  | .I16, .I16 => isTrue rfl
termination_by structural a

def decEq_fieldtype (a b : fieldtype) : Decidable (a = b) := match a, b with
  | .«%%» x0 x1, .«%%» y0 y1 =>
    match decEq x0 y0 with
    | isFalse h => isFalse (fun e => h (fieldtype.«%%».inj e).1)
    | isTrue h0 =>
    match decEq_storagetype x1 y1 with
    | isFalse h => isFalse (fun e => h (fieldtype.«%%».inj e).2)
    | isTrue h1 =>
      isTrue (by subst h0 h1; rfl)
termination_by structural a

def decEq_comptype (a b : comptype) : Decidable (a = b) := match a, b with
  | .STRUCT x0, .STRUCT y0 =>
    match decEq_list_fieldtype x0 y0 with
    | isFalse h => isFalse (fun e => h (comptype.STRUCT.inj e))
    | isTrue h0 =>
      isTrue (by subst h0; rfl)
  | .STRUCT x0, .ARRAY y0 => isFalse (fun e => comptype.noConfusion e)
  | .STRUCT x0, .«FUNC%->%» y0 y1 => isFalse (fun e => comptype.noConfusion e)
  | .ARRAY x0, .STRUCT y0 => isFalse (fun e => comptype.noConfusion e)
  | .ARRAY x0, .ARRAY y0 =>
    match decEq_fieldtype x0 y0 with
    | isFalse h => isFalse (fun e => h (comptype.ARRAY.inj e))
    | isTrue h0 =>
      isTrue (by subst h0; rfl)
  | .ARRAY x0, .«FUNC%->%» y0 y1 => isFalse (fun e => comptype.noConfusion e)
  | .«FUNC%->%» x0 x1, .STRUCT y0 => isFalse (fun e => comptype.noConfusion e)
  | .«FUNC%->%» x0 x1, .ARRAY y0 => isFalse (fun e => comptype.noConfusion e)
  | .«FUNC%->%» x0 x1, .«FUNC%->%» y0 y1 =>
    match decEq_list_valtype x0 y0 with
    | isFalse h => isFalse (fun e => h (comptype.«FUNC%->%».inj e).1)
    | isTrue h0 =>
    match decEq_list_valtype x1 y1 with
    | isFalse h => isFalse (fun e => h (comptype.«FUNC%->%».inj e).2)
    | isTrue h1 =>
      isTrue (by subst h0 h1; rfl)
termination_by structural a

def decEq_subtype (a b : subtype) : Decidable (a = b) := match a, b with
  | .SUB x0 x1 x2, .SUB y0 y1 y2 =>
    match decEq x0 y0 with
    | isFalse h => isFalse (fun e => h (subtype.SUB.inj e).1)
    | isTrue h0 =>
    match decEq_List_typeuse x1 y1 with
    | isFalse h => isFalse (fun e => h (subtype.SUB.inj e).2.1)
    | isTrue h1 =>
    match decEq_comptype x2 y2 with
    | isFalse h => isFalse (fun e => h (subtype.SUB.inj e).2.2)
    | isTrue h2 =>
      isTrue (by subst h0 h1 h2; rfl)
termination_by structural a

def decEq_rectype (a b : rectype) : Decidable (a = b) := match a, b with
  | .REC x0, .REC y0 =>
    match decEq_list_subtype x0 y0 with
    | isFalse h => isFalse (fun e => h (rectype.REC.inj e))
    | isTrue h0 =>
      isTrue (by subst h0; rfl)
termination_by structural a

def decEq_List_fieldtype (a b : List fieldtype) : Decidable (a = b) := match a, b with
  | [], [] => isTrue rfl
  | [], _ :: _ => isFalse (fun e => by cases e)
  | _ :: _, [] => isFalse (fun e => by cases e)
  | x :: xs, y :: ys =>
    match decEq_fieldtype x y with
    | isFalse h => isFalse (fun e => h (List.cons.inj e).1)
    | isTrue h0 =>
      match decEq_List_fieldtype xs ys with
      | isFalse h => isFalse (fun e => h (List.cons.inj e).2)
      | isTrue h1 => isTrue (by subst h0 h1; rfl)
termination_by structural a

def decEq_List_subtype (a b : List subtype) : Decidable (a = b) := match a, b with
  | [], [] => isTrue rfl
  | [], _ :: _ => isFalse (fun e => by cases e)
  | _ :: _, [] => isFalse (fun e => by cases e)
  | x :: xs, y :: ys =>
    match decEq_subtype x y with
    | isFalse h => isFalse (fun e => h (List.cons.inj e).1)
    | isTrue h0 =>
      match decEq_List_subtype xs ys with
      | isFalse h => isFalse (fun e => h (List.cons.inj e).2)
      | isTrue h1 => isTrue (by subst h0 h1; rfl)
termination_by structural a

def decEq_List_typeuse (a b : List typeuse) : Decidable (a = b) := match a, b with
  | [], [] => isTrue rfl
  | [], _ :: _ => isFalse (fun e => by cases e)
  | _ :: _, [] => isFalse (fun e => by cases e)
  | x :: xs, y :: ys =>
    match decEq_typeuse x y with
    | isFalse h => isFalse (fun e => h (List.cons.inj e).1)
    | isTrue h0 =>
      match decEq_List_typeuse xs ys with
      | isFalse h => isFalse (fun e => h (List.cons.inj e).2)
      | isTrue h1 => isTrue (by subst h0 h1; rfl)
termination_by structural a

def decEq_List_valtype (a b : List valtype) : Decidable (a = b) := match a, b with
  | [], [] => isTrue rfl
  | [], _ :: _ => isFalse (fun e => by cases e)
  | _ :: _, [] => isFalse (fun e => by cases e)
  | x :: xs, y :: ys =>
    match decEq_valtype x y with
    | isFalse h => isFalse (fun e => h (List.cons.inj e).1)
    | isTrue h0 =>
      match decEq_List_valtype xs ys with
      | isFalse h => isFalse (fun e => h (List.cons.inj e).2)
      | isTrue h1 => isTrue (by subst h0 h1; rfl)
termination_by structural a

def decEq_list_fieldtype (a b : list fieldtype) : Decidable (a = b) := match a, b with
  | .«%» xs, .«%» ys =>
    match decEq_List_fieldtype xs ys with
    | isFalse h => isFalse (fun e => h (list.«%».inj e))
    | isTrue h => isTrue (by subst h; rfl)
termination_by structural a

def decEq_list_subtype (a b : list subtype) : Decidable (a = b) := match a, b with
  | .«%» xs, .«%» ys =>
    match decEq_List_subtype xs ys with
    | isFalse h => isFalse (fun e => h (list.«%».inj e))
    | isTrue h => isTrue (by subst h; rfl)
termination_by structural a

def decEq_list_valtype (a b : list valtype) : Decidable (a = b) := match a, b with
  | .«%» xs, .«%» ys =>
    match decEq_List_valtype xs ys with
    | isFalse h => isFalse (fun e => h (list.«%».inj e))
    | isTrue h => isTrue (by subst h; rfl)
termination_by structural a

end

instance : DecidableEq typeuse := decEq_typeuse
instance : DecidableEq heaptype := decEq_heaptype
instance : DecidableEq valtype := decEq_valtype
instance : DecidableEq storagetype := decEq_storagetype
instance : DecidableEq fieldtype := decEq_fieldtype
instance : DecidableEq comptype := decEq_comptype
instance : DecidableEq subtype := decEq_subtype
instance : DecidableEq rectype := decEq_rectype

deriving instance DecidableEq for deftype
deriving instance DecidableEq for typevar
deriving instance DecidableEq for reftype
deriving instance DecidableEq for Inn
deriving instance DecidableEq for Fnn
deriving instance DecidableEq for Vnn
deriving instance DecidableEq for Cnn
deriving instance DecidableEq for packtype
deriving instance DecidableEq for lanetype
deriving instance DecidableEq for Jnn
deriving instance DecidableEq for Lnn
deriving instance DecidableEq for limits
deriving instance DecidableEq for globaltype
deriving instance DecidableEq for share
deriving instance DecidableEq for memtype
deriving instance DecidableEq for tabletype
deriving instance DecidableEq for datatype
deriving instance DecidableEq for externtype
deriving instance DecidableEq for moduletype
deriving instance DecidableEq for sz
deriving instance DecidableEq for sx
deriving instance DecidableEq for unop_.inst0
deriving instance DecidableEq for unop_.inst1
deriving instance DecidableEq for binop_.inst0
deriving instance DecidableEq for binop_.inst1
deriving instance DecidableEq for testop_.inst0
deriving instance DecidableEq for relop_.inst0
deriving instance DecidableEq for relop_.inst1
deriving instance DecidableEq for cvtop__.inst0
deriving instance DecidableEq for cvtop__.inst1
deriving instance DecidableEq for cvtop__.inst2
deriving instance DecidableEq for cvtop__.inst3
deriving instance DecidableEq for dim
deriving instance DecidableEq for shape
deriving instance DecidableEq for ishape
deriving instance DecidableEq for bshape
deriving instance DecidableEq for zero
deriving instance DecidableEq for half
deriving instance DecidableEq for vvunop
deriving instance DecidableEq for vvbinop
deriving instance DecidableEq for vvternop
deriving instance DecidableEq for vvtestop
deriving instance DecidableEq for vunop_.inst0
deriving instance DecidableEq for vunop_.inst1
deriving instance DecidableEq for vbinop_.inst0
deriving instance DecidableEq for vbinop_.inst1
deriving instance DecidableEq for vternop_.inst0
deriving instance DecidableEq for vternop_.inst1
deriving instance DecidableEq for vtestop_.inst0
deriving instance DecidableEq for vrelop_.inst0
deriving instance DecidableEq for vrelop_.inst1
deriving instance DecidableEq for vshiftop_.inst0
deriving instance DecidableEq for vswizzlop_.inst0
deriving instance DecidableEq for vextunop__.inst0
deriving instance DecidableEq for vextbinop__.inst0
deriving instance DecidableEq for vextternop__.inst0
deriving instance DecidableEq for vcvtop__.inst0
deriving instance DecidableEq for vcvtop__.inst1
deriving instance DecidableEq for vcvtop__.inst2
deriving instance DecidableEq for vcvtop__.inst3
deriving instance DecidableEq for memarg
deriving instance DecidableEq for loadop_.inst0
deriving instance DecidableEq for storeop_.inst0
deriving instance DecidableEq for vloadop_
deriving instance DecidableEq for blocktype
deriving instance DecidableEq for atomicop
deriving instance DecidableEq for «catch»
deriving instance DecidableEq for externaddr
deriving instance DecidableEq for exportinst
deriving instance DecidableEq for moduleinst
deriving instance DecidableEq for ref
-- 같음 판정 없음: val
-- 같음 판정 없음: frame
-- 같음 판정 없음: instr
-- 같음 판정 없음: elemmode
-- 같음 판정 없음: datamode
deriving instance DecidableEq for type
deriving instance DecidableEq for tag
-- 같음 판정 없음: global
deriving instance DecidableEq for mem
-- 같음 판정 없음: table
-- 같음 판정 없음: data
deriving instance DecidableEq for «local»
-- 같음 판정 없음: func
-- 같음 판정 없음: elem
deriving instance DecidableEq for start
deriving instance DecidableEq for «import»
deriving instance DecidableEq for «export»
-- 같음 판정 없음: module
deriving instance DecidableEq for init
deriving instance DecidableEq for localtype
deriving instance DecidableEq for instrtype
deriving instance DecidableEq for context
deriving instance DecidableEq for oktypenat
deriving instance DecidableEq for oktypeidx
-- 같음 판정 없음: nonfuncs
deriving instance DecidableEq for relaxed2
deriving instance DecidableEq for relaxed4
-- 같음 판정 없음: num
deriving instance DecidableEq for vec
-- 같음 판정 없음: result
deriving instance DecidableEq for hostfunc
-- 같음 판정 없음: funccode
deriving instance DecidableEq for taginst
-- 같음 판정 없음: globalinst
deriving instance DecidableEq for meminst
deriving instance DecidableEq for tableinst
-- 같음 판정 없음: funcinst
deriving instance DecidableEq for datainst
deriving instance DecidableEq for eleminst
deriving instance DecidableEq for packval
-- 같음 판정 없음: fieldval
-- 같음 판정 없음: structinst
-- 같음 판정 없음: arrayinst
-- 같음 판정 없음: exninst
-- 같음 판정 없음: store
-- 같음 판정 없음: state
-- 같음 판정 없음: config
-- 같음 판정 없음: hostcallresult

end Jeongbon.Wasm
