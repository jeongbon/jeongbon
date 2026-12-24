import Lean
import Jeongbon.Trusted.Wasm.Spec

/-! # 명세 값을 항으로 (생성됨: gen/toexpr.py, 무신뢰)

함수 단위 분할(`Jeongbon/Tool/Split.lean`)이 컴파일된 디코더·검사기가 낸 값을 커널이 볼 상수로 쓸 때 쓴다.
틀린 항을 내면 커널 검사가 실패할 뿐이다.
-/

namespace Jeongbon.Tool
open Lean Elab Command

/-- 명세 모듈의 귀납 타입마다 `ToExpr`를 유도한다(의존 순서를 모르므로 될 때까지 되풀이). -/
elab "#derive_toexpr" : command => do
  let env ← getEnv
  let some idx := env.getModuleIdx? `Jeongbon.Trusted.Wasm.Spec | throwError "Spec 없음"
  let mut todo : Array Name := #[]
  for n in env.header.moduleData[idx.toNat]!.constNames do
    if let some (.inductInfo ii) := env.find? n then
      if (`Jeongbon.Wasm).isPrefixOf n && !(ii.type.getForallBody == .sort .zero) then
        todo := todo.push n
  for _ in [0:12] do
    let mut next : Array Name := #[]
    for n in todo do
      let has ← liftTermElabM do
        match (← getEnv).find? n with
        | some (.inductInfo ii) =>
          if ii.numParams + ii.numIndices == 0 then
            return (← Meta.synthInstance? (mkApp (mkConst ``Lean.ToExpr [0]) (mkConst n))).isSome
          else return false
        | _ => return false
      if has then continue
      let grp := match (← getEnv).find? n with
        | some (.inductInfo ii) => ii.all.toArray
        | _ => #[n]
      let ids : Array Ident := grp.map mkIdent
      let stx ← `(command| deriving instance Lean.ToExpr for $ids,*)
      let s ← get
      try
        elabCommand stx
        if (← get).messages.hasErrors then
          next := next.push n; set s
      catch _ =>
        next := next.push n; set s
    if next.size == todo.size then break
    todo := next
  logInfo m!"ToExpr 못 만든 타입 {todo.size}개: {todo.toList.take 20}"

end Jeongbon.Tool

open Jeongbon.Wasm

set_option match.ignoreUnusedAlts true

#derive_toexpr

instance (numtype' : numtype) : Lean.ToExpr (num_ numtype') where
  toExpr := match numtype' with
    | numtype.I32 => fun (x : (let Inn' := Inn.I32; iN («$sizenn» (Inn.to_numtype (Inn'))))) => Lean.toExpr x
    | numtype.I64 => fun (x : (let Inn' := Inn.I64; iN («$sizenn» (Inn.to_numtype (Inn'))))) => Lean.toExpr x
    | numtype.F32 => fun (x : (let Fnn' := Fnn.F32; fN («$sizenn» (Fnn.to_numtype (Fnn'))))) => Lean.toExpr x
    | numtype.F64 => fun (x : (let Fnn' := Fnn.F64; fN («$sizenn» (Fnn.to_numtype (Fnn'))))) => Lean.toExpr x
    | _ => fun _ => Lean.mkConst ``Unit.unit
  toTypeExpr := Lean.mkAppN (Lean.mkConst ``num_) #[Lean.toExpr numtype']

instance (lanetype' : lanetype) : Lean.ToExpr (lane_ lanetype') where
  toExpr := match lanetype' with
    | lanetype.I32 => fun (x : (let Jnn' := Jnn.I32; iN («$lsizenn» (Jnn.to_lanetype (Jnn'))))) => Lean.toExpr x
    | lanetype.I64 => fun (x : (let Jnn' := Jnn.I64; iN («$lsizenn» (Jnn.to_lanetype (Jnn'))))) => Lean.toExpr x
    | lanetype.I8 => fun (x : (let Jnn' := Jnn.I8; iN («$lsizenn» (Jnn.to_lanetype (Jnn'))))) => Lean.toExpr x
    | lanetype.I16 => fun (x : (let Jnn' := Jnn.I16; iN («$lsizenn» (Jnn.to_lanetype (Jnn'))))) => Lean.toExpr x
    | lanetype.F32 => fun (x : (let Fnn' := Fnn.F32; fN («$sizenn» (Fnn.to_numtype (Fnn'))))) => Lean.toExpr x
    | lanetype.F64 => fun (x : (let Fnn' := Fnn.F64; fN («$sizenn» (Fnn.to_numtype (Fnn'))))) => Lean.toExpr x
    | _ => fun _ => Lean.mkConst ``Unit.unit
  toTypeExpr := Lean.mkAppN (Lean.mkConst ``lane_) #[Lean.toExpr lanetype']

instance (storagetype' : storagetype) : Lean.ToExpr (lit_ storagetype') where
  toExpr := match storagetype' with
    | storagetype.I32 => fun (x : (let numtype' := numtype.I32; num_ (numtype'))) => Lean.toExpr x
    | storagetype.I64 => fun (x : (let numtype' := numtype.I64; num_ (numtype'))) => Lean.toExpr x
    | storagetype.F32 => fun (x : (let numtype' := numtype.F32; num_ (numtype'))) => Lean.toExpr x
    | storagetype.F64 => fun (x : (let numtype' := numtype.F64; num_ (numtype'))) => Lean.toExpr x
    | storagetype.V128 => fun (x : (let vectype' := vectype.V128; vec_ (vectype.to_Vnn (vectype')))) => Lean.toExpr x
    | storagetype.I8 => fun (x : (let packtype' := packtype.I8; pack_ (packtype'))) => Lean.toExpr x
    | storagetype.I16 => fun (x : (let packtype' := packtype.I16; pack_ (packtype'))) => Lean.toExpr x
    | _ => fun _ => Lean.mkConst ``Unit.unit
  toTypeExpr := Lean.mkAppN (Lean.mkConst ``lit_) #[Lean.toExpr storagetype']

instance (numtype' : numtype) : Lean.ToExpr (unop_ numtype') where
  toExpr := match numtype' with
    | numtype.I32 => fun (x : (let Inn' := Inn.I32; unop_.inst0 (Inn'))) => Lean.toExpr x
    | numtype.I64 => fun (x : (let Inn' := Inn.I64; unop_.inst0 (Inn'))) => Lean.toExpr x
    | numtype.F32 => fun (x : (let Fnn' := Fnn.F32; unop_.inst1 (Fnn'))) => Lean.toExpr x
    | numtype.F64 => fun (x : (let Fnn' := Fnn.F64; unop_.inst1 (Fnn'))) => Lean.toExpr x
    | _ => fun _ => Lean.mkConst ``Unit.unit
  toTypeExpr := Lean.mkAppN (Lean.mkConst ``unop_) #[Lean.toExpr numtype']

instance (numtype' : numtype) : Lean.ToExpr (binop_ numtype') where
  toExpr := match numtype' with
    | numtype.I32 => fun (x : (let Inn' := Inn.I32; binop_.inst0 (Inn'))) => Lean.toExpr x
    | numtype.I64 => fun (x : (let Inn' := Inn.I64; binop_.inst0 (Inn'))) => Lean.toExpr x
    | numtype.F32 => fun (x : (let Fnn' := Fnn.F32; binop_.inst1 (Fnn'))) => Lean.toExpr x
    | numtype.F64 => fun (x : (let Fnn' := Fnn.F64; binop_.inst1 (Fnn'))) => Lean.toExpr x
    | _ => fun _ => Lean.mkConst ``Unit.unit
  toTypeExpr := Lean.mkAppN (Lean.mkConst ``binop_) #[Lean.toExpr numtype']

instance (numtype' : numtype) : Lean.ToExpr (testop_ numtype') where
  toExpr := match numtype' with
    | numtype.I32 => fun (x : (let Inn' := Inn.I32; testop_.inst0 (Inn'))) => Lean.toExpr x
    | numtype.I64 => fun (x : (let Inn' := Inn.I64; testop_.inst0 (Inn'))) => Lean.toExpr x
    | _ => fun _ => Lean.mkConst ``Unit.unit
  toTypeExpr := Lean.mkAppN (Lean.mkConst ``testop_) #[Lean.toExpr numtype']

instance (numtype' : numtype) : Lean.ToExpr (relop_ numtype') where
  toExpr := match numtype' with
    | numtype.I32 => fun (x : (let Inn' := Inn.I32; relop_.inst0 (Inn'))) => Lean.toExpr x
    | numtype.I64 => fun (x : (let Inn' := Inn.I64; relop_.inst0 (Inn'))) => Lean.toExpr x
    | numtype.F32 => fun (x : (let Fnn' := Fnn.F32; relop_.inst1 (Fnn'))) => Lean.toExpr x
    | numtype.F64 => fun (x : (let Fnn' := Fnn.F64; relop_.inst1 (Fnn'))) => Lean.toExpr x
    | _ => fun _ => Lean.mkConst ``Unit.unit
  toTypeExpr := Lean.mkAppN (Lean.mkConst ``relop_) #[Lean.toExpr numtype']

instance (numtype_1 : numtype) (numtype_2 : numtype) : Lean.ToExpr (cvtop__ numtype_1 numtype_2) where
  toExpr := match numtype_1, numtype_2 with
    | numtype.I32, numtype.I32 => fun (x : (let Inn_1 := Inn.I32; let Inn_2 := Inn.I32; cvtop__.inst0 (Inn_1) (Inn_2))) => Lean.toExpr x
    | numtype.I32, numtype.I64 => fun (x : (let Inn_1 := Inn.I32; let Inn_2 := Inn.I64; cvtop__.inst0 (Inn_1) (Inn_2))) => Lean.toExpr x
    | numtype.I64, numtype.I32 => fun (x : (let Inn_1 := Inn.I64; let Inn_2 := Inn.I32; cvtop__.inst0 (Inn_1) (Inn_2))) => Lean.toExpr x
    | numtype.I64, numtype.I64 => fun (x : (let Inn_1 := Inn.I64; let Inn_2 := Inn.I64; cvtop__.inst0 (Inn_1) (Inn_2))) => Lean.toExpr x
    | numtype.I32, numtype.F32 => fun (x : (let Inn_1 := Inn.I32; let Fnn_2 := Fnn.F32; cvtop__.inst1 (Inn_1) (Fnn_2))) => Lean.toExpr x
    | numtype.I32, numtype.F64 => fun (x : (let Inn_1 := Inn.I32; let Fnn_2 := Fnn.F64; cvtop__.inst1 (Inn_1) (Fnn_2))) => Lean.toExpr x
    | numtype.I64, numtype.F32 => fun (x : (let Inn_1 := Inn.I64; let Fnn_2 := Fnn.F32; cvtop__.inst1 (Inn_1) (Fnn_2))) => Lean.toExpr x
    | numtype.I64, numtype.F64 => fun (x : (let Inn_1 := Inn.I64; let Fnn_2 := Fnn.F64; cvtop__.inst1 (Inn_1) (Fnn_2))) => Lean.toExpr x
    | numtype.F32, numtype.I32 => fun (x : (let Fnn_1 := Fnn.F32; let Inn_2 := Inn.I32; cvtop__.inst2 (Fnn_1) (Inn_2))) => Lean.toExpr x
    | numtype.F32, numtype.I64 => fun (x : (let Fnn_1 := Fnn.F32; let Inn_2 := Inn.I64; cvtop__.inst2 (Fnn_1) (Inn_2))) => Lean.toExpr x
    | numtype.F64, numtype.I32 => fun (x : (let Fnn_1 := Fnn.F64; let Inn_2 := Inn.I32; cvtop__.inst2 (Fnn_1) (Inn_2))) => Lean.toExpr x
    | numtype.F64, numtype.I64 => fun (x : (let Fnn_1 := Fnn.F64; let Inn_2 := Inn.I64; cvtop__.inst2 (Fnn_1) (Inn_2))) => Lean.toExpr x
    | numtype.F32, numtype.F32 => fun (x : (let Fnn_1 := Fnn.F32; let Fnn_2 := Fnn.F32; cvtop__.inst3 (Fnn_1) (Fnn_2))) => Lean.toExpr x
    | numtype.F32, numtype.F64 => fun (x : (let Fnn_1 := Fnn.F32; let Fnn_2 := Fnn.F64; cvtop__.inst3 (Fnn_1) (Fnn_2))) => Lean.toExpr x
    | numtype.F64, numtype.F32 => fun (x : (let Fnn_1 := Fnn.F64; let Fnn_2 := Fnn.F32; cvtop__.inst3 (Fnn_1) (Fnn_2))) => Lean.toExpr x
    | numtype.F64, numtype.F64 => fun (x : (let Fnn_1 := Fnn.F64; let Fnn_2 := Fnn.F64; cvtop__.inst3 (Fnn_1) (Fnn_2))) => Lean.toExpr x
    | _, _ => fun _ => Lean.mkConst ``Unit.unit
  toTypeExpr := Lean.mkAppN (Lean.mkConst ``cvtop__) #[Lean.toExpr numtype_1, Lean.toExpr numtype_2]

instance (shape' : shape) : Lean.ToExpr (vunop_ shape') where
  toExpr := match shape' with
    | shape.«%X%» (lanetype.I32) (M') => fun (x : (let Jnn' := Jnn.I32; vunop_.inst0 (Jnn') (M'))) => Lean.toExpr x
    | shape.«%X%» (lanetype.I64) (M') => fun (x : (let Jnn' := Jnn.I64; vunop_.inst0 (Jnn') (M'))) => Lean.toExpr x
    | shape.«%X%» (lanetype.I8) (M') => fun (x : (let Jnn' := Jnn.I8; vunop_.inst0 (Jnn') (M'))) => Lean.toExpr x
    | shape.«%X%» (lanetype.I16) (M') => fun (x : (let Jnn' := Jnn.I16; vunop_.inst0 (Jnn') (M'))) => Lean.toExpr x
    | shape.«%X%» (lanetype.F32) (M') => fun (x : (let Fnn' := Fnn.F32; vunop_.inst1 (Fnn') (M'))) => Lean.toExpr x
    | shape.«%X%» (lanetype.F64) (M') => fun (x : (let Fnn' := Fnn.F64; vunop_.inst1 (Fnn') (M'))) => Lean.toExpr x
    | _ => fun _ => Lean.mkConst ``Unit.unit
  toTypeExpr := Lean.mkAppN (Lean.mkConst ``vunop_) #[Lean.toExpr shape']

instance (shape' : shape) : Lean.ToExpr (vbinop_ shape') where
  toExpr := match shape' with
    | shape.«%X%» (lanetype.I32) (M') => fun (x : (let Jnn' := Jnn.I32; vbinop_.inst0 (Jnn') (M'))) => Lean.toExpr x
    | shape.«%X%» (lanetype.I64) (M') => fun (x : (let Jnn' := Jnn.I64; vbinop_.inst0 (Jnn') (M'))) => Lean.toExpr x
    | shape.«%X%» (lanetype.I8) (M') => fun (x : (let Jnn' := Jnn.I8; vbinop_.inst0 (Jnn') (M'))) => Lean.toExpr x
    | shape.«%X%» (lanetype.I16) (M') => fun (x : (let Jnn' := Jnn.I16; vbinop_.inst0 (Jnn') (M'))) => Lean.toExpr x
    | shape.«%X%» (lanetype.F32) (M') => fun (x : (let Fnn' := Fnn.F32; vbinop_.inst1 (Fnn') (M'))) => Lean.toExpr x
    | shape.«%X%» (lanetype.F64) (M') => fun (x : (let Fnn' := Fnn.F64; vbinop_.inst1 (Fnn') (M'))) => Lean.toExpr x
    | _ => fun _ => Lean.mkConst ``Unit.unit
  toTypeExpr := Lean.mkAppN (Lean.mkConst ``vbinop_) #[Lean.toExpr shape']

instance (shape' : shape) : Lean.ToExpr (vternop_ shape') where
  toExpr := match shape' with
    | shape.«%X%» (lanetype.I32) (M') => fun (x : (let Jnn' := Jnn.I32; vternop_.inst0 (Jnn') (M'))) => Lean.toExpr x
    | shape.«%X%» (lanetype.I64) (M') => fun (x : (let Jnn' := Jnn.I64; vternop_.inst0 (Jnn') (M'))) => Lean.toExpr x
    | shape.«%X%» (lanetype.I8) (M') => fun (x : (let Jnn' := Jnn.I8; vternop_.inst0 (Jnn') (M'))) => Lean.toExpr x
    | shape.«%X%» (lanetype.I16) (M') => fun (x : (let Jnn' := Jnn.I16; vternop_.inst0 (Jnn') (M'))) => Lean.toExpr x
    | shape.«%X%» (lanetype.F32) (M') => fun (x : (let Fnn' := Fnn.F32; vternop_.inst1 (Fnn') (M'))) => Lean.toExpr x
    | shape.«%X%» (lanetype.F64) (M') => fun (x : (let Fnn' := Fnn.F64; vternop_.inst1 (Fnn') (M'))) => Lean.toExpr x
    | _ => fun _ => Lean.mkConst ``Unit.unit
  toTypeExpr := Lean.mkAppN (Lean.mkConst ``vternop_) #[Lean.toExpr shape']

instance (shape' : shape) : Lean.ToExpr (vtestop_ shape') where
  toExpr := match shape' with
    | shape.«%X%» (lanetype.I32) (M') => fun (x : (let Jnn' := Jnn.I32; vtestop_.inst0 (Jnn') (M'))) => Lean.toExpr x
    | shape.«%X%» (lanetype.I64) (M') => fun (x : (let Jnn' := Jnn.I64; vtestop_.inst0 (Jnn') (M'))) => Lean.toExpr x
    | shape.«%X%» (lanetype.I8) (M') => fun (x : (let Jnn' := Jnn.I8; vtestop_.inst0 (Jnn') (M'))) => Lean.toExpr x
    | shape.«%X%» (lanetype.I16) (M') => fun (x : (let Jnn' := Jnn.I16; vtestop_.inst0 (Jnn') (M'))) => Lean.toExpr x
    | _ => fun _ => Lean.mkConst ``Unit.unit
  toTypeExpr := Lean.mkAppN (Lean.mkConst ``vtestop_) #[Lean.toExpr shape']

instance (shape' : shape) : Lean.ToExpr (vrelop_ shape') where
  toExpr := match shape' with
    | shape.«%X%» (lanetype.I32) (M') => fun (x : (let Jnn' := Jnn.I32; vrelop_.inst0 (Jnn') (M'))) => Lean.toExpr x
    | shape.«%X%» (lanetype.I64) (M') => fun (x : (let Jnn' := Jnn.I64; vrelop_.inst0 (Jnn') (M'))) => Lean.toExpr x
    | shape.«%X%» (lanetype.I8) (M') => fun (x : (let Jnn' := Jnn.I8; vrelop_.inst0 (Jnn') (M'))) => Lean.toExpr x
    | shape.«%X%» (lanetype.I16) (M') => fun (x : (let Jnn' := Jnn.I16; vrelop_.inst0 (Jnn') (M'))) => Lean.toExpr x
    | shape.«%X%» (lanetype.F32) (M') => fun (x : (let Fnn' := Fnn.F32; vrelop_.inst1 (Fnn') (M'))) => Lean.toExpr x
    | shape.«%X%» (lanetype.F64) (M') => fun (x : (let Fnn' := Fnn.F64; vrelop_.inst1 (Fnn') (M'))) => Lean.toExpr x
    | _ => fun _ => Lean.mkConst ``Unit.unit
  toTypeExpr := Lean.mkAppN (Lean.mkConst ``vrelop_) #[Lean.toExpr shape']

instance (ishape' : ishape) : Lean.ToExpr (vshiftop_ ishape') where
  toExpr := match ishape' with
    | ishape.«%» (shape.«%X%» (lanetype.I32) (M')) => fun (x : (let Jnn' := Jnn.I32; vshiftop_.inst0 (Jnn') (M'))) => Lean.toExpr x
    | ishape.«%» (shape.«%X%» (lanetype.I64) (M')) => fun (x : (let Jnn' := Jnn.I64; vshiftop_.inst0 (Jnn') (M'))) => Lean.toExpr x
    | ishape.«%» (shape.«%X%» (lanetype.I8) (M')) => fun (x : (let Jnn' := Jnn.I8; vshiftop_.inst0 (Jnn') (M'))) => Lean.toExpr x
    | ishape.«%» (shape.«%X%» (lanetype.I16) (M')) => fun (x : (let Jnn' := Jnn.I16; vshiftop_.inst0 (Jnn') (M'))) => Lean.toExpr x
    | _ => fun _ => Lean.mkConst ``Unit.unit
  toTypeExpr := Lean.mkAppN (Lean.mkConst ``vshiftop_) #[Lean.toExpr ishape']

instance (bshape' : bshape) : Lean.ToExpr (vswizzlop_ bshape') where
  toExpr := match bshape' with
    | bshape.«%» (shape.«%X%» (lanetype.I8) (M')) => fun (x : (vswizzlop_.inst0 (M'))) => Lean.toExpr x
    | _ => fun _ => Lean.mkConst ``Unit.unit
  toTypeExpr := Lean.mkAppN (Lean.mkConst ``vswizzlop_) #[Lean.toExpr bshape']

instance (ishape_1 : ishape) (ishape_2 : ishape) : Lean.ToExpr (vextunop__ ishape_1 ishape_2) where
  toExpr := match ishape_1, ishape_2 with
    | ishape.«%» (shape.«%X%» (lanetype.I32) (M_1)), ishape.«%» (shape.«%X%» (lanetype.I32) (M_2)) => fun (x : (let Jnn_1 := Jnn.I32; let Jnn_2 := Jnn.I32; vextunop__.inst0 (Jnn_1) (M_1) (Jnn_2) (M_2))) => Lean.toExpr x
    | ishape.«%» (shape.«%X%» (lanetype.I32) (M_1)), ishape.«%» (shape.«%X%» (lanetype.I64) (M_2)) => fun (x : (let Jnn_1 := Jnn.I32; let Jnn_2 := Jnn.I64; vextunop__.inst0 (Jnn_1) (M_1) (Jnn_2) (M_2))) => Lean.toExpr x
    | ishape.«%» (shape.«%X%» (lanetype.I32) (M_1)), ishape.«%» (shape.«%X%» (lanetype.I8) (M_2)) => fun (x : (let Jnn_1 := Jnn.I32; let Jnn_2 := Jnn.I8; vextunop__.inst0 (Jnn_1) (M_1) (Jnn_2) (M_2))) => Lean.toExpr x
    | ishape.«%» (shape.«%X%» (lanetype.I32) (M_1)), ishape.«%» (shape.«%X%» (lanetype.I16) (M_2)) => fun (x : (let Jnn_1 := Jnn.I32; let Jnn_2 := Jnn.I16; vextunop__.inst0 (Jnn_1) (M_1) (Jnn_2) (M_2))) => Lean.toExpr x
    | ishape.«%» (shape.«%X%» (lanetype.I64) (M_1)), ishape.«%» (shape.«%X%» (lanetype.I32) (M_2)) => fun (x : (let Jnn_1 := Jnn.I64; let Jnn_2 := Jnn.I32; vextunop__.inst0 (Jnn_1) (M_1) (Jnn_2) (M_2))) => Lean.toExpr x
    | ishape.«%» (shape.«%X%» (lanetype.I64) (M_1)), ishape.«%» (shape.«%X%» (lanetype.I64) (M_2)) => fun (x : (let Jnn_1 := Jnn.I64; let Jnn_2 := Jnn.I64; vextunop__.inst0 (Jnn_1) (M_1) (Jnn_2) (M_2))) => Lean.toExpr x
    | ishape.«%» (shape.«%X%» (lanetype.I64) (M_1)), ishape.«%» (shape.«%X%» (lanetype.I8) (M_2)) => fun (x : (let Jnn_1 := Jnn.I64; let Jnn_2 := Jnn.I8; vextunop__.inst0 (Jnn_1) (M_1) (Jnn_2) (M_2))) => Lean.toExpr x
    | ishape.«%» (shape.«%X%» (lanetype.I64) (M_1)), ishape.«%» (shape.«%X%» (lanetype.I16) (M_2)) => fun (x : (let Jnn_1 := Jnn.I64; let Jnn_2 := Jnn.I16; vextunop__.inst0 (Jnn_1) (M_1) (Jnn_2) (M_2))) => Lean.toExpr x
    | ishape.«%» (shape.«%X%» (lanetype.I8) (M_1)), ishape.«%» (shape.«%X%» (lanetype.I32) (M_2)) => fun (x : (let Jnn_1 := Jnn.I8; let Jnn_2 := Jnn.I32; vextunop__.inst0 (Jnn_1) (M_1) (Jnn_2) (M_2))) => Lean.toExpr x
    | ishape.«%» (shape.«%X%» (lanetype.I8) (M_1)), ishape.«%» (shape.«%X%» (lanetype.I64) (M_2)) => fun (x : (let Jnn_1 := Jnn.I8; let Jnn_2 := Jnn.I64; vextunop__.inst0 (Jnn_1) (M_1) (Jnn_2) (M_2))) => Lean.toExpr x
    | ishape.«%» (shape.«%X%» (lanetype.I8) (M_1)), ishape.«%» (shape.«%X%» (lanetype.I8) (M_2)) => fun (x : (let Jnn_1 := Jnn.I8; let Jnn_2 := Jnn.I8; vextunop__.inst0 (Jnn_1) (M_1) (Jnn_2) (M_2))) => Lean.toExpr x
    | ishape.«%» (shape.«%X%» (lanetype.I8) (M_1)), ishape.«%» (shape.«%X%» (lanetype.I16) (M_2)) => fun (x : (let Jnn_1 := Jnn.I8; let Jnn_2 := Jnn.I16; vextunop__.inst0 (Jnn_1) (M_1) (Jnn_2) (M_2))) => Lean.toExpr x
    | ishape.«%» (shape.«%X%» (lanetype.I16) (M_1)), ishape.«%» (shape.«%X%» (lanetype.I32) (M_2)) => fun (x : (let Jnn_1 := Jnn.I16; let Jnn_2 := Jnn.I32; vextunop__.inst0 (Jnn_1) (M_1) (Jnn_2) (M_2))) => Lean.toExpr x
    | ishape.«%» (shape.«%X%» (lanetype.I16) (M_1)), ishape.«%» (shape.«%X%» (lanetype.I64) (M_2)) => fun (x : (let Jnn_1 := Jnn.I16; let Jnn_2 := Jnn.I64; vextunop__.inst0 (Jnn_1) (M_1) (Jnn_2) (M_2))) => Lean.toExpr x
    | ishape.«%» (shape.«%X%» (lanetype.I16) (M_1)), ishape.«%» (shape.«%X%» (lanetype.I8) (M_2)) => fun (x : (let Jnn_1 := Jnn.I16; let Jnn_2 := Jnn.I8; vextunop__.inst0 (Jnn_1) (M_1) (Jnn_2) (M_2))) => Lean.toExpr x
    | ishape.«%» (shape.«%X%» (lanetype.I16) (M_1)), ishape.«%» (shape.«%X%» (lanetype.I16) (M_2)) => fun (x : (let Jnn_1 := Jnn.I16; let Jnn_2 := Jnn.I16; vextunop__.inst0 (Jnn_1) (M_1) (Jnn_2) (M_2))) => Lean.toExpr x
    | _, _ => fun _ => Lean.mkConst ``Unit.unit
  toTypeExpr := Lean.mkAppN (Lean.mkConst ``vextunop__) #[Lean.toExpr ishape_1, Lean.toExpr ishape_2]

instance (ishape_1 : ishape) (ishape_2 : ishape) : Lean.ToExpr (vextbinop__ ishape_1 ishape_2) where
  toExpr := match ishape_1, ishape_2 with
    | ishape.«%» (shape.«%X%» (lanetype.I32) (M_1)), ishape.«%» (shape.«%X%» (lanetype.I32) (M_2)) => fun (x : (let Jnn_1 := Jnn.I32; let Jnn_2 := Jnn.I32; vextbinop__.inst0 (Jnn_1) (M_1) (Jnn_2) (M_2))) => Lean.toExpr x
    | ishape.«%» (shape.«%X%» (lanetype.I32) (M_1)), ishape.«%» (shape.«%X%» (lanetype.I64) (M_2)) => fun (x : (let Jnn_1 := Jnn.I32; let Jnn_2 := Jnn.I64; vextbinop__.inst0 (Jnn_1) (M_1) (Jnn_2) (M_2))) => Lean.toExpr x
    | ishape.«%» (shape.«%X%» (lanetype.I32) (M_1)), ishape.«%» (shape.«%X%» (lanetype.I8) (M_2)) => fun (x : (let Jnn_1 := Jnn.I32; let Jnn_2 := Jnn.I8; vextbinop__.inst0 (Jnn_1) (M_1) (Jnn_2) (M_2))) => Lean.toExpr x
    | ishape.«%» (shape.«%X%» (lanetype.I32) (M_1)), ishape.«%» (shape.«%X%» (lanetype.I16) (M_2)) => fun (x : (let Jnn_1 := Jnn.I32; let Jnn_2 := Jnn.I16; vextbinop__.inst0 (Jnn_1) (M_1) (Jnn_2) (M_2))) => Lean.toExpr x
    | ishape.«%» (shape.«%X%» (lanetype.I64) (M_1)), ishape.«%» (shape.«%X%» (lanetype.I32) (M_2)) => fun (x : (let Jnn_1 := Jnn.I64; let Jnn_2 := Jnn.I32; vextbinop__.inst0 (Jnn_1) (M_1) (Jnn_2) (M_2))) => Lean.toExpr x
    | ishape.«%» (shape.«%X%» (lanetype.I64) (M_1)), ishape.«%» (shape.«%X%» (lanetype.I64) (M_2)) => fun (x : (let Jnn_1 := Jnn.I64; let Jnn_2 := Jnn.I64; vextbinop__.inst0 (Jnn_1) (M_1) (Jnn_2) (M_2))) => Lean.toExpr x
    | ishape.«%» (shape.«%X%» (lanetype.I64) (M_1)), ishape.«%» (shape.«%X%» (lanetype.I8) (M_2)) => fun (x : (let Jnn_1 := Jnn.I64; let Jnn_2 := Jnn.I8; vextbinop__.inst0 (Jnn_1) (M_1) (Jnn_2) (M_2))) => Lean.toExpr x
    | ishape.«%» (shape.«%X%» (lanetype.I64) (M_1)), ishape.«%» (shape.«%X%» (lanetype.I16) (M_2)) => fun (x : (let Jnn_1 := Jnn.I64; let Jnn_2 := Jnn.I16; vextbinop__.inst0 (Jnn_1) (M_1) (Jnn_2) (M_2))) => Lean.toExpr x
    | ishape.«%» (shape.«%X%» (lanetype.I8) (M_1)), ishape.«%» (shape.«%X%» (lanetype.I32) (M_2)) => fun (x : (let Jnn_1 := Jnn.I8; let Jnn_2 := Jnn.I32; vextbinop__.inst0 (Jnn_1) (M_1) (Jnn_2) (M_2))) => Lean.toExpr x
    | ishape.«%» (shape.«%X%» (lanetype.I8) (M_1)), ishape.«%» (shape.«%X%» (lanetype.I64) (M_2)) => fun (x : (let Jnn_1 := Jnn.I8; let Jnn_2 := Jnn.I64; vextbinop__.inst0 (Jnn_1) (M_1) (Jnn_2) (M_2))) => Lean.toExpr x
    | ishape.«%» (shape.«%X%» (lanetype.I8) (M_1)), ishape.«%» (shape.«%X%» (lanetype.I8) (M_2)) => fun (x : (let Jnn_1 := Jnn.I8; let Jnn_2 := Jnn.I8; vextbinop__.inst0 (Jnn_1) (M_1) (Jnn_2) (M_2))) => Lean.toExpr x
    | ishape.«%» (shape.«%X%» (lanetype.I8) (M_1)), ishape.«%» (shape.«%X%» (lanetype.I16) (M_2)) => fun (x : (let Jnn_1 := Jnn.I8; let Jnn_2 := Jnn.I16; vextbinop__.inst0 (Jnn_1) (M_1) (Jnn_2) (M_2))) => Lean.toExpr x
    | ishape.«%» (shape.«%X%» (lanetype.I16) (M_1)), ishape.«%» (shape.«%X%» (lanetype.I32) (M_2)) => fun (x : (let Jnn_1 := Jnn.I16; let Jnn_2 := Jnn.I32; vextbinop__.inst0 (Jnn_1) (M_1) (Jnn_2) (M_2))) => Lean.toExpr x
    | ishape.«%» (shape.«%X%» (lanetype.I16) (M_1)), ishape.«%» (shape.«%X%» (lanetype.I64) (M_2)) => fun (x : (let Jnn_1 := Jnn.I16; let Jnn_2 := Jnn.I64; vextbinop__.inst0 (Jnn_1) (M_1) (Jnn_2) (M_2))) => Lean.toExpr x
    | ishape.«%» (shape.«%X%» (lanetype.I16) (M_1)), ishape.«%» (shape.«%X%» (lanetype.I8) (M_2)) => fun (x : (let Jnn_1 := Jnn.I16; let Jnn_2 := Jnn.I8; vextbinop__.inst0 (Jnn_1) (M_1) (Jnn_2) (M_2))) => Lean.toExpr x
    | ishape.«%» (shape.«%X%» (lanetype.I16) (M_1)), ishape.«%» (shape.«%X%» (lanetype.I16) (M_2)) => fun (x : (let Jnn_1 := Jnn.I16; let Jnn_2 := Jnn.I16; vextbinop__.inst0 (Jnn_1) (M_1) (Jnn_2) (M_2))) => Lean.toExpr x
    | _, _ => fun _ => Lean.mkConst ``Unit.unit
  toTypeExpr := Lean.mkAppN (Lean.mkConst ``vextbinop__) #[Lean.toExpr ishape_1, Lean.toExpr ishape_2]

instance (ishape_1 : ishape) (ishape_2 : ishape) : Lean.ToExpr (vextternop__ ishape_1 ishape_2) where
  toExpr := match ishape_1, ishape_2 with
    | ishape.«%» (shape.«%X%» (lanetype.I32) (M_1)), ishape.«%» (shape.«%X%» (lanetype.I32) (M_2)) => fun (x : (let Jnn_1 := Jnn.I32; let Jnn_2 := Jnn.I32; vextternop__.inst0 (Jnn_1) (M_1) (Jnn_2) (M_2))) => Lean.toExpr x
    | ishape.«%» (shape.«%X%» (lanetype.I32) (M_1)), ishape.«%» (shape.«%X%» (lanetype.I64) (M_2)) => fun (x : (let Jnn_1 := Jnn.I32; let Jnn_2 := Jnn.I64; vextternop__.inst0 (Jnn_1) (M_1) (Jnn_2) (M_2))) => Lean.toExpr x
    | ishape.«%» (shape.«%X%» (lanetype.I32) (M_1)), ishape.«%» (shape.«%X%» (lanetype.I8) (M_2)) => fun (x : (let Jnn_1 := Jnn.I32; let Jnn_2 := Jnn.I8; vextternop__.inst0 (Jnn_1) (M_1) (Jnn_2) (M_2))) => Lean.toExpr x
    | ishape.«%» (shape.«%X%» (lanetype.I32) (M_1)), ishape.«%» (shape.«%X%» (lanetype.I16) (M_2)) => fun (x : (let Jnn_1 := Jnn.I32; let Jnn_2 := Jnn.I16; vextternop__.inst0 (Jnn_1) (M_1) (Jnn_2) (M_2))) => Lean.toExpr x
    | ishape.«%» (shape.«%X%» (lanetype.I64) (M_1)), ishape.«%» (shape.«%X%» (lanetype.I32) (M_2)) => fun (x : (let Jnn_1 := Jnn.I64; let Jnn_2 := Jnn.I32; vextternop__.inst0 (Jnn_1) (M_1) (Jnn_2) (M_2))) => Lean.toExpr x
    | ishape.«%» (shape.«%X%» (lanetype.I64) (M_1)), ishape.«%» (shape.«%X%» (lanetype.I64) (M_2)) => fun (x : (let Jnn_1 := Jnn.I64; let Jnn_2 := Jnn.I64; vextternop__.inst0 (Jnn_1) (M_1) (Jnn_2) (M_2))) => Lean.toExpr x
    | ishape.«%» (shape.«%X%» (lanetype.I64) (M_1)), ishape.«%» (shape.«%X%» (lanetype.I8) (M_2)) => fun (x : (let Jnn_1 := Jnn.I64; let Jnn_2 := Jnn.I8; vextternop__.inst0 (Jnn_1) (M_1) (Jnn_2) (M_2))) => Lean.toExpr x
    | ishape.«%» (shape.«%X%» (lanetype.I64) (M_1)), ishape.«%» (shape.«%X%» (lanetype.I16) (M_2)) => fun (x : (let Jnn_1 := Jnn.I64; let Jnn_2 := Jnn.I16; vextternop__.inst0 (Jnn_1) (M_1) (Jnn_2) (M_2))) => Lean.toExpr x
    | ishape.«%» (shape.«%X%» (lanetype.I8) (M_1)), ishape.«%» (shape.«%X%» (lanetype.I32) (M_2)) => fun (x : (let Jnn_1 := Jnn.I8; let Jnn_2 := Jnn.I32; vextternop__.inst0 (Jnn_1) (M_1) (Jnn_2) (M_2))) => Lean.toExpr x
    | ishape.«%» (shape.«%X%» (lanetype.I8) (M_1)), ishape.«%» (shape.«%X%» (lanetype.I64) (M_2)) => fun (x : (let Jnn_1 := Jnn.I8; let Jnn_2 := Jnn.I64; vextternop__.inst0 (Jnn_1) (M_1) (Jnn_2) (M_2))) => Lean.toExpr x
    | ishape.«%» (shape.«%X%» (lanetype.I8) (M_1)), ishape.«%» (shape.«%X%» (lanetype.I8) (M_2)) => fun (x : (let Jnn_1 := Jnn.I8; let Jnn_2 := Jnn.I8; vextternop__.inst0 (Jnn_1) (M_1) (Jnn_2) (M_2))) => Lean.toExpr x
    | ishape.«%» (shape.«%X%» (lanetype.I8) (M_1)), ishape.«%» (shape.«%X%» (lanetype.I16) (M_2)) => fun (x : (let Jnn_1 := Jnn.I8; let Jnn_2 := Jnn.I16; vextternop__.inst0 (Jnn_1) (M_1) (Jnn_2) (M_2))) => Lean.toExpr x
    | ishape.«%» (shape.«%X%» (lanetype.I16) (M_1)), ishape.«%» (shape.«%X%» (lanetype.I32) (M_2)) => fun (x : (let Jnn_1 := Jnn.I16; let Jnn_2 := Jnn.I32; vextternop__.inst0 (Jnn_1) (M_1) (Jnn_2) (M_2))) => Lean.toExpr x
    | ishape.«%» (shape.«%X%» (lanetype.I16) (M_1)), ishape.«%» (shape.«%X%» (lanetype.I64) (M_2)) => fun (x : (let Jnn_1 := Jnn.I16; let Jnn_2 := Jnn.I64; vextternop__.inst0 (Jnn_1) (M_1) (Jnn_2) (M_2))) => Lean.toExpr x
    | ishape.«%» (shape.«%X%» (lanetype.I16) (M_1)), ishape.«%» (shape.«%X%» (lanetype.I8) (M_2)) => fun (x : (let Jnn_1 := Jnn.I16; let Jnn_2 := Jnn.I8; vextternop__.inst0 (Jnn_1) (M_1) (Jnn_2) (M_2))) => Lean.toExpr x
    | ishape.«%» (shape.«%X%» (lanetype.I16) (M_1)), ishape.«%» (shape.«%X%» (lanetype.I16) (M_2)) => fun (x : (let Jnn_1 := Jnn.I16; let Jnn_2 := Jnn.I16; vextternop__.inst0 (Jnn_1) (M_1) (Jnn_2) (M_2))) => Lean.toExpr x
    | _, _ => fun _ => Lean.mkConst ``Unit.unit
  toTypeExpr := Lean.mkAppN (Lean.mkConst ``vextternop__) #[Lean.toExpr ishape_1, Lean.toExpr ishape_2]

instance (shape_1 : shape) (shape_2 : shape) : Lean.ToExpr (vcvtop__ shape_1 shape_2) where
  toExpr := match shape_1, shape_2 with
    | shape.«%X%» (lanetype.I32) (M_1), shape.«%X%» (lanetype.I32) (M_2) => fun (x : (let Jnn_1 := Jnn.I32; let Jnn_2 := Jnn.I32; vcvtop__.inst0 (Jnn_1) (M_1) (Jnn_2) (M_2))) => Lean.toExpr x
    | shape.«%X%» (lanetype.I32) (M_1), shape.«%X%» (lanetype.I64) (M_2) => fun (x : (let Jnn_1 := Jnn.I32; let Jnn_2 := Jnn.I64; vcvtop__.inst0 (Jnn_1) (M_1) (Jnn_2) (M_2))) => Lean.toExpr x
    | shape.«%X%» (lanetype.I32) (M_1), shape.«%X%» (lanetype.I8) (M_2) => fun (x : (let Jnn_1 := Jnn.I32; let Jnn_2 := Jnn.I8; vcvtop__.inst0 (Jnn_1) (M_1) (Jnn_2) (M_2))) => Lean.toExpr x
    | shape.«%X%» (lanetype.I32) (M_1), shape.«%X%» (lanetype.I16) (M_2) => fun (x : (let Jnn_1 := Jnn.I32; let Jnn_2 := Jnn.I16; vcvtop__.inst0 (Jnn_1) (M_1) (Jnn_2) (M_2))) => Lean.toExpr x
    | shape.«%X%» (lanetype.I64) (M_1), shape.«%X%» (lanetype.I32) (M_2) => fun (x : (let Jnn_1 := Jnn.I64; let Jnn_2 := Jnn.I32; vcvtop__.inst0 (Jnn_1) (M_1) (Jnn_2) (M_2))) => Lean.toExpr x
    | shape.«%X%» (lanetype.I64) (M_1), shape.«%X%» (lanetype.I64) (M_2) => fun (x : (let Jnn_1 := Jnn.I64; let Jnn_2 := Jnn.I64; vcvtop__.inst0 (Jnn_1) (M_1) (Jnn_2) (M_2))) => Lean.toExpr x
    | shape.«%X%» (lanetype.I64) (M_1), shape.«%X%» (lanetype.I8) (M_2) => fun (x : (let Jnn_1 := Jnn.I64; let Jnn_2 := Jnn.I8; vcvtop__.inst0 (Jnn_1) (M_1) (Jnn_2) (M_2))) => Lean.toExpr x
    | shape.«%X%» (lanetype.I64) (M_1), shape.«%X%» (lanetype.I16) (M_2) => fun (x : (let Jnn_1 := Jnn.I64; let Jnn_2 := Jnn.I16; vcvtop__.inst0 (Jnn_1) (M_1) (Jnn_2) (M_2))) => Lean.toExpr x
    | shape.«%X%» (lanetype.I8) (M_1), shape.«%X%» (lanetype.I32) (M_2) => fun (x : (let Jnn_1 := Jnn.I8; let Jnn_2 := Jnn.I32; vcvtop__.inst0 (Jnn_1) (M_1) (Jnn_2) (M_2))) => Lean.toExpr x
    | shape.«%X%» (lanetype.I8) (M_1), shape.«%X%» (lanetype.I64) (M_2) => fun (x : (let Jnn_1 := Jnn.I8; let Jnn_2 := Jnn.I64; vcvtop__.inst0 (Jnn_1) (M_1) (Jnn_2) (M_2))) => Lean.toExpr x
    | shape.«%X%» (lanetype.I8) (M_1), shape.«%X%» (lanetype.I8) (M_2) => fun (x : (let Jnn_1 := Jnn.I8; let Jnn_2 := Jnn.I8; vcvtop__.inst0 (Jnn_1) (M_1) (Jnn_2) (M_2))) => Lean.toExpr x
    | shape.«%X%» (lanetype.I8) (M_1), shape.«%X%» (lanetype.I16) (M_2) => fun (x : (let Jnn_1 := Jnn.I8; let Jnn_2 := Jnn.I16; vcvtop__.inst0 (Jnn_1) (M_1) (Jnn_2) (M_2))) => Lean.toExpr x
    | shape.«%X%» (lanetype.I16) (M_1), shape.«%X%» (lanetype.I32) (M_2) => fun (x : (let Jnn_1 := Jnn.I16; let Jnn_2 := Jnn.I32; vcvtop__.inst0 (Jnn_1) (M_1) (Jnn_2) (M_2))) => Lean.toExpr x
    | shape.«%X%» (lanetype.I16) (M_1), shape.«%X%» (lanetype.I64) (M_2) => fun (x : (let Jnn_1 := Jnn.I16; let Jnn_2 := Jnn.I64; vcvtop__.inst0 (Jnn_1) (M_1) (Jnn_2) (M_2))) => Lean.toExpr x
    | shape.«%X%» (lanetype.I16) (M_1), shape.«%X%» (lanetype.I8) (M_2) => fun (x : (let Jnn_1 := Jnn.I16; let Jnn_2 := Jnn.I8; vcvtop__.inst0 (Jnn_1) (M_1) (Jnn_2) (M_2))) => Lean.toExpr x
    | shape.«%X%» (lanetype.I16) (M_1), shape.«%X%» (lanetype.I16) (M_2) => fun (x : (let Jnn_1 := Jnn.I16; let Jnn_2 := Jnn.I16; vcvtop__.inst0 (Jnn_1) (M_1) (Jnn_2) (M_2))) => Lean.toExpr x
    | shape.«%X%» (lanetype.I32) (M_1), shape.«%X%» (lanetype.F32) (M_2) => fun (x : (let Jnn_1 := Jnn.I32; let Fnn_2 := Fnn.F32; vcvtop__.inst1 (Jnn_1) (M_1) (Fnn_2) (M_2))) => Lean.toExpr x
    | shape.«%X%» (lanetype.I32) (M_1), shape.«%X%» (lanetype.F64) (M_2) => fun (x : (let Jnn_1 := Jnn.I32; let Fnn_2 := Fnn.F64; vcvtop__.inst1 (Jnn_1) (M_1) (Fnn_2) (M_2))) => Lean.toExpr x
    | shape.«%X%» (lanetype.I64) (M_1), shape.«%X%» (lanetype.F32) (M_2) => fun (x : (let Jnn_1 := Jnn.I64; let Fnn_2 := Fnn.F32; vcvtop__.inst1 (Jnn_1) (M_1) (Fnn_2) (M_2))) => Lean.toExpr x
    | shape.«%X%» (lanetype.I64) (M_1), shape.«%X%» (lanetype.F64) (M_2) => fun (x : (let Jnn_1 := Jnn.I64; let Fnn_2 := Fnn.F64; vcvtop__.inst1 (Jnn_1) (M_1) (Fnn_2) (M_2))) => Lean.toExpr x
    | shape.«%X%» (lanetype.I8) (M_1), shape.«%X%» (lanetype.F32) (M_2) => fun (x : (let Jnn_1 := Jnn.I8; let Fnn_2 := Fnn.F32; vcvtop__.inst1 (Jnn_1) (M_1) (Fnn_2) (M_2))) => Lean.toExpr x
    | shape.«%X%» (lanetype.I8) (M_1), shape.«%X%» (lanetype.F64) (M_2) => fun (x : (let Jnn_1 := Jnn.I8; let Fnn_2 := Fnn.F64; vcvtop__.inst1 (Jnn_1) (M_1) (Fnn_2) (M_2))) => Lean.toExpr x
    | shape.«%X%» (lanetype.I16) (M_1), shape.«%X%» (lanetype.F32) (M_2) => fun (x : (let Jnn_1 := Jnn.I16; let Fnn_2 := Fnn.F32; vcvtop__.inst1 (Jnn_1) (M_1) (Fnn_2) (M_2))) => Lean.toExpr x
    | shape.«%X%» (lanetype.I16) (M_1), shape.«%X%» (lanetype.F64) (M_2) => fun (x : (let Jnn_1 := Jnn.I16; let Fnn_2 := Fnn.F64; vcvtop__.inst1 (Jnn_1) (M_1) (Fnn_2) (M_2))) => Lean.toExpr x
    | shape.«%X%» (lanetype.F32) (M_1), shape.«%X%» (lanetype.I32) (M_2) => fun (x : (let Fnn_1 := Fnn.F32; let Inn_2 := Inn.I32; vcvtop__.inst2 (Fnn_1) (M_1) (Inn_2) (M_2))) => Lean.toExpr x
    | shape.«%X%» (lanetype.F32) (M_1), shape.«%X%» (lanetype.I64) (M_2) => fun (x : (let Fnn_1 := Fnn.F32; let Inn_2 := Inn.I64; vcvtop__.inst2 (Fnn_1) (M_1) (Inn_2) (M_2))) => Lean.toExpr x
    | shape.«%X%» (lanetype.F64) (M_1), shape.«%X%» (lanetype.I32) (M_2) => fun (x : (let Fnn_1 := Fnn.F64; let Inn_2 := Inn.I32; vcvtop__.inst2 (Fnn_1) (M_1) (Inn_2) (M_2))) => Lean.toExpr x
    | shape.«%X%» (lanetype.F64) (M_1), shape.«%X%» (lanetype.I64) (M_2) => fun (x : (let Fnn_1 := Fnn.F64; let Inn_2 := Inn.I64; vcvtop__.inst2 (Fnn_1) (M_1) (Inn_2) (M_2))) => Lean.toExpr x
    | shape.«%X%» (lanetype.F32) (M_1), shape.«%X%» (lanetype.F32) (M_2) => fun (x : (let Fnn_1 := Fnn.F32; let Fnn_2 := Fnn.F32; vcvtop__.inst3 (Fnn_1) (M_1) (Fnn_2) (M_2))) => Lean.toExpr x
    | shape.«%X%» (lanetype.F32) (M_1), shape.«%X%» (lanetype.F64) (M_2) => fun (x : (let Fnn_1 := Fnn.F32; let Fnn_2 := Fnn.F64; vcvtop__.inst3 (Fnn_1) (M_1) (Fnn_2) (M_2))) => Lean.toExpr x
    | shape.«%X%» (lanetype.F64) (M_1), shape.«%X%» (lanetype.F32) (M_2) => fun (x : (let Fnn_1 := Fnn.F64; let Fnn_2 := Fnn.F32; vcvtop__.inst3 (Fnn_1) (M_1) (Fnn_2) (M_2))) => Lean.toExpr x
    | shape.«%X%» (lanetype.F64) (M_1), shape.«%X%» (lanetype.F64) (M_2) => fun (x : (let Fnn_1 := Fnn.F64; let Fnn_2 := Fnn.F64; vcvtop__.inst3 (Fnn_1) (M_1) (Fnn_2) (M_2))) => Lean.toExpr x
    | _, _ => fun _ => Lean.mkConst ``Unit.unit
  toTypeExpr := Lean.mkAppN (Lean.mkConst ``vcvtop__) #[Lean.toExpr shape_1, Lean.toExpr shape_2]

instance (numtype' : numtype) : Lean.ToExpr (loadop_ numtype') where
  toExpr := match numtype' with
    | numtype.I32 => fun (x : (let Inn' := Inn.I32; loadop_.inst0 (Inn'))) => Lean.toExpr x
    | numtype.I64 => fun (x : (let Inn' := Inn.I64; loadop_.inst0 (Inn'))) => Lean.toExpr x
    | _ => fun _ => Lean.mkConst ``Unit.unit
  toTypeExpr := Lean.mkAppN (Lean.mkConst ``loadop_) #[Lean.toExpr numtype']

instance (numtype' : numtype) : Lean.ToExpr (storeop_ numtype') where
  toExpr := match numtype' with
    | numtype.I32 => fun (x : (let Inn' := Inn.I32; storeop_.inst0 (Inn'))) => Lean.toExpr x
    | numtype.I64 => fun (x : (let Inn' := Inn.I64; storeop_.inst0 (Inn'))) => Lean.toExpr x
    | _ => fun _ => Lean.mkConst ``Unit.unit
  toTypeExpr := Lean.mkAppN (Lean.mkConst ``storeop_) #[Lean.toExpr numtype']

#derive_toexpr
