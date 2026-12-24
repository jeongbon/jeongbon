import Jeongbon.Tool.SplitFn
import Jeongbon.Tool.ToExpr

/-! # 함수 단위 분할 명령 (무신뢰)

`#jb_split b`는 바이트 상수 `b`의 모듈을 컴파일된 디코더·검사기로 계산하고, 그 값들을 상수로, 확인을 함수마다 따로인
정리로 커널에 보인다. 마지막에 `b.valid : decodeModule b = some M ∧ Module_ok M MT`를 `split_ok`로 조립한다.
값이 틀리면 커널 검사가 실패할 뿐이다. 커널이 한 선언에서 하는 일은 머리 부분 또는 함수 하나로 나뉜다.
-/

namespace Jeongbon.Tool
open Lean Elab Command Meta Jeongbon.Wasm Jeongbon.Decode Jeongbon.Valid

unsafe def evalBytesImpl (n : Name) : CommandElabM (List Nat) := do
  match (← getEnv).evalConst (List Nat) (← getOptions) n with
  | .ok v => pure v
  | .error e => throwError e

@[implemented_by evalBytesImpl] opaque evalBytes (n : Name) : CommandElabM (List Nat)

/-- 코드 섹션의 내용(없으면 빈 벡터 `[0]`) -/
def secOf (F : Nat) (b : List Nat) : Option (List Nat) := do
  let (_, s) ← pmoduleA F b
  match skipc s with
  | 10 :: t =>
    let (.«%» len, t') ← pu32 F t
    pure (t'.take len)
  | _ => pure [0]

/-- 코드 섹션 내용을 머리(개수)와 항목 바이트들로 자른다 -/
def chunksOf (F : Nat) (sec : List Nat) : Option (List Nat × List (List Nat)) := do
  let (.«%» n, rest) ← pu32 F sec
  let hdr := sec.take (sec.length - rest.length)
  let rec go : Nat → List Nat → Option (List (List Nat))
    | 0, [] => some []
    | 0, _ => none
    | k + 1, r => do
      let (.«%» l, t) ← pu32 F r
      let h := r.length - t.length + l
      let ks ← go k (r.drop h)
      pure (r.take h :: ks)
  pure (hdr, ← go n rest)

/-- 진단용(JB_DEBUG=1): 단계마다 시간과 상주 메모리 -/
def dbg (what : String) : CoreM Unit := do
  if (← IO.getEnv "JB_DEBUG").isNone then return
  let pid ← IO.Process.getPID
  let o ← IO.Process.output { cmd := "ps", args := #["-o", "rss=", "-p", toString pid] }
  IO.eprintln s!"[jb] {what} t={(← IO.monoMsNow)} rss={o.stdout.trimAscii}KB"

-- 커널 검사를 선언마다 차례로 끝낸다(비동기면 여러 선언의 캐시가 동시에 살아 메모리가 더해진다).
def addD (n : Name) (ty val : Expr) : CoreM Unit := do
  withOptions (Elab.async.set · false) <| addDecl (.defnDecl { name := n, levelParams := [], type := ty, value := val, hints := .regular 0, safety := .safe })
  dbg n.toString

def addT (n : Name) (ty val : Expr) : CoreM Unit := do
  withOptions (Elab.async.set · false) <| addDecl (.thmDecl { name := n, levelParams := [], type := ty, value := val })
  dbg n.toString

/-- 같은 항 목록의 꼬리들(뒤에서부터 쌓은 `List.cons`)을 함께 만든다: 커널이 같은 포인터를 비교하게 -/
def listTails (ty : Expr) (xs : Array Expr) : Array Expr := Id.run do
  let mut acc := mkApp (mkConst ``List.nil [0]) ty
  let mut out : Array Expr := #[acc]
  for x in xs.reverse do
    acc := mkApp3 (mkConst ``List.cons [0]) ty x acc
    out := out.push acc
  return out.reverse  -- out[i] = xs[i:] 목록


/-! ## 함수 안 분할 -/

instance : Inhabited instr := ⟨.NOP⟩
instance : Inhabited blocktype := ⟨._RESULT none⟩
instance : Inhabited context := ⟨lblC0 []⟩
instance : Inhabited func := ⟨.FUNC (.«%» 0) [] []⟩

/-- 명령 수(안쪽 몸통 포함) -/
partial def isz : instr → Nat
  | .BLOCK _ is | .LOOP _ is => 1 + is.foldl (· + isz ·) 0
  | .«IF%%ELSE%» _ a b => 1 + a.foldl (· + isz ·) 0 + b.foldl (· + isz ·) 0
  | .TRY_TABLE _ _ is => 1 + is.foldl (· + isz ·) 0
  | _ => 1

def lsz (is : List instr) : Nat := is.foldl (· + isz ·) 0

structure SB where
  pre : Name
  cnt : IO.Ref Nat
  /-- 조각 하나의 명령 수 상한 -/
  S : Nat

def SB.fresh (sb : SB) (s : String) : IO Name := do
  let k ← sb.cnt.modifyGet fun k => (k, k + 1)
  return sb.pre ++ Name.mkSimple s!"{s}{k}"

def instrT : Expr := mkConst ``instr
def listInstrT : Expr := mkApp (mkConst ``List [0]) instrT
def reflTrue : Expr := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
def eqT (ty a b : Expr) : Expr := mkApp3 (mkConst ``Eq [1]) ty a b

/-- 새 문맥 상수 -/
def ctxConst (sb : SB) (C : context) : TermElabM Expr := do
  let n ← sb.fresh "C"
  addD n (mkConst ``context) (toExpr C)
  return mkConst n

/-- 증명 항의 타입으로 정리를 넣는다 -/
def addPf (sb : SB) (s : String) (pf : Expr) : TermElabM Expr := do
  let n ← sb.fresh s
  addT n (← inferType pf) pf
  return mkConst n

/-- 명령 열 `is`(문맥 `C`, 입력 스택 `a`, 도달 불가 뒤의 목표 `g`)의 조각 나무.
결과: (목록 항, `IOK' C 항 (IT a x b)` 정리, `x`, `b`) -/
partial def buildSeq (sb : SB) (C : context) (CE : Expr) (is : List instr) (a g : List valtype) :
    TermElabM (Expr × Expr × List idx × List valtype) := do
  let leaf (C : context) (CE : Expr) (P : List instr) (a g : List valtype) :
      TermElabM (Expr × Expr × List idx × List valtype) := do
    match run fuelR C P a.reverse a.length g with
    | some ⟨(k, xs, out), _⟩ =>
      unless k == 0 do throwError "조각의 스택이 모자람"
      let Ln ← sb.fresh "L"
      addD Ln listInstrT (toExpr P)
      let LE := mkConst Ln
      let pf := mkAppN (mkConst ``leafChk_sound) #[CE, LE, toExpr a, toExpr xs, toExpr out, toExpr g, reflTrue]
      return (LE, ← addPf sb "T" pf, xs, out)
    | none => throwError "조각 검사 실패"
  if lsz is ≤ sb.S then return ← leaf C CE is a g
  -- 조각: (목록 항, 정리, 문맥, 문맥 항, 입력, x, 출력)
  let mut pieces : Array (Expr × Expr × context × Expr × List valtype × List idx × List valtype) := #[]
  let mut cur := a
  let mut Cc := C
  let mut CcE := CE
  let mut pend : Array instr := #[]
  let mut psz := 0
  let arr := is.toArray
  let mut j := 0
  let mut stop := false
  while j < arr.size do
    let i := arr[j]!
    let big := isz i > sb.S && (match i with | .BLOCK .. | .LOOP .. | .«IF%%ELSE%» .. => true | _ => false)
    if ipoly i then
      -- 도달 불가 뒤는 나누지 않는다: 나머지 전부를 한 잎으로
      pend := pend ++ arr.extract j arr.size
      stop := true
      break
    if big || psz + isz i > sb.S then
      if pend.size > 0 then
        let (LE, T, xs, out) ← leaf Cc CcE pend.toList cur []
        pieces := pieces.push (LE, T, Cc, CcE, cur, xs, out)
        match lk Cc xs with
        | some ps =>
          match withL Cc xs ((ps.map Prod.snd).map (fun t => .«%%» .SET t)) with
          | some C' =>
            if decide (C' = Cc) then pure () else
              Cc := C'
              CcE ← ctxConst sb C'
          | none => throwError "지역 변수 갱신 실패"
        | none => throwError "지역 변수 찾기 실패"
        cur := out
        pend := #[]
        psz := 0
    if big then
      let (bt, I, lblT, bodies) : blocktype × (List valtype → List valtype) × Bool × List (List instr) := match i with
        | .BLOCK bt b => (bt, id, false, [b])
        | .LOOP bt b => (bt, id, true, [b])
        | .«IF%%ELSE%» bt b1 b2 => (bt, (· ++ [.I32]), false, [b1, b2])
        | _ => (default, id, false, [])
      let some ⟨.«%->_%%» (.«%» t1) [] (.«%» t2), _⟩ := sol_Blocktype_ok Cc bt | throwError "블록 타입"
      let some Cb := lblE Cc (if lblT then t1 else t2) | throwError "레이블 문맥"
      let CbE ← ctxConst sb Cb
      let mut bodyE : Array Expr := #[]
      let mut bodyT : Array Expr := #[]
      for body in bodies do
        let (Lb, Tb, xsb, outb) ← buildSeq sb Cb CbE body t1 t2
        let pf := mkAppN (mkConst ``body_ok) #[CbE, Lb, toExpr t1, toExpr outb, toExpr t2, toExpr xsb, Tb, reflTrue]
        bodyE := bodyE.push Lb
        bodyT := bodyT.push (← addPf sb "B" pf)
      let btE := toExpr bt
      let hl := mkApp2 (mkConst ``Eq.refl [1]) (mkApp (mkConst ``Option [0]) (mkConst ``context))
        (mkApp2 (mkConst ``Option.some [0]) (mkConst ``context) CbE)
      let (iE, hi) := match i with
        | .BLOCK .. => (mkApp2 (mkConst ``instr.BLOCK) btE bodyE[0]!,
            mkAppN (mkConst ``blockI) #[CcE, CbE, btE, bodyE[0]!, toExpr t1, toExpr t2, reflTrue, reflTrue, hl, bodyT[0]!])
        | .LOOP .. => (mkApp2 (mkConst ``instr.LOOP) btE bodyE[0]!,
            mkAppN (mkConst ``loopI) #[CcE, CbE, btE, bodyE[0]!, toExpr t1, toExpr t2, reflTrue, reflTrue, hl, bodyT[0]!])
        | _ => (mkApp3 (mkConst ``instr.«IF%%ELSE%») btE bodyE[0]! bodyE[1]!,
            mkAppN (mkConst ``ifI) #[CcE, CbE, btE, bodyE[0]!, bodyE[1]!, toExpr t1, toExpr t2, reflTrue, reflTrue, hl,
              bodyT[0]!, bodyT[1]!])
      let Iv := I t1
      unless Iv.length ≤ cur.length do throwError "블록 앞 스택이 모자람"
      let t := cur.take (cur.length - Iv.length)
      let sv := cur.drop (cur.length - Iv.length)
      let LE := mkApp3 (mkConst ``List.cons [0]) instrT iE (mkApp (mkConst ``List.nil [0]) instrT)
      let pf := mkAppN (mkConst ``bigI) #[CcE, iE, toExpr t, toExpr sv, toExpr Iv, toExpr t2,
        toExpr ([] : List idx), hi, reflTrue]
      let T ← addPf sb "P" pf
      pieces := pieces.push (LE, T, Cc, CcE, cur, [], t ++ t2)
      cur := t ++ t2
    else
      pend := pend.push i
      psz := psz + isz i
    j := j + 1
  if pend.size > 0 then
    let (LE, T, xs, out) ← leaf Cc CcE pend.toList cur g
    pieces := pieces.push (LE, T, Cc, CcE, cur, xs, out)
  let _ := stop
  -- 오른쪽부터 이어 붙인다
  let some last := pieces.back? | throwError "빈 조각"
  let (LE0, T0, _, _, _, x0, b0) := last
  let mut accL := LE0
  let mut accT := T0
  let mut accX := x0
  let accB := b0
  let mut nextCE := last.2.2.2.1
  let mut k := pieces.size - 1
  while k > 0 do
    k := k - 1
    let (Pk, Tk, Ck, CkE, ak, xk, bk) := pieces[k]!
    let pf := mkAppN (mkConst ``seq_ok) #[CkE, nextCE, Pk, accL, toExpr ak, toExpr bk, toExpr accB, toExpr xk,
      toExpr accX, Tk, accT, reflTrue]
    let _ := Ck
    accT ← addPf sb "S" pf
    accL := mkApp6 (mkConst ``HAppend.hAppend [0, 0, 0]) listInstrT listInstrT listInstrT
      (mkApp2 (mkConst ``instHAppendOfAppend [0]) listInstrT (mkApp (mkConst ``List.instAppend [0]) instrT)) Pk accL
    accX := xk ++ accX
    nextCE := CkE
  return (accL, accT, accX, accB)

elab "#jb_split " id:ident : command => do
  let bn ← liftCoreM <| realizeGlobalConstNoOverload id
  let b ← evalBytes bn
  let F := b.length + 1
  let some sec := secOf F b | throwError "모듈 머리를 못 읽음"
  let some (hdr, ks) := chunksOf F sec | throwError "코드 섹션을 못 자름"
  let some M := decodeModule b | throwError "디코드 실패"
  let some (FC, DT) := sol_Module_ctx M | throwError "문맥 계산 실패"
  let some MT := check M | throwError "검증 실패"
  let xs : Array Expr := match M with
    | .MODULE _ _ _ _ _ _ (.«%» fs) _ _ _ _ => (fs.map fun f => match f with | .FUNC x _ _ => toExpr x).toArray
  let mut cs : Array code := #[]
  for k in ks do
    match pcodeS F k with
    | some (c, []) => cs := cs.push c
    | _ => throwError "코드 항목 디코드 실패"
  let .MODULE tys ims tags globs mems tabs _ datas elems st exs := M
  unless xs.size == cs.size && DT.length == cs.size do throwError "함수 개수 불일치"
  let nm (s : String) : Name := bn ++ Name.mkSimple s
  let natT := mkConst ``Nat
  let lnT := mkApp (mkConst ``List [0]) natT
  let codeT := mkConst ``code
  let Fe := mkNatLit F
  let bC := mkConst bn
  let n := ks.length
  let segS := ((← IO.getEnv "JB_SEG").bind String.toNat?).getD 100
  let sb : SB := { pre := bn, cnt := ← IO.mkRef 0, S := segS }
  let fsV : Array func := match M with
    | .MODULE _ _ _ _ _ _ (.«%» fs) _ _ _ _ => fs.toArray
  -- 컴파일된 계산의 할당도 박동(heartbeat)으로 세므로 이 명령에서는 상한을 끈다
  liftTermElabM <| withTheReader Core.Context (fun ctx => { ctx with maxHeartbeats := 0 }) do
    addD (nm "FC") (mkConst ``context) (toExpr FC)
    let FCC := mkConst (nm "FC")
    let locT := mkApp (mkConst ``List [0]) (mkConst ``Jeongbon.Wasm.«local»)
    let exprT := mkConst ``Jeongbon.Wasm.expr
    -- 큰 함수: 몸통을 조각 나무로(함수 안 분할)
    let mut bigs : Array (Option (Expr × Expr × Expr)) := #[]  -- (몸통 문맥, 결과 타입, hE 증명)
    let mut cVal : Array Expr := #[]
    for i in [0:n] do
      let (ls, e) := cs[i]!
      if lsz e > segS then
        let some (EC, ERT) := sol_Func_ectx FC fsV[i]! | throwError "함수 문맥 계산 실패"
        let .«%» t2 := ERT
        let ECE ← ctxConst sb EC
        let (LE, T, xsE, outE) ← buildSeq sb EC ECE e [] t2
        let pf := mkAppN (mkConst ``expr_of) #[ECE, LE, toExpr xsE, toExpr outE, toExpr t2, T, reflTrue]
        bigs := bigs.push (some (ECE, toExpr ERT, ← addPf sb "E" pf))
        cVal := cVal.push (mkApp4 (mkConst ``Prod.mk [0, 0]) locT exprT (toExpr ls) LE)
      else
        bigs := bigs.push none
        cVal := cVal.push (toExpr cs[i]!)
    -- 코드 항목: 바이트, 값, 디코드 정리
    let mut kC : Array Expr := #[]
    let mut cC : Array Expr := #[]
    for i in [0:n] do
      addD (nm s!"k{i}") lnT (toExpr ks[i]!)
      addD (nm s!"c{i}") codeT cVal[i]!
      kC := kC.push (mkConst (nm s!"k{i}"))
      cC := cC.push (mkConst (nm s!"c{i}"))
    let nilN := mkApp (mkConst ``List.nil [0]) natT
    let mut dC : Array Expr := #[]
    for i in [0:n] do
      let rhs ← mkAppM ``Option.some #[← mkAppM ``Prod.mk #[cC[i]!, nilN]]
      let ty ← mkEq (mkApp2 (mkConst ``pcodeS) Fe kC[i]!) rhs
      addT (nm s!"d{i}") ty (← mkEqRefl rhs)
      dC := dC.push (mkConst (nm s!"d{i}"))
    let kT := listTails lnT kC
    let cT := listTails codeT cC
    addD (nm "hdr") lnT (toExpr hdr)
    addD (nm "ks") (mkApp (mkConst ``List [0]) lnT) kT[0]!
    addD (nm "cs") (mkApp (mkConst ``List [0]) codeT) cT[0]!
    let hdrC := mkConst (nm "hdr")
    addD (nm "sec") lnT (← mkAppM ``HAppend.hAppend #[hdrC, ← mkAppM ``List.flatten #[mkConst (nm "ks")]])
    -- 머리의 개수
    let hhR := toExpr (pu32 F hdr)
    addT (nm "hh") (← mkEq (mkApp2 (mkConst ``pu32) Fe hdrC) hhR) (← mkEqRefl hhR)
    let nE := mkNatLit n
    addT (nm "hn") (← mkEq (← mkAppM ``List.length #[mkConst (nm "ks")]) nE) (← mkEqRefl nE)
    let mut hk := mkApp (mkConst ``ChunksOk.nil) Fe
    for j in [0:n] do
      let i := n - 1 - j
      hk := mkAppN (mkConst ``ChunksOk.cons) #[Fe, kC[i]!, cC[i]!, kT[i+1]!, cT[i+1]!, dC[i]!, hk]
    let hsecV := mkAppN (mkConst ``plist_chunks) #[Fe, nE, hdrC, mkConst (nm "ks"), mkConst (nm "cs"), mkConst (nm "hh"), mkConst (nm "hn"), hk]
    let hsecT ← inferType hsecV
    addT (nm "hsec") hsecT hsecV
    -- 모듈 값: 함수 몸통은 항목 상수를 가리킨다
    let mut fE : Array Expr := #[]
    for i in [0:n] do
      fE := fE.push (mkApp3 (mkConst ``func.FUNC) xs[i]!
        (mkApp3 (mkConst ``Prod.fst [0, 0]) locT exprT cC[i]!) (mkApp3 (mkConst ``Prod.snd [0, 0]) locT exprT cC[i]!))
    let funcT := mkConst ``func
    let fT := listTails funcT fE
    let lst (t : Expr) (v : Expr) := mkApp2 (mkConst ``list.«%») t v
    let Me := mkAppN (mkConst ``module.MODULE) #[toExpr tys, toExpr ims, toExpr tags, toExpr globs, toExpr mems,
      toExpr tabs, lst funcT fT[0]!, toExpr datas, toExpr elems, toExpr st, toExpr exs]
    addD (nm "M") (mkConst ``module) Me
    let MC := mkConst (nm "M")
    -- 함수마다의 판정
    let dtT := mkConst ``deftype
    let dtE : Array Expr := (DT.map toExpr).toArray
    let dT := listTails dtT dtE
    addD (nm "DT") (mkApp (mkConst ``List [0]) dtT) dT[0]!
    let DTC := mkConst (nm "DT")
    let mut vC : Array Expr := #[]
    for i in [0:n] do
      match bigs[i]! with
      | none =>
        let ty := eqT (mkConst ``Bool) (mkApp3 (mkConst ``fchk) FCC dtE[i]! fE[i]!) (mkConst ``Bool.true)
        addT (nm s!"v{i}") ty reflTrue
        vC := vC.push (mkAppN (mkConst ``fchk_sound') #[FCC, dtE[i]!, fE[i]!, mkConst (nm s!"v{i}")])
      | some (ECE, ERTE, hE) =>
        let ty := eqT (mkConst ``Bool) (mkAppN (mkConst ``fchkE) #[ECE, ERTE, FCC, dtE[i]!, fE[i]!, hE]) (mkConst ``Bool.true)
        addT (nm s!"v{i}") ty reflTrue
        vC := vC.push (mkAppN (mkConst ``fchkE_sound) #[ECE, ERTE, FCC, dtE[i]!, fE[i]!, hE, mkConst (nm s!"v{i}")])
    let mut hF := mkApp (mkConst ``FuncsOk.nil) FCC
    for j in [0:n] do
      let i := n - 1 - j
      hF := mkAppN (mkConst ``FuncsOk.consP) #[FCC, dtE[i]!, fE[i]!, dT[i+1]!, fT[i+1]!, vC[i]!, hF]
    addT (nm "hF") (mkApp3 (mkConst ``FuncsOk) FCC DTC (mkApp (mkConst ``modFuncs) MC)) hF
    -- 모듈 판정
    let solE := mkAppN (mkConst ``sol_Module_okF) #[FCC, DTC, MC, mkConst (nm "hF")]
    let mtR := toExpr (some MT)
    addD (nm "MT") (mkConst ``moduletype) (toExpr MT)
    let mtT := mkConst ``moduletype
    let Pm := mkLambda `o .default mtT (mkApp2 (mkConst ``Module_ok) MC (mkBVar 0))
    let hvL := mkApp3 (mkConst ``solV) mtT Pm solE
    let optMT := mkApp (mkConst ``Option [0]) mtT
    addT (nm "hv") (eqT optMT hvL mtR) (mkApp2 (mkConst ``Eq.refl [1]) optMT mtR)
    -- 모듈 디코드: 코드 섹션은 바이트 비교만
    let pcStx ← `(fun (_ : Nat) (s : List Nat) => if s = $(mkIdent (nm "sec")) then some ($(mkIdent (nm "cs")), ([] : List Nat)) else none)
    let pc ← instantiateMVars (← Term.elabTerm pcStx (some (← mkArrow natT (mkApp (mkConst ``P) (mkApp (mkConst ``List [0]) codeT)))))
    let decR ← mkAppM ``Option.some #[← mkAppM ``Prod.mk #[MC, nilN]]
    addT (nm "hdec") (← mkEq (mkApp4 (mkConst ``pmoduleQ) (mkConst ``chkData) pc Fe bC) decR) (← mkEqRefl decR)
    -- 조립
    let v := mkAppN (mkConst ``split_ok) #[bC, mkConst (nm "sec"), mkConst (nm "cs"), MC, FCC, DTC, mkConst (nm "MT"),
      mkConst (nm "hdec"), mkConst (nm "hsec"), mkConst (nm "hF"), mkConst (nm "hv")]
    let ty ← mkAppM ``And #[← mkEq (mkApp (mkConst ``decodeModule) bC) (← mkAppM ``Option.some #[MC]),
      mkApp2 (mkConst ``Module_ok) MC (mkConst (nm "MT"))]
    addT (nm "valid") ty v

end Jeongbon.Tool
