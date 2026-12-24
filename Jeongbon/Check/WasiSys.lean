import Jeongbon.Tool.Io

/-!
# WASI 표와 계약이 서로 맞는가

`Tool/Io.lean`의 `hostThms`에 있는 계약마다, 그 이름이 `sysTable`에 있고 인자 타입이 같고 계약이 그 함수에 그대로 들어맞는지 커널로 확인한다.
표의 함수 46개가 하나도 빠짐없이 `hostThms`에 있는지도 본다.
-/

namespace Jeongbon.Check.WasiSys
open Jeongbon.Wasm Jeongbon.Rules Jeongbon.Lib Jeongbon.Lib.Wasi Jeongbon.Tool Jeongbon.Logic Jeongbon.Assemble Lean Elab Command Term

def prog : ImpSpec where
  W := Wasi.World
  init := {}
  imports := Wasi.sysTable (fun _ _ => True) fun _ _ => True
  names := []
  req _ _ _ := True
  ok _ _ _ _ _ := True

run_cmd liftTermElabM do
  let have_ := hostThms.map (·.full)
  let names ← unsafe Meta.evalExpr (List String) (toTypeExpr (List String)) (← elabTermEnsuringType (← `((Wasi.sysTable (fun _ _ => True) fun _ _ => True).map (·.1))) (toTypeExpr (List String)) |> (do let e ← ·; synthesizeSyntheticMVarsNoPostponing; instantiateMVars e))
  unless names.length == 46 && names.eraseDups.length == 46 do throwError "표의 함수가 {names.length}개다"
  for n in names do unless have_.contains n do throwError "계약이 없다: {n}"

run_cmd
  for h in hostThms do
    let tys ← h.params.toList.toArray.mapM fun c => if c == 'l' then `(valtype.I64) else `(valtype.I32)
    let res ← if h.res then `([valtype.I32]) else `([])
    -- 표마다 계약이 둘이면 `sysTable`의 것은 마지막이다
    for t in h.thms.getLast?.toList ++ h.multi do
      let t := mkIdent t; let nm := quote h.full
      let mk := fun (withMem : Bool) => do
        let tail ← if withMem then `(fun (hnm : names a = some $nm) (hF : HostFacts fi a [$tys,*] $res) (hm : m.MEMS[0]? = some 0) => $t (S := prog) (I := I) (T := T) (hW := rfl) (hnm := hnm) (hf := rfl) (hF := hF) (hm := hm))
          else `(fun (hnm : names a = some $nm) (hF : HostFacts fi a [$tys,*] $res) (_ : m.MEMS[0]? = some 0) => $t (S := prog) (I := I) (T := T) (hW := rfl) (hnm := hnm) (hf := rfl) (hF := hF))
        `(command| set_option linter.unusedVariables false in
          noncomputable example {I : Impl} {names : Nat → Option String} {T : Prop} {a : addr} {fi : funcinst} {m : moduleinst} := $tail)
      let ok ← fun c s => do
        let msgs := (← s.get).messages
        s.modify fun x => { x with messages := {} }
        elabCommand (← (mk true) c s) c s
        let bad := (← s.get).messages.hasErrors
        s.modify fun x => { x with messages := msgs }
        pure !bad
      unless ok do elabCommand (← mk false)

end Jeongbon.Check.WasiSys
