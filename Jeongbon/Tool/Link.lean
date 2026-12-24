import Jeongbon.Tool.Fn
import Jeongbon.Assemble.Verify

/-!
# 계약을 실제 번호로 잇기 (무신뢰)

`#jb_link <Ns>`: 등록된 함수 계약마다 `<Ns>.c_<이름> : store의 함수 표가 이 모듈의 것이면 Con F m T d <주소>`를 만든다.
부르는 함수의 계약은 서로 이어져 있으므로 사람이 할 일이 없다.
-/

namespace Jeongbon.Tool
open Lean Elab Command Jeongbon.Wasm Jeongbon.Assemble

unsafe def evalNamesImp (n : Name) : CommandElabM (List (String × Nat)) := do
  ofExcept <| (← getEnv).evalConst (List (String × Nat)) (← getOptions) n
@[implemented_by evalNamesImp] opaque evalNames (n : Name) : CommandElabM (List (String × Nat))

elab "#jb_link " ns:ident : command => do
  let nsN := ns.getId
  let fnames ← evalNames (nsN ++ `Asm ++ `fnames)
  let F := mkIdent (`_root_ ++ nsN ++ `F); let m := mkIdent (`_root_ ++ nsN ++ `m)
  let M := mkIdent (nsN ++ `Asm ++ `M)
  elabCommand (← `(command| /-- 모듈의 함수 표 -/ noncomputable abbrev $F : List funcinst := (cS $M).FUNCS))
  elabCommand (← `(command| /-- 모듈 인스턴스 -/ noncomputable abbrev $m : moduleinst := cM $M))
  let F := mkIdent (nsN ++ `F); let m := mkIdent (nsN ++ `m)
  let cs := (conExt.getState (← getEnv)).filter fun c => c.name.getPrefix == nsN ++ `Fn
  let addr := fun (x : Name) => (fnames.find? (fun p => Name.mkSimple p.1 == x.componentsRev.head!)).map (·.2)
  let last := fun (x : Name) => match x with | .str _ s => s | _ => ""
  elabCommand (← `(command| section))
  elabCommand (← implVars)
  -- 등록 순서가 이미 호출 순서다 (부르는 쪽이 부름받는 쪽을 import한다)
  let mut todo := cs.toList
  let mut done : List Name := []
  let mut fuel := cs.size + 1
  while !todo.isEmpty && fuel > 0 do
    fuel := fuel - 1
    for c in todo do
      unless c.callees.all (fun (y, u) => !u || done.contains y) && c.links.all done.contains do continue
      let some k := addr c.name | throwError "{c.name}이 모듈에 없다"
      let nm := mkIdent (`_root_ ++ nsN ++ .mkSimple s!"c_{last c.name}")
      let hS := mkIdent `hS; let hw := mkIdent `hw; let hd := mkIdent `hd
      let mut args : Array (TSyntax `term) := #[]
      for _ in [0:c.nums] do args := args.push (← `(rfl))
      args := args.push hd
      let fn := fun (y : Name) => mkIdent (nsN ++ `Asm ++ .mkSimple s!"fn_{last y}")
      args := args.push (← `(IsFn.of $hS ($(fn c.name) $hS $hw)))
      let conTerm := fun (c : ConInfo) (y : Name) => do
        let some cy := cs.find? (·.name == y) | throwError "{y}의 계약이 없다"
        let h ← if cy.trap then pure hd.raw else if c.trap then pure (← `(Or.inr $hd)).raw
          else pure (← `(Or.imp_left (fun h => by omega) $hd)).raw
        `($(mkIdent (nsN ++ .mkSimple s!"c_{last y}")) $hS $hw $(⟨h⟩))
      for (y, use) in c.callees do
        let some ky := addr y | throwError "{y}가 모듈에 없다"
        args := args.push (← `(IsCallee.of (k := $(quote ky)) $hS ($(fn y) $hS $hw) rfl (by decide) (by kernel_rfl)))
        if c.tail then args := args.push (← `(Arity.of $hS ($(fn y) $hS $hw) rfl))
        if use then args := args.push (← conTerm c y)
      for y in c.links do
        args := args.push (← `(IsNo.of $hS ($(fn y) $hS $hw) (by decide) (by kernel_rfl)))
        if c.tail then args := args.push (← `(Arity.of $hS ($(fn y) $hS $hw) rfl))
        args := args.push (← conTerm c y)
      let hdT ← if c.trap then `(T) else `($(quote c.height) ≤ d ∨ T)
      let ok := mkIdent (c.name ++ `ok); let con := mkIdent (c.name ++ `Con)
      let ix := mkIdent (nsN ++ `Fn ++ `Index ++ .mkSimple (last c.name))
      elabCommand (← `(command|
        theorem $nm {s : store} ($hS : s.FUNCS = $F) ($hw : store.wf s) {T : Prop} {d : Nat} ($hd : $hdT) :
            $con $F $m T d $(quote k) := $ok $ix $args*))
      done := c.name :: done
    todo := todo.filter fun c => !done.contains c.name
  elabCommand (← `(command| end))

end Jeongbon.Tool
