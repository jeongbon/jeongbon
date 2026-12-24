# 명세 타입의 ToExpr 인스턴스 생성(무신뢰). 귀납 타입은 자동 유도, 타입 족(abbrev … := match)은 같은 match를 따라 낸다.
import re
src = open('Jeongbon/Trusted/Wasm/Spec.lean').read().split('\n')
fam = []
i = 0
while i < len(src):
    m = re.match(r'abbrev (\S+) ((?:\([^()]+\) )+): Type :=$', src[i])
    if m and i + 1 < len(src) and src[i+1].strip().startswith('match '):
        name, ps = m.group(1), m.group(2).strip()
        pnames = re.findall(r'\((\S+) : [^()]+\)', ps)
        disc = src[i+1].strip()[len('match '):-len(' with')]
        arms = []
        j = i + 2
        while j < len(src) and src[j].startswith('  | '):
            pat, body = src[j][4:].split(' => ', 1)
            if body.strip() == 'Empty':
                arms.append('    | %s => fun _ => Lean.mkConst ``Unit.unit' % pat)
            else:
                arms.append('    | %s => fun (x : (%s)) => Lean.toExpr x' % (pat, body))
            j += 1
        fam.append('instance %s : Lean.ToExpr (%s %s) where\n  toExpr := match %s with\n%s\n  toTypeExpr := Lean.mkAppN (Lean.mkConst ``%s) #[%s]\n'
                   % (ps, name, ' '.join(pnames), disc, '\n'.join(arms), name, ', '.join('Lean.toExpr %s' % p for p in pnames)))
        i = j
        continue
    i += 1
head = '''import Lean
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

'''
open('Jeongbon/Tool/ToExpr.lean', 'w').write(head + '\n'.join(fam) + '\n#derive_toexpr\n')
print(len(fam))
