import Jeongbon.Trusted.Wasm.Spec

/-! # 함수 본문의 모듈 수준 번호 (design.md 단계 5)

생성된 본문 모듈(`<Ns>/Fn/<이름>/Body.lean`)은 함수·전역·타입·테이블·메모리·elem·data·태그 번호를 직접 쓰지 않고
`ι.f j`처럼 지역 번호 `j`(그 함수 안에서 처음 나온 순서)로 쓴다. 실제 번호는 조립 모듈이 채운다.
그래서 다른 함수가 바뀌거나 번호가 밀려도 본문 모듈의 원본은 그대로이고 lake가 다시 짓지 않는다.
-/

namespace Jeongbon.Tool
open Jeongbon.Wasm

structure Ix where
  f : Nat → funcidx
  g : Nat → globalidx
  t : Nat → typeidx
  tab : Nat → tableidx
  mem : Nat → memidx
  elem : Nat → elemidx
  data : Nat → dataidx
  tag : Nat → tagidx

/-- 실제 번호 목록으로 만든 `Ix` -/
def Ix.ofLists (f g t tab mem elem data tag : List Nat) : Ix where
  f j := .«%» (f.getD j 0)
  g j := .«%» (g.getD j 0)
  t j := .«%» (t.getD j 0)
  tab j := .«%» (tab.getD j 0)
  mem j := .«%» (mem.getD j 0)
  elem j := .«%» (elem.getD j 0)
  data j := .«%» (data.getD j 0)
  tag j := .«%» (tag.getD j 0)

/-- 함수의 겉모양과 부르는 함수들 (생성기가 본문 모듈에 적는다) -/
structure Sig where
  params : List valtype
  results : List valtype
  /-- 매개변수가 아닌 지역 변수와 그 기본값 -/
  extra : List valtype
  defaults : List (Option val)
  /-- `ι.f j`가 가리키는 함수: 이름, 인자 수, 결과 수 -/
  callees : List (String × Nat × Nat)
  /-- 함수가 아닌 번호 공간의 실제 번호 (공간 이름, 번호들) -/
  nums : List (String × List Nat)

end Jeongbon.Tool
