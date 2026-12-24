import Lean

/-! # 함수 계약의 등록부 (무신뢰, design.md §8.12의 4) -/

namespace Jeongbon.Tool
open Lean

/-- 등록된 계약: `<이름>.Con`(계약의 꼴)과 `<이름>.ok`(본문의 증명) -/
structure ConInfo where
  /-- 함수의 이름공간 (`CartEx.Fn.add`) -/
  name : Name
  /-- trap이 허락되어야만 서는 계약인가 -/
  trap : Bool
  /-- 필요한 호출 깊이 -/
  height : Nat
  /-- `ok`가 받는 번호 가정의 수 (함수가 아닌 공간) -/
  nums : Nat
  /-- 부르는 함수마다: 이름공간과, 계약을 쓰는가 -/
  callees : List (Name × Bool)
  /-- 표나 참조를 거쳐 부르는 함수 (`calls`로 적은 것): 계약을 함께 받는다 -/
  links : List Name := []
  /-- 꼬리 호출이 있어 부르는 함수들의 인자 수(`Arity`)도 받는가 -/
  tail : Bool := false
  deriving Inhabited

initialize conExt : SimplePersistentEnvExtension ConInfo (Array ConInfo) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun as => as.foldl (init := #[]) (· ++ ·) }

/-- 본문의 꼴만으로 계약이 정해지는 라이브러리 정리: 코드가 맞으면 `jb_lib`가 그대로 쓴다 -/
register_label_attr jb_recipe

/-- 모듈 불변식을 닫을 때 쓰는 고쳐쓰기: 사용자의 표현 함수(`flat` 따위)가 이어 붙이기를 어떻게 지나는지 -/
register_simp_attr jb_norm

/-- 환경 변수 `JB_LOG`가 파일이면 거기에 한 줄 덧붙인다 (멈춘 자리 찾기) -/
def jbLog (s : String) : IO Unit := do
  if let some f ← IO.getEnv "JB_LOG" then
    let h ← IO.FS.Handle.mk f .append
    h.putStrLn s!"{← IO.monoMsNow} {s}"

def conOf? (env : Environment) (n : Name) : Option ConInfo := (conExt.getState env).find? (·.name == n)

end Jeongbon.Tool
