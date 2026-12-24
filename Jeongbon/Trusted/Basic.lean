/-!
# 기본 타입 (신뢰 대상)

design.md 4절, 5절, 8.1. 이 폴더(`Jeongbon/Trusted`)의 정의는 신뢰 대상이며 감사기가 해시로 잠근다.
-/

namespace Jeongbon

/-! ## 바이트 (4절) -/

/-- 바이트 청크. `len` 바이트를 리틀 엔디언 `Nat` 하나로 담는다.
`val`이 `256 ^ len` 이상이면 넘친 부분은 버린다. -/
structure Chunk where
  val : Nat
  len : Nat

/-- 바이너리 전체. 청크를 차례로 이어 붙인 것이다. -/
abbrev Bytes := List Chunk

/-- 청크가 나타내는 바이트들. -/
def Chunk.toList (c : Chunk) : List UInt8 :=
  (List.range c.len).map fun i => UInt8.ofNat (c.val / 256 ^ i)

/-- 바이너리가 나타내는 바이트들. 감사기가 실제 `.wasm` 파일과 비교하는 기준이고,
`Verified`의 디코드도 이 바이트들에 대해 정의된다. -/
def Bytes.toList (b : Bytes) : List UInt8 :=
  b.flatMap Chunk.toList

/-! ## 엔진 보장 (3절) -/

/-- 엔진의 스케줄 공정성. 뜻은 `Run.Fair`에 있다. -/
inductive Fairness where
  | none
  | weak
  | strong
  deriving DecidableEq, Repr

/-- 엔진에 대한 보장. `minPages`, `minDepth`의 뜻은 의미론의 `step`이 정한다. -/
structure EngineBounds where
  /-- 메모리가 이 페이지 수보다 작을 때의 `memory.grow`는 실패하지 않는다. -/
  minPages : Nat
  /-- 호출 깊이가 이보다 얕을 때는 스택이 고갈되지 않는다. -/
  minDepth : Nat
  fairness : Fairness

/-! ## 실행의 주체 -/

/-- 실행의 한 스텝을 밟는 쪽. WASM 스레드이거나 호스트 스레드다 (3절: 호스트는 외부 스레드). -/
inductive Actor where
  | thread (t : Nat)
  | host (h : Nat)
  deriving DecidableEq, Repr

/-! ## 외부 사건 (5절) -/

/-- 외부 사건. 바깥에서 볼 수 있는 것은 전부 여기 들어간다 (완전성).

- `V`: WASM 값
- `X`: 외부 값 (import로 건네는 함수·메모리·전역·테이블·태그)
- `M`: 호스트의 공유 상태 접근 (주소, 크기, 원자 여부, 읽거나 쓴 값)
- `T`: trap과 인스턴스화 실패의 종류

`tid`는 WASM 스레드 번호다. 같은 스레드의 호출과 반환을 짝짓는 데 쓴다. -/
inductive Event (V X M T : Type) where
  /-- 바깥: 인스턴스화 (import 값 전달) -/
  | instantiate (imports : List X)
  /-- 모듈: 인스턴스화 완료 -/
  | instantiated
  /-- 모듈: 인스턴스화 실패 (링크 오류, 시작 함수의 trap 등) -/
  | instantiateFailed (k : T)
  /-- 바깥: 인스턴스 `inst`(인스턴스화 순서, 0부터)의 export 호출 -/
  | call (tid : Nat) (inst : Nat) (name : String) (args : List V)
  /-- 바깥: 얻은 함수 참조(함수 주소 `fa`)를 부른다. JS의 `table.get(i)(x)`, Component Model의 `thread.new-indirect`.
  반환·trap은 `call`과 같다. -/
  | callRef (tid : Nat) (fa : Nat) (args : List V)
  /-- 모듈: export 반환 -/
  | ret (tid : Nat) (results : List V)
  /-- 모듈: trap -/
  | trap (tid : Nat) (k : T)
  /-- 모듈: 잡히지 않고 바깥으로 나간 예외 -/
  | exn (tid : Nat) (tag : X) (args : List V)
  /-- 모듈: import 호출 -/
  | importCall (tid : Nat) (name : String) (args : List V)
  /-- 바깥: import 호출에 대한 반환 -/
  | importRet (tid : Nat) (results : List V)
  /-- 바깥: import 호출에서 던진 예외 -/
  | importExn (tid : Nat) (tag : X) (args : List V)
  /-- 바깥: export된 메모리·전역·테이블 접근. 읽은 값은 메모리 모델이 정한다. -/
  | access (h : Nat) (a : M)
  /-- 바깥: 인스턴스 종료 (`proc_exit`, 한 스레드의 trap으로 호스트가 전체를 끝냄 등) -/
  | terminate

instance {V X M T : Type} : Inhabited (Event V X M T) := ⟨.terminate⟩

/-! ## 관측 (5절) -/

/-- 관측된 결말. 반환과 trap은 결말이 아니라 기록 안의 사건이다. -/
inductive Behavior (E : Type) where
  /-- 멈춤: 실행할 스텝이 없거나 바깥이 인스턴스를 종료함 -/
  | finite (t : List E)
  /-- 유한 기록 뒤, 외부 사건 없이 계속 실행 -/
  | silent (t : List E)
  /-- 외부 사건이 끝없이 이어짐 -/
  | reacts (t : Nat → E)

/-- 관측 하나: 결말과 비용. 사건 번호는 기록 안의 위치다.
비용은 hb로 이어진 두 사건 사이에서 잰다 (5절). -/
structure Obs (E : Type) where
  beh : Behavior E
  /-- 기록 속 두 사건 사이의 인과 -/
  hb : Nat → Nat → Prop
  /-- 일: 두 사건 사이(hb 기준)에 실행된 모든 스레드의 명령 수 -/
  work : Nat → Nat → Nat
  /-- 경로: 두 사건 사이 가장 긴 hb 사슬의 명령 수 -/
  span : Nat → Nat → Nat
  /-- 두 사건 사이에 실행된 부동소수점 연산 수 -/
  flops : Nat → Nat → Nat
  /-- 선형 메모리 페이지 수가 실행 내내 `n` 이하다 -/
  pagesLE : Nat → Prop

end Jeongbon
