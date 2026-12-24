import Jeongbon.Trusted.Basic

/-!
# 의미론의 자리 (신뢰 대상)

`Observable`과 `Verified`는 이 자리에 대해 정의된다 (8.1).
실제 값은 8.2(생성된 WASM 의미론), 8.3(메모리 모델), 8.4(수치), 8.5(Canonical ABI)가 채운다.
자리로 둔 이유는 장난감 의미론을 끼워 신뢰 정의를 반례 정리로 시험하기 위해서다.
-/

namespace Jeongbon

/-- 메모리 모델 (8.3이 채운다).

그래프는 실행의 사건 나열 그 자체다: `acts i`는 `i`번째 사건이고, `none`은 실행이 끝난 뒤다.
읽기 사건의 값은 추측이며, 그래프가 공리를 만족하는 실행만 남는다 (3절).
`Witness`는 공리가 존재 양화하는 관계들(어느 쓰기를 읽었나, 전순서 등)이다. -/
structure MemModel (A : Type) where
  Witness : Type
  /-- 그래프 전체가 공식 공리를 만족한다 (무한 실행 포함). -/
  consistent : (Nat → Option A) → Witness → Prop
  /-- happens-before -/
  hb : (Nat → Option A) → Witness → Nat → Nat → Prop
  /-- 순차 일관 원자 연산의 전순서 -/
  sc : (Nat → Option A) → Witness → Nat → Nat → Prop

/-- 의미론의 자리.

- `Config`: 스레드마다의 지역 상태. 메모리는 없다 (메모리는 그래프다).
- `step eb c a x c'`: 주체 `a`가 사건 `x`를 내며 `c`에서 `c'`로 간다.
  WASM 스레드의 스텝은 `thread_step`의 요청 하나를 처리한 것이고, 호스트의 스텝은 외부 사건 하나다.
- `enabled eb c t`: WASM 스레드 `t`가 `c`에서 스텝을 밟을 수 있다.
- `event x`: 사건 `x`가 외부 사건이면 그것.
- `cost x`: 사건 `x`가 명령 하나의 시작이면 그 명령의 부동소수점 연산 수.
- `pages x`: 사건 `x` 뒤 선형 메모리 전체 페이지 수가 정해지면 그 값. -/
structure Sem where
  Module : Type
  /-- 바이트와 모듈의 관계. 공식 바이너리 문법 -/
  decode : List UInt8 → Module → Prop
  /-- 공식 검증(validation) -/
  valid : Module → Prop
  Val : Type
  Extern : Type
  Access : Type
  TrapKind : Type
  Config : Type
  Act : Type
  init : Module → Config
  step : EngineBounds → Config → Actor → Act → Config → Prop
  enabled : EngineBounds → Config → Nat → Prop
  event : Act → Option (Event Val Extern Access TrapKind)
  cost : Act → Option Nat
  pages : Act → Option Nat
  mem : MemModel (Actor × Act)

/-- 이 의미론의 외부 사건 타입 -/
abbrev Sem.Ev (S : Sem) : Type := Event S.Val S.Extern S.Access S.TrapKind

end Jeongbon
