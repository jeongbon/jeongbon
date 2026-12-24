import Lean

/-! # 엘라보레이터가 보는 보조정리 묶음 (무신뢰). 새 명령을 더할 때 여기에 이름을 달면 된다. -/

/-- 연산의 뜻: 의미론 함수를 기호 값에서 계산한 결과 -/
register_simp_attr wpe_sem
/-- 읽기-쓰기: 저장소를 바꾼 뒤의 읽기 -/
register_simp_attr wpe_ld
/-- 저장소를 바꿔도 함수 표는 그대로: `(바꾼 S).FUNCS = S.FUNCS`. 저장소를 바꾸는 새 명령은 이것을 하나 단다 -/
register_simp_attr wpe_keep
/-- 관용구: 앞 연산의 결과까지 보고 뜻을 붙이는 보조정리 (크기 등급, 정렬 등). 다른 규칙보다 먼저 쓴다. -/
register_simp_attr wpe_peep

/-- 결과가 없을 수도 있는(trap) 연산의 뜻: `연산 = some (if 나쁨 then [] else [값])` -/
register_simp_attr wpe_part
/-- 결과가 여럿일 수 있는 연산의 뜻: `연산 = some 허용 집합`. 집합이 비지 않고 잘 형성됨은 `@[wpe_okl]` -/
register_simp_attr wpe_set
register_label_attr wpe_okl
/-- 값의 범위: `식 < 상수` 꼴 보조정리. 목표에 그 식이 나오면 사실로 더해 omega에 넘긴다 -/
register_label_attr wpe_bnd

/-- 되부름 걸음: 명세 함수의 다음 인자에서의 값을 지금 인자에서의 값으로 (`f(다음) = f(지금)`), 그리고 끝에서의 값 -/
register_simp_attr wpe_rec
