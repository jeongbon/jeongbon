import Jeongbon.Trusted.Vocab
import Jeongbon.Trusted.Wasm.Sem

/-!
# 표준 어휘: 바깥 함수를 부르는 모듈의 명세 (신뢰 대상, design.md 5절)

`SeqSpec`에 바깥 함수(import)를 더한 틀이다. 명세를 쓰는 사람은 두 가지를 적는다.

- 바깥 함수마다 `HostFn`: 모듈이 어떻게 불러야 하고(`okCall`, `okAcc`), 불린 바깥이 무엇을 하는가
  (메모리를 어떻게 읽고 쓰는가 `reqAcc`, 무엇을 돌려주는가 `reqRet`, 세상이 어떻게 바뀌는가 `done`).
- `ImpSpec`: 세상의 상태 `W`(예: 지금까지 출력된 바이트)와, export마다의 요구와 결과. 결과는 부르기 전과 후의 세상으로 말한다.

기록을 앞에서부터 읽으며 단계(`Ph`)를 따라간다. 바깥은 단계가 허락한 사건만 내고(`req`, 가정), 모듈은 맞는 사건만 낸다(`ok`, 주장).
-/

set_option autoImplicit false

namespace Jeongbon.Wasm

/-- 바깥 함수 하나의 약속. `P`는 불린 동안의 진행 상태다. -/
structure HostFn (W : Type) where
  params : List valtype
  results : List valtype
  P : Type
  /-- 모듈이 이렇게 불러도 되는가 (모듈이 지킬 것) -/
  okCall : W → List val → Prop := fun _ _ => True
  start : W → List val → P
  /-- 바깥이 할 수 있는 접근 (바깥이 지킬 것) -/
  reqAcc : P → Access → Prop := fun _ _ => False
  /-- 그 접근이 본 값이 맞는가 (모듈이 지킬 것) -/
  okAcc : P → Access → Prop := fun _ _ => True
  nextAcc : P → Access → P := fun p _ => p
  /-- 바깥이 돌려줄 수 있는 값 (바깥이 지킬 것) -/
  reqRet : P → List val → Prop
  /-- 돌아온 뒤의 세상 -/
  done : P → List val → W

/-- 함수 타입 `ps → rs`의 정의 타입 -/
def ftype (ps rs : List valtype) : deftype :=
  ._DEF (.REC (.«%» [.SUB (some .FINAL) [] (.«FUNC%->%» (.«%» ps) (.«%» rs))])) 0

structure ImpSpec where
  /-- 세상의 상태 -/
  W : Type
  init : W
  /-- 바깥이 내놓는 함수들: 이름(`모듈.항목`)과 약속 -/
  imports : List (String × HostFn W)
  /-- 부를 수 있는 export 이름 -/
  names : List String
  req : W → String → List val → Prop := fun _ _ _ => True
  /-- 부르기 전 세상, 이름, 인자, 돌아온 때의 세상, 결과 -/
  ok : W → String → List val → W → List val → Prop
  /-- 돌아온 뒤 명세가 이어 갈 세상 -/
  next : W → String → List val → W → List val → W := fun _ _ _ w _ => w
  mayTrap : W → String → List val → Prop := fun _ _ _ => False
  depth : Nat := 1000
  /-- 부르지 않는 동안의 바깥 접근 -/
  reqAcc : W → Access → Prop := fun _ _ => False
  okAcc : W → Access → Prop := fun _ _ => True
  nextAcc : W → Access → W := fun w _ => w

namespace ImpSpec
variable (S : ImpSpec)

/-- 바깥이 인스턴스화 때 내놓는 것 -/
def provided : List HostExtern := S.imports.map fun (n, f) => .func n (ftype f.params f.results)

/-- 이름으로 바깥 함수를 찾는다 -/
def find (n : String) : Option (HostFn S.W) := (S.imports.find? fun p => p.1 == n).map (·.2)

/-- 도는 중인 export 호출: 이름, 인자, 부르기 전 세상 -/
structure Call where
  nm : String
  args : List val
  w0 : S.W

/-- 기록의 단계 -/
inductive Ph where
  | fresh
  /-- 인스턴스화하는 중 (시작 함수가 돌 수 있다) -/
  | boot (w : S.W)
  | idle (w : S.W)
  /-- 스레드 `t`가 export를 도는 중, `w`는 지금 세상 -/
  | run (t : Nat) (k : S.Call) (w : S.W)
  /-- 바깥 함수 `f`를 기다리는 중 (`k`가 없으면 인스턴스화 중에 부른 것) -/
  | wait (t : Nat) (k : Option S.Call) (f : HostFn S.W) (p : f.P)
  /-- trap 등으로 끝난 뒤 -/
  | over

def Ph.step : S.Ph → Ev → S.Ph
  | p, .terminate => p
  | .fresh, .instantiate _ => .boot S.init
  | .boot w, .instantiated => .idle w
  | .idle w, .call t _ nm args => .run t ⟨nm, args, w⟩ w
  | .idle w, .access _ x => .idle (S.nextAcc w x)
  | .boot w, .importCall t i as =>
    match S.find i with
    | some f => .wait t none f (f.start w as)
    | none => .over
  | .run t k w, .importCall _ i as =>
    match S.find i with
    | some f => .wait t (some k) f (f.start w as)
    | none => .over
  | .run _ k w, .ret _ vs => .idle (S.next k.w0 k.nm k.args w vs)
  | .wait t k f p, .access _ x => .wait t k f (f.nextAcc p x)
  | .wait _ none f p, .importRet _ vs => .boot (f.done p vs)
  | .wait t (some k) f p, .importRet _ vs => .run t k (f.done p vs)
  | _, _ => .over

def phase (h : List Ev) : S.Ph := h.foldl (Ph.step S) .fresh

/-- 바깥이 이 단계에서 낼 수 있는 사건 -/
def Ph.req : S.Ph → Ev → Prop
  | _, .terminate => True
  | .fresh, .instantiate xs => xs = S.provided
  | .idle w, .call _ _ nm args => nm ∈ S.names ∧ S.req w nm args
  | .idle w, .access _ x => S.reqAcc w x
  | .wait _ _ f p, .access _ x => f.reqAcc p x
  | .wait t _ f p, .importRet u vs => u = t ∧ f.reqRet p vs
  | _, _ => False

/-- 이 단계에서 이 사건이 맞는가. 바깥의 사건은 접근이 본 값만 따진다. -/
def Ph.ok : S.Ph → Ev → Prop
  | .wait _ _ f p, .access _ x => f.okAcc p x
  | .idle w, .access _ x => S.okAcc w x
  | _, .instantiate _ | _, .call _ _ _ _ | _, .callRef _ _ _ | _, .importRet _ _ | _, .importExn _ _ _
  | _, .access _ _ | _, .terminate => True
  | .boot _, .instantiated => True
  | .run t k w, .ret u vs => u = t ∧ S.ok k.w0 k.nm k.args w vs
  | .run t k _, .trap u _ => u = t ∧ S.mayTrap k.w0 k.nm k.args
  | .boot w, .importCall _ i as => ∃ f, S.find i = some f ∧ f.okCall w as
  | .run t _ w, .importCall u i as => u = t ∧ ∃ f, S.find i = some f ∧ f.okCall w as
  | _, _ => False

end ImpSpec

/-- 가정: 바깥은 약속한 함수들을 내놓고, 단계가 허락한 사건만 낸다. -/
def ImpHost (S : ImpSpec) (w : World Ev) : Prop :=
  ∀ h ev, w.allows h ev → ImpSpec.Ph.req S (S.phase h) ev

/-- 주장: 모든 사건이 그 단계에 맞는다. -/
def ImpOk (S : ImpSpec) (h : List Ev) : Prop :=
  ∀ k ev, h[k]? = some ev → ImpSpec.Ph.ok S (S.phase (h.take k)) ev

/-- 표준 명세 -/
def impSpec (S : ImpSpec) (build : Build) (I : Impl) : Spec (sem I) where
  assumptions := [.locked fun e => ImpHost S e.world, .locked fun e => S.depth < e.engine.minDepth]
  claims := [.locked (Always (ImpOk S)), .locked NoDiverge]
  build := build

end Jeongbon.Wasm
