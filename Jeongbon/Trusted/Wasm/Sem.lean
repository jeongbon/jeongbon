import Jeongbon.Trusted.Spec
import Jeongbon.Trusted.Wasm.Spec
import Jeongbon.Trusted.Wasm.Relaxed

/-!
# WASM 3.0 의미론을 의미론의 자리에 잇기 (신뢰 대상, design.md 8.2 "의미론 연결")

생성된 IL 정의(`Spec.lean`)는 고치지 않고 그대로 쓴다. 이 파일은 그 위에
인스턴스화, export 호출, import 호출(호스트), 호스트의 메모리 접근, 엔진 보장을 얹는다.

threads: 공유 메모리의 내용은 설정에 없고 메모리 모델의 그래프에 있다. 스레드 스텝은 공유 메모리
스냅숏 위에서 IL `Step`을 밟고, 공식 threads 규칙이 그 명령에 정한 동작을 낸다 (design.md 8.2 "스레드 전이").
공유되지 않는 상태(전역, 테이블, 비공유 메모리 등)는 공식 threads 의미론처럼 하나의 저장소에 있다.
-/

set_option autoImplicit false

namespace Jeongbon.Wasm

open Classical

noncomputable section

/-! ## 구현 매개변수 -/

/-- 명세가 구현에 맡긴 선택들. `$hostcall`은 여기 없다: `Wasm.sem`이 사건으로 직접 채운다. -/
structure Impl where
  nd : «$ND.Impl»
  fmadd : «$R_fmadd.Impl»
  fmin : «$R_fmin.Impl»
  fmax : «$R_fmax.Impl»
  idot : «$R_idot.Impl»
  idotAdd : «$R_idot_add.Impl»
  iq15mulr : «$R_iq15mulr.Impl»
  truncU : «$R_trunc_u.Impl»
  truncS : «$R_trunc_s.Impl»
  swizzle : «$R_swizzle.Impl»
  laneselect : «$R_laneselect.Impl»
  rtrunc : «$relaxed_trunc_R».Impl

/-- 구현 매개변수와 호스트 응답을 정한 IL `Step` -/
def IStep (I : Impl) (h : «$hostcall.Impl») (c c' : config) : Prop :=
  @Step I.nd I.fmadd I.fmin I.fmax I.idot I.idotAdd I.iq15mulr I.truncU I.truncS I.swizzle
    I.laneselect I.rtrunc h c c'

/-- 구현 매개변수를 정한 IL `$instantiate` (호스트 함수는 인스턴스화 중 직접 불리지 않는다) -/
def IInstantiate (I : Impl) (s : store) (m : module) (xs : List externaddr) : Option config :=
  @«$instantiate» I.nd I.fmadd I.fmin I.fmax I.idot I.idotAdd I.iq15mulr I.truncU I.truncS I.swizzle
    I.laneselect I.rtrunc ⟨fun _ _ _ => []⟩ s m xs

/-! ## 호스트 응답 -/

/-- 아무것도 하지 않는 호스트: 호스트 함수 규칙이 하나도 적용되지 않는다. -/
abbrev noHost : «$hostcall.Impl» := ⟨fun _ _ _ => []⟩

/-- 호스트 함수 `fa`가 저장소 `s`와 인자 `args`로 불렸을 때에만 `(s', r)`로 응답하는 호스트 -/
abbrev respond (fa : Nat) (s : store) (args : List val) (s' : store) (r : result) : «$hostcall.Impl» :=
  ⟨fun hf s0 args0 =>
    if hf = .«_HOSTFUNC» (toString fa) ∧ s0 = s ∧ args0 = args then [.RES s' r] else []⟩

/-! ## 호스트가 건네는 외부 값과 접근 -/

/-- 호스트가 인스턴스화 때 건네는 외부 값, 또는 예외의 태그 -/
inductive HostExtern where
  /-- 저장소에 이미 있는 것 (이 인스턴스가 export한 것 등) -/
  | addr (a : externaddr)
  /-- 호스트 함수: import 이름과 타입 -/
  | func (name : String) (ty : deftype)
  | global (gt : globaltype) (v : val)
  | mem (mt : memtype)
  | table (tt : tabletype) (r : ref)
  | tag (tt : tagtype)

/-- 호스트의 저장소 접근 (JS API의 메모리·전역·테이블 조작) -/
inductive Access where
  /-- `sc`: 순차 일관(원자) 접근인가. 공유 메모리에서만 뜻이 있다. -/
  | memRead (a : memaddr) (i : Nat) (bs : List byte) (sc : Bool)
  | memWrite (a : memaddr) (i : Nat) (bs : List byte) (sc : Bool)
  | memGrow (a : memaddr) (n : Nat) (ok : Bool)
  /-- 메모리 길이(바이트) 읽기 -/
  | memSize (a : memaddr) (n : Nat)
  | globalGet (a : globaladdr) (v : val)
  | globalSet (a : globaladdr) (v : val)
  | tableGet (a : tableaddr) (i : Nat) (r : ref)
  | tableSet (a : tableaddr) (i : Nat) (r : ref)
  | tableGrow (a : tableaddr) (n : Nat) (r : ref) (ok : Bool)
  /-- 테이블 길이 읽기 -/
  | tableSize (a : tableaddr) (n : Nat)
  /-- 함수 참조의 타입 읽기 (인자, 결과) -/
  | funcType (fa : funcaddr) (ts rs : List valtype)

/-- 외부 사건 -/
abbrev Ev := Event val HostExtern Access Unit

/-! ## 설정 -/

def emptyInst : moduleinst := ⟨[], [], [], [], [], [], [], [], []⟩
def emptyStore : store := ⟨[], [], [], [], [], [], [], [], [], []⟩

/-- 활성 기록: 인스턴스화 실행(그 인스턴스 번호)이거나 export 호출 하나 -/
structure Activation where
  boot : Option Nat
  frame : frame
  instrs : List instr
  /-- 기다리는 호스트 함수 주소와 인자 -/
  wait : Option (Nat × List val)
  /-- `memory.atomic.wait`로 멈춤 (공식 `WAITX loc n`): 위치, 제한 시간, 깨어난 결과를 끼울 자리 -/
  waitx : Option (Relaxed.Loc × Int × (List instr → List instr))

inductive Phase where
  /-- 인스턴스화가 링크 단계에서 실패했고, 실패 사건을 아직 내지 않음 -/
  | linkFailed
  | booting
  | ready
  | failed
  deriving DecidableEq

/-- 인스턴스 하나: 인스턴스화한 호스트 스레드, 단계, 인스턴스 -/
structure InstSt where
  owner : Nat
  phase : Phase
  inst : moduleinst

/-- 설정. 저장소는 하나이고 인스턴스는 여럿일 수 있다(wasi-threads는 스레드마다 같은 모듈을
새로 인스턴스화하고 공유 메모리만 import로 나눈다). -/
structure Cfg where
  mdl : module
  st : store
  /-- 인스턴스화 순서대로 -/
  insts : List InstSt
  /-- 호스트 함수 주소 → import 이름 -/
  hostName : Nat → Option String
  /-- 스레드 번호 → 활성 기록 스택 (맨 앞이 맨 위) -/
  stacks : Nat → List Activation
  /-- 바깥이 얻은 함수 참조들 -/
  held : List Nat := []

/-- 한 자리만 바꾼 함수 -/
def upd {α : Type} (g : Nat → α) (i : Nat) (v : α) : Nat → α := fun j => if j = i then v else g j

def Cfg.init (m : module) : Cfg :=
  ⟨m, emptyStore, [], fun _ => none, fun _ => [], []⟩

/-- 인스턴스 `i`가 준비됐다 -/
def Cfg.ready (c : Cfg) (i : Nat) (mi : moduleinst) : Prop :=
  ∃ is, c.insts[i]? = some is ∧ is.phase = .ready ∧ is.inst = mi

/-- 인스턴스 `i`의 단계를 바꾼다 -/
def Cfg.setPhase (c : Cfg) (i : Nat) (p : Phase) : Cfg :=
  { c with insts := c.insts.modify i fun is => { is with phase := p } }

/-- 호스트 스레드 `h`가 WASM을 돌리고 있지 않다 (스택이 비었거나 맨 위가 호스트 호출을 기다림) -/
def Cfg.hostFree (c : Cfg) (h : Nat) : Prop := ∀ a, (c.stacks h).head? = some a → a.wait.isSome

/-- 맨 위 활성 기록을 바꾼 설정 -/
def Cfg.setTop (c : Cfg) (t : Nat) (s : store) (a : Activation) : Cfg :=
  { c with st := s, stacks := upd c.stacks t (a :: (c.stacks t).tail) }

def Cfg.pop (c : Cfg) (t : Nat) : Cfg :=
  { c with stacks := upd c.stacks t (c.stacks t).tail }

/-- WASM 코드가 돌고 있지 않다: 모든 스택의 맨 위가 없거나, 호스트를 기다리거나, `wait`로 멈췄다. -/
def Cfg.idle (c : Cfg) : Prop :=
  ∀ t a, (c.stacks t).head? = some a → a.wait.isSome ∨ a.waitx.isSome

/-- 스레드 `t`가 `memory.atomic.wait`로 멈췄다. 같은 번호의 호스트(같은 OS 스레드)도 움직이지 못한다. -/
def Cfg.suspended (c : Cfg) (t : Nat) : Prop :=
  ∃ a, (c.stacks t).head? = some a ∧ a.waitx.isSome

/-- 저장소 전체 선형 메모리 페이지 수 -/
def pagesOf (s : store) : Nat :=
  (s.MEMS.map fun mi => mi.BYTES.length / 65536).sum

/-- IL 설정 -/
def mkConfig (s : store) (f : frame) (is : List instr) : config :=
  .«%;%» (.«%;%» s f) is

/-! ## 명령 목록의 모양 -/

def instrVal? : instr → Option val
  | .CONST t a => some (.CONST t a)
  | .VCONST t a => some (.VCONST t a)
  | .«REF.I31_NUM» a => some (.«REF.I31_NUM» a)
  | .«REF.NULL_ADDR» => some .«REF.NULL_ADDR»
  | .«REF.STRUCT_ADDR» a => some (.«REF.STRUCT_ADDR» a)
  | .«REF.ARRAY_ADDR» a => some (.«REF.ARRAY_ADDR» a)
  | .«REF.FUNC_ADDR» a => some (.«REF.FUNC_ADDR» a)
  | .«REF.EXN_ADDR» a => some (.«REF.EXN_ADDR» a)
  | .«REF.HOST_ADDR» a => some (.«REF.HOST_ADDR» a)
  | .«REF.EXTERN» a => some (.«REF.EXTERN» a)
  | _ => none

/-- 명령 목록이 값뿐이면 그 값들 -/
def valsOf (is : List instr) : Option (List val) := is.mapM instrVal?

/-- 프레임 깊이 -/
def depth : List instr → Nat
  | [] => 0
  | .«LABEL_%{%}%» _ _ b :: r => max (depth b) (depth r)
  | .«HANDLER_%{%}%» _ _ b :: r => max (depth b) (depth r)
  | .«FRAME_%{%}%» _ _ b :: r => max (depth b + 1) (depth r)
  | _ :: r => depth r

/-- `focus`의 몸통. `acc`는 같은 층에서 이미 지나온 값들이다. -/
def focusAt (f : frame) (acc : List instr) : List instr → Option (frame × List instr × instr × (List instr → List instr))
  | [] => none
  | i :: r =>
    match instrVal? i with
    | some _ => focusAt f (acc ++ [i]) r
    | none =>
      let inner : Option (frame × List instr × instr × (List instr → List instr)) :=
        match i with
        | .«LABEL_%{%}%» n c b =>
          (focusAt f [] b).map fun (g, vs, j, k) => (g, vs, j, fun x => acc ++ .«LABEL_%{%}%» n c (k x) :: r)
        | .«HANDLER_%{%}%» n c b =>
          (focusAt f [] b).map fun (g, vs, j, k) => (g, vs, j, fun x => acc ++ .«HANDLER_%{%}%» n c (k x) :: r)
        | .«FRAME_%{%}%» n f' b =>
          (focusAt f' [] b).map fun (g, vs, j, k) => (g, vs, j, fun x => acc ++ .«FRAME_%{%}%» n f' (k x) :: r)
        | _ => none
      match inner with
      | some p => some p
      | none => some (f, acc, i, fun x => x ++ r)

/-- redex: 앞선 값들 뒤 첫 명령. 블록 문맥(레이블, 핸들러, 프레임)이 아직 끝나지 않았으면 안으로 들어간다.
돌려주는 것: 그 자리의 프레임, 같은 층의 앞선 값들, redex 명령, 그리고 "앞선 값들과 redex"를 바꿔 끼우는 함수.
바깥 층의 값들은 제자리에 남는다. -/
def focus (f : frame) (l : List instr) : Option (frame × List instr × instr × (List instr → List instr)) := focusAt f [] l

/-- 부동소수점 수 타입인가 -/
def isFloat : numtype → Bool
  | .F32 | .F64 => true
  | _ => false

/-- redex 명령 하나의 부동소수점 연산 수 (스칼라 연산 하나는 1) -/
def flopsOf : instr → Nat
  | .UNOP t _ | .BINOP t _ | .RELOP t _ => if isFloat t then 1 else 0
  | .CVTOP t1 t2 _ => if isFloat t1 || isFloat t2 then 1 else 0
  | _ => 0

/-! ## 호스트 함수 부르기 -/

/-- 활성 기록이 호스트 함수 `fa`를 인자 `args`로 부르는 자리에 있다.
"아무것도 안 하는 호스트"로는 스텝이 없고, 이 호출에만 응답하는 호스트로는 스텝이 있다. -/
def CallingHost (I : Impl) (s : store) (f : frame) (is : List instr) (fa : Nat) (args : List val) : Prop :=
  (¬ ∃ c', IStep I noHost (mkConfig s f is) c') ∧
  ∃ s' r c', IStep I (respond fa s args s' r) (mkConfig s f is) c'

/-- 함수 주소 `fa`의 결과 타입 -/
def ResultTypes (s : store) (fa : Nat) (ts : List valtype) : Prop :=
  ∃ fi ts1, s.FUNCS[fa]? = some fi ∧
    Expand fi.TYPE (.«FUNC%->%» (.«%» ts1) (.«%» ts))

/-- 함수 주소 `fa`의 인자 타입 -/
def ParamTypes (s : store) (fa : Nat) (ts : List valtype) : Prop :=
  ∃ fi ts2, s.FUNCS[fa]? = some fi ∧
    Expand fi.TYPE (.«FUNC%->%» (.«%» ts) (.«%» ts2))

def WellTyped (s : store) (vs : List val) (ts : List valtype) : Prop :=
  vs.length = ts.length ∧ ∀ (i : Nat) v t, vs[i]? = some v → ts[i]? = some t → Val_ok s v t

/-- 값들에 든 함수 참조 (바깥으로 나가면 바깥이 부를 수 있다) -/
def funcRefs (vs : List val) : List Nat := vs.filterMap fun
  | .«REF.FUNC_ADDR» fa => some fa
  | _ => none

/-- 바깥이 함수 참조를 얻은 설정 -/
def Cfg.learn (c : Cfg) (vs : List val) : Cfg := { c with held := funcRefs vs ++ c.held }

/-- 접근으로 바깥이 얻는 함수 참조 -/
def Access.learned : Access → List Nat
  | .globalGet _ v => funcRefs [v]
  | .tableGet _ _ (.«REF.FUNC_ADDR» fa) => [fa]
  | _ => []

/-! ## 인스턴스화 -/

/-- 호스트 함수 하나를 할당한다. 코드 이름은 함수 주소다. -/
def allocExtern (s : store) (hn : Nat → Option String) :
    HostExtern → Option (store × (Nat → Option String) × externaddr)
  | .addr a => some (s, hn, a)
  | .func name ty =>
    let fa := s.FUNCS.length
    («$allocfunc» s ty (.«_HOSTFUNC» (toString fa)) emptyInst).map fun (s', a) =>
      (s', upd hn fa (some name), .FUNC a)
  | .global gt v => («$allocglobal» s gt v).map fun (s', a) => (s', hn, .GLOBAL a)
  | .mem mt => («$allocmem» s mt).map fun (s', a) => (s', hn, .MEM a)
  | .table tt r => («$alloctable» s tt r).map fun (s', a) => (s', hn, .TABLE a)
  | .tag tt => («$alloctag» s tt).map fun (s', a) => (s', hn, .TAG a)

def allocExterns (s : store) (hn : Nat → Option String) :
    List HostExtern → Option (store × (Nat → Option String) × List externaddr)
  | [] => some (s, hn, [])
  | x :: xs => do
    let (s1, hn1, a) ← allocExtern s hn x
    let (s2, hn2, as) ← allocExterns s1 hn1 xs
    pure (s2, hn2, a :: as)

/-- 문자열 → IL 이름 -/
def ilName (n : String) : name := .«%» (n.toList.map fun ch => .«%» ch.toNat)

/-- import의 이름: `모듈.항목` (글자의 번호로) -/
def importName : «import» → List Nat
  | .IMPORT (.«%» a) (.«%» b) _ => a.map num ++ '.'.toNat :: b.map num
where num : «char» → Nat | .«%» i => i

/-- 이름이 `n`인 호스트 함수 -/
def HostExtern.named (n : List Nat) : HostExtern → Bool
  | .func nm _ => nm.toList.map (·.toNat) == n
  | _ => false

/-- 호스트가 내놓은 것 `xs`를 모듈의 import 자리에 맞춘다. 이름이 같은 호스트 함수가 있으면 그것이 들어가고(순서와 상관없다),
없으면 이름 없는 것(`rest`: 메모리, 전역 등)이 차례로 들어간다. 모자라면 목록이 짧아지고 남으면 길어져서 링크가 실패한다. -/
def resolveIn (xs : List HostExtern) : List (List Nat) → List HostExtern → List HostExtern
  | [], rest => rest
  | n :: ns, rest =>
    match xs.find? (·.named n), rest with
    | some x, _ => x :: resolveIn xs ns rest
    | none, y :: rest => y :: resolveIn xs ns rest
    | none, [] => []

def resolve (m : module) (xs : List HostExtern) : List HostExtern :=
  match m with
  | .MODULE _ (.«%» is) _ _ _ _ _ _ _ _ _ =>
    resolveIn xs (is.map importName) (xs.filter fun | .func _ _ => false | _ => true)

/-! ## 호스트 접근 -/

def setMem (s : store) (a : Nat) (mi : meminst) : store := { s with MEMS := s.MEMS.set a mi }
def setGlobal (s : store) (a : Nat) (g : globalinst) : store := { s with GLOBALS := s.GLOBALS.set a g }
def setTable (s : store) (a : Nat) (ti : tableinst) : store := { s with TABLES := s.TABLES.set a ti }

/-- 공유 메모리인가 -/
def isShared (mi : meminst) : Bool :=
  match mi.TYPE with
  | .«%%PAGE%» _ _ .SHARED => true
  | _ => false

/-- 호스트 접근 한 번: 저장소 `s`에서 `s'`로 (공유 메모리 접근은 `SharedAccess`) -/
def HostAccess (s : store) : Access → store → Prop
  | .memRead a i bs _, s' => s' = s ∧ ∃ mi, s.MEMS[a]? = some mi ∧ isShared mi = false ∧
      listSlice mi.BYTES i bs.length = some bs
  | .memWrite a i bs _, s' => ∃ mi, s.MEMS[a]? = some mi ∧ isShared mi = false ∧
      i + bs.length ≤ mi.BYTES.length ∧ (∀ b ∈ bs, byte.wf b) ∧
      s' = setMem s a { mi with BYTES := mi.BYTES.take i ++ bs ++ mi.BYTES.drop (i + bs.length) }
  | .memGrow a n ok, s' => ∃ mi, s.MEMS[a]? = some mi ∧ isShared mi = false ∧
      (if ok then ∃ mi', «$growmem» mi n = some (some mi') ∧ s' = setMem s a mi' else s' = s)
  | .memSize a n, s' => s' = s ∧ ∃ mi, s.MEMS[a]? = some mi ∧ isShared mi = false ∧ mi.BYTES.length = n
  | .globalGet a v, s' => s' = s ∧ ∃ g, s.GLOBALS[a]? = some g ∧ g.VALUE = v
  | .globalSet a v, s' => ∃ g t, s.GLOBALS[a]? = some g ∧
      g.TYPE = .«%%» (some .MUT) t ∧ Val_ok s v t ∧ s' = setGlobal s a { g with VALUE := v }
  | .tableGet a i r, s' => s' = s ∧ ∃ ti, s.TABLES[a]? = some ti ∧ ti.REFS[i]? = some r
  | .tableSet a i r, s' => ∃ ti aty lim rt, s.TABLES[a]? = some ti ∧ i < ti.REFS.length ∧
      ti.TYPE = .«%%%» aty lim rt ∧ Ref_ok s r rt ∧ s' = setTable s a { ti with REFS := ti.REFS.set i r }
  | .tableGrow a n r ok, s' => ∃ ti aty lim rt, s.TABLES[a]? = some ti ∧
      ti.TYPE = .«%%%» aty lim rt ∧ Ref_ok s r rt ∧
      (if ok then ∃ ti', «$growtable» ti n r = some (some ti') ∧ s' = setTable s a ti' else s' = s)
  | .tableSize a n, s' => s' = s ∧ ∃ ti, s.TABLES[a]? = some ti ∧ ti.REFS.length = n
  | .funcType fa ts rs, s' => s' = s ∧ ∃ fi, s.FUNCS[fa]? = some fi ∧
      Expand fi.TYPE (.«FUNC%->%» (.«%» ts) (.«%» rs))

/-! ## 공유 메모리 (threads)

공유 메모리의 내용은 설정에 없다. 설정의 저장소에는 공유 메모리마다 길이만 맞춘 자리(0으로 채움)가 있고,
그 길이는 성장한 만큼 늘어난다(페이지 수를 재는 데만 쓴다).
스레드 스텝은 공유 메모리 전체의 스냅숏 `ρ`를 가정하고 IL `Step`을 밟는다. 스냅숏은 추측이고,
스텝이 내는 동작(읽은 값 포함)이 메모리 모델의 공리를 만족하는 실행만 남는다.
어떤 동작을 내는지는 명령마다 공식 threads 규칙(`tools/threads/document/core/exec/instructions.rst`)을
1:1로 옮긴 표 `memActs`가 정한다. 읽은 값은 스냅숏에서, 쓴 값은 스텝 뒤 저장소에서 온다. -/

def uNval {N : Nat} : uN N → Nat
  | .«%» i => i

/-- 정수 상수의 값 -/
def numNat : (t : numtype) → num_ t → Nat
  | .I32, a => uNval (N := «$sizenn» (Inn.to_numtype Inn.I32)) a
  | .I64, a => uNval (N := «$sizenn» (Inn.to_numtype Inn.I64)) a
  | _, _ => 0

/-- 공유 메모리 스냅숏: 주소마다 바이트 내용. 길이가 곧 `LEN` 위치의 값이다. -/
abbrev Snap := Nat → List byte

/-- 저장소의 공유 메모리 내용을 스냅숏으로 바꾼다. -/
def withSnap (s : store) (ρ : Snap) : store :=
  { s with MEMS := s.MEMS.mapIdx fun a mi => if isShared mi then { mi with BYTES := ρ a } else mi }

def byteVal : byte → Nat
  | .«%» n => n

def bytesOf (s : store) (a : Nat) : List byte := ((s.MEMS[a]?).map (·.BYTES)).getD []

def slice (bs : List byte) (i n : Nat) : List byte := (bs.drop i).take n

def lenLoc (a : Nat) : Relaxed.Loc := ⟨⟨a, .LEN⟩, 0⟩
def dataLoc (a i : Nat) : Relaxed.Loc := ⟨⟨a, .DATA⟩, i⟩
def bsv (bs : List byte) : Relaxed.StoreVal := .bytes (bs.map byteVal)

/-- `(RD a.LEN n)` -/
def lenRd (a n : Nat) : Relaxed.Act := .RD .UNORD (lenLoc a) (.val n) false

def ordOf (sc : Bool) : Relaxed.Ord := if sc then .SEQCST else .UNORD

/-- 프레임 `g`에서 메모리 색인 `x`가 가리키는 주소, 공유 메모리일 때만 -/
def sharedAddr (s : store) (g : frame) (x : memidx) : Option Nat :=
  match g.MODULE.MEMS[uNval x]? with
  | some a => if (s.MEMS[a]?).any isShared then some a else none
  | none => none

/-- 상수 명령의 값 -/
def constNat : instr → Option Nat
  | .CONST t c => some (numNat t c)
  | _ => none

/-- 유효 주소: 앞선 값들 가운데 끝에서 `pos`번째(0부터)가 주소다. -/
def effAddr (vs : List instr) (pos : Nat) (ao : memarg) : Option Nat :=
  ((vs.reverse[pos]?).bind constNat).map (· + uNval ao.OFFSET)

def isInt : numtype → Bool
  | .I32 | .I64 => true
  | _ => false

/-- `tearing(t, N, ea)` (runtime.rst): 정수 타입이고, 정렬되었고, 32비트 이하면 `NOTEARS` -/
def tearing (int : Bool) (N ea : Nat) : Bool := int && ea % (N / 8) == 0 && decide (N ≤ 32)

inductive Kind where
  | rd (o : Relaxed.Ord)
  | wr (o : Relaxed.Ord)
  | rmw

/-- 공유 메모리 `a`의 `ea`부터 `nb`바이트에 접근하는 명령의 동작: 길이를 비원자로 읽고(`RD a.LEN n`),
경계 안이고 정렬 조건을 만족하면 접근 동작을 더한다. 아니면 trap이고 길이 읽기만 낸다. -/
def accActs (sρ s' : store) (a ea nb : Nat) (k : Kind) (nt aligned : Bool) : List Relaxed.Act :=
  let l := (bytesOf sρ a).length
  let r := slice (bytesOf sρ a) ea nb
  let w := slice (bytesOf s' a) ea nb
  lenRd a l ::
    if ea + nb ≤ l ∧ aligned = true then
      [match k with
       | .rd o => .RD o (dataLoc a ea) (bsv r) nt
       | .wr o => .WR o (dataLoc a ea) (bsv w) nt
       | .rmw => .RMW (dataLoc a ea) (bsv r) (bsv w)]
    else []

/-- 메모리 `x`의 `N`비트 접근. `pos`는 주소 피연산자의 위치, `seq`는 원자 접근(정렬 필요)인가. -/
def acc (sρ s' : store) (g : frame) (vs : List instr) (x : memidx) (ao : memarg) (pos N : Nat)
    (k : Kind) (int seq : Bool) : List Relaxed.Act :=
  match sharedAddr sρ g x, effAddr vs pos ao with
  | some a, some e => accActs sρ s' a e (N / 8) k (tearing int N e) (!seq || e % (N / 8) == 0)
  | _, _ => []

def loadN : (t : numtype) → Option (loadop_ t) → Nat
  | .I32, some (.«%_%» (.«%» n) _) => n
  | .I64, some (.«%_%» (.«%» n) _) => n
  | t, _ => «$size» t

def storeN : (t : numtype) → Option (storeop_ t) → Nat
  | .I32, some (.«%» (.«%» n)) => n
  | .I64, some (.«%» (.«%» n)) => n
  | t, _ => «$size» t

def vloadN : Option (vloadop_ .V128) → Nat
  | none => «$vsize» .V128
  | some (.«SHAPE%X%_%» (.«%» n) (.«%» m) _) => n * m
  | some (.SPLAT (.«%» n)) => n
  | some (.ZERO (.«%» n)) => n

/-- 메모리 `x`가 공유 메모리면 그 길이 읽기 -/
def lenActs (sρ : store) (g : frame) (x : memidx) (o : Relaxed.Ord) : List Relaxed.Act :=
  match sharedAddr sρ g x with
  | some a => [.RD o (lenLoc a) (.val (bytesOf sρ a).length) false]
  | none => []

/-- 스레드 스텝 하나가 내는 동작 (instructions.rst의 공유 메모리 규칙과 1:1).
`sρ`: 스냅숏을 넣은 저장소, `s'`: 스텝 뒤 저장소, `g`, `vs`: redex의 프레임과 앞선 값들,
`failed`: `memory.grow`가 실패(-1)했는가. `memory.atomic.wait`/`notify`는 따로 규칙이 있다(`WStep`). -/
def memActs (sρ s' : store) (g : frame) (vs : List instr) (failed : Prop) : instr → List Relaxed.Act
  | .LOAD t lo x ao => acc sρ s' g vs x ao 0 (loadN t lo) (.rd .UNORD) (isInt t) false
  | .STORE t so x ao => acc sρ s' g vs x ao 1 (storeN t so) (.wr .UNORD) (isInt t) false
  | .VLOAD _ lo x ao => acc sρ s' g vs x ao 0 (vloadN lo) (.rd .UNORD) false false
  | .VLOAD_LANE _ (.«%» n) x ao _ => acc sρ s' g vs x ao 1 n (.rd .UNORD) false false
  | .VSTORE _ x ao => acc sρ s' g vs x ao 1 («$vsize» .V128) (.wr .UNORD) false false
  | .VSTORE_LANE _ (.«%» n) x ao _ => acc sρ s' g vs x ao 1 n (.wr .UNORD) false false
  | .«ATOMIC.LOAD» t so x ao =>
    acc sρ s' g vs x ao 0 («$atomsize» (Inn.to_numtype t) so) (.rd .SEQCST) true true
  | .«ATOMIC.STORE» t so x ao =>
    acc sρ s' g vs x ao 1 («$atomsize» (Inn.to_numtype t) so) (.wr .SEQCST) true true
  | .«ATOMIC.RMW» t so _ x ao =>
    acc sρ s' g vs x ao 1 («$atomsize» (Inn.to_numtype t) so) .rmw true true
  | .«ATOMIC.CMPXCHG» t so x ao =>
    let N := «$atomsize» (Inn.to_numtype t) so
    -- 읽은 바이트가 기대값(`c_2`를 `N`비트로 자른 것)과 같으면 읽기-수정-쓰기, 아니면 순차 일관 읽기
    let eq : Bool := match sharedAddr sρ g x, effAddr vs 2 ao, (vs.reverse[1]?).bind constNat with
      | some a, some e, some c2 =>
        slice (bytesOf sρ a) e (N / 8) ==
          «$ibytes_» N («$wrap__» («$size» (Inn.to_numtype t)) N (uN.«%» c2))
      | _, _, _ => false
    acc sρ s' g vs x ao 2 N (cond eq .rmw (.rd .SEQCST)) true true
  | .«MEMORY.SIZE» x => lenActs sρ g x .SEQCST
  | .«MEMORY.GROW» x =>
    match sharedAddr sρ g x with
    | some a =>
      let l := (bytesOf sρ a).length
      let l' := (bytesOf s' a).length
      if failed then [.RD .SEQCST (lenLoc a) (.val l) false]
      else [.RMW (lenLoc a) (.val l) (.val l'),
            .WR .UNORD (dataLoc a l) (bsv (slice (bytesOf s' a) l (l' - l))) false]
    | none => []
  | .«MEMORY.FILL» x => lenActs sρ g x .UNORD
  | .«MEMORY.INIT» x _ => lenActs sρ g x .UNORD
  | .«MEMORY.COPY» x1 x2 =>
    lenActs sρ g x1 .UNORD ++
      (if sharedAddr sρ g x2 = sharedAddr sρ g x1 then [] else lenActs sρ g x2 .UNORD)
  | .«ATOMIC.FENCE» => [.FENCE]
  | _ => []

/-- 공유 메모리 `a`의 스텝 뒤 길이: 이 스텝이 `LEN`을 읽기-수정-쓰기했으면 그 값, 아니면 그대로 -/
def lenAfter (old : store) (acts : List Relaxed.Act) (a : Nat) : Nat :=
  match acts.findSome? (fun
    | .RMW ⟨⟨a', .LEN⟩, _⟩ _ (.val l) => if a' = a then some l else none
    | _ => none) with
  | some l => l
  | none => (bytesOf old a).length

/-- 스텝 뒤 설정의 저장소: 공유 메모리는 내용 없이 길이만 남긴다. -/
def commit (old s' : store) (acts : List Relaxed.Act) : store :=
  { s' with MEMS := s'.MEMS.mapIdx fun a mi =>
      if isShared mi then { mi with BYTES := List.replicate (lenAfter old acts a) (.«%» 0) } else mi }

/-- 인스턴스화가 새로 만든 공유 메모리의 초기화 쓰기 (영역 전체를 한 동작으로) -/
def initActs (old new : store) : List Relaxed.Act :=
  ((List.range new.MEMS.length).drop old.MEMS.length).flatMap fun a =>
    match new.MEMS[a]? with
    | some mi =>
      if isShared mi then
        [.WR .INIT (lenLoc a) (.val mi.BYTES.length) false, .WR .INIT (dataLoc a 0) (bsv mi.BYTES) false]
      else []
    | none => []

/-- 호스트의 공유 메모리 접근: 동작과 스텝 뒤 저장소. 읽은 값과 길이는 추측이고 메모리 모델이 거른다. -/
def SharedAccess (s : store) : Access → List Relaxed.Act → store → Prop
  | .memRead a i bs sc, acts, s' => s' = s ∧ (s.MEMS[a]?).any isShared ∧ (∀ b ∈ bs, byte.wf b) ∧
      ∃ l, i + bs.length ≤ l ∧ acts = [lenRd a l, .RD (ordOf sc) (dataLoc a i) (bsv bs) false]
  | .memWrite a i bs sc, acts, s' => s' = s ∧ (s.MEMS[a]?).any isShared ∧ (∀ b ∈ bs, byte.wf b) ∧
      ∃ l, i + bs.length ≤ l ∧ acts = [lenRd a l, .WR (ordOf sc) (dataLoc a i) (bsv bs) false]
  | .memGrow a n ok, acts, s' => ∃ mi l, s.MEMS[a]? = some mi ∧ isShared mi ∧
      if ok then ∃ mi', «$growmem» { mi with BYTES := List.replicate l (.«%» 0) } n = some (some mi') ∧
        acts = [.RMW (lenLoc a) (.val l) (.val mi'.BYTES.length),
                .WR .UNORD (dataLoc a l) (bsv (mi'.BYTES.drop l)) false] ∧
        s' = setMem s a { mi with BYTES := List.replicate mi'.BYTES.length (.«%» 0) }
      else acts = [.RD .SEQCST (lenLoc a) (.val l) false] ∧ s' = s
  | .memSize a n, acts, s' => s' = s ∧ (s.MEMS[a]?).any isShared ∧
      acts = [.RD .SEQCST (lenLoc a) (.val n) false]
  | _, _, _ => False

/-! ## 스텝 -/

/-- 스텝의 동작: 외부 사건(있으면), 명령 하나의 시작이면 그 부동소수점 연산 수, 스텝 뒤 페이지 수,
메모리 모델에 내는 동작들 -/
structure WAct where
  ev : Option Ev
  flops : Option Nat
  pages : Nat
  mem : List Relaxed.Act := []

/-- 엔진이 `memory.grow`를 실패시켜선 안 되는 자리다: 성장 뒤 크기가 `minPages` 이하이고 성장이 가능하다. -/
def GrowMustSucceed (eb : EngineBounds) (s : store) (f : frame) (is : List instr) : Prop :=
  ∃ g vs x k t n, focus f is = some (g, vs, .«MEMORY.GROW» x, k) ∧
    vs.getLast? = some (.CONST t n) ∧
    ∃ a mi mi', g.MODULE.MEMS[x.1]? = some a ∧ s.MEMS[a]? = some mi ∧
      «$growmem» mi (numNat t n) = some (some mi') ∧ mi'.BYTES.length / 65536 ≤ eb.minPages

/-- 실패한 `memory.grow`의 결과(-1)로 바꾼 명령 목록 -/
def growFailed (f : frame) (is is' : List instr) : Prop :=
  ∃ g vs x k t n m, focus f is = some (g, vs, .«MEMORY.GROW» x, k) ∧
    vs.getLast? = some (.CONST t n) ∧ is' = k (vs.dropLast ++ [.CONST t m]) ∧
    ((t = .I32 ∧ numNat t m = 2 ^ 32 - 1) ∨ (t = .I64 ∧ numNat t m = 2 ^ 64 - 1))

variable (I : Impl) (eb : EngineBounds)

inductive WStep : Cfg → Actor → WAct → Cfg → Prop
  /-- 호스트 `h`가 인스턴스화를 시작한다. 새 인스턴스를 저장소에 더하고 시작 함수를 `h`의 스택에서 돌린다.
  새로 만든 공유 메모리는 초기화 쓰기를 낸다. -/
  | instantiate {c : Cfg} {h : Nat} {xs : List HostExtern} {s1 hn as s2 f is} :
      ¬ c.suspended h → c.hostFree h →
      allocExterns c.st c.hostName (resolve c.mdl xs) = some (s1, hn, as) →
      IInstantiate I s1 c.mdl as = some (mkConfig s2 f is) →
      WStep c (.host h) ⟨some (.instantiate xs), none, pagesOf s2, initActs c.st s2⟩
        { c with st := s2, insts := c.insts ++ [⟨h, .booting, f.MODULE⟩], hostName := hn,
                 stacks := upd c.stacks h (⟨some c.insts.length, f, is, none, none⟩ :: c.stacks h) }
  /-- 링크 실패 (할당이 안 되거나 `$instantiate`가 정의되지 않음) -/
  | linkFail {c : Cfg} {h : Nat} {xs : List HostExtern} :
      ¬ c.suspended h → c.hostFree h →
      (∀ s1 hn as, allocExterns c.st c.hostName (resolve c.mdl xs) = some (s1, hn, as) →
        IInstantiate I s1 c.mdl as = none) →
      WStep c (.host h) ⟨some (.instantiate xs), none, pagesOf c.st, []⟩
        { c with insts := c.insts ++ [⟨h, .linkFailed, emptyInst⟩] }
  | linkFailed {c : Cfg} {i : Nat} {is : InstSt} :
      c.insts[i]? = some is → is.phase = .linkFailed →
      WStep c (.thread is.owner) ⟨some (.instantiateFailed ()), none, pagesOf c.st, []⟩ (c.setPhase i .failed)
  /-- 인스턴스화 실행이 끝났다. -/
  | booted {c : Cfg} {t i : Nat} {f : frame} :
      (c.stacks t).head? = some ⟨some i, f, [], none, none⟩ →
      WStep c (.thread t) ⟨some .instantiated, none, pagesOf c.st, []⟩ ((c.pop t).setPhase i .ready)
  /-- 인스턴스화 실행이 trap이나 잡히지 않은 예외로 끝났다. -/
  | bootFailed {c : Cfg} {t i : Nat} {f : frame} {is : List instr} :
      (c.stacks t).head? = some ⟨some i, f, is, none, none⟩ →
      (is = [.TRAP] ∨ ∃ a, is = [.«REF.EXN_ADDR» a, .THROW_REF]) →
      WStep c (.thread t) ⟨some (.instantiateFailed ()), none, pagesOf c.st, []⟩
        ((c.pop t).setPhase i .failed)
  /-- 호스트가 export를 부른다. -/
  | call {c : Cfg} {h t i : Nat} {mi : moduleinst} {name : String} {args : List val} {e : exportinst} {fa s' f is} :
      c.ready i mi → ¬ c.suspended h →
      c.hostFree t →
      e ∈ mi.EXPORTS → e.NAME = ilName name → e.ADDR = .FUNC fa →
      «$invoke» c.st fa args = some (mkConfig s' f is) →
      WStep c (.host h) ⟨some (.call t i name args), none, pagesOf s', []⟩
        { c with st := s', stacks := upd c.stacks t (⟨none, f, is, none, none⟩ :: c.stacks t) }
  /-- 호스트가 얻은 함수 참조를 부른다. 인자 타입이 맞아야 한다. -/
  | callRef {c : Cfg} {h t fa : Nat} {args : List val} {ts : List valtype} {s' f is} :
      ¬ c.suspended h → c.hostFree t → fa ∈ c.held →
      ParamTypes c.st fa ts → WellTyped c.st args ts →
      «$invoke» c.st fa args = some (mkConfig s' f is) →
      WStep c (.host h) ⟨some (.callRef t fa args), none, pagesOf s', []⟩
        { c with st := s', stacks := upd c.stacks t (⟨none, f, is, none, none⟩ :: c.stacks t) }
  /-- 내부 스텝: 맨 위 활성 기록에 공유 메모리 스냅숏 `ρ`를 가정하고 IL `Step` 한 번.
  공식 threads 규칙이 이 명령에 정한 동작(`memActs`)을 낸다. -/
  | tau {c : Cfg} {t : Nat} {a : Activation} {ρ : Snap} {s' f' is' g vs i k acts} :
      (c.stacks t).head? = some a → a.wait = none → a.waitx = none →
      IStep I noHost (mkConfig (withSnap c.st ρ) a.frame a.instrs) (mkConfig s' f' is') →
      (GrowMustSucceed eb (withSnap c.st ρ) a.frame a.instrs → ¬ growFailed a.frame a.instrs is') →
      focus a.frame a.instrs = some (g, vs, i, k) →
      acts = memActs (withSnap c.st ρ) s' g vs (growFailed a.frame a.instrs is') i →
      WStep c (.thread t) ⟨none, some (flopsOf i), pagesOf (commit c.st s' acts), acts⟩
        (c.setTop t (commit c.st s' acts) { a with frame := f', instrs := is' })
  /-- 스택 고갈: 프레임 깊이가 `minDepth` 이상일 때 깊이를 늘리는 스텝 대신 trap -/
  | exhaust {c : Cfg} {t : Nat} {a : Activation} {s' f' is'} :
      (c.stacks t).head? = some a → a.wait = none → a.waitx = none →
      eb.minDepth ≤ depth a.instrs + (c.stacks t).length →
      IStep I noHost (mkConfig c.st a.frame a.instrs) (mkConfig s' f' is') →
      depth a.instrs < depth is' →
      WStep c (.thread t) ⟨none, some 0, pagesOf c.st, []⟩
        (c.setTop t c.st { a with instrs := [.TRAP] })
  /-- 공유 메모리의 `memory.atomic.notify`: 경계 밖이거나 정렬되지 않으면 trap -/
  | notifyTrap {c : Cfg} {t : Nat} {a : Activation} {g vs vs0 x ao k} {aty : numtype} {i kk}
      {ma n : Nat} :
      (c.stacks t).head? = some a → a.wait = none → a.waitx = none →
      focus a.frame a.instrs = some (g, vs, .«MEMORY.ATOMIC.NOTIFY» x ao, k) →
      vs = vs0 ++ [.CONST aty i, .CONST .I32 kk] → sharedAddr c.st g x = some ma →
      (numNat aty i + uNval ao.OFFSET + 4 > n ∨ (numNat aty i + uNval ao.OFFSET) % 4 ≠ 0) →
      WStep c (.thread t) ⟨none, some 0, pagesOf c.st, [lenRd ma n]⟩
        (c.setTop t c.st { a with instrs := k (vs0 ++ [.TRAP]) })
  /-- 공유 메모리의 `memory.atomic.notify`: 기다리는 스레드 `j`개(`j ≤ k`)를 깨우고 `j`를 돌려준다.
  몇 개를 깨울 수 있는지는 메모리 모델의 대기 큐 규칙이 정한다. -/
  | notify {c : Cfg} {t : Nat} {a : Activation} {g vs vs0 x ao k} {aty : numtype} {i kk}
      {ma n j : Nat} :
      (c.stacks t).head? = some a → a.wait = none → a.waitx = none →
      focus a.frame a.instrs = some (g, vs, .«MEMORY.ATOMIC.NOTIFY» x ao, k) →
      vs = vs0 ++ [.CONST aty i, .CONST .I32 kk] → sharedAddr c.st g x = some ma →
      numNat aty i + uNval ao.OFFSET + 4 ≤ n → (numNat aty i + uNval ao.OFFSET) % 4 = 0 →
      j ≤ numNat .I32 kk →
      WStep c (.thread t)
        ⟨none, some 0, pagesOf c.st,
          [lenRd ma n, .NOTIFY (dataLoc ma (numNat aty i + uNval ao.OFFSET)) j (numNat .I32 kk)]⟩
        (c.setTop t c.st { a with instrs := k (vs0 ++ [.CONST .I32 (mkuN 32 j)]) })
  /-- 공유 메모리의 `memory.atomic.wait`: 경계 밖이거나 정렬되지 않으면 trap -/
  | waitTrap {c : Cfg} {t : Nat} {a : Activation} {g vs vs0 x ao k} {nt : Inn} {aty : numtype}
      {i cv kt} {ma n : Nat} :
      (c.stacks t).head? = some a → a.wait = none → a.waitx = none →
      focus a.frame a.instrs = some (g, vs, .«MEMORY.ATOMIC.WAIT» nt x ao, k) →
      vs = vs0 ++ [.CONST aty i, .CONST (Inn.to_numtype nt) cv, .CONST .I64 kt] →
      sharedAddr c.st g x = some ma →
      (numNat aty i + uNval ao.OFFSET + «$size» (Inn.to_numtype nt) / 8 > n ∨
        (numNat aty i + uNval ao.OFFSET) % («$size» (Inn.to_numtype nt) / 8) ≠ 0) →
      WStep c (.thread t) ⟨none, some 0, pagesOf c.st, [lenRd ma n]⟩
        (c.setTop t c.st { a with instrs := k (vs0 ++ [.TRAP]) })
  /-- 공유 메모리의 `memory.atomic.wait`: 읽은 값이 기대값과 같으면 대기 큐에 들어가 멈춘다 (`WAITX`). -/
  | waitSuspend {c : Cfg} {t : Nat} {a : Activation} {g vs vs0 x ao k} {nt : Inn} {aty : numtype}
      {i cv kt} {ma n : Nat} :
      (c.stacks t).head? = some a → a.wait = none → a.waitx = none →
      focus a.frame a.instrs = some (g, vs, .«MEMORY.ATOMIC.WAIT» nt x ao, k) →
      vs = vs0 ++ [.CONST aty i, .CONST (Inn.to_numtype nt) cv, .CONST .I64 kt] →
      sharedAddr c.st g x = some ma →
      numNat aty i + uNval ao.OFFSET + «$size» (Inn.to_numtype nt) / 8 ≤ n →
      (numNat aty i + uNval ao.OFFSET) % («$size» (Inn.to_numtype nt) / 8) = 0 →
      WStep c (.thread t)
        ⟨none, some 0, pagesOf c.st,
          [lenRd ma n,
           .RD .SEQCST (dataLoc ma (numNat aty i + uNval ao.OFFSET))
             (bsv («$ibytes_» («$size» (Inn.to_numtype nt)) (uN.«%» (numNat _ cv)))) false,
           .WAIT (dataLoc ma (numNat aty i + uNval ao.OFFSET))
             ((«$signed_» 64 (numNat .I64 kt)).getD 0)]⟩
        (c.setTop t c.st { a with
          waitx := some (dataLoc ma (numNat aty i + uNval ao.OFFSET),
                         ((«$signed_» 64 (numNat .I64 kt)).getD 0), fun r => k (vs0 ++ r)) })
  /-- 공유 메모리의 `memory.atomic.wait`: 읽은 값이 기대값과 다르면 1을 돌려준다. -/
  | waitNotEqual {c : Cfg} {t : Nat} {a : Activation} {g vs vs0 x ao k} {nt : Inn} {aty : numtype}
      {i cv kt} {ma n : Nat} {bs : List byte} :
      (c.stacks t).head? = some a → a.wait = none → a.waitx = none →
      focus a.frame a.instrs = some (g, vs, .«MEMORY.ATOMIC.WAIT» nt x ao, k) →
      vs = vs0 ++ [.CONST aty i, .CONST (Inn.to_numtype nt) cv, .CONST .I64 kt] →
      sharedAddr c.st g x = some ma →
      numNat aty i + uNval ao.OFFSET + «$size» (Inn.to_numtype nt) / 8 ≤ n →
      (numNat aty i + uNval ao.OFFSET) % («$size» (Inn.to_numtype nt) / 8) = 0 →
      bs.length = «$size» (Inn.to_numtype nt) / 8 → (∀ b ∈ bs, byte.wf b) →
      bs ≠ «$ibytes_» («$size» (Inn.to_numtype nt)) (uN.«%» (numNat _ cv)) →
      WStep c (.thread t)
        ⟨none, some 0, pagesOf c.st,
          [lenRd ma n, .RD .SEQCST (dataLoc ma (numNat aty i + uNval ao.OFFSET)) (bsv bs) false]⟩
        (c.setTop t c.st { a with instrs := k (vs0 ++ [.CONST .I32 (mkuN 32 1)]) })
  /-- 멈춘 스레드가 `notify`로 깨어나 0을 돌려준다 (`WOKEN`). -/
  | woken {c : Cfg} {t : Nat} {a : Activation} {l : Relaxed.Loc} {tm : Int} {r} :
      (c.stacks t).head? = some a → a.waitx = some (l, tm, r) →
      WStep c (.thread t) ⟨none, none, pagesOf c.st, [.WOKEN l]⟩
        (c.setTop t c.st { a with instrs := r [.CONST .I32 (mkuN 32 0)], waitx := none })
  /-- 제한 시간이 있는 대기가 끝나 2를 돌려준다 (`TIMEOUT`). -/
  | timeout {c : Cfg} {t : Nat} {a : Activation} {l : Relaxed.Loc} {tm : Int} {r} :
      (c.stacks t).head? = some a → a.waitx = some (l, tm, r) → 0 ≤ tm →
      WStep c (.thread t) ⟨none, none, pagesOf c.st, [.TIMEOUT l]⟩
        (c.setTop t c.st { a with instrs := r [.CONST .I32 (mkuN 32 2)], waitx := none })
  /-- export 호출이 값을 돌려준다. -/
  | ret {c : Cfg} {t : Nat} {a : Activation} {vs : List val} :
      (c.stacks t).head? = some a → a.boot = none → a.wait = none → a.waitx = none →
      valsOf a.instrs = some vs →
      WStep c (.thread t) ⟨some (.ret t vs), none, pagesOf c.st, []⟩ ((c.pop t).learn vs)
  | trap {c : Cfg} {t : Nat} {a : Activation} :
      (c.stacks t).head? = some a → a.boot = none → a.wait = none → a.waitx = none →
      a.instrs = [.TRAP] →
      WStep c (.thread t) ⟨some (.trap t ()), none, pagesOf c.st, []⟩ (c.pop t)
  | exn {c : Cfg} {t : Nat} {a : Activation} {ea : Nat} {x : exninst} :
      (c.stacks t).head? = some a → a.boot = none → a.wait = none → a.waitx = none →
      a.instrs = [.«REF.EXN_ADDR» ea, .THROW_REF] → c.st.EXNS[ea]? = some x →
      WStep c (.thread t) ⟨some (.exn t (.addr (.TAG x.TAG)) x.FIELDS), none, pagesOf c.st, []⟩ ((c.pop t).learn x.FIELDS)
  /-- 활성 기록이 호스트 함수를 부른다. -/
  | importCall {c : Cfg} {t : Nat} {a : Activation} {fa : Nat} {args : List val} {name : String} :
      (c.stacks t).head? = some a → a.wait = none → a.waitx = none →
      CallingHost I c.st a.frame a.instrs fa args →
      c.hostName fa = some name →
      WStep c (.thread t) ⟨some (.importCall t name args), none, pagesOf c.st, []⟩
        ((c.setTop t c.st { a with wait := some (fa, args) }).learn args)
  /-- 호스트가 import 호출에 값을 돌려준다. -/
  | importRet {c : Cfg} {h t : Nat} {a : Activation} {fa : Nat} {args vs : List val} {ts s' f' is'} :
      ¬ c.suspended h →
      (c.stacks t).head? = some a → a.wait = some (fa, args) →
      ResultTypes c.st fa ts → WellTyped c.st vs ts →
      IStep I (respond fa c.st args c.st (._VALS vs)) (mkConfig c.st a.frame a.instrs)
        (mkConfig s' f' is') →
      WStep c (.host h) ⟨some (.importRet t vs), none, pagesOf s', []⟩
        (c.setTop t s' { a with frame := f', instrs := is', wait := none })
  /-- 호스트가 import 호출에서 예외를 던진다. -/
  | importExn {c : Cfg} {h t : Nat} {a : Activation} {fa : Nat} {args vs : List val} {ta : Nat}
      {ti : taginst} {ts s' f' is'} :
      ¬ c.suspended h →
      (c.stacks t).head? = some a → a.wait = some (fa, args) →
      c.st.TAGS[ta]? = some ti →
      (∃ dt, «$as_deftype» ti.TYPE = some dt ∧ Expand dt (.«FUNC%->%» (.«%» ts) (.«%» []))) → WellTyped c.st vs ts →
      IStep I (respond fa c.st args
          { c.st with EXNS := c.st.EXNS ++ [⟨ta, vs⟩] }
          (.«(REF.EXN_ADDR%)THROW_REF» c.st.EXNS.length))
        (mkConfig c.st a.frame a.instrs) (mkConfig s' f' is') →
      WStep c (.host h) ⟨some (.importExn t (.addr (.TAG ta)) vs), none, pagesOf s', []⟩
        (c.setTop t s' { a with frame := f', instrs := is', wait := none })
  /-- 호스트가 공유되지 않는 상태에 접근한다. WASM 코드가 돌고 있지 않을 때만. -/
  | access {c : Cfg} {h : Nat} {x : Access} {s' : store} :
      ¬ c.suspended h → c.idle → HostAccess c.st x s' →
      WStep c (.host h) ⟨some (.access h x), none, pagesOf s', []⟩ { c with st := s', held := x.learned ++ c.held }
  /-- 호스트가 공유 메모리에 접근한다. 언제든 (메모리 모델 안의 외부 스레드). -/
  | accessShared {c : Cfg} {h : Nat} {x : Access} {acts : List Relaxed.Act} {s' : store} :
      ¬ c.suspended h → SharedAccess c.st x acts s' →
      WStep c (.host h) ⟨some (.access h x), none, pagesOf s', acts⟩ { c with st := s' }
  /-- 호스트가 인스턴스를 끝낸다. -/
  | terminate {c : Cfg} {h : Nat} :
      ¬ c.suspended h →
      WStep c (.host h) ⟨some .terminate, none, pagesOf c.st, []⟩ c

/-! ## 메모리 모델 (design.md 8.3) -/

/-- 주체의 번호. 호스트 `h`와 WASM 스레드 `h`는 같은 OS 스레드다. -/
def actorNum : Actor → Nat
  | .thread t => t
  | .host h => h

/-- 사건이 가리키는 WASM 스레드. 인스턴스화 실행은 인스턴스화를 부른 호스트 스레드에서 돈다. -/
def evTid : Ev → Option Nat
  | .call t _ _ _ | .callRef t _ _ | .ret t _ | .trap t _ | .exn t _ _ | .importCall t _ _ | .importRet t _
  | .importExn t _ _ => some t
  | _ => none

/-- 스텝이 속한 스레드들: 주체와, 사건이 가리키는 스레드 -/
def agents (x : Actor × WAct) : List Nat :=
  actorNum x.1 :: (x.2.ev.bind evTid).toList

/-- 두 스텝이 같은 스레드에 속한다 (프로그램 순서로 이어진다). -/
def Linked (x y : Actor × WAct) : Prop := ∃ n ∈ agents x, n ∈ agents y

/-- `j`번째 스텝 앞에서 같은 스레드에 속한 마지막 스텝 -/
def prevStep (acts : Nat → Option (Actor × WAct)) (j : Nat) : Option Nat :=
  (List.range j).reverse.find? fun i =>
    decide (∃ x y, acts i = some x ∧ acts j = some y ∧ Linked x y)

/-- 실행을 공식 모델의 트레이스로: `i`번째 스텝은 시간 `i + 1`의 사건이고,
`time_p`는 같은 스레드의 바로 앞 스텝의 시간이다(없으면 0). -/
def trace (acts : Nat → Option (Actor × WAct)) : Relaxed.Trace := fun n =>
  (acts n).map fun x => ⟨x.2.mem, ((prevStep acts n).map (· + 1)).getD 0, n + 1⟩

/-- 순차 일관 동작이 있는 스텝 -/
def HasSC (o : Option (Actor × WAct)) : Prop :=
  ∃ x, o = some x ∧ ∃ a ∈ x.2.mem, Relaxed.ord? a = some .SEQCST

/-- threads의 메모리 모델: 증인은 happens-before이고, 공식 공리(`Relaxed.consistent`)와
프로그램 순서(같은 스레드의 스텝은 hb로 이어짐, 공식 전역 규칙의 `h ≺hb h'`)를 만족한다. 공식 공리에 둘을 더한다.
- **앞선 쓰기에서만 읽는다.** 읽기마다 공급 쓰기를 나열에서 앞선 것으로 고를 수 있다. 공식 모델은 같은 스레드에서
  뒤에 오는 쓰기를 먼저 읽는 것(load buffering)과 그 의존 고리로 생기는 허공 값을 허락하고, 그러면 레이스 없는
  SC 실행만 보는 논리가 건전하지 않다. 실제 하드웨어에서 이 조건은 공유 메모리 적재가 프로그램 순서상 뒤의 저장보다
  먼저 끝난다는 뜻이다(x86-64는 그대로, AArch64는 엔진이 `LDAPR`이나 제어 의존으로 지키고 9절이 대조한다.
  호스트의 공유 메모리 접근도 같다).
- **외부 인과.** 호스트의 스텝은 앞선 모든 외부 사건 뒤에 hb로 온다. 바깥 세계는 기록 전체를 보고
  다음 사건을 정하므로(`Env.world.allows`), 앞선 사건을 안 뒤의 동작이기 때문이다. 앞선 사건에 기대지 않는
  실제 동작은 나열에서 그 사건 앞에 두면 된다. -/
def threadsMem : MemModel (Actor × WAct) where
  Witness := Relaxed.HB
  consistent acts w := Relaxed.consistent w (trace acts) ∧
    (∀ i j x y, i < j → acts i = some x → acts j = some y → Linked x y → w.rel (i + 1) (j + 1)) ∧
    (∀ r eR, Relaxed.readingIn (trace acts) r eR →
      ∃ eWs, Relaxed.readseachfrom w (trace acts) r eR eWs ∧ ∀ eW ∈ eWs, Relaxed.time eW < Relaxed.time eR) ∧
    ∀ i j x y h, i < j → acts i = some x → acts j = some (.host h, y) → x.2.ev.isSome →
      w.rel (i + 1) (j + 1)
  hb acts w i j := (acts i).isSome ∧ (acts j).isSome ∧ w.rel (i + 1) (j + 1)
  sc acts _ i j := i < j ∧ HasSC (acts i) ∧ HasSC (acts j)

/-! ## 의미론의 자리에 넣기 -/

/-- WASM 3.0 + threads 의미론 (구현 매개변수 `I`를 정한 것).
`memory.atomic.wait`로 멈춘 스레드는 실행 가능하지 않다(깨어남은 메모리 모델이 정한다). -/
def sem (I : Impl) : Sem where
  Module := module
  decode b m := Bmodule (b.map (·.toNat)) m
  valid m := ∃ mt, Module_ok m mt
  Val := val
  Extern := HostExtern
  Access := Access
  TrapKind := Unit
  Config := Cfg
  Act := WAct
  init := Cfg.init
  step eb c a x c' := WStep I eb c a x c'
  enabled eb c t := ¬ c.suspended t ∧ ∃ x c', WStep I eb c (.thread t) x c'
  event x := x.ev
  cost x := x.flops
  pages x := some x.pages
  mem := threadsMem

end

/-- 최종 정리의 문장: 명세가 구현에 맡긴 모든 선택에 대해 `Verified`가 성립한다. -/
def Verified (b : Bytes) (s : (I : Impl) → Jeongbon.Spec (sem I)) : Prop :=
  ∀ I, Jeongbon.Verified (sem I) b (s I)

end Jeongbon.Wasm
