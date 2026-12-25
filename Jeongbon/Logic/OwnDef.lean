import Jeongbon.Logic.FuncsKeep

/-!
# "자기 것": 인스턴스 하나가 닿는 부분 (무신뢰, design.md 8.12 스레드마다의 인스턴스)

스레드마다 인스턴스를 따로 만들면 저장소에는 여러 인스턴스의 전역·표가 함께 있다. 인스턴스 `mi`의 코드는
`mi`가 가리키는 주소만 본다. `Own mi s f l`: 저장소의 `mi` 부분, 프레임, 명령 목록의 함수 참조가 모두 `mi`의
함수이고, 프레임의 모듈이 `mi` 안에 있고, 할당하는 GC·예외 명령이 없다.
-/

namespace Jeongbon.Logic
open Jeongbon.Wasm

/-- 모듈 `m`이 가리키는 주소가 모두 `mi`의 것이다 -/
structure SubM (m mi : moduleinst) : Prop where
  funcs : ∀ a ∈ m.FUNCS, a ∈ mi.FUNCS
  globals : ∀ a ∈ m.GLOBALS, a ∈ mi.GLOBALS
  tables : ∀ a ∈ m.TABLES, a ∈ mi.TABLES
  elems : ∀ a ∈ m.ELEMS, a ∈ mi.ELEMS
  datas : ∀ a ∈ m.DATAS, a ∈ mi.DATAS
  tags : ∀ a ∈ m.TAGS, a ∈ mi.TAGS

theorem SubM.refl (m : moduleinst) : SubM m m := ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h⟩

/-- 참조가 자기 함수이거나 저장소를 안 가리킨다 -/
def ownR (mi : moduleinst) : ref → Prop
  | .«REF.FUNC_ADDR» a => a ∈ mi.FUNCS
  | .«REF.STRUCT_ADDR» _ => False
  | .«REF.ARRAY_ADDR» _ => False
  | .«REF.EXN_ADDR» _ => False
  | .«REF.EXTERN» r => ownR mi r
  | _ => True
termination_by structural x => x

def ownV (mi : moduleinst) : val → Prop
  | .«REF.FUNC_ADDR» a => a ∈ mi.FUNCS
  | .«REF.STRUCT_ADDR» _ => False
  | .«REF.ARRAY_ADDR» _ => False
  | .«REF.EXN_ADDR» _ => False
  | .«REF.EXTERN» r => ownR mi r
  | _ => True

def OwnF (mi : moduleinst) (f : frame) : Prop :=
  SubM f.MODULE mi ∧ ∀ v, some v ∈ f.LOCALS → ownV mi v

mutual
def ownI (mi : moduleinst) : instr → Prop
  | .BLOCK _ b => ownB mi b
  | .LOOP _ b => ownB mi b
  | .«IF%%ELSE%» _ a b => ownB mi a ∧ ownB mi b
  | .TRY_TABLE _ _ b => ownB mi b
  | .«LABEL_%{%}%» _ c b => ownB mi c ∧ ownB mi b
  | .«HANDLER_%{%}%» _ _ b => ownB mi b
  | .«FRAME_%{%}%» _ f b => OwnF mi f ∧ ownB mi b
  | .«REF.FUNC_ADDR» a => a ∈ mi.FUNCS
  | .«REF.STRUCT_ADDR» _ => False
  | .«REF.ARRAY_ADDR» _ => False
  | .«REF.EXN_ADDR» _ => False
  | .«REF.EXTERN» r => ownR mi r
  | .«STRUCT.NEW» _ => False
  | .«STRUCT.NEW_DEFAULT» _ => False
  | .«ARRAY.NEW» _ => False
  | .«ARRAY.NEW_DEFAULT» _ => False
  | .«ARRAY.NEW_FIXED» _ _ => False
  | .«ARRAY.NEW_DATA» _ _ => False
  | .«ARRAY.NEW_ELEM» _ _ => False
  | .THROW _ => False
  | _ => True
termination_by structural x => x
def ownB (mi : moduleinst) : List instr → Prop
  | [] => True
  | i :: r => ownI mi i ∧ ownB mi r
termination_by structural x => x
end

/-- 저장소의 `mi` 부분이 자기 것만 가리킨다 -/
structure OwnS (mi : moduleinst) (s : store) : Prop where
  funcs : ∀ a ∈ mi.FUNCS, ∀ fi, s.FUNCS[a]? = some fi → SubM fi.MODULE mi ∧
    ∀ x t b, fi.CODE = .FUNC x t b → ownB mi b
  globals : ∀ a ∈ mi.GLOBALS, ∀ g, s.GLOBALS[a]? = some g → ownV mi g.VALUE
  tables : ∀ a ∈ mi.TABLES, ∀ g, s.TABLES[a]? = some g → ∀ r ∈ g.REFS, ownR mi r
  elems : ∀ a ∈ mi.ELEMS, ∀ g, s.ELEMS[a]? = some g → ∀ r ∈ g.REFS, ownR mi r

def OwnC (mi : moduleinst) : config → Prop
  | .«%;%» (.«%;%» s f) l => OwnS mi s ∧ OwnF mi f ∧ ownB mi l

section
variable {mi : moduleinst}

theorem ownB_iff {l : List instr} : ownB mi l ↔ ∀ i ∈ l, ownI mi i := by
  induction l with
  | nil => simp [ownB]
  | cons i r ih => simp [ownB, ih]

@[simp] theorem ownB_nil : ownB mi [] ↔ True := by simp [ownB]
@[simp] theorem ownB_cons {i : instr} {r : List instr} : ownB mi (i :: r) ↔ ownI mi i ∧ ownB mi r := by simp [ownB]
@[simp] theorem ownB_append {a b : List instr} : ownB mi (a ++ b) ↔ ownB mi a ∧ ownB mi b := by
  simp only [ownB_iff, List.mem_append]
  exact ⟨fun h => ⟨fun i hi => h i (.inl hi), fun i hi => h i (.inr hi)⟩, fun h i hi => hi.elim (h.1 i) (h.2 i)⟩
@[simp] theorem ownI_val {v : val} : ownI mi v.to_instr ↔ ownV mi v := by cases v <;> simp [val.to_instr, ownI, ownV]
@[simp] theorem ownI_ref {v : ref} : ownI mi v.to_instr ↔ ownR mi v := by cases v <;> simp [ref.to_instr, ownI, ownR]
@[simp] theorem ownB_vals {vs : List val} : ownB mi (vs.map val.to_instr) ↔ ∀ v ∈ vs, ownV mi v := by
  simp [ownB_iff]
@[simp] theorem ownB_refs {vs : List ref} : ownB mi (vs.map ref.to_instr) ↔ ∀ v ∈ vs, ownR mi v := by
  simp [ownB_iff]
end

end Jeongbon.Logic
