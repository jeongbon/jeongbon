import Jeongbon.Rules.Tab

/-!
# 힙(예외·구조체·배열 인스턴스)만 바꾼 저장소 (무신뢰, design.md 8.8)

`throw`, `struct.*`, `array.*`는 저장소의 `EXNS`, `STRUCTS`, `ARRAYS`만 바꾼다. 결과를 모두 `sheap S st ar ex` 하나로 적으면
메모리·전역·표에 관한 사실은 아래 정리들로 한꺼번에 지나간다.
-/

namespace Jeongbon.Rules
open Jeongbon.Wasm Jeongbon.Logic

def sheap (S : store) (st : List structinst) (ar : List arrayinst) (ex : List exninst) : store :=
  { S with STRUCTS := st, ARRAYS := ar, EXNS := ex }

variable (S : store) (st st' : List structinst) (ar ar' : List arrayinst) (ex ex' : List exninst) (m : moduleinst) (x : idx)

@[wpe_ld, wpe_keep] theorem sheap_FUNCS : (sheap S st ar ex).FUNCS = S.FUNCS := rfl
@[wpe_ld, wpe_keep] theorem sheap_STRUCTS : (sheap S st ar ex).STRUCTS = st := rfl
@[wpe_ld, wpe_keep] theorem sheap_ARRAYS : (sheap S st ar ex).ARRAYS = ar := rfl
@[wpe_ld, wpe_keep] theorem sheap_EXNS : (sheap S st ar ex).EXNS = ex := rfl
@[wpe_ld, wpe_keep] theorem sheap_sheap : sheap (sheap S st ar ex) st' ar' ex' = sheap S st' ar' ex' := rfl
@[wpe_ld, wpe_keep] theorem sheap_smbytes : smbytes (sheap S st ar ex) m x = smbytes S m x := rfl
@[wpe_ld, wpe_keep] theorem sheap_sld32 (e : Nat) : sld32 (sheap S st ar ex) m x e = sld32 S m x e := rfl
@[wpe_ld, wpe_keep] theorem sheap_sld (k e : Nat) : sld k (sheap S st ar ex) m x e = sld k S m x e := rfl
@[wpe_ld, wpe_keep] theorem sheap_sgval : sgval (sheap S st ar ex) m x = sgval S m x := rfl
@[wpe_ld, wpe_keep] theorem sheap_stable : stable (sheap S st ar ex) m x = stable S m x := rfl
@[wpe_ld, wpe_keep] theorem sheap_stlen : stlen (sheap S st ar ex) m x = stlen S m x := rfl
@[wpe_ld, wpe_keep] theorem sheap_sref (i : Nat) : sref (sheap S st ar ex) m x i = sref S m x i := rfl
@[wpe_ld, wpe_keep] theorem sheap_serefs : serefs (sheap S st ar ex) m x = serefs S m x := rfl
@[wpe_ld, wpe_keep] theorem sheap_sdbytes : sdbytes (sheap S st ar ex) m x = sdbytes S m x := rfl
@[wpe_ld, wpe_keep] theorem sheap_memOk : MemOk (sheap S st ar ex) m x ↔ MemOk S m x := Iff.rfl
@[wpe_ld, wpe_keep] theorem sheap_tabOk : TabOk (sheap S st ar ex) m x ↔ TabOk S m x := Iff.rfl
@[wpe_ld, wpe_keep] theorem sheap_elemOk : ElemOk (sheap S st ar ex) m x ↔ ElemOk S m x := Iff.rfl
@[wpe_ld, wpe_keep] theorem sheap_dataOk : DataOk (sheap S st ar ex) m x ↔ DataOk S m x := Iff.rfl

theorem smemSet_heap (ea : Nat) (bs : List byte) : (smemSet S m x ea bs).STRUCTS = S.STRUCTS ∧
    (smemSet S m x ea bs).ARRAYS = S.ARRAYS ∧ (smemSet S m x ea bs).EXNS = S.EXNS := by
  unfold smemSet; split
  · split <;> simp
  · simp
theorem sgSet_heap (v : val) : (sgSet S m x v).STRUCTS = S.STRUCTS ∧
    (sgSet S m x v).ARRAYS = S.ARRAYS ∧ (sgSet S m x v).EXNS = S.EXNS := by
  unfold sgSet; split
  · split <;> simp
  · simp
@[wpe_ld, wpe_keep] theorem smemSet_STRUCTS (ea : Nat) (bs : List byte) : (smemSet S m x ea bs).STRUCTS = S.STRUCTS := (smemSet_heap ..).1
@[wpe_ld, wpe_keep] theorem smemSet_ARRAYS (ea : Nat) (bs : List byte) : (smemSet S m x ea bs).ARRAYS = S.ARRAYS := (smemSet_heap ..).2.1
@[wpe_ld, wpe_keep] theorem smemSet_EXNS (ea : Nat) (bs : List byte) : (smemSet S m x ea bs).EXNS = S.EXNS := (smemSet_heap ..).2.2
@[wpe_ld, wpe_keep] theorem sgSet_STRUCTS (v : val) : (sgSet S m x v).STRUCTS = S.STRUCTS := (sgSet_heap ..).1
@[wpe_ld, wpe_keep] theorem sgSet_ARRAYS (v : val) : (sgSet S m x v).ARRAYS = S.ARRAYS := (sgSet_heap ..).2.1
@[wpe_ld, wpe_keep] theorem sgSet_EXNS (v : val) : (sgSet S m x v).EXNS = S.EXNS := (sgSet_heap ..).2.2

variable {S st ar ex m x}

/-- 새 원소는 목록의 끝에 있다 -/
theorem get_new {α : Type _} (l : List α) (e : α) : (l ++ [e])[l.length]? = some e := by simp

theorem sheap_wf (h : store.wf S) (h1 : ∀ s ∈ st, structinst.wf s) (h2 : ∀ a ∈ ar, arrayinst.wf a) (h3 : ∀ e ∈ ex, exninst.wf e) :
    store.wf (sheap S st ar ex) := by
  cases h with
  | mk a b c d e f g i j k =>
    unfold sheap
    constructor <;> assumption

theorem store_heap_wf (h : store.wf S) : (∀ s ∈ S.STRUCTS, structinst.wf s) ∧ (∀ a ∈ S.ARRAYS, arrayinst.wf a) ∧ (∀ e ∈ S.EXNS, exninst.wf e) := by
  cases h with
  | mk a b c d e f g i j k => exact ⟨by assumption, by assumption, by assumption⟩

end Jeongbon.Rules
