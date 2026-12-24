import Jeongbon.Logic.MemMono
import Jeongbon.Logic.NoShared

/-!
# IL 스텝은 공유 메모리를 만들지 않는다 (무신뢰, design.md 단계 6 일반 조립)

메모리를 바꾸는 스텝은 바이트 쓰기(`$with_mem`)와 늘리기(`$growmem`)뿐이고 둘 다 메모리 타입의 공유 표시를
그대로 둔다. 그래서 공유 메모리가 없는 저장소는 스텝 뒤에도 그렇다(`step_noShared`). 증명 틀은
`step_memLe'`(MemMono)와 같다.
-/

namespace Jeongbon.Logic

open Jeongbon.Wasm Jeongbon.Wasm.ScDrf Jeongbon.Logic.Conc

/-- 스텝 전후의 성질: 공유 메모리가 없으면 뒤에도 없다 -/
def NSKeep (s s' : store) : Prop := NoShared s → NoShared s'

theorem nsKeep_refl (s : store) : NSKeep s s := id

theorem nsKeep_eq {s s' : store} (h : s'.MEMS = s.MEMS) : NSKeep s s' := by
  intro hn mi hm; rw [h] at hm; exact hn mi hm

theorem nsKeep_modify {s : store} {i : Nat} {f : meminst → Option meminst} {ms : List meminst}
    (h : listModify s.MEMS i f = some ms)
    (hf : ∀ x y, s.MEMS[i]? = some x → f x = some y → isShared y = isShared x) :
    NSKeep s { s with MEMS := ms } := by
  unfold listModify at h
  split at h
  · simp at h
  · rename_i x hx
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨y, hy, rfl⟩ := h
    intro hn mi hm
    rcases List.mem_iff_getElem?.mp hm with ⟨a, ha⟩
    by_cases e : a = i
    · subst e
      have hlt := (List.getElem?_eq_some_iff.mp hx).1
      rw [List.getElem?_set_self hlt] at ha
      cases ha
      rw [hf _ _ hx hy]
      exact hn x (List.mem_of_getElem? hx)
    · rw [List.getElem?_set_ne (Ne.symm e)] at ha
      exact hn mi (List.mem_of_getElem? ha)

theorem growmem_shared {mi mi' : meminst} {n : Nat} (h : «$growmem» mi n = some (some mi')) :
    isShared mi' = isShared mi := by
  unfold «$growmem» at h
  simp only at h
  split at h
  · simp at h
  · rename_i v hv
    subst h
    unfold guessC at hv
    split at hv
    · rename_i hex
      have hs := Classical.choose_spec hex
      simp only [Option.some.injEq] at hv
      rw [hv] at hs
      obtain ⟨g, -, hk⟩ := hs
      obtain ⟨m3, at', i, j, sh, bs, i'⟩ := g
      simp only at hk
      repeat' (first | (simp at hk; done) | split at hk)
      simp only [Option.some.injEq] at hk; subst hk; subst_vars
      simp only [bind, Option.bind_eq_some_iff, Option.some.injEq] at *
      destr
      have e1 := decEq' (a := mi) ‹_›
      have e2 := decEq' (a := m3) ‹_›
      subst e1 e2
      cases sh <;> rfl
    · split at hv <;> simp at hv

section
variable {z z' : state} {l l' : List instr}

macro "same_mems_ns " d:ident : tactic => `(tactic| (
  apply nsKeep_eq; cases z
  simp only [$d:ident, Option.bind_eq_some_iff, bind, Option.some.injEq] at *
  destr; subst_vars; simp [cstore, «$sof», «$store», «$fof», «$frame»]))

theorem ns_local {x v} (h : «$with_local» z x v = some z') :
    NSKeep (cstore (.«%;%» z l)) (cstore (.«%;%» z' l')) := by same_mems_ns «$with_local»
theorem ns_global {x v} (h : «$with_global» z x v = some z') :
    NSKeep (cstore (.«%;%» z l)) (cstore (.«%;%» z' l')) := by same_mems_ns «$with_global»
theorem ns_table {x i v} (h : «$with_table» z x i v = some z') :
    NSKeep (cstore (.«%;%» z l)) (cstore (.«%;%» z' l')) := by same_mems_ns «$with_table»
theorem ns_tableinst {x v} (h : «$with_tableinst» z x v = some z') :
    NSKeep (cstore (.«%;%» z l)) (cstore (.«%;%» z' l')) := by same_mems_ns «$with_tableinst»
theorem ns_elem {x v} (h : «$with_elem» z x v = some z') :
    NSKeep (cstore (.«%;%» z l)) (cstore (.«%;%» z' l')) := by same_mems_ns «$with_elem»
theorem ns_data {x v} (h : «$with_data» z x v = some z') :
    NSKeep (cstore (.«%;%» z l)) (cstore (.«%;%» z' l')) := by same_mems_ns «$with_data»
theorem ns_struct {x i v} (h : «$with_struct» z x i v = some z') :
    NSKeep (cstore (.«%;%» z l)) (cstore (.«%;%» z' l')) := by same_mems_ns «$with_struct»
theorem ns_array {x i v} (h : «$with_array» z x i v = some z') :
    NSKeep (cstore (.«%;%» z l)) (cstore (.«%;%» z' l')) := by same_mems_ns «$with_array»

theorem ns_mem {x i j bs} (h : «$with_mem» z x i j bs = some z') :
    NSKeep (cstore (.«%;%» z l)) (cstore (.«%;%» z' l')) := by
  cases z
  simp only [«$with_mem», Option.bind_eq_some_iff, bind, Option.some.injEq] at h
  destr; subst_vars
  simp only [cstore, «$sof»]
  refine nsKeep_modify ‹_› fun x y _ hy => ?_
  simp only [Option.bind_eq_some_iff, Option.some.injEq] at hy
  destr; subst_vars
  simp [isShared]

theorem ns_grow {x mi m0 n} (hg : «$growmem» m0 n = some (some mi)) (hm : «$mem» z x = some m0)
    (h : «$with_meminst» z x mi = some z') :
    NSKeep (cstore (.«%;%» z l)) (cstore (.«%;%» z' l')) := by
  cases z
  simp only [«$with_meminst», Option.bind_eq_some_iff, bind, Option.some.injEq] at h
  simp only [«$mem», Option.bind_eq_some_iff, bind, Option.some.injEq] at hm
  destr; subst_vars
  simp only [cstore, «$sof»]
  refine nsKeep_modify ‹_› fun x y hx hy => ?_
  cases hy
  simp only [«$sof», «$store», «$fof», «$frame»] at *
  have := growmem_shared hg
  grind

end

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]

/-- 호스트 응답이 공유 메모리를 만들지 않는다 -/
def HostNS : Prop :=
  ∀ hf s args s' r, hostcallresult.RES s' r ∈ «$hostcall» hf s args → NSKeep s s'

set_option maxHeartbeats 16000000 in
/-- **IL 스텝은 공유 메모리를 만들지 않는다** (호스트 응답이 그러면) -/
theorem step_nsKeep (hH : HostNS) {c c' : config} (h : Step c c') : NSKeep (cstore c) (cstore c') := by
  induction h
  all_goals first
    | exact nsKeep_refl _
    | assumption
    | skip
  all_goals
    (try simp only [bind, Option.bind_eq_some_iff, Option.some.injEq] at *) <;> destr <;> (try subst_vars)
  all_goals first
    | exact nsKeep_refl _
    | assumption
    | exact ns_local ‹_›
    | exact ns_global ‹_›
    | exact ns_table ‹_›
    | exact ns_tableinst ‹_›
    | exact ns_elem ‹_›
    | exact ns_data ‹_›
    | exact ns_struct ‹_›
    | exact ns_array ‹_›
    | exact ns_mem ‹_›
    | (have e := decEq' ‹_›; subst e; exact ns_grow ‹_› ‹_› ‹_›)
    | exact hH _ _ _ _ _ (ofDecP (p := hostcallresult.RES _ _ ∈ «$hostcall» _ _ _) ‹_›)

end

end Jeongbon.Logic
