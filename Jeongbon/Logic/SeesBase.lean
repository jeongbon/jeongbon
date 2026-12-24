import Jeongbon.Logic.OwnKeep
import Jeongbon.Logic.LocalStep

/-!
# 인스턴스 하나의 국소성 (무신뢰, design.md 8.12 스레드마다의 인스턴스)

`Sees mi s s2`: 두 저장소가 `mi`가 가리키는 주소에서 같고 메모리가 같다. 그러면 자기 것만 보는 명령(`OwnC`)의
스텝이 `s`에서 되면 `s2`에서도 되고, 결과도 다시 `Sees`이며 `mi` 밖은 안 바뀐다.
-/

namespace Jeongbon.Logic
open Jeongbon.Wasm Lean Meta Elab Tactic

structure Sees (mi : moduleinst) (s s2 : store) : Prop where
  funcs : ∀ a ∈ mi.FUNCS, s2.FUNCS[a]? = s.FUNCS[a]?
  globals : ∀ a ∈ mi.GLOBALS, s2.GLOBALS[a]? = s.GLOBALS[a]?
  tables : ∀ a ∈ mi.TABLES, s2.TABLES[a]? = s.TABLES[a]?
  elems : ∀ a ∈ mi.ELEMS, s2.ELEMS[a]? = s.ELEMS[a]?
  datas : ∀ a ∈ mi.DATAS, s2.DATAS[a]? = s.DATAS[a]?
  tags : ∀ a ∈ mi.TAGS, s2.TAGS[a]? = s.TAGS[a]?
  mems : s2.MEMS = s.MEMS
  structs : s2.STRUCTS = s.STRUCTS
  arrays : s2.ARRAYS = s.ARRAYS
  exns : s2.EXNS = s.EXNS

variable {mi : moduleinst} {s s2 s3 : store} {f : frame}

theorem Sees.refl (mi : moduleinst) (s : store) : Sees mi s s :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl, rfl, rfl⟩
theorem Sees.symm (h : Sees mi s s2) : Sees mi s2 s :=
  ⟨fun a m => (h.funcs a m).symm, fun a m => (h.globals a m).symm, fun a m => (h.tables a m).symm, fun a m => (h.elems a m).symm,
   fun a m => (h.datas a m).symm, fun a m => (h.tags a m).symm, h.mems.symm, h.structs.symm, h.arrays.symm, h.exns.symm⟩
theorem Sees.trans (h : Sees mi s s2) (g : Sees mi s2 s3) : Sees mi s s3 :=
  ⟨fun a m => (g.funcs a m).trans (h.funcs a m), fun a m => (g.globals a m).trans (h.globals a m), fun a m => (g.tables a m).trans (h.tables a m),
   fun a m => (g.elems a m).trans (h.elems a m), fun a m => (g.datas a m).trans (h.datas a m), fun a m => (g.tags a m).trans (h.tags a m),
   g.mems.trans h.mems, g.structs.trans h.structs, g.arrays.trans h.arrays, g.exns.trans h.exns⟩

theorem Sees.own (h : Sees mi s s2) (ho : OwnS mi s) : OwnS mi s2 := by
  constructor
  · intro a ha fi hf; rw [h.funcs a ha] at hf; exact ho.funcs a ha fi hf
  · intro a ha fi hf; rw [h.globals a ha] at hf; exact ho.globals a ha fi hf
  · intro a ha fi hf; rw [h.tables a ha] at hf; exact ho.tables a ha fi hf
  · intro a ha fi hf; rw [h.elems a ha] at hf; exact ho.elems a ha fi hf

theorem Sees.global (h : Sees mi s s2) (hf : SubM f.MODULE mi) (x : globalidx) :
    «$global» (.«%;%» s2 f) x = «$global» (.«%;%» s f) x := by
  simp only [«$global», «$fof», «$sof», «$store», «$frame», bind]
  cases hx : f.MODULE.GLOBALS[x.1]? with
  | none => simp [hx]
  | some a => simp only [hx, Option.bind_some, h.globals a (hf.globals a (List.mem_of_getElem? hx))]
theorem Sees.table (h : Sees mi s s2) (hf : SubM f.MODULE mi) (x : tableidx) :
    «$table» (.«%;%» s2 f) x = «$table» (.«%;%» s f) x := by
  simp only [«$table», «$fof», «$sof», «$store», «$frame», bind]
  cases hx : f.MODULE.TABLES[x.1]? with
  | none => simp [hx]
  | some a => simp only [hx, Option.bind_some, h.tables a (hf.tables a (List.mem_of_getElem? hx))]
theorem Sees.elem (h : Sees mi s s2) (hf : SubM f.MODULE mi) (x : elemidx) :
    «$elem» (.«%;%» s2 f) x = «$elem» (.«%;%» s f) x := by
  simp only [«$elem», «$fof», «$sof», «$store», «$frame», bind]
  cases hx : f.MODULE.ELEMS[x.1]? with
  | none => simp [hx]
  | some a => simp only [hx, Option.bind_some, h.elems a (hf.elems a (List.mem_of_getElem? hx))]
theorem Sees.data (h : Sees mi s s2) (hf : SubM f.MODULE mi) (x : dataidx) :
    «$data» (.«%;%» s2 f) x = «$data» (.«%;%» s f) x := by
  simp only [«$data», «$fof», «$sof», «$store», «$frame», bind]
  cases hx : f.MODULE.DATAS[x.1]? with
  | none => simp [hx]
  | some a => simp only [hx, Option.bind_some, h.datas a (hf.datas a (List.mem_of_getElem? hx))]
theorem Sees.tag (h : Sees mi s s2) (hf : SubM f.MODULE mi) (x : tagidx) :
    «$tag» (.«%;%» s2 f) x = «$tag» (.«%;%» s f) x := by
  simp only [«$tag», «$fof», «$sof», «$store», «$frame», bind]
  cases hx : f.MODULE.TAGS[x.1]? with
  | none => simp [hx]
  | some a => simp only [hx, Option.bind_some, h.tags a (hf.tags a (List.mem_of_getElem? hx))]
theorem Sees.mem (h : Sees mi s s2) (x : memidx) : «$mem» (.«%;%» s2 f) x = «$mem» (.«%;%» s f) x := by
  simp only [«$mem», «$fof», «$sof», «$store», «$frame», h.mems]
theorem Sees.func (h : Sees mi s s2) {a : Nat} (ha : a ∈ mi.FUNCS) :
    («$s» (.«%;%» s2 f)).FUNCS[a]? = («$s» (.«%;%» s f)).FUNCS[a]? := h.funcs a ha
theorem bt_sees (bt : blocktype) : «$blocktype_» (.«%;%» s2 f) bt = «$blocktype_» (.«%;%» s f) bt := by cases bt <;> rfl

theorem lt_iff_get {α : Type} {l l' : List α} {a : Nat} (h : l'[a]? = l[a]?) (i : decide (a < l.length) = true) :
    decide (a < l'.length) = true := by
  have := of_decide_eq_true i
  rw [List.getElem?_eq_getElem this] at h
  exact decide_eq_true (List.getElem?_eq_some_iff.mp h).1

theorem ref_ok_own (h : Sees mi s s2) (hs2 : store.wf s2) {r : ref} {rt : reftype} (ho : ownR mi r) (hr : Ref_ok s r rt) :
    Ref_ok s2 r rt := by
  induction hr with
  | null => exact .null hs2
  | i31 _ h => exact .i31 hs2 h
  | struct => exact ho.elim
  | array => exact ho.elim
  | func _ h1 h2 h3 =>
    have e := h.funcs _ ho
    refine .func hs2 h1 ?_ ?_
    · first | exact lt_iff_get e h2 | (rw [e]; exact h2)
    · first | exact lt_iff_get e h3 | (rw [e]; exact h3)
  | exn => exact ho.elim
  | host _ => exact .host hs2
  | extern _ h1 _ h2 ih => exact .extern hs2 h1 (ih ho) h2
  | sub _ h1 h2 h3 _ h4 h5 ih => exact .sub hs2 h1 h2 h3 (ih ho) h4 h5

/-- 같은 명령 목록의 술어 `E`가 두 저장소에서 함께 선다 -/
def MovesO (E : config → Prop) : Prop :=
  ∀ (mi : moduleinst) (s : store) (f : frame) (l : List instr) (s2 : store), E (.«%;%» (.«%;%» s f) l) → OwnS mi s → OwnF mi f → ownB mi l →
    Sees mi s s2 → store.wf s → store.wf s2 → state.wf (.«%;%» s f) → state.wf (.«%;%» s2 f) → E (.«%;%» (.«%;%» s2 f) l)

theorem MovesO.not {E : config → Prop} (hE : MovesO E) {l : List instr} (ho : OwnS mi s) (hf : OwnF mi f) (hl : ownB mi l)
    (hS : Sees mi s s2) (hs1 : store.wf s) (hs2 : store.wf s2) (hz1 : state.wf (.«%;%» s f)) (hz2 : state.wf (.«%;%» s2 f))
    (hn : ¬ E (.«%;%» (.«%;%» s f) l)) : ¬ E (.«%;%» (.«%;%» s2 f) l) :=
  fun he => hn (hE mi s2 f l s he (hS.own ho) hf hl hS.symm hs2 hs1 hz2 hz1)

elab "else_mo " ho:ident hf:ident hl:ident hS:ident hs1:ident hs2:ident hz1:ident hz2:ident : tactic => withMainContext do
  let t ← instantiateMVars (← (← getMainGoal).getType)
  let some (_, b) := t.consumeMData.arrow? | throwError "꼴이 다름"
  let some e := b.consumeMData.not? | throwError "꼴이 다름"
  let .const n _ := e.getAppFn | throwError "꼴이 다름"
  let .str _ c := n | throwError "꼴이 다름"
  let lem := mkIdent (`Jeongbon.Logic ++ Name.mkSimple ("mo_" ++ (c.splitOn ".").getLastD ""))
  evalTactic (← `(tactic| exact MovesO.not $lem $ho $hf $hl $hS $hs1 $hs2 $hz1 $hz2))

end Jeongbon.Logic
