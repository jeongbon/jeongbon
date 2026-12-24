import Jeongbon.Assemble.Seq
import Jeongbon.Rules.Contract
import Jeongbon.Rules.Indirect
import Jeongbon.Logic.StoreMono

/-!
# export 호출에서 함수 계약으로 (무신뢰, design.md 단계 6 일반 조립)

- `invoke_gen`: `$invoke`는 저장소를 그대로 두고, 빈 틀에서 `인자; ref.func_addr fa; call_ref`를 돌린다.
  인자는 함수 타입의 매개변수 타입에 맞는다.
- `callWP_of_contract`: 함수 계약의 사후조건이 export 관계와 모듈 불변식을 주면 `SeqMod.call`이 요구하는 WP가 선다.
-/

namespace Jeongbon.Assemble

open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Rules

theorem invoke_gen {S : store} {fi : funcinst} {fa : Nat} {args : List val} {s' : store} {f : frame}
    {is : List instr} {t1 t2 : List valtype} (hfi : S.FUNCS[fa]? = some fi)
    (hexp : Expand fi.TYPE (.«FUNC%->%» (list.«%» t1) (list.«%» t2)))
    (h : «$invoke» S fa args = some (mkConfig s' f is)) :
    s' = S ∧ f = ⟨[], emptyInst⟩ ∧ args.length = t1.length ∧
      (∀ i (h1 : i < args.length) (h2 : i < t1.length), Val_ok S args[i] t1[i]) ∧
      is = args.map val.to_instr ++ [.«REF.FUNC_ADDR» fa, .CALL_REF fi.TYPE.to_typeuse] := by
  unfold «$invoke» at h
  simp only at h
  split at h
  · simp at h
  · rename_i v hv
    subst h
    obtain ⟨⟨u1, u2⟩, -, hk⟩ := Jeongbon.Logic.guessC_some hv
    clear hv
    simp only [hfi, bind, Option.bind] at hk
    split at hk
    · simp at hk
    rename_i ct hct
    have hct' : ct = .«FUNC%->%» (list.«%» u1) (list.«%» u2) := by
      revert hct; unfold list.«%».ok?
      by_cases e1 : u1.length < 2^32 <;> by_cases e2 : u2.length < 2^32 <;> simp [e1, e2] <;>
        exact fun h => h.symm
    subst hct'
    split at hk
    rotate_left
    · simp at hk
    rename_i hex
    have := expand_det hex hexp
    simp only [comptype.«FUNC%->%».injEq, list.«%».injEq] at this
    obtain ⟨rfl, rfl⟩ := this
    split at hk
    rotate_left
    · simp at hk
    rename_i hargs
    obtain ⟨hlen, hty⟩ := hargs
    simp only [mkConfig, Option.some.injEq, config.«%;%».injEq, state.«%;%».injEq] at hk
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hk
    refine ⟨rfl, rfl, hlen.symm, fun i h1 h2 => hty i h2 _ _ (by simp [h1, h2]) (by simp [h1, h2]), rfl⟩

theorem val_ok_wf {S : store} {v : val} {t : valtype} (h : Val_ok S v t) : val.wf v := by
  cases h with
  | num _ hn _ => cases hn; exact val.wf.CONST ‹_›
  | vec _ hv _ => cases hv; exact val.wf.VCONST ‹_›
  | ref _ hr _ _ => cases hr <;> (constructor <;> assumption)

theorem typeuse_wf_of {fi : funcinst} (h : funcinst.wf fi) : typeuse.wf fi.TYPE.to_typeuse := by
  cases h with
  | mk hd _ _ => cases hd; exact typeuse.wf._DEF ‹_›

theorem frame0_wf : frame.wf ⟨[], emptyInst⟩ :=
  frame.wf.mk (by simp) (moduleinst.wf.mk (by simp) (by simp))

/-- 구현 매개변수 `I`와 호스트 없음으로 정한 함수 계약 -/
abbrev ContractI (I : Impl) :=
  @Contract I.nd I.fmadd I.fmin I.fmax I.idot I.idotAdd I.iq15mulr I.truncU I.truncS I.swizzle I.laneselect
    I.rtrunc noHost

/-- **export 계약에서 호출 WP로**: 계약의 사후조건이 `Q`를 주면 호출 WP가 선다. -/
theorem callWP_of_contract {I : Impl} {R : Foot} {S : store} {fi : funcinst} {fa : Nat}
    {args : List val} {s' : store} {f : frame} {is : List instr} {t1 t2 : List valtype} {n : Nat}
    {Pre : store → List val → Prop} {Post : store → List val → store → List val → Prop}
    {Q : List val → store → Prop}
    (hS : store.wf S) (hfi : S.FUNCS[fa]? = some fi)
    (hexp : Expand fi.TYPE (.«FUNC%->%» (list.«%» t1) (list.«%» t2)))
    (hC : ContractI I R fa t1.length n Pre Post)
    (hpre : (∀ i (h1 : i < args.length) (h2 : i < t1.length), Val_ok S args[i] t1[i]) →
      args.length = t1.length → Pre S args)
    (hpost : ∀ S' vs, Post S args S' vs → Q vs S')
    (h : «$invoke» S fa args = some (mkConfig s' f is)) :
    s' = S ∧ sdepth is = 0 ∧ WPA I R (CallPost Q) (.«%;%» s' f) is := by
  obtain ⟨rfl, rfl, hlen, hty, rfl⟩ := invoke_gen hfi hexp h
  refine ⟨rfl, by rw [sdepth_append, sdepth_flat (l := args.map val.to_instr) (by simp)]; simp [sdepth], ?_⟩
  useI I, noHost
  have hfiw := store_func_wf hS hfi
  have hargs : ∀ v ∈ args, val.wf v := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    exact val_ok_wf (hty i hi (hlen ▸ hi))
  have := hC s' args hlen (hpre hty hlen) hS hargs (CallPost Q) ⟨[], emptyInst⟩ [] []
    fi.TYPE.to_typeuse frame0_wf (typeuse_wf_of hfiw) (by simp) (by simp [WfL])
    (fun S' vs hp hS' _ _ => .done ⟨.«%;%» hS' frame0_wf, vs, by simp, hpost S' vs hp⟩)
  simpa using this

end Jeongbon.Assemble
