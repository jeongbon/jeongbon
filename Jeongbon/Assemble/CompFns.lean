import Jeongbon.Assemble.CompVerify
import Jeongbon.Rules.ContractAll

/-!
# 함수마다의 계약에서 성분의 `Contracts`로 (무신뢰, design.md 8.12.1의 1)

`CFn`: 코어 export 하나의 계약. 보조 변수 `ι`마다 선다. `Contracts.of`는 결과를 *모든* 보조 변수로 말하므로
부르는 쪽이 자기가 든 값(예: 지금의 블록 목록)으로 결과를 받는다. `coreOk_of`가 `ContractI`를 `CoreOk`로 옮긴다.
-/

namespace Jeongbon.Assemble
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Rules Jeongbon.Abi

structure CFn where
  name : String
  ι : Type
  /-- trap이 허락될 때만 부를 수 있는가 -/
  trap : Bool := true
  pre : ι → store → List val → Prop
  post : ι → store → List val → store → List val → Prop
  /-- 결과는 평탄 값이고 함수 표는 그대로다 -/
  num : ∀ {i s args s' vs}, pre i s args → post i s args s' vs → (coreResults vs).isSome ∧ s'.FUNCS = s.FUNCS

def Contracts.of (fs : List CFn) : Contracts where
  names := fs.map (·.name)
  pre nm P s args := ∃ f ∈ fs, f.name = nm ∧ (f.trap = true → P) ∧ ∃ i, f.pre i s args
  post nm s args s' vs := (coreResults vs).isSome ∧ ∀ f ∈ fs, f.name = nm → ∀ i, f.pre i s args → f.post i s args s' vs
  num h := h.1

theorem name_inj {fs : List CFn} (hn : (fs.map (·.name)).Nodup) {f g : CFn} (hf : f ∈ fs) (hg : g ∈ fs) (h : f.name = g.name) : f = g := by
  induction fs with
  | nil => cases hf
  | cons a fs ih =>
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp hf with e | hf' <;> rcases List.mem_cons.mp hg with e' | hg'
    · rw [e, e']
    · exact absurd (List.mem_map.mpr ⟨g, hg', by rw [← h, e]⟩) hn.1
    · exact absurd (List.mem_map.mpr ⟨f, hf', by rw [h, e']⟩) hn.1
    · exact ih hn.2 hf' hg'

theorem vals_stuck (vs : List val) : ¬ Active (vs.map val.to_instr) ∧ ¬ Trapped (vs.map val.to_instr) := by
  constructor
  · rintro ⟨us, j, r, h, -, h1, -⟩
    have : j ∈ vs.map val.to_instr := by rw [h]; simp
    rw [allVal_map vs j this] at h1; cases h1
  · rintro ⟨ws, r, -, h⟩
    have : instr.TRAP ∈ vs.map val.to_instr := by rw [h]; simp
    have := allVal_map vs _ this; cases this

theorem coreOk_of {I : Impl} {m : module} {C : CompSpec} {fs : List CFn} (hn : (fs.map (·.name)).Nodup) {f : CFn} (hf : f ∈ fs) {fa n : Nat} {t1 : List valtype}
    (h : ∀ s P, s.FUNCS = (cS m).FUNCS → store.wf s → (f.trap = true → P) → ∀ i, ContractI I (Ft P C.depth) fa t1.length n (f.pre i) (f.post i)) :
    CoreOk I m C (.of fs) f.name fa t1 := by
  rintro s args P hw hS ⟨g, hg, h1, h2, i, h3⟩ -
  obtain rfl := name_inj hn hg hf h1
  refine ⟨n, fun s args => ∃ i, g.pre i s args, fun s args s' vs => ∀ i, g.pre i s args → g.post i s args s' vs, ?_, ⟨i, h3⟩, fun s' vs hp => ⟨⟨(g.num h3 (hp i h3)).1, fun g' hg' h4 j hj => ?_⟩, (g.num h3 (hp i h3)).2.trans hS⟩⟩
  · useI I, noHost
    exact contract_forall vals_stuck (h s P hS hw h2)
  · obtain rfl := name_inj hn hg' hg h4
    exact hp j hj

/-- 부르는 쪽: 사전조건 하나를 대고, 그 보조 변수의 사후조건을 받는다 -/
theorem of_pre {fs : List CFn} {f : CFn} (hf : f ∈ fs) {P : Prop} (hP : f.trap = true → P) {s : store} {args : List val} {i : f.ι} (h : f.pre i s args) :
    (Contracts.of fs).pre f.name P s args := ⟨f, hf, rfl, hP, i, h⟩
theorem of_post {fs : List CFn} {f : CFn} (hf : f ∈ fs) {s s' : store} {args vs : List val} {i : f.ι} (h : f.pre i s args)
    (hp : (Contracts.of fs).post f.name s args s' vs) : f.post i s args s' vs := hp.2 f hf rfl i h
theorem of_mem {fs : List CFn} {f : CFn} (hf : f ∈ fs) : f.name ∈ (Contracts.of fs).names := List.mem_map_of_mem (f := (·.name)) hf

end Jeongbon.Assemble
