import MemoEx.Fn.__wasm_init_memory.Body
import MemoEx.Inv

/-!
# 시작 함수

- `first`: 첫 인스턴스. 메모리는 모두 자기 것이고 깃발이 0이라 데이터를 채우고 깃발을 2로 세운다.
- `later`: 나중 인스턴스. 깃발이 2인 것을 보고 아무것도 하지 않는다. 다른 스레드가 `tick`을 부르는 중일 수 있다.
-/

namespace MemoEx.Fn.__wasm_init_memory
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Logic.Conc Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib Jeongbon.Assemble

set_option maxHeartbeats 0 in
theorem first {I : Impl} {K busy} {m : moduleinst} (ι : Ix) (hm0 : ι.mem 0 = x0) (hmem : m.MEMS[0]? = some 0)
    {S : store} {f0 : frame} (hf0 : frame.wf f0) (hz : state.wf (.«%;%» S ⟨[], m⟩))
    (hsh : Shr S 0) (hlen : (smbytes S m x0).length = 131072) (h0 : sld32 S m x0 65540 = 0)
    {Φ : TR memo.A Unit → state → List instr → Prop} {kn st}
    (hΦ : ∀ S', store.wf S' → S'.FUNCS = S.FUNCS → Shr S' 0 → (smbytes S' m x0).length = 131072 → (∀ x, sgval S' m x = sgval S m x) →
      sld32 S' m x0 65536 = 0 → sld32 S' m x0 65540 = 2 → Φ ⟨πall S, kn, some memo.init, RA.unit, st, [], []⟩ (.«%;%» S' f0) []) :
    TW memo I K busy False Φ none ⟨πall S, kn, some memo.init, RA.unit, st, [], []⟩ (.«%;%» S f0)
      (plug .nil [.«FRAME_%{%}%» 0 ⟨[], m⟩ [.«LABEL_%{%}%» 0 [] (body ι)]]) := by
  have hE : CxFits .nil 1000 memo.depth := .nil (Nat.le_refl _)
  unfold body; simp only [hm0]
  tw_go
  tw_land
  tw_own_step
  case no => exact fun h => absurd h0 h
  intro hz1
  tw_go
  tw_land
  tw_own_step
  intro hz2
  tw_go
  tw_land
  tw_own_step
  intro j hj
  tw_go
  tw_end
  refine tw_done ?_
  rw [show filB 0 4 = leb 4 0 from rfl]
  refine hΦ _ (store_of_wf (by assumption)) ?_ (by simpa using hsh) (by simpa only [len_smemSet'] using hlen) ?_ ?_ ?_
  · simp only [smemSet_FUNCS]
  · intro x; simp only [sgval_smemSet]
  · simp (disch := wpe_mem) only [wpe_ld]
  · simp (disch := wpe_mem) only [wpe_ld]

set_option maxHeartbeats 0 in
theorem later {I : Impl} {cb : Nat} {m : moduleinst} (ι : Ix) (hm0 : ι.mem 0 = x0) (hmem : m.MEMS[0]? = some 0)
    {S : store} {f0 : frame} (hf0 : frame.wf f0) (hz : state.wf (.«%;%» S ⟨[], m⟩)) (hB : Base m S) :
    TW memo I K busy False (fun r z l => state.wf z ∧ l = [] ∧ ((«$sof» z).FUNCS = S.FUNCS ∧ Base m («$sof» z)) ∧ r.hold = [] ∧ r.debt = [])
      none (instR memo Unit Ys cb) (.«%;%» S f0)
      (plug .nil [.«FRAME_%{%}%» 0 ⟨[], m⟩ [.«LABEL_%{%}%» 0 [] (body ι)]]) := by
  have hE : CxFits .nil 1000 memo.depth := .nil (Nat.le_refl _)
  obtain ⟨hsh, hlen, -⟩ := id hB
  unfold body; simp only [hm0]
  tw_go
  tw_land
  tw_shared cell1
  intro S1 w u hR hw hz1 hV hO hl1 hsh1
  obtain ⟨rfl, rfl⟩ := hR
  refine ⟨none, .idle, .inl ⟨rfl, rfl⟩, ⟨rfl, by simp⟩, ?_⟩
  tw_go
  tw_end
  exact tw_done ⟨.«%;%» (by assumption) hf0, rfl, ⟨virt_FUNCS hV, hB.virt hmem hV⟩, rfl, rfl⟩

end MemoEx.Fn.__wasm_init_memory
