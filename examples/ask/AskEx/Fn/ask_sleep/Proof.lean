import AskEx.Fn.ask_sleep.Deps
import AskEx.Kit

/-! # `sleep`: 새 묶음에 기다리는 끝을 넣고 잔다 -/

namespace AskEx
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib Jeongbon.Assemble Jeongbon.Assemble.React Jeongbon.Assemble.React.Multi Jeongbon.Abi

jb_co AskEx.Fn.ask_sleep (t k tx : Nat) (pd : Pd) (dm : D) (x : Call)
  requires args = [i32c k, i32c (pd.ix tx)] ∧ k < 64 ∧ pd.ix tx < 2 ^ 28 ∧ r.ret = true ∧ r.solo = true ∧ dm pd.b = some ⟨k, tx, none, pd.w⟩ ∧ pd.Ok ∧
    Rn I fs tys names m dm dm [] t { hs := pd.hs tx, cs := pd.cs tx k none, x := some x } W S ∧ ¬ T
  ensures Fin I fs tys names m t vs r' W' S'
  by
    jb_split
    subst_vars
    have hW : Rn I S.FUNCS tys names m dm dm [] t { hs := pd.hs tx, cs := pd.cs tx k none, x := some x } W S := by assumption
    have hd : dm pd.b = some ⟨k, tx, none, pd.w⟩ := by assumption
    have hp : pd.Ok := by assumption
    have hk : k < 64 := by assumption
    have ho := cfok (K := Kt S.FUNCS m) (I := I) (F := S.FUNCS) (tys := tys) (names := names) (m := m)
    hw_go
    co_imp c__waitable_set_new_
    refine run_wsnew (ho (by assumption)) hW (.inl ⟨by cases pd <;> simp [Pd.hs, cf], rfl⟩) ?_
    intro S0 si W1 hsi0 hsi hW1
    co_back
    hw_go
    co_imp c__waitable_join_
    refine pd_join I (by assumption) hk hd hp (by omega) hW1 ?_
    intro W2 hW2
    co_back
    obtain ⟨_, hM2⟩ := hW2.fact
    obtain ⟨hm2, hl2, hl2'⟩ := hM2.1
    hw_go
    co_imp c__context_set_0_
    refine ctx_set0 ?_
    co_back
    hw_go
    co_end
    exact sleep_fin (k := k) I (by assumption) (by assumption) (by assumption) rfl hsi hd hk hp hW2 (by unfold sB; omega)

end AskEx
