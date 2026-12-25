import RelayEx.Fn._callback__async_lift_run.Deps
import RelayEx.Kit

namespace RelayEx
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib Jeongbon.Assemble Jeongbon.Assemble.React Jeongbon.Abi

jb_co RelayEx.Fn._callback__async_lift_run (t x o i ws j : Nat)
  requires Num o i ws j ∧ x < 2 ^ 32 ∧ r = cs t x ∧ Mem m S ∧ Saved m i j S ∧ ¬ T ∧
    (args = [i32c 1, i32c i, i32c 1] ∧ W = busy t (.asked (t + 1) x o) (pic o i ws j 0 (sub x i ws true)) ∨
      args = [i32c 1, i32c i, i32c 2] ∧ ∃ y, y < 2 ^ 32 ∧ sld32 S m x0 1048576 = y ∧ W = busy t (.got (t + 1) x y) (pic o i ws j 0 (subDone i ws)))
  ensures (vs = [i32c (j * 16 + 2)] ∧ r' = cs t x ∧ W' = busy t (.asked (t + 1) x o) (pic o i ws j 0 (sub x i ws true)) ∧ Mem m S' ∧ Saved m i j S') ∨
    (vs = [i32c 0] ∧ r' = CS.returned { task := t, ex := run, sto := (x, 0) } ∧ W' = busy t .idle {} ∧ Mem m S')
  by
    unfold Mem Saved Num cs at *
    jb_split
    rcases ‹_ ∨ _› with ⟨rfl, rfl⟩ | ⟨rfl, y, hy, hv, rfl⟩
    · subst_vars
      hw_go
      co_end
      exact .inl ⟨by rw [code_or (by decide), Nat.mod_eq_of_lt (by omega)], rfl, rfl, by assumption, by assumption⟩
    · subst_vars
      hw_go
      co_imp c__subtask_drop_
      refine sub_drop (o := o) (ws := ws) (es := [o]) (n := 0) (x := subDone (sld32 S m x0 1048584) ws) ?_ ?_ ⟨rfl, rfl, rfl⟩ ?_ (by assumption) ?_
      · simp [busy, pic, upd, *]
      · simp [busy, pic, upd, *]
      · simp [busy, pic, upd]
      co_world (busy _r0.task (.got (_r0.task + 1) x (sld32 S m x0 1048576)) (pic2 ws (sld32 S m x0 1048580))) using [busy, pic, pic2]
      co_back
      hw_go
      co_imp c__waitable_set_drop_
      refine ws_drop (ws := ws) ?_ ?_ ?_
      · simp [busy, pic2, upd]
      · simp [busy, pic2, upd]
      co_world (busy _r0.task (.got (_r0.task + 1) x (sld32 S m x0 1048576)) {}) using [busy, pic2]
      co_back
      hw_go
      co_imp c__context_get_0_
      refine ctx_get0 ?_
      co_back
      hw_go
      co_imp c__task_return_run
      refine ret_one (by assumption) [.int ((x + sld32 S m x0 1048576) % 2 ^ 32 : Nat)] (by simp [run, ValType.beqList, ValType.beq]) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, Nat.le_of_ble_eq_true rfl⟩ (.inl (show 1 < TMAX by decide)) (by first | rfl | (rw [Nat.add_comm]; rfl)) ⟨⟨by omega, by omega⟩, trivial⟩ ⟨rfl, rfl, x, _, rfl, rfl⟩ (trn_quiet closed quiet0 ?_)
      co_back
      hw_go
      co_end
      exact .inr ⟨rfl, rfl, by assumption, by assumption⟩

end RelayEx
