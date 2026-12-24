import Jeongbon.Elab.Vec
import Jeongbon.Rules.VecMem

/-! # 엔진: SIMD 메모리 명령 (무신뢰, design.md 8.8) -/
namespace Jeongbon.Elab
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Rules

theorem jwI8 : jw .I8 = 1 := rfl
theorem jwI16 : jw .I16 = 2 := rfl
theorem jwI32 : jw .I32 = 4 := rfl
theorem jwI64 : jw .I64 = 8 := rfl

/-- 읽기·쓰기 뒤의 다듬기 (`wpe_load`와 같다) -/
macro "wpe_vmtidy" : tactic => `(tactic| (
  all_goals (try simp only [jwI8, jwI16, jwI32, jwI64])
  all_goals (try simp only [ldn_mk, memSet_mk, mbytes_mk, uval_mk])
  all_goals (try simp only [addZ, zeroAdd, wpeAddLit])
  all_goals (try simp (disch := wpe_mem) only [wpe_ld])))
macro "wpe_wild" : tactic => `(tactic| first | trivial | exact fun _ => trivial | exact fun _ _ => trivial | wpe_hook)

macro "wpe_sel_VLOAD" : tactic => `(tactic| first
    | refine wp_vload_num (n := ?n) (hops := ?hops) (hwo := ?hwo) (hA := ?hA) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    | refine wp_vload_splat .I8 (n := ?n) (hops := ?hops) (hwo := ?hwo) (hA := ?hA) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    | refine wp_vload_splat .I16 (n := ?n) (hops := ?hops) (hwo := ?hwo) (hA := ?hA) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    | refine wp_vload_splat .I32 (n := ?n) (hops := ?hops) (hwo := ?hwo) (hA := ?hA) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    | refine wp_vload_splat .I64 (n := ?n) (hops := ?hops) (hwo := ?hwo) (hA := ?hA) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    | refine wp_vload_zero 4 (n := ?n) (hops := ?hops) (hwo := ?hwo) (hp := .inl rfl) (hA := ?hA) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    | refine wp_vload_zero 8 (n := ?n) (hops := ?hops) (hwo := ?hwo) (hp := .inr rfl) (hA := ?hA) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    | refine wp_vload_pack .I16 1 8 _ (.inl ⟨rfl, rfl, rfl⟩) (n := ?n) (hops := ?hops) (hwo := ?hwo) (hA := ?hA) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    | refine wp_vload_pack .I32 2 4 _ (.inr (.inl ⟨rfl, rfl, rfl⟩)) (n := ?n) (hops := ?hops) (hwo := ?hwo) (hA := ?hA) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    | refine wp_vload_pack .I64 4 2 _ (.inr (.inr ⟨rfl, rfl, rfl⟩)) (n := ?n) (hops := ?hops) (hwo := ?hwo) (hA := ?hA) ?_ ?_ ?_ ?_ ?_ ?_ ?_)
macro "wpe_sel_VLOAD_LANE" : tactic => `(tactic| first
    | refine wp_vload_lane .I8 (n := ?n) (v1 := ?v1) (hops := ?hops) (hwo := ?hwo) (hi := ?hi) (hA := ?hA) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    | refine wp_vload_lane .I16 (n := ?n) (v1 := ?v1) (hops := ?hops) (hwo := ?hwo) (hi := ?hi) (hA := ?hA) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    | refine wp_vload_lane .I32 (n := ?n) (v1 := ?v1) (hops := ?hops) (hwo := ?hwo) (hi := ?hi) (hA := ?hA) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    | refine wp_vload_lane .I64 (n := ?n) (v1 := ?v1) (hops := ?hops) (hwo := ?hwo) (hi := ?hi) (hA := ?hA) ?_ ?_ ?_ ?_ ?_ ?_ ?_)
macro "wpe_sel_VSTORE_LANE" : tactic => `(tactic| first
    | refine wp_vstore_lane .I8 (n := ?n) (c := ?c) (hops := ?hops) (hwo := ?hwo) (hi := ?hi) (hA := ?hA) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    | refine wp_vstore_lane .I16 (n := ?n) (c := ?c) (hops := ?hops) (hwo := ?hwo) (hi := ?hi) (hA := ?hA) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    | refine wp_vstore_lane .I32 (n := ?n) (c := ?c) (hops := ?hops) (hwo := ?hwo) (hi := ?hi) (hA := ?hA) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    | refine wp_vstore_lane .I64 (n := ?n) (c := ?c) (hops := ?hops) (hwo := ?hwo) (hi := ?hi) (hA := ?hA) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)

macro_rules
  | `(tactic| wpe_ext VLOAD) => `(tactic| (wpe_sel_VLOAD; (case hops => wpe_ops); (case hwo => wpe_iwf); (case hA => wpe_wild); wpe_vmtidy))
  | `(tactic| wpe_ext VSTORE) => `(tactic| (refine wp_vstore (n := ?n) (c := ?c) (hops := ?hops) (hwo := ?hwo) (hA := ?hA) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_; (case hops => wpe_ops); (case hwo => wpe_iwf); (case hA => wpe_wild); wpe_vmtidy))
  | `(tactic| wpe_ext VLOAD_LANE) => `(tactic| (wpe_sel_VLOAD_LANE; (case hops => wpe_ops); (case hwo => wpe_iwf); (case hi => decide); (case hA => wpe_wild); wpe_vmtidy))
  | `(tactic| wpe_ext VSTORE_LANE) => `(tactic| (wpe_sel_VSTORE_LANE; (case hops => wpe_ops); (case hwo => wpe_iwf); (case hi => decide); (case hA => wpe_wild); wpe_vmtidy))

end Jeongbon.Elab
