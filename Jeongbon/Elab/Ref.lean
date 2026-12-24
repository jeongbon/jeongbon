import Jeongbon.Elab.Go
import Jeongbon.Rules.Ref
import Jeongbon.Rules.Contract

/-!
# 참조 명령을 엔진에 잇기 (무신뢰)

명령마다 규칙(`Rules/Ref.lean`)을 부르는 한 줄이다. 점이 든 이름은 `«…»`로 쓴다.
`call_ref`는 `call_indirect`와 같은 꼴로, 계약·사전조건·사후조건을 엔진이 푼다
(전제: 스택 끝 참조가 함수 `a`를 가리키고 `a`의 계약이 가정에 있다).
-/
namespace Jeongbon.Elab
open Jeongbon.Wasm Jeongbon.Rules Jeongbon.Logic

macro "wpe_ref_func" : tactic => `(tactic| focus (
  refine wp_ref_func_e (a := ?a) ?_ ?_ ?_ ?_ ?_ ?hfa ?_
  case hfa => ((try simp only [«$f», «$frame», uval_mk])); with_reducible assumption))

macro "wpe_ref_null" : tactic => `(tactic| refine wp_ref_null_e (ht := ?ht) ?_ ?_ ?_ ?_ ?_ ?_)

macro "wpe_call_ref_c" : tactic => `(tactic| focus (
  apply wp_call_ref_e
  case' hC => wpe_contract
  case hops => (wpe_flat; (try simp only [List.length_cons, List.length_nil, List.drop, Nat.reduceAdd]); wpe_args)
  case hk_len => rfl
  case' hpre => wpe_pre
  case' hk => (intro _S' _vs _hP _hz' _hvs _hl; (try simp only [wpe_unfold] at _hP); (try simp only [wpeAddLit] at _hP); wpe_post _hP; (try simp (disch := wpe_mem) only [wpe_ld, uval_mk, addZ]); wpe_norm_wf_all)))
macro "wpe_call_ref_x" : tactic => `(tactic| focus (
  apply wp_call_ref_x_e
  case' hC => first | wpe_contract | (apply Contract.toX; wpe_contract)
  case hops => (wpe_flat; (try simp only [List.length_cons, List.length_nil, List.drop, Nat.reduceAdd]); wpe_args)
  case hk_len => rfl
  case' hpre => wpe_pre
  case' hk => (intro _S' _vs _hP _hz' _hvs _hl; (try simp only [wpe_unfold] at _hP); (try simp only [wpeAddLit] at _hP); wpe_post _hP; (try simp (disch := wpe_mem) only [wpe_ld, uval_mk, addZ]); wpe_norm_wf_all)
  case' hth => first | exact fun _ _ h => h.elim | (intro _S' _x _hP _hz'; (try simp only [wpe_unfold] at _hP); (try simp only [wpeAddLit] at _hP); wpe_post _hP; (try simp (disch := wpe_mem) only [wpe_ld, uval_mk, addZ]); wpe_norm_wf_all)))
macro "wpe_call_ref" : tactic => `(tactic| first | (wpe_has_cx; wpe_call_ref_x) | wpe_call_ref_c)

macro_rules
  | `(tactic| wpe_ext «REF.NULL») => `(tactic| wpe_ref_null)
  | `(tactic| wpe_ext «REF.FUNC») => `(tactic| wpe_ref_func)
  | `(tactic| wpe_ext «REF.IS_NULL») => `(tactic| (
      refine wp_ref_is_null_e (r := ?r) ?hops ?_ ?_ ?_ ?_ ?_ ?_ ?_
      case hops => wpe_ops_any))
  | `(tactic| wpe_ext «REF.AS_NON_NULL») => `(tactic| (
      refine wp_ref_as_non_null_e (r := ?r) ?hops ?_ ?_ ?_ ?_ ?_ ?_ ?_
      case hops => wpe_ops_any))
  | `(tactic| wpe_ext BR_ON_NULL) => `(tactic| (
      refine wp_br_on_null_e (v := ?v) ?hops ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      case hops => wpe_ops_any))
  | `(tactic| wpe_ext BR_ON_NON_NULL) => `(tactic| (
      refine wp_br_on_non_null_e (v := ?v) ?hops ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      case hops => wpe_ops_any))
  | `(tactic| wpe_ext CALL_REF) => `(tactic| wpe_call_ref)

end Jeongbon.Elab
