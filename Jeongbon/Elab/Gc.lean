import Jeongbon.Elab.Go
import Jeongbon.Rules.Gc

/-!
# GC 참조 명령을 엔진에 잇기 (무신뢰)

형 검사(`ref.test`, `br_on_cast`)는 두 갈래로 나뉘고, 갈래마다 `CastIs`(그 참조가 그 형인가)를 사실로 얻는다.
가정에 `CastOk`가 있으면 아닌 쪽 갈래는 바로 닫힌다.
-/
namespace Jeongbon.Elab
open Jeongbon.Wasm Jeongbon.Rules Jeongbon.Logic

/-- 형 검사의 아닌 쪽 갈래: `CastOk` 가정이 있으면 모순으로 닫는다 -/
macro "wpe_cast_no" : tactic => `(tactic| (
  intro _hn
  first
    | (exact absurd (castIs_of_wf (by assumption) (by with_reducible assumption)) _hn)
    | skip))

macro_rules
  | `(tactic| wpe_ext «REF.EQ») => `(tactic| (refine wp_ref_eq_e (r1 := ?r1) (r2 := ?r2) ?hops ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_; (case hops => wpe_ops_any)))
  | `(tactic| wpe_ext «REF.I31») => `(tactic| (refine wp_ref_i31_n (a := ?a) ?hops ?_ ?_ ?_ ?_ ?_ ?_; (case hops => wpe_ops)))
  | `(tactic| wpe_ext «I31.GET») => `(tactic| (refine wp_i31_get_n (k := ?k) ?hops ?_ ?_ ?_ ?_ ?hi ?_; (case hops => wpe_ops); (case hi => with_reducible assumption); all_goals (try simp only [extv_u, extv_s])))
  | `(tactic| wpe_ext «EXTERN.CONVERT_ANY») => `(tactic| (refine wp_extern_convert_any_e (r := ?r) ?hops ?_ ?_ ?_ ?_ ?_ ?_ ?_; (case hops => wpe_ops_any)))
  | `(tactic| wpe_ext «ANY.CONVERT_EXTERN») => `(tactic| (refine wp_any_convert_extern_r (r := ?r) ?hops ?_ ?_ ?_ ?_ ?hr ?_; (case hops => wpe_ops); (case hr => with_reducible assumption)))
  | `(tactic| wpe_ext «REF.CAST») => `(tactic| (refine wp_ref_cast_e (r := ?r) ?hops ?_ ?_ ?_ ?_ ?_ ?_ ?hok ?_; (case hops => wpe_ops_any); (case hok => ((try simp only [castOk_smemSet, castOk_sgSet]); with_reducible assumption))))
  | `(tactic| wpe_ext «REF.TEST») => `(tactic| (refine wp_ref_test_e (r := ?r) ?hops ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?hk0; (case hops => wpe_ops_any); (case' hk0 => wpe_cast_no)))
  | `(tactic| wpe_ext BR_ON_CAST) => `(tactic| (refine wp_br_on_cast_e (r := ?r) ?hops ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?hk0; (case hops => wpe_ops_any); (case' hk0 => wpe_cast_no)))
  | `(tactic| wpe_ext BR_ON_CAST_FAIL) => `(tactic| (refine wp_br_on_cast_fail_e (r := ?r) ?hops ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?hk0; (case hops => wpe_ops_any); (case' hk0 => wpe_cast_no)))

end Jeongbon.Elab
