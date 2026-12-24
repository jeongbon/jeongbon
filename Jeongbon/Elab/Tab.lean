import Jeongbon.Elab.VecMem
import Jeongbon.Rules.Tab

/-! # 엔진: 표 명령과 조각 (`table.*`, `elem.drop`, `memory.init`, `data.drop`) (무신뢰, design.md 8.8)

부수 조건: 표가 32비트 꼴(`TabOk S m x`), 색인이 `stlen S m x` 안, 조각이 있음(`ElemOk`, `DataOk`). -/
namespace Jeongbon.Elab
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Rules

/-- `TabOk`: 쓰기를 지나 가정으로 -/
syntax "wpe_tabok_r" : tactic
macro_rules
  | `(tactic| wpe_tabok_r) => `(tactic| first
      | with_reducible assumption
      | (with_reducible apply tabOk_stabSet; wpe_tabok_r)
      | (with_reducible apply tabOk_selemDrop; wpe_tabok_r)
      | (with_reducible apply tabOk_smemSet; wpe_tabok_r)
      | (with_reducible apply tabOk_sgSet; wpe_tabok_r)
      | (with_reducible refine tabOk_sgrowt _ ?_ ?_; focus wpe_tabok_r; focus (try simp only [wpe_ld]; omega))
      | wpe_hook)
macro "wpe_tabok" : tactic => `(tactic| (try wpe_tabok_r))
macro_rules
  | `(tactic| wpe_memok_r) => `(tactic| (simp only [memOk_stabSet, memOk_sgrowt, memOk_selemDrop, memOk_sdataDrop]; wpe_memok_r))

/-- 표의 범위 조건 -/
macro "wpe_trng" : tactic => `(tactic| (
  (try dsimp only)
  (try simp (disch := first | omega | wpe_tabok_r) only [wpe_ld, stlen_sgrowt])
  first | with_reducible assumption | omega | wpe_hook))
macro "wpe_tin" : tactic => `(tactic| (intro _hz; (try dsimp only at _hz)))

macro_rules
  | `(tactic| wpe_ext «TABLE.SIZE») => `(tactic| (refine wp_table_size_e ?_ ?_ ?_ ?_ ?_ ?ht ?hk; (case ht => wpe_tabok); (case' hk => intro _hl)))
  | `(tactic| wpe_ext «TABLE.GET») => `(tactic| (refine wp_table_get_s (i := ?i) ?hops ?_ ?_ ?_ ?_ ?_ ?_ ?hb ?hk; (case hops => wpe_ops); (case hb => wpe_trng); (case' hk => intro _hrw); all_goals (try simp (disch := wpe_trng) only [sref_stabSet_same, sref_stabSet_ne])))
  | `(tactic| wpe_ext «TABLE.SET») => `(tactic| (refine wp_table_set_e (i := ?i) (r := ?r) ?hops ?hR ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?hb ?hk; (case hops => wpe_ops); (case hR => wpe_wild); (case hb => wpe_trng); (case' hk => wpe_tin)))
  | `(tactic| wpe_ext «TABLE.GROW») => `(tactic| (refine wp_table_grow_e (n := ?n) (r := ?r) ?hops ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?ht ?hR ?hfail ?hk; (case hops => wpe_ops); (case hR => wpe_wild); (case ht => wpe_tabok); (case' hk => (intro _hl; wpe_tin))))
  | `(tactic| wpe_ext «TABLE.FILL») => `(tactic| (refine wp_table_fill_e (d := ?d) (r := ?r) (n := ?n) ?hops ?hR ?_ ?_ ?_ ?_ ?_ ?_ ?h0 ?h1 ?hk; (case hops => wpe_ops); (case hR => wpe_wild); (case h0 => wpe_trng); (case h1 => wpe_trng); (case' hk => wpe_tin)))
  | `(tactic| wpe_ext «TABLE.COPY») => `(tactic| (refine wp_table_copy_e (d := ?d) (s := ?s) (n := ?n) ?hops ?hR ?_ ?_ ?_ ?_ ?_ ?_ ?h0 ?h1 ?h2 ?h3 ?hk; (case hops => wpe_ops); (case hR => wpe_wild); (case h0 => wpe_trng); (case h1 => wpe_trng); (case h2 => wpe_trng); (case h3 => wpe_trng); (case' hk => wpe_tin)))
  | `(tactic| wpe_ext «TABLE.INIT») => `(tactic| (refine wp_table_init_e (i := ?i) (j := ?j) (n := ?n) ?hops ?hR ?_ ?_ ?_ ?_ ?_ ?_ ?h0 ?h1 ?h2 ?h3 ?hk; (case hops => wpe_ops); (case hR => wpe_wild); (case h0 => wpe_trng); (case h1 => wpe_trng); (case h2 => wpe_trng); (case h3 => wpe_trng); (case' hk => wpe_tin)))
  | `(tactic| wpe_ext «ELEM.DROP») => `(tactic| (refine wp_elem_drop_e ?hR ?_ ?_ ?_ ?_ ?_ ?h ?hk; (case hR => wpe_wild); (case h => first | with_reducible assumption | wpe_hook); (case' hk => wpe_tin)))
  | `(tactic| wpe_ext «MEMORY.INIT») => `(tactic| (refine wp_memory_init_s (i := ?i) (j := ?j) (n := ?n) ?hops ?hR ?hA ?_ ?_ ?_ ?_ ?_ ?_ ?h0 ?h1 ?_ ?h3 ?hk; (case hops => wpe_ops); (case hR => wpe_wild); (case hA => wpe_wild); (case h0 => wpe_trng); (case h1 => wpe_trng); (case h3 => wpe_trng); (case' hk => wpe_tin)))
  | `(tactic| wpe_ext «DATA.DROP») => `(tactic| (refine wp_data_drop_s ?hR ?_ ?_ ?_ ?_ ?_ ?h ?hk; (case hR => wpe_wild); (case h => first | with_reducible assumption | wpe_hook); (case' hk => wpe_tin)))

end Jeongbon.Elab
