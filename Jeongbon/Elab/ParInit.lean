import Jeongbon.Elab.Par
import Jeongbon.Elab.Tab

/-! # 스레드 증명 속의 `memory.init` (무신뢰, design.md 8.12)

표 명령의 전술(`Elab/Tab.lean`)까지 들여오면 다른 스레드 증명이 무거워지므로 따로 둔다. 데이터를 채우는 모듈만 import한다. -/

namespace Jeongbon.Logic.Conc
open Jeongbon.Wasm Jeongbon.Assemble Jeongbon.Rules Jeongbon.Elab Jeongbon.Lib

/-- 스레드가 자기 칸에 하는 `memory.init`: 문맥에 세그먼트의 길이 `(sdbytes S m y).length = n`이 있어야 한다 -/
macro_rules
  | `(tactic| wpe_ext «MEMORY.INIT») => `(tactic| (refine wp_minit_e (i := ?i) (j := ?j) (n := ?n) ?hops (by wpe_hook) ?hP ?hA ?_ ?_ ?_ ?_ ?_ ?_ ?h0 ?h1 ?_ ?h3 ?hk; (case hops => wpe_ops); (case hP => (try dsimp only); wpe_hook); (case hA => wpe_hook); (case h0 => wpe_trng); (case h1 => wpe_trng); (case h3 => first | assumption | ((try simp only [sdbytes_smemSet, sdbytes_sgSet]); omega) | wpe_trng); (case' hk => wpe_tin)))

end Jeongbon.Logic.Conc
