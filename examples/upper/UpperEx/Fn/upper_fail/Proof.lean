import UpperEx.Fn.upper_fail.Deps
import UpperEx.Mem
import Jeongbon.Tool.Io

/-! # `fail`: 바깥이 실패했을 때만 부른다. 돌아오지 않는다. -/

namespace UpperEx
open Jeongbon.Wasm Jeongbon.Wasm.Wasi Jeongbon.Logic Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib Jeongbon.Assemble

jb_io UpperEx.Fn.upper_fail
  requires args = [] ∧ w.failed = true ∧ w.err = [] ∧ w.out <+: w.inp.map up
  ensures False
  by
    hw_go
    hw_step c_proc_exit
    rintro _ _ _ ⟨⟩

end UpperEx
