import BackupEx.Fn.backup_fail.Deps
import BackupEx.Mem
import Jeongbon.Tool.Io

/-! # `fail`: 바깥이 실패했을 때만 부른다. 돌아오지 않는다. -/

namespace BackupEx
open Jeongbon.Wasm Jeongbon.Wasm.Wasi Jeongbon.Logic Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib Jeongbon.Assemble

jb_io BackupEx.Fn.backup_fail
  requires args = [] ∧ Bad w
  ensures False
  by
    unfold Bad at *
    hw_go
    hw_step c_proc_exit
    rintro _ _ _ ⟨⟩

end BackupEx
