import UpperEx.Spec
import Jeongbon.Lib.Txt
import Jeongbon.Tool.Fn

/-! # 모듈이 늘 지키는 것: 스택 꼭대기와 메모리 길이. 버퍼는 1048576부터 1024바이트다. -/

namespace UpperEx
open Jeongbon.Wasm Jeongbon.Rules Jeongbon.Lib Jeongbon.Elab

@[wpe_unfold] def Mem (m : moduleinst) (S : store) : Prop := MemOk S m x0 ∧ sgval S m x0 = some (i32c 1048576) ∧ mlen S m = 1114112

end UpperEx
