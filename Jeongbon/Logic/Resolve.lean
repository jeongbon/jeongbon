import Jeongbon.Trusted.Wasm.Sem

/-! # 아무것도 내놓지 않은 호스트의 링크 (무신뢰) -/

namespace Jeongbon.Wasm

theorem resolve_nil (m : module) : resolve m [] = [] := by
  cases m with
  | MODULE _ is => cases is with
    | «%» is => cases is <;> rfl

end Jeongbon.Wasm
