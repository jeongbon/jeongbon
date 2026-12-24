import Jeongbon.Valid.Mod

/-! # 모듈 검사기 (무신뢰)

`check m = some mt`이면 명세의 `Module_ok m mt`가 성립한다. 증명은 판정기 안에 들어 있다.
-/

namespace Jeongbon.Valid
open Jeongbon.Wasm

def check (m : module) : Option moduletype := solV (sol_Module_ok m)

theorem check_sound {m : module} {mt : moduletype} (h : check m = some mt) : Module_ok m mt := by
  unfold check solV at h
  cases e : sol_Module_ok m with
  | none => rw [e] at h; cases h
  | some s =>
    rw [e] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    exact s.2

end Jeongbon.Valid
