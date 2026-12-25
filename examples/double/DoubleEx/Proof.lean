import DoubleEx.Link
import DoubleEx.Fn._async_lift_double.Proof
import Jeongbon.Assemble.BootMem

/-! # double 컴포넌트의 최종 정리 -/

namespace DoubleEx
open Jeongbon Jeongbon.Wasm Jeongbon.Logic Jeongbon.Logic.Conc Jeongbon.Rules Jeongbon.Assemble Jeongbon.Assemble.React Jeongbon.Assemble.React.Multi Jeongbon.Lib Jeongbon.Tool Jeongbon.Abi Asm

jb_co_link DoubleEx

section
variable {I : Impl} {names : Nat → Option String}

theorem kok (I : Impl) (_ : NamesOk Asm.imps names) : KOk.{0} (envOf I M prog tys names) (Kt F m) := kok_of (by simp) (by simp)

theorem fns (hN : NamesOk Asm.imps names) : CfFn (Kt F m) (cf I F tys names m) where
  core nm e h d t args cl is o W s h1 h2 h3 h4 h5 hW := by
    useI I, noHost
    obtain ⟨rfl, rfl⟩ := only h
    obtain ⟨-, rfl, e, rfl⟩ := h1
    obtain ⟨i, rfl⟩ := List.length_eq_one_iff.mp h4
    co_call at__async_lift_double c__async_lift_double t o e i
    · exact ⟨rfl, (h5 i (List.mem_singleton.mpr rfl)).2, rfl, hW, id⟩
    · rintro _ _ s' _ ⟨h7, rfl, h8⟩ - - -
      rw [h7]
      exact ⟨rfl, run_exit (cf := cf I F tys names m) (d := ()) (m := fun _ => Mem m) (rs := {}) (r := csr t) cfok h8 rfl rfl rfl ((cfok (K := Kt F m) (I := I) (F := F) (tys := tys) (names := names) (m := m)).exps _ _ h) fun _ h => h⟩
  set _ _ _ _ _ _ _ _ _ _ _ _ _ _ h := by cases h
  yld _ _ _ _ _ _ _ _ _ _ h := by cases h
end

theorem pages : bootPages M = 17 := by kernel_rfl

def d0 : Unit := ()
theorem init_ok (I : Impl) (_ : NoShared («$sof» (bootZ M))) : Mem m («$sof» (bootZ M)) := by
  useI I, noHost
  have hs := cshape inst
  have hl : mlen («$sof» (bootZ M)) m = 1114112 := (boot_mlen hs).trans (by rw [pages])
  exact ⟨(boot_memOk hs (by kernel_rfl)).1, by rw [hl]; exact ⟨Nat.le_refl _, by decide⟩⟩

jb_co_module DoubleEx

end DoubleEx
