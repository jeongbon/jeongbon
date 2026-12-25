import AskEx.Link
import AskEx.Fn._async_lift_ask.Proof
import AskEx.Fn._callback__async_lift_ask.Proof
import AskEx.Fn.ask_sleep.Proof
import AskEx.Fn.ask_take.Proof
import Jeongbon.Assemble.BootMem

/-! # ask 컴포넌트의 최종 정리 -/

namespace AskEx
open Jeongbon Jeongbon.Wasm Jeongbon.Logic Jeongbon.Logic.Conc Jeongbon.Rules Jeongbon.Assemble Jeongbon.Assemble.React Jeongbon.Assemble.React.Multi Jeongbon.Lib Jeongbon.Tool Jeongbon.Abi Asm

jb_co_link AskEx

section
variable {I : Impl} {names : Nat → Option String}

theorem kok (I : Impl) (_ : NamesOk Asm.imps names) : KOk.{0} (envOf I M prog tys names) (Kt F m) := kok_of (by simp) (by simp)

theorem fns (hN : NamesOk Asm.imps names) : CfFn (Kt F m) (cf I F tys names m) where
  core nm e h d t args cl is o W s h1 h2 h3 h4 h5 hW := by
    useI I, noHost
    have hcb := (cfok (K := Kt F m) (tys := tys) (names := names) I (by rfl)).exps _ _ h
    obtain ⟨rfl, rfl⟩ := only h
    obtain ⟨-, o, e, rfl, rfl, rfl⟩ := h1
    obtain ⟨i, rfl⟩ := List.length_eq_one_iff.mp h4
    co_call at__async_lift_ask c__async_lift_ask t o e i d
    · exact ⟨rfl, (h5 i (List.mem_singleton.mpr rfl)).2, rfl, hW, id⟩
    · rintro _ _ s' _ h7 h8 h9 h10
      obtain ⟨v, rfl, -⟩ := h7.out
      exact ⟨rfl, h7.back I (by rfl) h8 h10 (by rw [h9]; exact hcb)⟩
  set nm e cb h hcb d g r w es n ws W s _ hF he hme hso hws hW := by
    useI I, noHost
    have hcb1 := (cfok (K := Kt F m) (tys := tys) (names := names) I (by rfl)).exps _ _ h
    obtain ⟨rfl, rfl⟩ := only h
    cases hcb
    refine wake I (by rfl) hF he hme hso hws hW fun ev i c V hw => ?_
    co_call at__callback__async_lift_ask c__callback__async_lift_ask r.task ev i c
    · exact ⟨rfl, hw, id⟩
    · rintro _ _ s' _ h7 h8 h9 h10
      obtain ⟨v, rfl, -⟩ := h7.out
      exact ⟨rfl, h7.back I (by rfl) h8 (h10.trans hme) (by rw [h9, he]; exact hcb1)⟩
  yld nm e cb _ _ d g r W s _ h := by
    obtain ⟨p, k, tx, si, S, x, -, -, -, -, h, -⟩ := h
    cases h
end

theorem pages : bootPages M = 17 := by kernel_rfl

def d0 : D := fun _ => none
theorem init_ok (I : Impl) (_ : NoShared («$sof» (bootZ M))) : Mx m d0 [] (fun _ => []) («$sof» (bootZ M)) := by
  useI I, noHost
  have hs := cshape inst
  have hl : mlen («$sof» (bootZ M)) m = 1114112 := (boot_mlen hs).trans (by rw [pages])
  exact ⟨⟨(boot_memOk hs (by kernel_rfl)).1, by rw [hl]; exact ⟨Nat.le_refl _, by decide⟩⟩, cell_nil, (fun _ _ _ _ h => by cases h), fun _ _ h => by cases h⟩

jb_co_module AskEx

end AskEx
