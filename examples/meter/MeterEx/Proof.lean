import MeterEx.Link
import MeterEx.Fn.tick.Proof
import Jeongbon.Assemble.BootMem

/-! # meter 컴포넌트의 최종 정리 -/

namespace MeterEx
open Jeongbon Jeongbon.Wasm Jeongbon.Logic Jeongbon.Logic.Conc Jeongbon.Rules Jeongbon.Assemble Jeongbon.Assemble.React Jeongbon.Lib Jeongbon.Tool Jeongbon.Abi Asm

jb_co_link MeterEx

section
variable {I : Impl} {names : Nat → Option String}

theorem kok (I : Impl) (_ : NamesOk Asm.imps names) : KOk.{0} (envOf I M prog tys names) (Kt F m) := kok_of (by simp) (by simp)

theorem tick_ok (hN : NamesOk Asm.imps names) : ExpOk (envOf I M prog tys names) (Kt F m) (Inv m) "tick" tick := by
  refine exp_one closed mem0 rfl ⟨rfl, rfl⟩ rfl (by decide) (by decide) (by rintro W s ⟨n, rfl, -⟩; exact quiet0) ?_
  rintro W s task args ⟨n, rfl, hm⟩ - - hreq hf
  obtain rfl : args = [] := by cases args with | nil => rfl | cons => exact hf.elim
  refine ⟨.inl (show 0 < TMAX by decide), .inl (show 1 < TMAX by decide), ?_⟩
  co_call at_tick c_tick n
  · exact ⟨rfl, rfl, rfl, rfl, hm, id⟩
  · rintro _ _ s' _ ⟨t, ht, rfl, rfl, rfl, hm'⟩ - - -
    have hn := hm.1
    refine ⟨rfl, [.int (((t : Int) - n) % 2 ^ 32)], ?_, ⟨⟨by omega, by omega⟩, trivial⟩, .inl (show 1 < TMAX by decide), rfl, rfl, quiet0, ⟨t, rfl, rfl⟩, t, rfl, hm'⟩
    show [i32c _] = [i32c _]
    congr 2; omega

theorem rinv (I : Impl) (hN : NamesOk Asm.imps names) : RInv (envOf I M prog tys names) (Kt F m) (Inv m) where
  moves := moves_quiet closed (by rintro W s ⟨n, rfl, -⟩; exact quiet0)
  exps nm e h := by
    have h : (if nm = "tick" then some tick else none) = some e := h
    split at h <;> cases h
    subst nm; exact tick_ok hN
  ents nm e h h1 := by
    have h : (if nm = "tick" then some tick else none) = some e := h
    split at h <;> cases h; cases h1
  cxls nm e h h1 := by
    have h : (if nm = "tick" then some tick else none) = some e := h
    split at h <;> cases h; cases h1
  cancel W s c _ h := (closed.cancel _ _ h).elim
  cbs nm e cb h _ h1 := by
    have h : (if nm = "tick" then some tick else none) = some e := h
    split at h <;> cases h; cases h1

end

theorem pages : bootPages M = 17 := by kernel_rfl

theorem init_ok (I : Impl) (_ : NoShared («$sof» (bootZ M))) : Inv m { w := prog.init } («$sof» (bootZ M)) := by
  useI I, noHost
  have hs := cshape inst
  refine ⟨0, rfl, by decide, (boot_mlen hs).trans (by rw [pages]), ?_⟩
  exact (boot_sld hs bootOk 4 _ (by rw [pages]; omega)).trans (by kernel_rfl)

jb_co_module MeterEx

end MeterEx
