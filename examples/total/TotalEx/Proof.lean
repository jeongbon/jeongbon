import TotalEx.Link
import TotalEx.Fn._async_lift_total.Proof
import Jeongbon.Assemble.BootMem

/-! # total 컴포넌트의 최종 정리 -/

namespace TotalEx
open Jeongbon Jeongbon.Wasm Jeongbon.Logic Jeongbon.Logic.Conc Jeongbon.Rules Jeongbon.Assemble Jeongbon.Assemble.React Jeongbon.Lib Jeongbon.Tool Jeongbon.Abi Asm

jb_co_link TotalEx

section
variable {I : Impl} {names : Nat → Option String}

theorem kok (I : Impl) (_ : NamesOk Asm.imps names) : KOk.{0} (envOf I M prog tys names) (Kt F m) := kok_of (by simp) (by simp)

theorem only {nm : String} {e : Export} (h : prog.iface.exports nm = some e) : nm = "total" ∧ e = total := by
  have h : (if nm = "total" then some total else none) = some e := h
  split at h <;> cases h
  exact ⟨‹_›, rfl⟩

theorem run_ok (hN : NamesOk Asm.imps names) : ExpOk (envOf I M prog tys names) (Kt F m) (Inv m) "total" total := by
  useI I, noHost
  refine exp_stream mem0 (cb := "[callback][async-lift]total") (t := .u32) rfl ⟨rfl, rfl⟩ rfl rfl plain ?_
  rintro W s t o hI hL hnb hreq
  -- 부를 수 있는 것은 바깥이 스트림을 만들어 둔 때뿐이다
  rcases hI with ((⟨f, rfl, -, -⟩ | ⟨o', e, f, h1, h2, l, V', h3, rfl⟩) | ⟨t', g, -, -, l, V', -, rfl⟩)
  · exact hreq.elim
  · obtain ⟨-, rfl, -, hs⟩ := hreq
    refine ⟨?_, st o e (some (t + 1)), { ob := f }, e, l, fun _ s => Mem m s, h1, src h1, rfl, hs, h3, fun _ => .inl (show 1 < TMAX by decide), show 0 < TMAX by decide, rfl, quiet_ne h2, h2.1, ?_⟩
    · obtain ⟨rd, wr, got, -, -, rfl, -⟩ := h3
      exact ⟨Int.le_refl 0, rfl, rfl⟩
    intro i l2 V2 s2 h4 h5 _ h6
    co_call at__async_lift_total c__async_lift_total t o e i f l2 V2
    · exact ⟨rfl, h5, h1, h2, rfl, rfl, h6, id⟩
    · rintro _ _ s' _ ⟨h7, rfl, h8⟩ - - -
      exact ⟨by rw [h7]; rfl, 0, by decide, h7, rfl, .inl (fin_rest h8)⟩
  · cases hreq.2.2.1

/-- 콜백이 받을 사건이 없다: 읽기는 함수 안에서 기다린다 -/
theorem back_ok : CbOk (envOf I M prog tys names) (Kt F m) (Inv m) "[callback][async-lift]total" total := by
  useI I, noHost
  refine cb_ok (fun W s h => ⟨(inv_no h).1, fun i g r => (inv_no h).2 i g r .cxl (by rintro _ ⟨⟩)⟩) ?_
  rintro W s g r h - - -
  exact ⟨fun h1 => ((inv_no h).2 _ _ _ _ (by rintro _ ⟨⟩) h1).elim, fun ws h1 => ((inv_no h).2 _ _ _ _ (by rintro _ ⟨⟩) h1).elim⟩

theorem no_ent (nm : String) : EntOk (envOf I M prog tys names) (Kt F m) (Inv m) nm total ∧ EntCxl (envOf I M prog tys names) (Kt F m) (Inv m) nm total := by
  useI I, noHost
  exact ent_none fun _ _ i g r _ h => (inv_no h).2 i g r _ (by rintro _ ⟨⟩)

theorem no_cancel {w : prog.W} {c : Nat} : ¬ prog.req w (.cancel c) := by cases w <;> exact id

theorem rinv (I : Impl) (hN : NamesOk Asm.imps names) : RInv (envOf I M prog tys names) (Kt F m) (Inv m) where
  moves := moves mem0
  exps nm e h := by obtain ⟨rfl, rfl⟩ := only h; exact run_ok hN
  ents nm e h h1 := by obtain ⟨rfl, rfl⟩ := only h; exact (no_ent _).1
  cxls nm e h h1 := by obtain ⟨rfl, rfl⟩ := only h; exact (no_ent _).2
  cancel W s c _ h := (no_cancel h).elim
  cbs nm e cb h h1 _ := by obtain ⟨rfl, rfl⟩ := only h; cases h1; exact back_ok

end

theorem pages : bootPages M = 17 := by kernel_rfl

theorem init_ok (I : Impl) (_ : NoShared («$sof» (bootZ M))) : Inv m { w := prog.init } («$sof» (bootZ M)) := by
  useI I, noHost
  have hs := cshape inst
  have hq : Quiet ({} : HV) := ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩
  exact .inl (.inl ⟨fun _ => none, rfl, hq, (boot_memOk hs (by kernel_rfl)).1, (boot_mlen hs).trans (by rw [pages])⟩)

jb_co_module TotalEx

end TotalEx
