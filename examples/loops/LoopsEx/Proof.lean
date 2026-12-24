import LoopsEx.Asm
import LoopsEx.Fn.loops_sq.Proof
import LoopsEx.Fn.sumsq.Proof
import LoopsEx.Fn.fib.Proof
import LoopsEx.Fn.sum.Proof
import LoopsEx.Fn.max3.Proof

/-! # loops 모듈의 최종 정리: export마다 함수 계약을 명세에 잇는다 -/

namespace LoopsEx
open Jeongbon Jeongbon.Wasm Jeongbon.Logic Jeongbon.Rules Jeongbon.Assemble Asm

/-- 이 모듈의 증명한 export들은 저장소를 쓰지 않는다 -/
abbrev J (_ : seq.A) (_ : store) : Prop := True

theorem fib_ok (I : Impl) : ExportOk I M seq J "fib" 6 [.I32] := by
  intro s a args hw hinv _ hargs
  useI I, noHost
  obtain ⟨v, vs, hv, rfl, h⟩ := args_i32 hargs
  obtain rfl := argsOk_nil h
  obtain ⟨fi, hfi, hm, hF⟩ := fn_fib hinv.1 hw
  refine ⟨1, _, _, Fn.fib.contract _ 6 rfl (by decide) hF rfl rfl (by rw [hm]; kernel_rfl) v
      ((Nat.lt_or_ge v 1000).imp id fun h => ⟨rfl, v, h, rfl⟩),
    ⟨rfl, hfi, hv⟩, ?_⟩
  rintro s' vs ⟨rfl, rfl⟩
  exact ⟨rfl, hinv⟩

theorem sum_ok (I : Impl) : ExportOk I M seq J "sum" 9 [.I32] := by
  intro s a args hw hinv hreq hargs
  useI I, noHost
  obtain ⟨n, vs, hn, rfl, h⟩ := args_i32 hargs
  obtain rfl := argsOk_nil h
  have hn' : n < 2^32 - 1 := by
    have h1 : n ≠ 2^32 - 1 := fun e => hreq rfl (by subst e; rfl)
    omega
  obtain ⟨fi, hfi, hm, hF⟩ := fn_sum hinv.1 hw
  refine ⟨1, _, _, Fn.sum.contract (.inl (by decide)) _ hF rfl rfl n, ⟨rfl, hfi, hn'⟩, ?_⟩
  rintro s' vs ⟨rfl, rfl⟩
  exact ⟨rfl, hinv⟩

theorem max3_ok (I : Impl) : ExportOk I M seq J "max3" 8 [.I32, .I32, .I32] := by
  intro s a args hw hinv _ hargs
  useI I, noHost
  obtain ⟨p, vs, hp, rfl, h1⟩ := args_i32 hargs
  obtain ⟨q, vs, hq, rfl, h2⟩ := args_i32 h1
  obtain ⟨r, vs, hr, rfl, h3⟩ := args_i32 h2
  obtain rfl := argsOk_nil h3
  obtain ⟨fi, hfi, hm, hF⟩ := fn_max3 hinv.1 hw
  refine ⟨1, _, _, Fn.max3.contract (.inl (by decide)) _ hF rfl rfl p q r, ⟨rfl, hfi, hp, hq, hr⟩, ?_⟩
  rintro s' vs ⟨rfl, h⟩
  exact ⟨h, hinv⟩

theorem sumsq_ok (I : Impl) : ExportOk I M seq J "sumsq" 10 [.I32, .I32] := by
  intro s a args hw hinv _ hargs
  useI I, noHost
  obtain ⟨p, vs, hp, rfl, h1⟩ := args_i32 hargs
  obtain ⟨q, vs, hq, rfl, h2⟩ := args_i32 h1
  obtain rfl := argsOk_nil h2
  obtain ⟨fi, hfi, hm, hF⟩ := fn_sumsq hinv.1 hw
  obtain ⟨fiSq, hfiSq, hmSq, hFSq⟩ := fn_loops_sq hinv.1 hw
  refine ⟨1, _, _, Fn.sumsq.contract (.inl (by decide)) (aSq := 0) _ 0 rfl (by decide) hF rfl rfl (by rw [hm]; kernel_rfl)
    (Fn.loops_sq.contract (.inl (by decide)) _ hFSq rfl rfl) p q, ⟨⟨rfl, hfi, hp, hq⟩, hfiSq⟩, ?_⟩
  rintro s' vs ⟨rfl, rfl⟩
  exact ⟨rfl, hinv⟩

noncomputable def proof (I : Impl) : ModProof I M seq where
  tys := tys
  J := J
  inst := inst
  code := code
  bootOk := bootOk
  tysOk := tysOk
  startWf := by rw [show startInstrs (startOf M) = [] from rfl]; simp [WfL]
  start := start_none rfl trivial
  exports := by
    intro nm hnm
    simp only [seq, List.mem_cons, List.not_mem_nil, or_false] at hnm
    rcases hnm with rfl | rfl | rfl | rfl
    · exact ⟨10, _, _, by kernel_rfl, rfl, sumsq_ok I⟩
    · exact ⟨6, _, _, by kernel_rfl, rfl, fib_ok I⟩
    · exact ⟨9, _, _, by kernel_rfl, rfl, sum_ok I⟩
    · exact ⟨8, _, _, by kernel_rfl, rfl, max3_ok I⟩
  access := fun _ _ _ _ _ _ _ h _ => h.elim

/-- **최종 정리** -/
theorem verified : Wasm.Verified Lock.bytes spec :=
  verified_of bytes_eq bytes.valid linkOk fun I => ⟨proof I⟩

end LoopsEx
