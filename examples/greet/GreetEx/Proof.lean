import GreetEx.Spec
import GreetEx.Contracts
import Jeongbon.Assemble.BootMem
import Jeongbon.Assemble.CompVerify
import Jeongbon.Lib.Abi

/-! # greet 컴포넌트의 최종 정리: 문자열을 내리고, 코어 함수를 부르고, 결과를 들어올리고, 결과 자리를 치운다 -/

namespace GreetEx
open Jeongbon Jeongbon.Wasm Jeongbon.Logic Jeongbon.Rules Jeongbon.Assemble Jeongbon.Lib Jeongbon.Abi Asm
open Fn.greet (hello)

noncomputable section

/-- 코어 export 셋의 계약 -/
def K : Contracts where
  names := ["cabi_realloc", "greet", "cabi_post_greet"]
  pre nm P s args := (nm = "cabi_realloc" ∧ P ∧ ∃ n L, Fn.cabi_realloc.pre H F m n L G s args) ∨
    (nm = "greet" ∧ P ∧ ∃ p n L L', Fn.greet.pre H F m p n L L' G s args) ∨
    (nm = "cabi_post_greet" ∧ ∃ r n L L', Fn.cabi_post_greet.pre H F m r n L L' G s args)
  post nm s args s' vs := (nm = "cabi_realloc" ∧ ∃ n L, Fn.cabi_realloc.pre H F m n L G s args ∧ Fn.cabi_realloc.post H F m n L G s args s' vs) ∨
    (nm = "greet" ∧ ∃ p n L L', Fn.greet.pre H F m p n L L' G s args ∧ Fn.greet.post H F m p n L' G s args s' vs) ∨
    (nm = "cabi_post_greet" ∧ ∃ r n L L', Fn.cabi_post_greet.pre H F m r n L L' G s args ∧ Fn.cabi_post_greet.post H F m L' G s args s' vs)
  num h := by
    rcases h with ⟨-, n, L, -, p, rfl, -⟩ | ⟨-, p, n, L, L', -, rfl, -⟩ | ⟨-, r, n, L, L', -, rfl, -⟩ <;> rfl

/-- 쉬는 동안: 할당자가 성하고 상수 글이 그대로다 -/
def J (_ : comp.A) (s : store) : Prop := ∃ L, World H F m s L G ∧ txt s m 1048576 7 = hello

theorem glob0 : sgval (cS M) (cM M) x0 = none := by kernel_rfl
theorem pages : bootPages M = 17 := by kernel_rfl
theorem heapOk : bootHeapB H M = true := by kernel_rfl
theorem hello0 : ((List.range 7).map fun i => bootLd M (1048576 + i) 1) = hello := by kernel_rfl

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]

/-- 상수 글은 할당자 밖을 지키는 연산에 그대로다 -/
theorem hello_eff {s s' : store} {P : Nat → Prop} (he : Eff m s s' P) (hl : 1048724 ≤ mlen s m)
    (hP : ∀ a, 1048576 ≤ a → a < 1048584 → P a) (h : txt s m 1048576 7 = hello) : txt s' m 1048576 7 = hello :=
  (he.txt (by omega) fun i hi => hP _ (by omega) (by omega)).trans h

theorem low {L : List (Nat × Nat)} {a : Nat} (h : a < 1048592) : Kept H L a :=
  .low (by unfold H; simp only; omega) (.inl h) (.inl (by unfold H; simp only; omega))

theorem export_ok (nm : String) (ex : Export) (hx : comp.iface.exports nm = some ex) : ExportOkC comp K J nm ex := by
  have hx' : (if nm = "greet" then some greet else none) = some ex := hx
  split at hx' <;> simp only [Option.some.injEq, reduceCtorEq] at hx'
  subst hx'
  refine ⟨rfl, rfl, ?_⟩
  rintro a args s hs ⟨L, hw, hh1⟩ ⟨name, n, rfl⟩ hg tk
  have hn : n = (utf8Encode name).length := by
    have := hg.1.2 0 (Nat.zero_lt_one) (Nat.zero_lt_one)
    cases this with
    | string _ _ _ h => exact h
    | special h => exact absurd rfl h
  refine lower_flat (by simp [flattenTypes, greet, flattenType, MAX_FLAT_PARAMS]) (lower_cons (lower_str rfl rfl rfl rfl (by simp [K]) mem0 hn fun hn32 => ⟨.inl ⟨rfl, trivial, n, L, rfl, hw, hn32⟩, ?_⟩))
  -- `realloc`이 돌아온 뒤 이름을 적는다
  intro s1 vs hp
  rcases hp with ⟨-, n1, L1, ⟨h1, hw1, -⟩, p, rfl, hp32, he1, hpost⟩ | ⟨h, -⟩ | ⟨h, -⟩
  rotate_left
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  obtain rfl : n1 = n := by simpa using h1.symm
  refine ⟨p, rfl, hp32, .inl trivial, fun hl => ?_⟩
  obtain ⟨L2, hL2, hw2, ht2, he2⟩ := World.put hn.symm (hpost.imp_right fun h => ⟨h.1, h.2.1, h.2.2.2.2⟩) hl
  have hh2 := hello_eff he2 (Nat.le_trans hw1.lo he1.len) (fun a _ h => low (by omega)) (hello_eff he1 hw1.lo (fun a _ h => low (by omega)) hh1)
  refine lower_nil ⟨by simp [K, greet], fun vs hv => ?_⟩
  obtain ⟨_, -, rfl, hv1⟩ := carries_cons hv
  obtain ⟨_, -, rfl, hv2⟩ := carries_cons hv1
  obtain rfl := carries_nil hv2
  refine ⟨.inr (.inl ⟨rfl, trivial, p, n1, L2, L1, rfl, hw2, hp32, hn32, hL2, hh2⟩), ?_⟩
  -- 본체가 돌아온 뒤 결과를 들어올린다
  intro s3 vs rs hp3 hrs
  rcases hp3 with ⟨h, -⟩ | ⟨-, p', n', L3, L4, ⟨h3, hw3, -, -, hL3, -⟩, rfl, r1, r2, r3, r4, r5⟩ | ⟨h, -⟩
  · exact absurd h (by decide)
  rotate_left
  · exact absurd h (by decide)
  obtain ⟨rfl, rfl⟩ : p' = p ∧ n' = n1 := by simpa [eq_comm] using h3
  obtain rfl : rs = [1048584] := by simpa [coreResults, valNat, uval] using hrs.symm
  refine lift_str rfl rfl rfl mem0 (str := "Hello, " ++ name ++ "!") (.inl trivial) (fun _ _ => ?_) fun _ => ?_
  · rw [r1, r5, ht2, utf8Encode_append, utf8Encode_append]; rfl
  refine ⟨⟨name, .UTF8, n', .UTF8, _, rfl, rfl⟩, by simp [K, greet], fun vs hv => ?_⟩
  obtain ⟨_, -, rfl, hv1⟩ := carries_cons hv
  obtain rfl := carries_nil hv1
  refine ⟨.inr (.inr ⟨rfl, 1048584, n' + 8, _, L4, rfl, r2, by decide, r1, r1 ▸ ?_, by omega, .here⟩), ?_⟩
  · have := r2.cap; omega
  -- `post-return` 뒤
  intro s4 vs rs' hp4 hrs'
  rcases hp4 with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, r, n4, L5, L6, ⟨h4, hw5, -⟩, rfl, hw6, he6⟩
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  rotate_left
  refine ⟨L6, hw6, ?_⟩
  exact hello_eff he6 hw5.lo (fun a _ h => low (by omega)) (hello_eff r4 hw3.lo (fun a _ h => ⟨low (by omega), .inl h⟩) hh2)

end

theorem init_ok (I : Impl) : J comp.init («$sof» (bootZ M)) := by
  useI I, noHost
  have hs := cshape inst
  have hw := boot_world (H := H) hs bootOk heapOk
  rw [glob0] at hw
  refine ⟨[], hw, ?_⟩
  rw [← hello0]
  exact List.map_congr_left fun i hi => boot_sld hs bootOk 1 _ (by have := List.mem_range.mp hi; rw [pages]; omega)

theorem exports_ok (I : Impl) : ∀ nm ∈ K.names, ∃ fa t1 t2, expB (cM M).EXPORTS nm fa = true ∧ tys[fa]? = some (t1, t2) ∧ CoreOk I M comp K nm fa t1 := by
  useI I, noHost
  intro nm hnm
  simp only [K, List.mem_cons, List.not_mem_nil, or_false] at hnm
  rcases hnm with rfl | rfl | rfl
  · refine ⟨3, _, _, by kernel_rfl, rfl, ?_⟩
    rintro s args P hw hS (⟨-, hP, n, L, hp⟩ | ⟨h, -⟩ | ⟨h, -⟩) -
    rotate_left
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    refine ⟨_, _, _, c_realloc I hS hw hP n L G, hp, fun s' vs hq => ⟨.inl ⟨rfl, n, L, hp, hq⟩, ?_⟩⟩
    obtain ⟨p, -, -, he, -⟩ := hq; exact he.funcs.trans hS
  · refine ⟨4, _, _, by kernel_rfl, rfl, ?_⟩
    rintro s args P hw hS (⟨h, -⟩ | ⟨-, hP, p, n, L, L', hp⟩ | ⟨h, -⟩) -
    · exact absurd h (by decide)
    rotate_left
    · exact absurd h (by decide)
    refine ⟨_, _, _, c_greet I hS hw hP p n L L' G, hp, fun s' vs hq => ⟨.inr (.inl ⟨rfl, p, n, L, L', hp, hq⟩), ?_⟩⟩
    exact hq.2.2.1.funcs
  · refine ⟨2, _, _, by kernel_rfl, rfl, ?_⟩
    rintro s args P hw hS (⟨h, -⟩ | ⟨h, -⟩ | ⟨-, r, n, L, L', hp⟩) -
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    rotate_left
    refine ⟨_, _, _, c_post I hS hw (.inl (by decide)) r n L L' G, hp, fun s' vs hq => ⟨.inr (.inr ⟨rfl, r, n, L, L', hp, hq⟩), ?_⟩⟩
    exact hq.2.1.funcs

theorem begins_ok (I : Impl) : Begins comp K J := by
  useI I, noHost
  exact begins_of export_ok

def proof (I : Impl) : CompProof I M comp where
  K := K
  J := J
  tys := tys
  inst := inst
  code := code
  bootOk := bootOk
  tysOk := tysOk
  startWf := by rw [show startInstrs (startOf M) = [] from rfl]; simp [WfL]
  start := compStart_none rfl (init_ok I)
  exports := exports_ok I
  begins := begins_ok I

/-- **최종 정리** -/
theorem verified : Wasm.Verified Lock.bytes spec :=
  compVerified bytes_eq bytes.valid linkOk fun I => ⟨proof I⟩

end
end GreetEx
