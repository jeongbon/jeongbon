import BestEx.Link
import BestEx.Vals
import Jeongbon.Assemble.BootMem
import Jeongbon.Assemble.CompFns

/-! # best 컴포넌트의 최종 정리: 값 변환은 일반 정리(`export_of`)가 끝냈고, 여기서는 코어 함수의 계약을 명세의 값으로 읽는다 -/

namespace BestEx
open Jeongbon Jeongbon.Wasm Jeongbon.Logic Jeongbon.Rules Jeongbon.Assemble Jeongbon.Lib Jeongbon.Abi Asm

noncomputable section

def bestFn : CFn where
  name := "best"
  ι := Nat × Nat × List (Nat × Nat)
  pre i := Fn.best.pre F m i.1 i.2.1 i.2.2
  post i := Fn.best.post F m i.1 i.2.1 i.2.2
  num _ h := by
    refine ⟨by rw [h.1]; rfl, ?_⟩
    rcases Nat.eq_zero_or_pos _ with h0 | h0
    · exact (h.2.1 h0).2.2.funcs
    · exact (h.2.2 (by omega)).2.2.2.2.2.2.funcs

def postFn : CFn where
  name := "cabi_post_best"
  ι := List (Nat × Nat)
  trap := false
  pre L := Fn.cabi_post_best.pre F m L
  post L := Fn.cabi_post_best.post F m L
  num _ h := ⟨by rw [h.1]; rfl, h.2.2.funcs⟩

/-- 코어 export 셋의 계약 -/
def Fs : List CFn := [reFn H F m G "cabi_realloc", bestFn, postFn]
abbrev K : Contracts := .of Fs

abbrev Inv (_ : comp.A) (_ : List (Nat × Nat)) (_ : store) : Prop := True
abbrev J (a : comp.A) (s : store) : Prop := ∃ L, World H F m s L G ∧ Inv a L s

theorem glob0 : sgval (cS M) (cM M) x0 = none := by kernel_rfl
theorem heapOk : bootHeapB H M = true := by kernel_rfl

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]

theorem export_ok (nm : String) (ex : Export) (hx : comp.iface.exports nm = some ex) : ExportOkC comp K J nm ex := by
  have hx' : (if nm = "best" then some best else none) = some ex := hx
  split at hx' <;> simp only [Option.some.injEq, reduceCtorEq] at hx'
  subst hx'
  refine export_of rfl rfl rfl (fun _ _ _ => .of (by simp [Fs]) rfl rfl rfl rfl trivial) (fun _ _ _ => trivial) (by simp [Fs, bestFn, best, Contracts.of]) ?_
  intro a args s L L0 flat vs tk _ hfit hw _ cx hargs hv
  -- 놓인 인자: 목록의 주소와 길이
  have hf : flatN cx.reverseDirection MAX_FLAT_PARAMS best.ft.params = [.i32, .i32] := rfl
  rw [hf] at hargs hv
  unfold ArgsAt at hargs
  have h2 : (flattenTypes cx.reverseDirection best.ft.params).length = 2 := rfl
  rw [h2, ite_eq_right (show ¬ 2 > MAX_FLAT_PARAMS by decide)] at hargs
  obtain ⟨v, rfl⟩ : ∃ v, args = [v] := by
    match args, hfit with
    | [v], _ => exact ⟨v, rfl⟩
    | _ :: _ :: _, h => exact h.2.elim
  simp only [best, Lib.nm, HFTuple] at hargs
  obtain ⟨-, v1, v2, L1, L2, e1, rfl, h1, rfl, -, rfl⟩ := hargs
  rw [List.append_nil] at e1 hw; subst e1
  obtain ⟨xs, rfl⟩ : ∃ xs, v = .list xs := by cases v <;> first | exact ⟨_, rfl⟩ | (simp only [HoldsFlat] at h1)
  simp only [HoldsFlat] at h1
  obtain ⟨w1, w2, q, L', e2, rfl, ⟨t1, y1, rfl, -, c1⟩, ⟨t2, y2, rfl, -, c2⟩, hal, hle, hseq⟩ := h1
  obtain ⟨a1, a2, rest, rfl⟩ : ∃ a1 a2 rest, flat = a1 :: a2 :: rest := by
    match flat, e2 with
    | a1 :: a2 :: rest, _ => exact ⟨a1, a2, rest, rfl⟩
  simp only [List.zip_cons_cons, List.zip_nil_left, List.cons_append, List.nil_append, List.cons.injEq, Prod.mk.injEq, and_true] at e2
  obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := e2
  obtain ⟨_, b1, rfl, hv1⟩ := carries_cons hv
  obtain ⟨_, b2, rfl, hv2⟩ := carries_cons hv1
  obtain rfl := carries_nil hv2
  obtain rfl : a1 = q := c1
  obtain rfl : a2 = xs.length := c2
  rw [size4 rfl] at hseq hw
  rw [align4 rfl] at hal
  have hq : a1 % 4 = 0 := by unfold alignTo at hal; omega
  obtain ⟨xs, rfl, hb, hat⟩ := holds_items (s := s) (m := m) rfl rfl (p := a1) hq (L0 := L0) (i := 0) hseq
  rw [blk, ← bk_app, hb] at hw
  rw [List.length_map] at *
  have hpre : bestFn.pre (a1, xs.length, L0) s [i32c a1, i32c xs.length] := ⟨rfl, hw, b1, b2⟩
  refine ⟨of_pre (by simp [Fs]) (fun _ => trivial) hpre, fun s2 vs' rs hpost hrs => ?_⟩
  -- 본체의 결과
  obtain ⟨rfl, r0, r1⟩ := of_post (f := bestFn) (by simp [Fs]) hpre hpost
  dsimp only at r0 r1
  obtain rfl : rs = [1048576] := by simpa [coreResults, valNat, uval] using hrs.symm
  have hf2 : flatN cx MAX_FLAT_RESULTS best.ft.result = [.i32] := rfl
  rw [hf2]
  -- 결과 자리를 치우는 일은 두 갈래에 같다
  have post : ∀ ws, World H F m s2 (if sld32 s2 m x0 1048576 = 0 then L0 else bk (sld32 s2 m x0 1048580) (sld32 s2 m x0 1048584) L0) G →
      "cabi_post_best" ∈ K.names ∧ ∀ vs, CarriesAll ([CoreValType.i32].zip [1048576]) vs → K.pre "cabi_post_best" False s2 vs ∧
        ∀ s4 vs' rs', K.post "cabi_post_best" s2 vs s4 vs' → coreResults vs' = some rs' → ∃ L, World H F m s4 L G ∧ Inv (comp.next a nm [.list (xs.map Item.val)] ws) L s4 := by
    intro ws hw2
    refine ⟨of_mem (f := postFn) (by simp [Fs]), fun vs hv => ?_⟩
    obtain ⟨_, -, rfl, hv1⟩ := carries_cons hv
    obtain rfl := carries_nil hv1
    have hp : postFn.pre L0 s2 [i32c 1048576] := ⟨rfl, hw2⟩
    exact ⟨of_pre (f := postFn) (by simp [Fs]) (fun h => nomatch h) hp, fun s4 vs' _ h _ => ⟨L0, (of_post (f := postFn) (by simp [Fs]) hp h).2.1, trivial⟩⟩
  rcases Nat.eq_zero_or_pos xs.length with h0 | h0
  · obtain ⟨t0, w2, -⟩ := r0 h0
    have hl : 1048728 ≤ mlen s2 m := w2.lo
    refine ⟨[.variant "none" none], [], true, res_at rfl (by decide) (by omega) (ret_none (by omega) t0), .inl trivial, fun ws hws => ?_⟩
    simp only [SameL] at hws
    obtain ⟨w, _, rfl, h1, rfl⟩ := hws
    obtain rfl := same_none h1
    exact ⟨⟨xs, rfl, .inl ⟨List.eq_nil_of_length_eq_zero h0, rfl⟩⟩, post _ (by rw [ite_eq_left t0]; exact w2)⟩
  · obtain ⟨t0, t1, t2, t3, t4, w2, he⟩ := r1 (by omega)
    have hl : 1048728 ≤ mlen s2 m := w2.lo
    obtain ⟨x, -, ⟨x1, x2, x3, x4⟩, hx⟩ := isBest hat h0
    have ht : txt s2 m (nmA s m a1 (bi s m a1 xs.length)) (nmL s m a1 (bi s m a1 xs.length)) = utf8Encode x.name := by
      rw [he.txt x1 fun i hi => ?_, x2]
      have w3 := w2; rw [bk_pos (by omega)] at w3
      have hb := w3.ai.nonzero (List.mem_cons_self ..)
      have hc := le_cls (nmL s m a1 (bi s m a1 xs.length))
      have hlo : 1048728 ≤ nmA s m a1 (bi s m a1 xs.length) := hb.1
      refine ⟨Kept.ofBlk w2 ⟨_, _, by rw [bk_pos (by omega)]; exact List.mem_cons_self .., by omega, by omega⟩, .inr (by omega)⟩
    have hle2 : nmA s m a1 (bi s m a1 xs.length) + nmL s m a1 (bi s m a1 xs.length) ≤ mlen s2 m := Nat.le_trans x1 he.len
    refine ⟨[.variant "some" (some { x with enc := x.enc }.val)], _, true, res_at rfl (by decide) (by omega)
      (ret_some rfl rfl (by decide) (by omega) t0 (by rw [t1, t2]; exact hle2) (by rw [t1, t2]; exact ht) (t3.trans x3) (t4.trans x4)), .inl trivial, fun ws hws => ?_⟩
    simp only [SameL] at hws
    obtain ⟨w, _, rfl, h1, rfl⟩ := hws
    obtain ⟨enc, rfl⟩ := same_some h1
    exact ⟨⟨xs, rfl, .inr ⟨x, enc, hx, rfl⟩⟩, post _ (by rw [ite_eq_right (by omega), t1, t2]; exact w2)⟩

end

theorem init_ok (I : Impl) : J comp.init («$sof» (bootZ M)) := by
  useI I, noHost
  have hw := boot_world (H := H) (cshape inst) bootOk heapOk
  rw [glob0] at hw
  exact ⟨[], hw, trivial⟩

theorem exports_ok (I : Impl) : ∀ nm ∈ K.names, ∃ fa t1 t2, expB (cM M).EXPORTS nm fa = true ∧ tys[fa]? = some (t1, t2) ∧ CoreOk I M comp K nm fa t1 := by
  have hn : (Fs.map (·.name)).Nodup := by simp [Fs, reFn, bestFn, postFn]
  intro nm hnm
  simp only [Contracts.of, Fs, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hnm
  rcases hnm with rfl | rfl | rfl
  · refine ⟨4, _, _, by kernel_rfl, rfl, coreOk_of (n := 1) hn (by simp [Fs]) fun s P hS hw hP i => ?_⟩
    useI I, noHost
    exact c_cabi_realloc hS hw (hP rfl) i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2 G
  · refine ⟨2, _, _, by kernel_rfl, rfl, coreOk_of (n := 1) hn (by simp [Fs]) fun s P hS hw hP i => ?_⟩
    useI I, noHost
    exact c_best hS hw (hP rfl) i.1 i.2.1 i.2.2
  · refine ⟨3, _, _, by kernel_rfl, rfl, coreOk_of (n := 0) hn (by simp [Fs]) fun s P hS hw hP i => ?_⟩
    useI I, noHost
    exact c_cabi_post_best hS hw (.inl (by decide)) i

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
end BestEx
