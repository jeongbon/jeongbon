import Jeongbon.Assemble.ReactT

/-!
# 스트림의 값이 놓이는 자리 (무신뢰, design.md 8.12.1의 2)

- `Words`: 선형 메모리의 32비트 단어들. `dst_words`: 그 자리는 읽기의 버퍼가 된다.
-/

set_option linter.unusedSectionVars false

namespace Jeongbon.Assemble.React
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Logic.Conc Jeongbon.Wasm.ScDrf Jeongbon.Rules Jeongbon.Abi Jeongbon.Decode Jeongbon.Assemble Jeongbon.Valid Jeongbon.Lib

section
variable {E : Env0} {K : Contracts} {G : Type} {I : CW E.C (WT G) → store → Prop}

variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]

/-- 평탄 값 하나짜리 값을 메모리에 적는다 -/
theorem store_one {cn : Canon} {T : Prop} {m : moduleinst} (h0 : m.MEMS[0]? = some 0) (hz : cn.cx.mem = 0) {cx : Opts} (hc : CxOk cx cn) {t : ValType} (h1 : isOne t) {a : Val} (hv : Fits AnyH t a) {q : Nat} {s : store}
    (hM : MemOk s m x0) (ha : szOne t ∣ q) (hl : q + szOne t ≤ mlen s m) : VWP K cn T (Abi.store cx q t a) (fun _ s' => Wrote m t q a s s') s := by
  obtain ⟨e1, e2⟩ := size_one (cx := cx) h1
  have hp : PlainT t ∧ ScalarT t := by cases t <;> simp only [isOne, Bool.false_eq_true] at h1 <;> exact ⟨rfl, rfl⟩
  have hin : In [(q, elemSize cx t)] q (elemSize cx t) := ⟨_, List.mem_cons_self .., Nat.le_refl _, Nat.le_refl _⟩
  refine (nr_store t hp.2 q a).vwp (vwp_mono ?_ (store_ok (inw_arena h0 hz (s0 := s) (q := q) (n := elemSize cx t)) ⟨hc.mem, hc.m64⟩ (P := AnyH) (fun _ _ => .inr (ghost_mover h0 hz fun w hb => w.inb _ hb)) t hp.1 hv
    (by rw [e2]; exact ha) ⟨by simp, by simpa [e1] using hl, by simp, .refl hM, rfl, fun _ => rfl⟩ hin))
  rintro - s' ⟨L', w, -, -, h3⟩
  exact ⟨by have := w.eff; rw [e1] at this; exact this, w.len, w.glob, holds_ld h1 hv h3⟩

/-! ## `u32` 버퍼 -/

/-- 받은 값 `got`이 `p`부터 놓여 있다 -/
def Words (m : moduleinst) (p : Nat) (got : List Val) (s : store) : Prop := got = (wds s m p got.length).map fun x : Nat => Val.int x

/-- `u32` 배열은 스트림에서 읽은 값의 자리이다. `Mem`은 메모리의 다른 사실이고, 배열 밖만 지키면 남는다. -/
theorem dst_words {m : moduleinst} (h0 : m.MEMS[0]? = some 0) {f : Buf} (hz : f.c.cx.mem = 0) (hc : CxOk f.cx f.c) (ha : 4 ∣ f.ptr) {Mem : store → Prop} (hM : ∀ s, Mem s → MemOk s m x0 ∧ f.ptr + 4 * f.n ≤ mlen s m)
    (hk : ∀ s s', Mem s → Eff m s s' (fun x => x < f.ptr ∨ f.ptr + 4 * f.n ≤ x) → mlen s' m = mlen s m → (∀ x, sgval s' m x = sgval s m x) → Mem s') :
    Dst K .u32 f fun got s => Mem s ∧ Words m f.ptr got s := by
  rintro T got v s ⟨h1, h2⟩ h3 h4
  obtain ⟨x, rfl⟩ : ∃ x, v = .int x := by cases v <;> simp [Fits] at h4; exact ⟨_, rfl⟩
  obtain ⟨g1, g2⟩ := hM s h1
  have e1 : elemSize f.cx .u32 = 4 := (size_one (cx := f.cx) (t := .u32) rfl).1
  rw [e1]
  refine vwp_mono ?_ (store_one h0 hz hc (t := .u32) rfl h4 g1 (show 4 ∣ _ by omega) (show _ + 4 ≤ _ by omega))
  rintro - s' ⟨w1, w2, w3, w4⟩
  dsimp only [szOne, AtOne] at w1 w4
  refine ⟨hk s s' h1 ⟨w1.funcs, w1.mem, w1.len, w1.cap, fun a b c => w1.same a b (by omega)⟩ w2 w3, ?_⟩
  unfold Words at *
  simp only [Fits] at h4
  rw [List.length_append, List.length_singleton, wds_succ, List.map_append]
  have e2 : wds s' m f.ptr got.length = wds s m f.ptr got.length := wds_congr fun i hi => w1.ld _ (by omega) fun j hj => .inl (by omega)
  rw [e2, ← h2]
  refine congrArg _ ?_
  rw [Nat.mul_comm 4 got.length, show sld32 s' m x0 (f.ptr + got.length * 4) = x.toNat from w4]
  simp; omega

end
end Jeongbon.Assemble.React
