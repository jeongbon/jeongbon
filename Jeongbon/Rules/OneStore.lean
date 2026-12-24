import Jeongbon.Rules.One

/-! # 쓰기: 폭과 뜻 (무신뢰, design.md 8.8) -/

set_option linter.unusedSectionVars false

namespace Jeongbon.Rules
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab Jeongbon.Num Jeongbon.Decode

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]
  {R : Foot}

/-- 쓰기 명령 `STORE t so`는 값 `c`의 `k`바이트 `leb k (g c)`를 쓴다 -/
structure StoreSem (t : numtype) (so : Option (storeop_ t)) (k : Nat) (g : num_ t → Nat) : Prop where
  pos : 0 < k
  width : storeN t so / 8 = k
  iwf : ∀ x ao, idx.wf x → memarg.wf ao → instr.wf (.STORE t so x ao)
  step : ∀ {z z' : state} {x : idx} {ao : memarg} {n : Nat} {c : num_ t}, state.wf z → n < 2^32 → num_.wf t c →
    idx.wf x → memarg.wf ao → «$with_mem» z x (n + uval ao.OFFSET) k (leb k (g c)) = some z' →
    Step (.«%;%» z [.CONST .I32 (uN.«%» n), .CONST t c, .STORE t so x ao]) (.«%;%» z' [])
  inv : ∀ {z z' : state} {x : idx} {ao : memarg} {V2 l'' : List instr},
    BaseOf (.STORE t so x ao) (.«%;%» z (V2 ++ [.STORE t so x ao])) (.«%;%» z' l'') →
    ∃ (at' : addrtype) (a : num_ (addrtype.to_numtype at')) (c : num_ t),
      V2 = [.CONST (addrtype.to_numtype at') a, .CONST t c] ∧
      ∀ n, instr.CONST (addrtype.to_numtype at') a = .CONST .I32 (uN.«%» n) →
      ((l'' = [] ∧ «$with_mem» z x (n + uval ao.OFFSET) k (leb k (g c)) = some z') ∨
       ∃ mi, «$mem» z x = some mi ∧ mi.BYTES.length < n + uval ao.OFFSET + k)

theorem wm_intro {z z' : state} {x : idx} {n o k : Nat} {bs : List byte}
    (h : «$with_mem» z x (n + o) k bs = some z') :
    ((((((ratDiv (((8 * k : Nat) : Rat)) (((8 : Nat) : Nat) : Rat) >>= fun v2 => ratToNat v2) >>= fun v3 => some v3) >>=
      fun v4 => «$with_mem» z x (n + o) v4 bs) >>= fun v5 => some v5) >>= fun v6 =>
        some (@config.«%;%» v6 [])) >>= fun v7 => some v7) = some (.«%;%» z' []) := by
  rw [rat_div8]; simp [bind, Option.bind, rat_toNat, h]

theorem wm_inv {z z' : state} {x : idx} {n o k : Nat} {bs : List byte} {l'' : List instr}
    (h : ((((((ratDiv (((8 * k : Nat) : Rat)) (((8 : Nat) : Nat) : Rat) >>= fun v2 => ratToNat v2) >>= fun v3 => some v3) >>=
      fun v4 => «$with_mem» z x (n + o) v4 bs) >>= fun v5 => some v5) >>= fun v6 =>
        some (@config.«%;%» v6 [])) >>= fun v7 => some v7) = some (.«%;%» z' l'')) :
    l'' = [] ∧ «$with_mem» z x (n + o) k bs = some z' := by
  rw [rat_div8] at h
  simp only [bind, Option.bind, rat_toNat] at h
  cases hw : «$with_mem» z x (n + o) k bs with
  | none => simp [hw] at h
  | some z2 =>
    simp only [hw, Option.some.injEq, config.«%;%».injEq] at h
    obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩

theorem leb_wf (k w : Nat) : ∀ b ∈ leb k w, byte.wf b := fun b hb => byte_wf_of (bytes_wf_leb k w b hb)

theorem leb_mod (k w N : Nat) (h : k ≤ N) : leb k (w % 256 ^ N) = leb k w := by
  induction k generalizing w N with
  | zero => rfl
  | succ k ih =>
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    have h1 : w % 256 ^ (M + 1) % 256 = w % 256 := Nat.mod_mod_of_dvd _ ⟨256 ^ M, by rw [Nat.pow_succ']⟩
    have h2 : w % 256 ^ (M + 1) / 256 = w / 256 % 256 ^ M := by rw [Nat.pow_succ']; exact Nat.mod_mul_right_div_self ..
    simp only [leb]; rw [h1, h2, ih _ _ (by omega)]

theorem wrap_bytes {M j : Nat} (c : iN M) : «$ibytes_» (8 * j) («$wrap__» M (8 * j) c) = leb j (uval c) := by
  rw [ibytes_leb]
  simp only [«$wrap__», mkuN, uval]
  rw [show 2 ^ (8 * j) = 256 ^ j by rw [Nat.pow_mul], Nat.mod_mod, leb_mod _ _ _ (Nat.le_refl _)]

set_option hygiene false in
macro "store_inv " K:term:max E:term:max : tactic => `(tactic| (
  intro z z' x ao V2 l'' hb
  change «Base.STORE» _ _ at hb
  generalize hc : config.«%;%» z (V2 ++ [_]) = c at hb
  generalize hc' : config.«%;%» z' l'' = c' at hb
  cases hb
  all_goals (injection hc with e1 e2; subst e1
             obtain ⟨rfl, hl⟩ := snoc_inv (show V2 ++ _ = [_, _] ++ [_] from e2)
             cases hl)
  all_goals try (injection hc' with e3 e4; subst e3 e4)
  all_goals try subst hc'
  all_goals refine ⟨_, _, _, rfl, fun n hn => ?_⟩
  all_goals (first
    | (exfalso; cases hn; done)
    | (cases hn; right; exact oob_inv (k := $K) (o := uval ao.OFFSET) ‹_›)
    | (left
       simp only [decide_eq_true_eq] at *
       have hbs : (_ : List byte) = _ := ‹_›
       have hcomp : (_ : Option config) = some _ := ‹_›
       cases hn
       subst hbs
       have hh := wm_inv (k := $K) (n := n) (o := uval ao.OFFSET) hcomp
       refine ⟨hh.1, ?_⟩
       exact Eq.trans (congrArg (fun b => «$with_mem» z x (n + uval ao.OFFSET) $K b) (by first | exact ($E _).symm | exact ($E _ ‹_›).symm)) hh.2))))

theorem store_i32 : StoreSem .I32 none 4 uval where
  pos := by decide
  width := rfl
  iwf x ao h1 h2 := instr.wf.STORE (by simp) h1 h2
  step := by
    intro z z' x ao n c hz hn hc hx hao hw
    exact «Base.STORE.sound» (.«s_store-num-val_I32_I32» («b*» := leb 4 (uval c)) (wm_intro (k := 4) (o := uval ao.OFFSET) hw)
      hz (u32wf _ hn) hc hx hao (leb_wf _ _) (by simp only [decide_eq_true_eq]; exact (ibytes_leb 4 c).symm))
  inv := by
    store_inv 4 (ibytes_leb 4)

theorem store_i64 : StoreSem .I64 none 8 uval where
  pos := by decide
  width := rfl
  iwf x ao h1 h2 := instr.wf.STORE (by simp) h1 h2
  step := by
    intro z z' x ao n c hz hn hc hx hao hw
    exact «Base.STORE.sound» (.«s_store-num-val_I32_I64» («b*» := leb 8 (uval c)) (wm_intro (k := 8) (o := uval ao.OFFSET) hw)
      hz (u32wf _ hn) hc hx hao (leb_wf _ _) (by simp only [decide_eq_true_eq]; exact (ibytes_leb 8 c).symm))
  inv := by
    store_inv 8 (ibytes_leb 8)

/-- 실수의 비트 값 -/
def fencOf : (t : numtype) → num_ t → Nat
  | .F32, c => fenc 32 c
  | .F64, c => fenc 64 c
  | _, _ => 0

theorem fencOf_f32 (c : num_ .F32) : fencOf .F32 c = fenc 32 c := rfl
theorem fencOf_f64 (c : num_ .F64) : fencOf .F64 c = fenc 64 c := rfl

theorem nbytes_f32 (c : num_ .F32) (hc : num_.wf .F32 c) :
    «$nbytes_» .F32 c = leb 4 (fencOf .F32 c) := by
  show littleEndian (fbitsOf 32 c) = _
  rw [(enc32 c hc).2.1]
  have e2 := le_bitsOf (k := 4) (w := fenc 32 c)
  rw [show (8 * 4 : Nat) = 32 from rfl] at e2
  rw [e2]; rfl

theorem nbytes_f64 (c : num_ .F64) (hc : num_.wf .F64 c) :
    «$nbytes_» .F64 c = leb 8 (fencOf .F64 c) := by
  show littleEndian (fbitsOf 64 c) = _
  rw [(enc64 c hc).2.1]
  have e2 := le_bitsOf (k := 8) (w := fenc 64 c)
  rw [show (8 * 8 : Nat) = 64 from rfl] at e2
  rw [e2]; rfl

theorem store_f32 : StoreSem .F32 none 4 (fencOf .F32) where
  pos := by decide
  width := rfl
  iwf x ao h1 h2 := instr.wf.STORE (by simp) h1 h2
  step := by
    intro z z' x ao n c hz hn hc hx hao hw
    exact «Base.STORE.sound» (.«s_store-num-val_I32_F32» («b*» := leb 4 (fencOf .F32 c)) (wm_intro (k := 4) (o := uval ao.OFFSET) hw)
      hz (u32wf _ hn) hc hx hao (leb_wf _ _) (by simp only [decide_eq_true_eq]; exact (nbytes_f32 c hc).symm))
  inv := by
    store_inv 4 nbytes_f32

theorem store_f64 : StoreSem .F64 none 8 (fencOf .F64) where
  pos := by decide
  width := rfl
  iwf x ao h1 h2 := instr.wf.STORE (by simp) h1 h2
  step := by
    intro z z' x ao n c hz hn hc hx hao hw
    exact «Base.STORE.sound» (.«s_store-num-val_I32_F64» («b*» := leb 8 (fencOf .F64 c)) (wm_intro (k := 8) (o := uval ao.OFFSET) hw)
      hz (u32wf _ hn) hc hx hao (leb_wf _ _) (by simp only [decide_eq_true_eq]; exact (nbytes_f64 c hc).symm))
  inv := by
    store_inv 8 nbytes_f64

theorem store_p32 (j : Nat) (hj : j = 1 ∨ j = 2) :
    StoreSem .I32 (some (storeop_.inst0.«%» (.«%» (8 * j)))) j uval where
  pos := by omega
  width := Nat.mul_div_cancel_left _ (by decide)
  iwf x ao h1 h2 := instr.wf.STORE (by
    intro v hv; cases hv
    exact .«%» (.«%» (by rcases hj with rfl | rfl <;> decide)) (by rcases hj with rfl | rfl <;> decide)) h1 h2
  step := by
    intro z z' x ao n c hz hn hc hx hao hw
    exact «Base.STORE.sound» (.«s_store-pack-val_I32_I32» («b*» := leb j (uval c)) (wm_intro (k := j) (o := uval ao.OFFSET) hw)
      (by rcases hj with rfl | rfl <;> rfl)
      hz (u32wf _ hn) hc hx hao (leb_wf _ _) (by simp only [decide_eq_true_eq]; exact (wrap_bytes c).symm))
  inv := by
    store_inv j (wrap_bytes)

theorem store_p64 (j : Nat) (hj : j = 1 ∨ j = 2 ∨ j = 4) :
    StoreSem .I64 (some (storeop_.inst0.«%» (.«%» (8 * j)))) j uval where
  pos := by omega
  width := Nat.mul_div_cancel_left _ (by decide)
  iwf x ao h1 h2 := instr.wf.STORE (by
    intro v hv; cases hv
    exact .«%» (.«%» (by rcases hj with rfl | rfl | rfl <;> decide)) (by rcases hj with rfl | rfl | rfl <;> decide)) h1 h2
  step := by
    intro z z' x ao n c hz hn hc hx hao hw
    exact «Base.STORE.sound» (.«s_store-pack-val_I32_I64» («b*» := leb j (uval c)) (wm_intro (k := j) (o := uval ao.OFFSET) hw)
      (by rcases hj with rfl | rfl | rfl <;> rfl)
      hz (u32wf _ hn) hc hx hao (leb_wf _ _) (by simp only [decide_eq_true_eq]; exact (wrap_bytes c).symm))
  inv := by
    store_inv j (wrap_bytes)

theorem wp_storen_e {Φ : state → List instr → Prop} {z : state} {V rest : List instr}
    {t : numtype} {so : Option (storeop_ t)} {k : Nat} {g : num_ t → Nat} (hL : StoreSem t so k g)
    {x : idx} {ao : memarg} {n : Nat} {c : num_ t}
    (hops : V.drop (V.length - 2) = [.CONST .I32 (uN.«%» n), .CONST t c])
    (hz : state.wf z) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest) (hn : n < 2 ^ 32)
    (hx : idx.wf x) (hao : memarg.wf ao) (hb : n + uval ao.OFFSET + k ≤ (mbytes z x).length)
    (hA : AccOk R z x (n + uval ao.OFFSET) k true)
    (hR : Keep R z (memSet z x (n + uval ao.OFFSET) (leb k (g c))))
    (hk : state.wf (memSet z x (n + uval ao.OFFSET) (leb k (g c))) →
      WPK R Φ (memSet z x (n + uval ao.OFFSET) (leb k (g c))) (V.take (V.length - 2) ++ rest)) :
    WPK R Φ z (V ++ [.STORE t so x ao] ++ rest) := by
  have hp := hL.pos
  have hl : (leb k (g c)).length = k := leb_length _ _
  have hz' := memSet_wf hz (bytes_wf_leb k (g c)) (ea := n + uval ao.OFFSET) (x := x) (by rw [hl]; exact hb)
  have hw := with_mem_eq (z := z) (x := x) (ea := n + uval ao.OFFSET) (bs := leb k (g c)) (by omega) (by omega)
  rw [hl] at hw
  have hc : num_.wf t c := by
    have h : instr.wf (.CONST t c) := hV _ (List.mem_of_mem_drop (by rw [hops]; simp))
    cases h; assumption
  refine wp_ops_e hops rfl hz hVa hV hrest rfl (by simp) (by simp) (hL.iwf x ao hx hao) ?_ ?_ rfl
    (by intro y hy; simp only [fpI, fpP, effAddr_2 hops, hL.width, List.mem_singleton] at hy; subst hy; exact hA)
  · exact ⟨_, _, hL.step hz hn hc hx hao hw, hz', by simp [WfL]⟩
  · intro V2 z' l'' hb'
    obtain ⟨at', a, c', rfl, h⟩ := hL.inv hb'
    refine ⟨rfl, fun he => ?_⟩
    simp only [List.cons.injEq, and_true] at he
    obtain ⟨he1, he2⟩ := he
    cases he2
    rcases h n he1 with ⟨rfl, hw'⟩ | ⟨mi', hm', hlt'⟩
    · rw [hw] at hw'; cases hw'
      exact ⟨hR, by simpa using hk hz'⟩
    · obtain ⟨mi, hm, hB⟩ := mem_of_mbytes (z := z) (x := x) (by omega)
      rw [hm] at hm'; cases hm'; rw [hB] at hlt'; omega

end
end Jeongbon.Rules
