import Jeongbon.Lib.Wasi
import Jeongbon.Trusted.Wasm.WasiSys

/-!
# 나머지 WASI 함수의 계약 (무신뢰, design.md 8.12의 2)

`Trusted/Wasm/WasiSys.lean`의 `SysFn`은 모두 계약 하나(`sys_con`)로 지나간다. 함수마다의 계약은 그것을 그 함수의 말로 옮긴 것이다.
-/

namespace Jeongbon.Lib.Wasi
open Jeongbon.Wasm Jeongbon.Wasm.Wasi Jeongbon.Logic Jeongbon.Logic.Conc Jeongbon.Rules Jeongbon.Assemble Jeongbon.Lib
set_option linter.unusedSectionVars false

/-- 저장소에서 본, 시킨 일과 적을 자리들 -/
def reqS (F : SysFn) (s : store) (m : moduleinst) (a : List Nat) : Op × List (Nat × Nat) :=
  let bs := (F.ins a).map fun r => txt s m r.1 r.2
  match F.bufs a with
  | .none => (F.op a bs [], F.outs a)
  | .gather base n => (F.op a bs (gather s m base n), F.outs a)
  | .scatter base n => (F.op a bs (List.replicate ((iovs s m base n).map (·.2)).sum 0), iovs s m base n ++ F.outs a)

/-- 저장소에서 본, 넘긴 자리들이 메모리 안 -/
def InS (F : SysFn) (s : store) (m : moduleinst) (a : List Nat) : Prop :=
  (∀ r ∈ F.fixed a, r.1 + r.2 ≤ mlen s m) ∧
    match F.bufs a with
    | .none => True
    | .gather b n | .scatter b n => ∀ k, k < n → sld32 s m x0 (b + 8 * k) + sld32 s m x0 (b + 8 * k + 4) ≤ mlen s m

theorem Cons.req {F : SysFn} {v : View} {s : store} {m : moduleinst} (h : Cons v (smbytes s m x0)) {a : List Nat} {q : Op × List (Nat × Nat)}
    (hq : F.req a v = some q) : q = reqS F s m a := by
  unfold SysFn.req at hq
  simp only [bind, Option.bind_eq_some_iff] at hq
  obtain ⟨bs, h1, hq⟩ := hq
  have hb : bs = (F.ins a).map fun r => txt s m r.1 r.2 :=
    mapM_eq (fun r _ y hy => by rw [(h.bytes hy).1, txt_eq]) h1
  subst hb
  unfold reqS
  cases hb : F.bufs a <;> simp only [hb, pure, Option.some.injEq, Option.bind_eq_some_iff] at hq ⊢
  · exact hq.symm
  · obtain ⟨l, h2, d, h3, rfl⟩ := hq
    rw [h.gather h2 h3]
  · obtain ⟨l, h2, rfl⟩ := hq
    rw [h.iovs h2]

theorem Cons.sysIn {F : SysFn} {v : View} {s : store} {m : moduleinst} (h : Cons v (smbytes s m x0)) {a : List Nat} (hi : InS F s m a) : F.In a v := by
  intro sz hsz
  obtain rfl := h.2 _ hsz
  refine ⟨hi.1, ?_⟩
  have h2 := hi.2
  have h1 := hi.1
  unfold SysFn.fixed at h1
  cases hb : F.bufs a <;> simp only [hb] at h1 h2 ⊢
  all_goals
    intro sz hsz'
    obtain rfl := h.2 _ hsz'
    refine ⟨h1 (_, _) (by simp), fun k hk p len hp hl => ?_⟩
    rw [h.u32 hp, h.u32 hl]; exact h2 k hk

theorem InS.regs {F : SysFn} {s : store} {m : moduleinst} {a : List Nat} (hi : InS F s m a) : ∀ r ∈ (reqS F s m a).2, r.1 + r.2 ≤ mlen s m := by
  have h1 := hi.1; have h2 := hi.2
  have ho : ∀ r ∈ F.outs a, r.1 + r.2 ≤ mlen s m := fun r hr => h1 r (by unfold SysFn.fixed; simp [hr])
  unfold reqS
  cases hb : F.bufs a <;> simp only [hb] at h2 ⊢
  · exact ho
  · exact ho
  · intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · unfold iovs at hr
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hr
      exact h2 k (List.mem_range.mp hk)
    · exact ho r hr

/-- 돌아온 뒤: 자리마다 `bss`가 적혔고, 세상에는 부름 하나가 더해졌다 -/
def sysPost (F : SysFn) (m : moduleinst) (a : List Nat) (w : Wasm.Wasi.World) (s : store) (w' : Wasm.Wasi.World) (s' : store) (vs : List val) : Prop :=
  ∃ (e : Nat) (bss : List (List byte)), vs = [i32v e] ∧ e < 2 ^ 32 ∧ bss.map List.length = (reqS F s m a).2.map (·.2) ∧ (∀ bs ∈ bss, ∀ b ∈ bs, Rules.bval b < 256) ∧
    s' = fill m s (((reqS F s m a).2.map (·.1)).zip bss) ∧
    (e = 0 → ∃ ds r, F.ret w (reqS F s m a).1 ds = some r ∧ Agrs ds bss ∧ w' = w.after ⟨(reqS F s m a).1, 0, r⟩) ∧
    (e ≠ 0 → w' = w.after ⟨(reqS F s m a).1, e, .unit⟩)

section
variable {I : Impl} {S : ImpSpec} (hW : S.W = Wasm.Wasi.World) {names : Nat → Option String} {T : Prop} {a : addr} {nm : String} {fi : funcinst} {m : moduleinst}

local macro "PreT " S:ident : term => `(($S).W → store → List val → Prop)
local macro "PostT " S:ident : term => `(($S).W → store → List val → ($S).W → store → List val → Prop)

/-- **`SysFn` 모두의 계약** -/
theorem sys_con (F : SysFn) {allow : Wasm.Wasi.World → Op → Prop} {k : Nat} (hk : F.params.length = k) (hk32 : k < 2 ^ 32)
    (hp : ∀ t ∈ F.params, valtype.wf t)
    (hnm : names a = some nm) (hf : S.find nm = some (hW ▸ F.host allow)) (hF : HostFacts fi a F.params [.I32]) (hm : m.MEMS[0]? = some 0) (as : List Nat) :
    HCon I S names T 0 a k 1
      (hW ▸ fun (w : Wasm.Wasi.World) s args => s.FUNCS[a]? = some fi ∧ args.map natOf = as ∧ InS F s m as ∧ allow w (reqS F s m as).1 : PreT S)
      (hW ▸ fun (w : Wasm.Wasi.World) s _ w' s' vs => sysPost F m as w s w' s' vs : PostT S) := by
  obtain ⟨W, init, imports, nms, req, ok, next, mayTrap, depth, reqAcc, okAcc, nextAcc⟩ := S
  dsimp only at hW; subst hW
  refine hcon_host hnm hf hF.wf hF.code hF.exp hp (by intro t ht; simp [SysFn.host] at ht; subst ht; exact .I32)
    hk rfl hk32 (by decide) (fun _ _ _ h => h.1) ?_
  useI I, noHost
  rintro w s args ⟨hfi, rfl, hin, hal⟩ hw
  have hC0 : Cons {} (smbytes s m x0) := ⟨fun _ _ h => (by cases h), fun _ h => (by cases h)⟩
  have hmay : ∀ v', Cons v' (smbytes s m x0) → F.May allow w (args.map natOf) v' := fun v' hC' q hq => by rw [hC'.req hq]; exact hal
  have h2 := hin.regs
  refine ⟨hmay _ hC0, ?_⟩
  refine ⟨fun p s1 => p.w = w ∧ p.args = args.map natOf ∧ Cons p.v (smbytes s m x0) ∧
    ∃ B', s1 = smemSet s m x0 0 B' ∧ SameOut (smbytes s m x0) B' (reqS F s m (args.map natOf)).2 ∧ (p.began = false → B' = smbytes s m x0) ∧
      (∀ j b, p.wr j = some b → (B'[j]?).map byteVal = some b), ⟨rfl, rfl, hC0,
        _, smemSet_id.symm, ⟨rfl, fun _ _ => rfl⟩, fun _ => rfl, fun _ _ h => by cases h⟩, ?_⟩
  rintro ⟨pw, pas, v, wr, bg⟩ s1 ⟨h4, h5, hC, B', rfl, hB, hbg, hwr⟩ hw1 hn1
  dsimp only at h4 h5 hC hbg hwr
  subst h4; subst h5
  have hB1 : smbytes (smemSet s m x0 0 B') m x0 = B' := by rw [smbytes_set]; unfold splice; simp [hB.1]
  refine ⟨fun x s2 hr ha => ?_, fun vs hr ht hw2 hvw hl => ?_⟩
  · cases x <;> first | exact hr.elim | skip
    case memSize a n =>
      have hC' : Cons (v.next (.memSize a n)) (smbytes s m x0) := by
        have := (show Cons ⟨v.size, fun _ => none⟩ (smbytes (smemSet s m x0 0 B') m x0) from
          ⟨fun _ _ h => by (cases h), fun n h => by rw [hB1, hB.1]; exact hC.2 n h⟩).next hm (x := .memSize a n) hr ha
        exact ⟨hC.1, fun k hk => by rw [this.2 k hk, hB1, hB.1]⟩
      obtain rfl := ha.1
      exact ⟨hw1, hn1, ⟨hC'.sysIn hin, hmay _ hC'⟩, rfl, rfl, hC', B', rfl, hB, hbg, hwr⟩
    case memRead a i bs k =>
      obtain ⟨hr, hbf⟩ := hr
      obtain rfl := hbg hbf
      have hC' := (show Cons v (smbytes (smemSet s m x0 0 (smbytes s m x0)) m x0) by rw [hB1]; exact hC).next hm (x := .memRead a i bs k) hr ha
      rw [hB1] at hC'
      obtain rfl := ha.1
      exact ⟨hw1, hn1, ⟨hC'.sysIn hin, hmay _ hC'⟩, rfl, rfl, hC', _, rfl, hB, hbg, hwr⟩
    case memWrite a i bs k =>
      obtain ⟨rfl, q, hq, r, hr, hi1, hi2⟩ := hr
      obtain rfl := hC.req hq
      obtain ⟨rfl, g1, g2, g3⟩ := memWrite_smemSet hm hw1 hn1 ha
      have hle : i + bs.length ≤ B'.length := by have := h2 r hr; have := hB.1; omega
      refine ⟨g1, g2, ⟨hC.sysIn hin, hmay _ hC⟩, rfl, rfl, hC, splice B' i bs, smemSet_twice hB.1, ⟨by rw [splice_length]; exact hB.1, fun j hj => ?_⟩, (fun h => by cases h), fun j b hb => ?_⟩
      · rw [splice_get hle, ← hB.2 j hj]
        have := hj r hr
        split
        · rfl
        · rw [if_neg (by omega)]
      · rw [splice_get hle]
        have hb : (if i ≤ j ∧ j < i + bs.length then (bs[j - i]?).map byteVal else wr j) = some b := hb
        split at hb
        · rename_i h; rw [if_neg (by omega), if_pos h.2]; exact hb
        · rename_i h
          split
          · exact hwr _ _ hb
          · rw [if_neg (by omega)]; exact hwr _ _ hb
  · obtain ⟨e, rfl, -, q, hq, hr3⟩ := hr
    dsimp only at hq hr3
    have hq' := hq
    obtain rfl := hC.req hq
    have he : e < 2 ^ 32 := i32v_lt (hvw _ (.head _))
    refine ⟨e, (reqS F s m (args.map natOf)).2.map fun r => (B'.drop r.1).take r.2, rfl, he, ?_, ?_, ?_, ?_, ?_⟩
    · rw [List.map_map]
      refine List.map_congr_left fun r hr => ?_
      have := h2 r hr; have := hB.1; simp; omega
    · intro bs hbs b hb
      obtain ⟨r, -, rfl⟩ := List.mem_map.mp hbs
      have hb := List.mem_of_mem_drop (List.mem_of_mem_take hb)
      rw [← hB1] at hb
      exact wf_byte hw1 b hb
    · rw [cuts_zip, fill_whole, fill_cuts hB h2]
    · rintro rfl
      obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (hr3 rfl)
      refine ⟨_, r, hr, agrs_map (f := written wr) (g := fun r => (B'.drop r.1).take r.2) fun r hr => ⟨?_, fun j x hx => ?_⟩, ?_⟩
      · have := h2 r hr; have := hB.1; simp [written] <;> omega
      · simp only [written, List.getElem?_map, Option.map_eq_some_iff] at hx
        obtain ⟨j', hj, hx⟩ := hx
        obtain ⟨hj1, hj2⟩ := List.getElem?_eq_some_iff.mp hj
        simp at hj1 hj2; subst hj2
        rw [window_get, if_pos hj1]; exact hwr _ _ hx
      · show (SysFn.host F allow).done ⟨pw, args.map natOf, v, wr, bg⟩ [i32v 0] = _
        simp only [SysFn.host, i32v, hq', hr, Option.getD_some]
    · intro hne
      show (SysFn.host F allow).done ⟨pw, args.map natOf, v, wr, bg⟩ [i32v e] = _
      cases e with
      | zero => exact (hne rfl).elim
      | succ e => simp only [SysFn.host, i32v, hq']

end

/-! ## 적힌 답과 바이트 -/

theorem Agr.drop {d : List (Option Nat)} {bs : List byte} (h : Agr d bs) (c : Nat) : Agr (d.drop c) (bs.drop c) := by
  refine ⟨by simp [h.1], fun j x hj => ?_⟩
  rw [List.getElem?_drop] at hj ⊢
  exact h.2 _ x hj

theorem Agr.rd {d : List (Option Nat)} {bs : List byte} (h : Agr d bs) {o k x : Nat} (hx : Wasm.Wasi.rd d o k = some x) : x = ldv ((bs.drop o).take k) := by
  unfold Wasm.Wasi.rd at hx
  simp only [Option.map_eq_some_iff] at hx
  obtain ⟨l, h1, rfl⟩ := hx
  exact leNat_full ((h.drop o).take k) h1

theorem Agr.rd0 {d : List (Option Nat)} {bs : List byte} (h : Agr d bs) {k x : Nat} (hk : bs.length = k) (hx : Wasm.Wasi.rd d 0 k = some x) : x = ldv bs := by
  rw [h.rd hx, List.drop_zero, List.take_of_length_le (by omega)]

theorem Agr.bytes {d : List (Option Nat)} {bs : List byte} (h : Agr d bs) {c : Nat} {l : List Nat} (hx : rdBytes d c = some l) :
    c ≤ bs.length ∧ l = (bs.take c).map byteVal := by
  unfold rdBytes at hx
  split at hx
  · exact ⟨by rw [← h.1]; assumption, (h.take c).full hx⟩
  · cases hx

theorem Agr.append {d d' : List (Option Nat)} {b b' : List byte} (h : Agr d b) (h' : Agr d' b') : Agr (d ++ d') (b ++ b') := by
  refine ⟨by simp [h.1, h'.1], fun j x hj => ?_⟩
  rw [List.getElem?_append] at hj ⊢
  rw [h.1] at hj
  split at hj
  · rename_i hlt; rw [if_pos hlt]; exact h.2 j x hj
  · rename_i hlt; rw [if_neg hlt]; exact h'.2 _ x hj

theorem Agrs.flatten : ∀ {ds : List (List (Option Nat))} {bss : List (List byte)}, Agrs ds bss → Agr ds.flatten bss.flatten
  | _, _, .nil => ⟨rfl, fun j x h => by simp at h⟩
  | _, _, .cons h h' => h.append h'.flatten

theorem agrs_app : ∀ {bss : List (List byte)} {cs : List (List byte)} {ds : List (List (Option Nat))}, Agrs ds (bss ++ cs) → ∃ d1 d2, ds = d1 ++ d2 ∧ Agrs d1 bss ∧ Agrs d2 cs
  | [], _, ds, h => ⟨[], ds, rfl, .nil, h⟩
  | b :: bss, cs, _, .cons h h' => by
    obtain ⟨d1, d2, rfl, h1, h2⟩ := agrs_app (bss := bss) h'
    exact ⟨_ :: d1, d2, rfl, .cons h h1, h2⟩

theorem fill_app {m : moduleinst} : ∀ {l l' : List (Nat × List byte)} {s : store}, fill m s (l ++ l') = fill m (fill m s l) l'
  | [], _, _ => rfl
  | (p, bs) :: l, l', s => fill_app (l := l) (s := smemSet s m x0 p bs)

theorem len_app {l : List (List byte)} {a b : List Nat} (h : l.map List.length = a ++ b) : ∃ l1 l2, l = l1 ++ l2 ∧ l1.map List.length = a ∧ l2.map List.length = b := by
  obtain ⟨l1, l2, h1, h2, h3⟩ := List.map_eq_append_iff.mp h
  exact ⟨l1, l2, h1, h2, h3⟩

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]

/-- 적은 바이트의 일부는 적은 뒤의 메모리에서 읽은 것이다 -/
theorem ldv_part {s : store} {m : moduleinst} {p : Nat} {bs : List byte} (hl : p + bs.length ≤ mlen s m) {o k : Nat} (h : o + k ≤ bs.length) :
    ldv ((bs.drop o).take k) = sld k (smemSet s m x0 p bs) m x0 (p + o) := by
  unfold sld
  congr 1
  rw [smbytes_set, splice_in hl]
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_take, List.getElem?_drop]
  split
  · rw [List.append_assoc, List.getElem?_append_right (by simp; omega), List.getElem?_append_left (by simp; omega)]
    congr 1; simp; omega
  · rfl

/-- 글의 일부로 만든 수는 메모리에서 읽은 것이다 -/
theorem num_txt {s : store} {m : moduleinst} {p N q o k : Nat} (hl : p + N ≤ mlen s m) (h : q + o + k ≤ N) :
    Wasm.Wasi.num ((txt s m p N).drop q) o k = sld k s m x0 (p + q + o) := by
  unfold Wasm.Wasi.num sld
  rw [← txt_eq, bytesAt_eq hl, List.drop_drop, ← List.map_drop, ← List.map_take, leNat_ldv]
  congr 1
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_take, List.getElem?_drop]
  split
  · rw [if_pos (by omega)]; congr 1; omega
  · rfl

/-- 메모리에 있는 `subscription` -/
def subAt (s : store) (m : moduleinst) (p : Nat) : Sub where
  userdata := sld 8 s m x0 p
  wait := match sld 1 s m x0 (p + 8) with
    | 0 => .clock (sld 4 s m x0 (p + 16)) (sld 8 s m x0 (p + 24)) (sld 8 s m x0 (p + 32)) (sld 2 s m x0 (p + 40))
    | 1 => .read (sld 4 s m x0 (p + 16))
    | 2 => .write (sld 4 s m x0 (p + 16))
    | t => .other t

theorem subOf_txt {s : store} {m : moduleinst} {p n i : Nat} (hl : p + 48 * n ≤ mlen s m) (hi : i < n) :
    subOf ((txt s m p (48 * n)).drop (48 * i)) = subAt s m (p + 48 * i) := by
  unfold subOf subAt
  simp (disch := omega) only [num_txt hl, Nat.add_zero]
  rfl
end

/-! ## 갈래마다의 계약 -/

section
variable {I : Impl} {S : ImpSpec} (hW : S.W = Wasm.Wasi.World) {names : Nat → Option String} {T : Prop} {a : addr} {nm : String} {fi : funcinst} {m : moduleinst}
  {allow : Wasm.Wasi.World → Op → Prop}

local macro "PreT " S:ident : term => `(($S).W → store → List val → Prop)
local macro "PostT " S:ident : term => `(($S).W → store → List val → ($S).W → store → List val → Prop)

/-- 적어 주는 것이 없는 함수 -/
theorem unit_con (F : SysFn) {k : Nat} (hk : F.params.length = k) (hk32 : k < 2 ^ 32) (hp : ∀ t ∈ F.params, valtype.wf t)
    (hnm : names a = some nm) (hf : S.find nm = some (hW ▸ F.host allow)) (hF : HostFacts fi a F.params [.I32]) (hm : m.MEMS[0]? = some 0)
    (args0 : List val) (hb : F.bufs (args0.map natOf) = .none) (ho : F.outs (args0.map natOf) = []) (hr : F.ret = retUnit) :
    HCon I S names T 0 a k 1
      (hW ▸ fun (w : Wasm.Wasi.World) s args => args = args0 ∧ s.FUNCS[a]? = some fi ∧ (∀ r ∈ F.ins (args0.map natOf), r.1 + r.2 ≤ mlen s m) ∧
        allow w (F.op (args0.map natOf) ((F.ins (args0.map natOf)).map fun r => txt s m r.1 r.2) []) : PreT S)
      (hW ▸ fun (w : Wasm.Wasi.World) s _ (w' : Wasm.Wasi.World) s' vs => ∃ e, vs = [i32v e] ∧ e < 2 ^ 32 ∧ s' = s ∧
        w' = w.after ⟨F.op (args0.map natOf) ((F.ins (args0.map natOf)).map fun r => txt s m r.1 r.2) [], e, .unit⟩ : PostT S) := by
  have h := sys_con (I := I) (T := T) hW F hk hk32 hp hnm hf hF hm (args0.map natOf)
  obtain ⟨W, init, imports, nms, req, ok, next, mayTrap, depth, reqAcc, okAcc, nextAcc⟩ := S
  dsimp only at hW; subst hW
  have hq : ∀ s, reqS F s m (args0.map natOf) = (F.op (args0.map natOf) ((F.ins (args0.map natOf)).map fun r => txt s m r.1 r.2) [], []) := by
    intro s; unfold reqS; simp only [hb, ho]
  refine h.mono ?_ ?_
  · rintro w s args ⟨rfl, h1, h2, h3⟩
    refine ⟨h1, rfl, ⟨?_, by simp only [hb]⟩, by rw [hq]; exact h3⟩
    unfold SysFn.fixed; simpa [hb, ho] using h2
  · rintro w s args w' s' vs - ⟨e, bss, rfl, he, hl, -, rfl, h0, h1⟩
    simp only [hq] at hl h0 h1 ⊢
    refine ⟨e, rfl, he, by simp [fill], ?_⟩
    by_cases he0 : e = 0
    · subst he0
      obtain ⟨ds, r, hr', -, rfl⟩ := h0 rfl
      rw [hr] at hr'; cases hr'; rfl
    · exact h1 he0

/-- 바이트들이 한 자리에 적히는 함수. `R`: 적힌 바이트에서 본 답 -/
theorem one_con (F : SysFn) {k : Nat} (hk : F.params.length = k) (hk32 : k < 2 ^ 32) (hp : ∀ t ∈ F.params, valtype.wf t)
    (hnm : names a = some nm) (hf : S.find nm = some (hW ▸ F.host allow)) (hF : HostFacts fi a F.params [.I32]) (hm : m.MEMS[0]? = some 0)
    (args0 : List val) (p n : Nat) (hb : F.bufs (args0.map natOf) = .none) (ho : F.outs (args0.map natOf) = [(p, n)])
    {R : Wasm.Wasi.World → List byte → Ret → Prop}
    (hr : ∀ w x r d bs, F.ret w (F.op (args0.map natOf) x []) [d] = some r → bs.length = n → Agr d bs → R w bs r) :
    HCon I S names T 0 a k 1
      (hW ▸ fun (w : Wasm.Wasi.World) s args => args = args0 ∧ s.FUNCS[a]? = some fi ∧ (∀ r ∈ F.ins (args0.map natOf), r.1 + r.2 ≤ mlen s m) ∧ p + n ≤ mlen s m ∧
        allow w (F.op (args0.map natOf) ((F.ins (args0.map natOf)).map fun r => txt s m r.1 r.2) []) : PreT S)
      (hW ▸ fun (w : Wasm.Wasi.World) s _ (w' : Wasm.Wasi.World) s' vs => ∃ (e : Nat) (bs : List byte), vs = [i32v e] ∧ e < 2 ^ 32 ∧ bs.length = n ∧ (∀ b ∈ bs, Rules.bval b < 256) ∧
        s' = smemSet s m x0 p bs ∧ p + n ≤ mlen s m ∧
        (e = 0 → ∃ r, R w bs r ∧ w' = w.after ⟨F.op (args0.map natOf) ((F.ins (args0.map natOf)).map fun r => txt s m r.1 r.2) [], 0, r⟩) ∧
        (e ≠ 0 → w' = w.after ⟨F.op (args0.map natOf) ((F.ins (args0.map natOf)).map fun r => txt s m r.1 r.2) [], e, .unit⟩) : PostT S) := by
  have h := sys_con (I := I) (T := T) hW F hk hk32 hp hnm hf hF hm (args0.map natOf)
  obtain ⟨W, init, imports, nms, req, ok, next, mayTrap, depth, reqAcc, okAcc, nextAcc⟩ := S
  dsimp only at hW; subst hW
  have hq : ∀ s, reqS F s m (args0.map natOf) = (F.op (args0.map natOf) ((F.ins (args0.map natOf)).map fun r => txt s m r.1 r.2) [], [(p, n)]) := by
    intro s; unfold reqS; simp only [hb, ho]
  refine h.mono ?_ ?_
  · rintro w s args ⟨rfl, h1, h2, h3, h4⟩
    refine ⟨h1, rfl, ⟨?_, by simp only [hb]⟩, by rw [hq]; exact h4⟩
    unfold SysFn.fixed
    simp only [hb, ho, List.append_nil]
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact h2 r hr
    · rw [List.mem_singleton] at hr; subst hr; exact h3
  · rintro w s args w' s' vs ⟨-, -, -, h3, -⟩ ⟨e, bss, rfl, he, hl, hbv, rfl, h0, h1⟩
    simp only [hq] at hl h0 h1 ⊢
    obtain ⟨b, rfl, hl'⟩ := len1 hl
    refine ⟨e, b, rfl, he, hl', hbv b (by simp), rfl, h3, fun h => ?_, h1⟩
    obtain ⟨ds, r, hr', ha, rfl⟩ := h0 h
    obtain ⟨d, rfl, hd⟩ := agrs1 ha
    exact ⟨r, hr _ _ _ _ _ hr' hl' hd, rfl⟩

/-- `k`바이트 수 하나를 적는 함수. `P`: 그 수가 지킬 것, `R`: 답 -/
theorem num_con (F : SysFn) {k : Nat} (hk : F.params.length = k) (hk32 : k < 2 ^ 32) (hp : ∀ t ∈ F.params, valtype.wf t)
    (hnm : names a = some nm) (hf : S.find nm = some (hW ▸ F.host allow)) (hF : HostFacts fi a F.params [.I32]) (hm : m.MEMS[0]? = some 0)
    (args0 : List val) (p n : Nat) (hb : F.bufs (args0.map natOf) = .none) (ho : F.outs (args0.map natOf) = [(p, n)])
    {P : Wasm.Wasi.World → Nat → Prop} {R : Nat → Ret}
    (hr : ∀ w x r d, F.ret w (F.op (args0.map natOf) x []) [d] = some r → ∃ t, Wasm.Wasi.rd d 0 n = some t ∧ P w t ∧ r = R t) :
    HCon I S names T 0 a k 1
      (hW ▸ fun (w : Wasm.Wasi.World) s args => args = args0 ∧ s.FUNCS[a]? = some fi ∧ (∀ r ∈ F.ins (args0.map natOf), r.1 + r.2 ≤ mlen s m) ∧ p + n ≤ mlen s m ∧
        allow w (F.op (args0.map natOf) ((F.ins (args0.map natOf)).map fun r => txt s m r.1 r.2) []) : PreT S)
      (hW ▸ fun (w : Wasm.Wasi.World) s _ (w' : Wasm.Wasi.World) s' vs => ∃ e t : Nat, vs = [i32v e] ∧ e < 2 ^ 32 ∧ t < 256 ^ n ∧ s' = smemSet s m x0 p (leb n t) ∧
        (e = 0 → P w t ∧ w' = w.after ⟨F.op (args0.map natOf) ((F.ins (args0.map natOf)).map fun r => txt s m r.1 r.2) [], 0, R t⟩) ∧
        (e ≠ 0 → w' = w.after ⟨F.op (args0.map natOf) ((F.ins (args0.map natOf)).map fun r => txt s m r.1 r.2) [], e, .unit⟩) : PostT S) := by
  have h := one_con (I := I) (T := T) hW F hk hk32 hp hnm hf hF hm args0 p n hb ho (R := fun w bs r => P w (ldv bs) ∧ r = R (ldv bs)) (by
    intro w x r d bs h1 h2 h3
    obtain ⟨t, g1, g2, g3⟩ := hr w x r d h1
    obtain rfl := h3.rd0 h2 g1
    exact ⟨g2, g3⟩)
  obtain ⟨W, init, imports, nms, req, ok, next, mayTrap, depth, reqAcc, okAcc, nextAcc⟩ := S
  dsimp only at hW; subst hW
  refine h.mono (fun _ _ _ h => h) ?_
  rintro w s args w' s' vs - ⟨e, bs, rfl, he, hl, hbv, rfl, -, h0, h1⟩
  have e1 : leb bs.length (ldv bs) = bs := by useI I, noHost; exact leb_ldv bs hbv
  have e2 : ldv bs < 256 ^ bs.length := by useI I, noHost; exact ldv_lt bs hbv
  rw [hl] at e1 e2
  refine ⟨e, ldv bs, rfl, he, e2, by rw [e1], fun h => ?_, h1⟩
  obtain ⟨r, ⟨g1, rfl⟩, g2⟩ := h0 h
  exact ⟨g1, g2⟩

/-- 버퍼 하나와 개수를 적는 함수 (`fd_readdir`, `path_readlink`) -/
theorem buf_con (F : SysFn) {k : Nat} (hk : F.params.length = k) (hk32 : k < 2 ^ 32) (hp : ∀ t ∈ F.params, valtype.wf t)
    (hnm : names a = some nm) (hf : S.find nm = some (hW ▸ F.host allow)) (hF : HostFacts fi a F.params [.I32]) (hm : m.MEMS[0]? = some 0)
    (args0 : List val) (p len res : Nat) (hb : F.bufs (args0.map natOf) = .none) (ho : F.outs (args0.map natOf) = [(p, len), (res, 4)]) (hr : F.ret = retBuf) :
    HCon I S names T 0 a k 1
      (hW ▸ fun (w : Wasm.Wasi.World) s args => args = args0 ∧ s.FUNCS[a]? = some fi ∧ (∀ r ∈ F.ins (args0.map natOf), r.1 + r.2 ≤ mlen s m) ∧ p + len ≤ mlen s m ∧ res + 4 ≤ mlen s m ∧
        allow w (F.op (args0.map natOf) ((F.ins (args0.map natOf)).map fun r => txt s m r.1 r.2) []) : PreT S)
      (hW ▸ fun (w : Wasm.Wasi.World) s _ (w' : Wasm.Wasi.World) s' vs => ∃ (e c : Nat) (bs : List byte), vs = [i32v e] ∧ e < 2 ^ 32 ∧ c < 2 ^ 32 ∧ bs.length = len ∧
        (∀ b ∈ bs, Rules.bval b < 256) ∧ s' = smemSet (smemSet s m x0 p bs) m x0 res (leb 4 c) ∧
        (e = 0 → c ≤ len ∧ w' = w.after ⟨F.op (args0.map natOf) ((F.ins (args0.map natOf)).map fun r => txt s m r.1 r.2) [], 0, .bytes ((bs.take c).map byteVal)⟩) ∧
        (e ≠ 0 → w' = w.after ⟨F.op (args0.map natOf) ((F.ins (args0.map natOf)).map fun r => txt s m r.1 r.2) [], e, .unit⟩) : PostT S) := by
  have h := sys_con (I := I) (T := T) hW F hk hk32 hp hnm hf hF hm (args0.map natOf)
  obtain ⟨W, init, imports, nms, req, ok, next, mayTrap, depth, reqAcc, okAcc, nextAcc⟩ := S
  dsimp only at hW; subst hW
  have hq : ∀ s, reqS F s m (args0.map natOf) = (F.op (args0.map natOf) ((F.ins (args0.map natOf)).map fun r => txt s m r.1 r.2) [], [(p, len), (res, 4)]) := by
    intro s; unfold reqS; simp only [hb, ho]
  refine h.mono ?_ ?_
  · rintro w s args ⟨rfl, h1, h2, h3, h4, h5⟩
    refine ⟨h1, rfl, ⟨?_, by simp only [hb]⟩, by rw [hq]; exact h5⟩
    unfold SysFn.fixed
    simp only [hb, ho, List.append_nil]
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact h2 r hr
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> assumption
  · rintro w s args w' s' vs - ⟨e, bss, rfl, he, hl, hbv, rfl, h0, h1⟩
    simp only [hq] at hl h0 h1 ⊢
    obtain ⟨b0, b1, rfl, hl0, hl1⟩ := len2 hl
    have hb1 := hbv b1 (by simp)
    have e1 : leb b1.length (ldv b1) = b1 := by useI I, noHost; exact leb_ldv b1 hb1
    have e2 : ldv b1 < 256 ^ b1.length := by useI I, noHost; exact ldv_lt b1 hb1
    dsimp only at hl0 hl1
    rw [hl1] at e1 e2
    refine ⟨e, ldv b1, b0, rfl, he, e2, hl0, hbv b0 (by simp), by rw [e1]; rfl, fun h => ?_, h1⟩
    obtain ⟨ds, r, hr', ha, rfl⟩ := h0 h
    obtain ⟨d0, d1, rfl, a0, a1⟩ := agrs2 ha
    rw [hr] at hr'
    simp only [retBuf, List.getD_cons_zero, List.getD_cons_succ, bind, Option.bind_eq_some_iff, Functor.map, Option.map_eq_some_iff] at hr'
    obtain ⟨c, g1, l, g2, rfl⟩ := hr'
    obtain rfl := a1.rd0 hl1 g1
    obtain ⟨g3, rfl⟩ := a0.bytes g2
    exact ⟨hl0 ▸ g3, rfl⟩

/-- 버퍼들의 내용을 보내고 개수를 적어 받는 함수 (`fd_write`, `fd_pwrite`, `sock_send`) -/
theorem gather_con (F : SysFn) {k : Nat} (hk : F.params.length = k) (hk32 : k < 2 ^ 32) (hp : ∀ t ∈ F.params, valtype.wf t)
    (hnm : names a = some nm) (hf : S.find nm = some (hW ▸ F.host allow)) (hF : HostFacts fi a F.params [.I32]) (hm : m.MEMS[0]? = some 0)
    (args0 : List val) (base n res : Nat) (hi : F.ins (args0.map natOf) = []) (hb : F.bufs (args0.map natOf) = .gather base n) (ho : F.outs (args0.map natOf) = [(res, 4)])
    {data : Op → List Nat} (hr : F.ret = retWrite data) (hd : ∀ d, data (F.op (args0.map natOf) [] d) = d) :
    HCon I S names T 0 a k 1
      (hW ▸ fun (w : Wasm.Wasi.World) s args => args = args0 ∧ s.FUNCS[a]? = some fi ∧ base + 8 * n ≤ mlen s m ∧
        (∀ k, k < n → sld32 s m x0 (base + 8 * k) + sld32 s m x0 (base + 8 * k + 4) ≤ mlen s m) ∧ res + 4 ≤ mlen s m ∧
        allow w (F.op (args0.map natOf) [] (gather s m base n)) : PreT S)
      (hW ▸ fun (w : Wasm.Wasi.World) s _ (w' : Wasm.Wasi.World) s' vs => ∃ e c, vs = [i32v e] ∧ e < 2 ^ 32 ∧ c < 2 ^ 32 ∧ s' = smemSet s m x0 res (leb 4 c) ∧
        (e = 0 → c ≤ (gather s m base n).length ∧ w' = w.after ⟨F.op (args0.map natOf) [] (gather s m base n), 0, .num c⟩) ∧
        (e ≠ 0 → w' = w.after ⟨F.op (args0.map natOf) [] (gather s m base n), e, .unit⟩) : PostT S) := by
  have h := sys_con (I := I) (T := T) hW F hk hk32 hp hnm hf hF hm (args0.map natOf)
  obtain ⟨W, init, imports, nms, req, ok, next, mayTrap, depth, reqAcc, okAcc, nextAcc⟩ := S
  dsimp only at hW; subst hW
  have hq : ∀ s, reqS F s m (args0.map natOf) = (F.op (args0.map natOf) [] (gather s m base n), [(res, 4)]) := by
    intro s; unfold reqS; simp only [hb, ho, hi, List.map_nil]
  refine h.mono ?_ ?_
  · rintro w s args ⟨rfl, h1, h2, h3, h4, h5⟩
    refine ⟨h1, rfl, ⟨?_, by simp only [hb]; exact h3⟩, by rw [hq]; exact h5⟩
    unfold SysFn.fixed
    simp only [hb, ho, hi, List.nil_append]
    intro r hr
    simp only [List.mem_append, List.mem_singleton] at hr
    rcases hr with rfl | rfl <;> assumption
  · rintro w s args w' s' vs - ⟨e, bss, rfl, he, hl, hbv, rfl, h0, h1⟩
    simp only [hq] at hl h0 h1 ⊢
    obtain ⟨b1, rfl, hl1⟩ := len1 hl
    have hb1 := hbv b1 (by simp)
    have e1 : leb b1.length (ldv b1) = b1 := by useI I, noHost; exact leb_ldv b1 hb1
    have e2 : ldv b1 < 256 ^ b1.length := by useI I, noHost; exact ldv_lt b1 hb1
    rw [hl1] at e1 e2
    refine ⟨e, ldv b1, rfl, he, e2, by rw [e1]; rfl, fun h => ?_, h1⟩
    obtain ⟨ds, r, hr', ha, rfl⟩ := h0 h
    obtain ⟨d1, rfl, a1⟩ := agrs1 ha
    rw [hr] at hr'
    simp only [retWrite, List.getD_cons_zero, bind, Option.bind_eq_some_iff, hd] at hr'
    obtain ⟨c, g1, hr'⟩ := hr'
    obtain rfl := a1.rd0 hl1 g1
    split at hr'
    · cases hr'; exact ⟨by assumption, rfl⟩
    · cases hr'

/-- 버퍼들을 채우고 `outs`에 개수 등을 적는 함수 (`fd_read`, `fd_pread`, `sock_recv`). `os`: 그 자리들. -/
theorem scatter_con (F : SysFn) {k : Nat} (hk : F.params.length = k) (hk32 : k < 2 ^ 32) (hp : ∀ t ∈ F.params, valtype.wf t)
    (hnm : names a = some nm) (hf : S.find nm = some (hW ▸ F.host allow)) (hF : HostFacts fi a F.params [.I32]) (hm : m.MEMS[0]? = some 0)
    (args0 : List val) (base : Nat) (l : List (Nat × Nat)) (os : List (Nat × Nat)) (hi : F.ins (args0.map natOf) = [])
    (hb : F.bufs (args0.map natOf) = .scatter base l.length) (ho : F.outs (args0.map natOf) = os) :
    HCon I S names T 0 a k 1
      (hW ▸ fun (w : Wasm.Wasi.World) s args => args = args0 ∧ s.FUNCS[a]? = some fi ∧ base + 8 * l.length ≤ mlen s m ∧ iovs s m base l.length = l ∧
        (∀ r ∈ l, r.1 + r.2 ≤ mlen s m) ∧ (∀ r ∈ os, r.1 + r.2 ≤ mlen s m) ∧ allow w (F.op (args0.map natOf) [] (List.replicate (l.map (·.2)).sum 0)) : PreT S)
      (hW ▸ fun (w : Wasm.Wasi.World) s _ (w' : Wasm.Wasi.World) s' vs => ∃ (e : Nat) (bss cs : List (List byte)), vs = [i32v e] ∧ e < 2 ^ 32 ∧ bss.map List.length = l.map (·.2) ∧
        cs.map List.length = os.map (·.2) ∧ (∀ bs ∈ bss ++ cs, ∀ b ∈ bs, Rules.bval b < 256) ∧ s' = fill m (fill m s ((l.map (·.1)).zip bss)) ((os.map (·.1)).zip cs) ∧
        (e = 0 → ∃ d1 d2 r, F.ret w (F.op (args0.map natOf) [] (List.replicate (l.map (·.2)).sum 0)) (d1 ++ d2) = some r ∧ Agrs d1 bss ∧ Agrs d2 cs ∧
          w' = w.after ⟨F.op (args0.map natOf) [] (List.replicate (l.map (·.2)).sum 0), 0, r⟩) ∧
        (e ≠ 0 → w' = w.after ⟨F.op (args0.map natOf) [] (List.replicate (l.map (·.2)).sum 0), e, .unit⟩) : PostT S) := by
  have h := sys_con (I := I) (T := T) hW F hk hk32 hp hnm hf hF hm (args0.map natOf)
  obtain ⟨W, init, imports, nms, req, ok, next, mayTrap, depth, reqAcc, okAcc, nextAcc⟩ := S
  dsimp only at hW; subst hW
  have hq : ∀ s, iovs s m base l.length = l → reqS F s m (args0.map natOf) = (F.op (args0.map natOf) [] (List.replicate (l.map (·.2)).sum 0), l ++ os) := by
    intro s hs; unfold reqS; simp only [hb, ho, hi, List.map_nil, hs]
  refine h.mono ?_ ?_
  · rintro w s args ⟨rfl, h1, h2, h3, h4, h5, h6⟩
    refine ⟨h1, rfl, ⟨?_, ?_⟩, by rw [hq _ h3]; exact h6⟩
    · unfold SysFn.fixed
      simp only [hb, ho, hi, List.nil_append]
      intro r hr
      simp only [List.mem_append, List.mem_singleton] at hr
      rcases hr with rfl | hr
      · exact h2
      · exact h5 r hr
    · simp only [hb]
      intro j hj
      exact h4 (sld32 s m x0 (base + 8 * j), sld32 s m x0 (base + 8 * j + 4)) (by rw [← h3]; exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
  · rintro w s args w' s' vs ⟨-, -, -, h3, -⟩ ⟨e, bss, rfl, he, hl, hbv, rfl, h0, h1⟩
    simp only [hq s h3, List.map_append] at hl h0 h1 ⊢
    obtain ⟨b1, b2, rfl, hl1, hl2⟩ := len_app hl
    have hz : (l.map (·.1) ++ os.map (·.1)).zip (b1 ++ b2) = (l.map (·.1)).zip b1 ++ (os.map (·.1)).zip b2 := by
      apply List.zip_append
      have := congrArg List.length hl1; simp at this ⊢; omega
    refine ⟨e, b1, b2, rfl, he, hl1, hl2, hbv, by rw [hz, fill_app], fun h => ?_, h1⟩
    obtain ⟨ds, r, hr', ha, rfl⟩ := h0 h
    obtain ⟨d1, d2, rfl, a1, a2⟩ := agrs_app ha
    exact ⟨d1, d2, r, hr', a1, a2, rfl⟩

/-- 메모리에 적힌 `event` -/
def EvAt (s : store) (m : moduleinst) (p : Nat) (v : Wasm.Wasi.Event) : Prop :=
  v.userdata = sld 8 s m x0 p ∧ v.error = sld 2 s m x0 (p + 8) ∧ v.type = sld 1 s m x0 (p + 10) ∧
    (v.error = 0 → v.type ≠ 0 → v.io = some (sld 8 s m x0 (p + 16), sld 2 s m x0 (p + 24)))

theorem mapM_get {α β : Type} {f : α → Option β} : ∀ {l : List α} {r : List β}, l.mapM f = some r →
    r.length = l.length ∧ ∀ (i : Nat) (v : β), r[i]? = some v → ∃ x, l[i]? = some x ∧ f x = some v
  | [], r, h => by simp at h; subst h; simp
  | x :: l, r, h => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨y, h1, ys, h2, rfl⟩ := h
    obtain ⟨g1, g2⟩ := mapM_get h2
    refine ⟨by simp [g1], fun i v hv => ?_⟩
    cases i with
    | zero => simp at hv; subst hv; exact ⟨x, rfl, h1⟩
    | succ i => simpa using g2 i v (by simpa using hv)

/-! ## 함수마다의 계약 -/

theorem pwf : ∀ {ts : List valtype}, (ts.all fun t => t matches .I32 | .I64) = true → ∀ t ∈ ts, valtype.wf t
  | t :: ts, h, x, hx => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · cases x <;> first | exact .I32 | exact .I64 | (have := h.1; simp at this)
    · exact pwf h.2 x hx

/-- 세상의 타입을 하나로 -/
local macro "one_world" : tactic => `(tactic| (
  obtain ⟨W, init, imports, nms, req, ok, next, mayTrap, depth, reqAcc, okAcc, nextAcc⟩ := $(Lean.mkIdent `S)
  dsimp only at $(Lean.mkIdent `hW):ident; subst $(Lean.mkIdent `hW)))

variable (hnm : names a = some nm) (hm : m.MEMS[0]? = some 0)
include hnm hm

/-- **`fd_advise`** -/
theorem fdAdvise1 (hf : S.find nm = some (hW ▸ SysFn.host fdAdvise allow)) (hF : HostFacts fi a [.I32, .I64, .I64, .I32] [.I32]) (fd off len adv : Nat) :
    HCon I S names T 0 a 4 1
      (hW ▸ fun (w : Wasm.Wasi.World) s args => args = [i32v fd, i64v off, i64v len, i32v adv] ∧ s.FUNCS[a]? = some fi ∧ allow w (.advise fd off len adv) : PreT S)
      (hW ▸ fun (w : Wasm.Wasi.World) s _ (w' : Wasm.Wasi.World) s' vs => ∃ e, vs = [i32v e] ∧ e < 2 ^ 32 ∧ s' = s ∧ w' = w.after ⟨.advise fd off len adv, e, .unit⟩ : PostT S) := by
  one_world
  refine (unit_con (I := I) (T := T) rfl fdAdvise rfl (by decide) (pwf rfl) hnm hf hF hm [i32v fd, i64v off, i64v len, i32v adv] rfl rfl rfl).mono ?_ ?_
  · rintro w s args ⟨rfl, h1, hal⟩
    exact ⟨rfl, h1, (by intro r hr; simp only [fdAdvise, pathFn, pathCreateDirectory, pathRemoveDirectory, pathUnlinkFile, List.not_mem_nil, List.mem_cons, or_false] at hr), hal⟩
  · intro w s args w' s' vs _ h; exact h

/-- **`fd_allocate`** -/
theorem fdAllocate1 (hf : S.find nm = some (hW ▸ SysFn.host fdAllocate allow)) (hF : HostFacts fi a [.I32, .I64, .I64] [.I32]) (fd off len : Nat) :
    HCon I S names T 0 a 3 1
      (hW ▸ fun (w : Wasm.Wasi.World) s args => args = [i32v fd, i64v off, i64v len] ∧ s.FUNCS[a]? = some fi ∧ allow w (.allocate fd off len) : PreT S)
      (hW ▸ fun (w : Wasm.Wasi.World) s _ (w' : Wasm.Wasi.World) s' vs => ∃ e, vs = [i32v e] ∧ e < 2 ^ 32 ∧ s' = s ∧ w' = w.after ⟨.allocate fd off len, e, .unit⟩ : PostT S) := by
  one_world
  refine (unit_con (I := I) (T := T) rfl fdAllocate rfl (by decide) (pwf rfl) hnm hf hF hm [i32v fd, i64v off, i64v len] rfl rfl rfl).mono ?_ ?_
  · rintro w s args ⟨rfl, h1, hal⟩
    exact ⟨rfl, h1, (by intro r hr; simp only [fdAllocate, pathFn, pathCreateDirectory, pathRemoveDirectory, pathUnlinkFile, List.not_mem_nil, List.mem_cons, or_false] at hr), hal⟩
  · intro w s args w' s' vs _ h; exact h

/-- **`fd_close`** -/
theorem fdClose1 (hf : S.find nm = some (hW ▸ SysFn.host fdClose allow)) (hF : HostFacts fi a [.I32] [.I32]) (fd : Nat) :
    HCon I S names T 0 a 1 1
      (hW ▸ fun (w : Wasm.Wasi.World) s args => args = [i32v fd] ∧ s.FUNCS[a]? = some fi ∧ allow w (.close fd) : PreT S)
      (hW ▸ fun (w : Wasm.Wasi.World) s _ (w' : Wasm.Wasi.World) s' vs => ∃ e, vs = [i32v e] ∧ e < 2 ^ 32 ∧ s' = s ∧ w' = w.after ⟨.close fd, e, .unit⟩ : PostT S) := by
  one_world
  refine (unit_con (I := I) (T := T) rfl fdClose rfl (by decide) (pwf rfl) hnm hf hF hm [i32v fd] rfl rfl rfl).mono ?_ ?_
  · rintro w s args ⟨rfl, h1, hal⟩
    exact ⟨rfl, h1, (by intro r hr; simp only [fdClose, pathFn, pathCreateDirectory, pathRemoveDirectory, pathUnlinkFile, List.not_mem_nil, List.mem_cons, or_false] at hr), hal⟩
  · intro w s args w' s' vs _ h; exact h

/-- **`fd_datasync`** -/
theorem fdDatasync1 (hf : S.find nm = some (hW ▸ SysFn.host fdDatasync allow)) (hF : HostFacts fi a [.I32] [.I32]) (fd : Nat) :
    HCon I S names T 0 a 1 1
      (hW ▸ fun (w : Wasm.Wasi.World) s args => args = [i32v fd] ∧ s.FUNCS[a]? = some fi ∧ allow w (.datasync fd) : PreT S)
      (hW ▸ fun (w : Wasm.Wasi.World) s _ (w' : Wasm.Wasi.World) s' vs => ∃ e, vs = [i32v e] ∧ e < 2 ^ 32 ∧ s' = s ∧ w' = w.after ⟨.datasync fd, e, .unit⟩ : PostT S) := by
  one_world
  refine (unit_con (I := I) (T := T) rfl fdDatasync rfl (by decide) (pwf rfl) hnm hf hF hm [i32v fd] rfl rfl rfl).mono ?_ ?_
  · rintro w s args ⟨rfl, h1, hal⟩
    exact ⟨rfl, h1, (by intro r hr; simp only [fdDatasync, pathFn, pathCreateDirectory, pathRemoveDirectory, pathUnlinkFile, List.not_mem_nil, List.mem_cons, or_false] at hr), hal⟩
  · intro w s args w' s' vs _ h; exact h

/-- **`fd_sync`** -/
theorem fdSync1 (hf : S.find nm = some (hW ▸ SysFn.host fdSync allow)) (hF : HostFacts fi a [.I32] [.I32]) (fd : Nat) :
    HCon I S names T 0 a 1 1
      (hW ▸ fun (w : Wasm.Wasi.World) s args => args = [i32v fd] ∧ s.FUNCS[a]? = some fi ∧ allow w (.sync fd) : PreT S)
      (hW ▸ fun (w : Wasm.Wasi.World) s _ (w' : Wasm.Wasi.World) s' vs => ∃ e, vs = [i32v e] ∧ e < 2 ^ 32 ∧ s' = s ∧ w' = w.after ⟨.sync fd, e, .unit⟩ : PostT S) := by
  one_world
  refine (unit_con (I := I) (T := T) rfl fdSync rfl (by decide) (pwf rfl) hnm hf hF hm [i32v fd] rfl rfl rfl).mono ?_ ?_
  · rintro w s args ⟨rfl, h1, hal⟩
    exact ⟨rfl, h1, (by intro r hr; simp only [fdSync, pathFn, pathCreateDirectory, pathRemoveDirectory, pathUnlinkFile, List.not_mem_nil, List.mem_cons, or_false] at hr), hal⟩
  · intro w s args w' s' vs _ h; exact h

/-- **`fd_fdstat_set_flags`** -/
theorem fdFdstatSetFlags1 (hf : S.find nm = some (hW ▸ SysFn.host fdFdstatSetFlags allow)) (hF : HostFacts fi a [.I32, .I32] [.I32]) (fd fl : Nat) :
    HCon I S names T 0 a 2 1
      (hW ▸ fun (w : Wasm.Wasi.World) s args => args = [i32v fd, i32v fl] ∧ s.FUNCS[a]? = some fi ∧ allow w (.setFlags fd fl) : PreT S)
      (hW ▸ fun (w : Wasm.Wasi.World) s _ (w' : Wasm.Wasi.World) s' vs => ∃ e, vs = [i32v e] ∧ e < 2 ^ 32 ∧ s' = s ∧ w' = w.after ⟨.setFlags fd fl, e, .unit⟩ : PostT S) := by
  one_world
  refine (unit_con (I := I) (T := T) rfl fdFdstatSetFlags rfl (by decide) (pwf rfl) hnm hf hF hm [i32v fd, i32v fl] rfl rfl rfl).mono ?_ ?_
  · rintro w s args ⟨rfl, h1, hal⟩
    exact ⟨rfl, h1, (by intro r hr; simp only [fdFdstatSetFlags, pathFn, pathCreateDirectory, pathRemoveDirectory, pathUnlinkFile, List.not_mem_nil, List.mem_cons, or_false] at hr), hal⟩
  · intro w s args w' s' vs _ h; exact h

/-- **`fd_fdstat_set_rights`** -/
theorem fdFdstatSetRights1 (hf : S.find nm = some (hW ▸ SysFn.host fdFdstatSetRights allow)) (hF : HostFacts fi a [.I32, .I64, .I64] [.I32]) (fd rb ri : Nat) :
    HCon I S names T 0 a 3 1
      (hW ▸ fun (w : Wasm.Wasi.World) s args => args = [i32v fd, i64v rb, i64v ri] ∧ s.FUNCS[a]? = some fi ∧ allow w (.setRights fd rb ri) : PreT S)
      (hW ▸ fun (w : Wasm.Wasi.World) s _ (w' : Wasm.Wasi.World) s' vs => ∃ e, vs = [i32v e] ∧ e < 2 ^ 32 ∧ s' = s ∧ w' = w.after ⟨.setRights fd rb ri, e, .unit⟩ : PostT S) := by
  one_world
  refine (unit_con (I := I) (T := T) rfl fdFdstatSetRights rfl (by decide) (pwf rfl) hnm hf hF hm [i32v fd, i64v rb, i64v ri] rfl rfl rfl).mono ?_ ?_
  · rintro w s args ⟨rfl, h1, hal⟩
    exact ⟨rfl, h1, (by intro r hr; simp only [fdFdstatSetRights, pathFn, pathCreateDirectory, pathRemoveDirectory, pathUnlinkFile, List.not_mem_nil, List.mem_cons, or_false] at hr), hal⟩
  · intro w s args w' s' vs _ h; exact h

/-- **`fd_filestat_set_size`** -/
theorem fdFilestatSetSize1 (hf : S.find nm = some (hW ▸ SysFn.host fdFilestatSetSize allow)) (hF : HostFacts fi a [.I32, .I64] [.I32]) (fd sz : Nat) :
    HCon I S names T 0 a 2 1
      (hW ▸ fun (w : Wasm.Wasi.World) s args => args = [i32v fd, i64v sz] ∧ s.FUNCS[a]? = some fi ∧ allow w (.setSize fd sz) : PreT S)
      (hW ▸ fun (w : Wasm.Wasi.World) s _ (w' : Wasm.Wasi.World) s' vs => ∃ e, vs = [i32v e] ∧ e < 2 ^ 32 ∧ s' = s ∧ w' = w.after ⟨.setSize fd sz, e, .unit⟩ : PostT S) := by
  one_world
  refine (unit_con (I := I) (T := T) rfl fdFilestatSetSize rfl (by decide) (pwf rfl) hnm hf hF hm [i32v fd, i64v sz] rfl rfl rfl).mono ?_ ?_
  · rintro w s args ⟨rfl, h1, hal⟩
    exact ⟨rfl, h1, (by intro r hr; simp only [fdFilestatSetSize, pathFn, pathCreateDirectory, pathRemoveDirectory, pathUnlinkFile, List.not_mem_nil, List.mem_cons, or_false] at hr), hal⟩
  · intro w s args w' s' vs _ h; exact h

/-- **`fd_filestat_set_times`** -/
theorem fdFilestatSetTimes1 (hf : S.find nm = some (hW ▸ SysFn.host fdFilestatSetTimes allow)) (hF : HostFacts fi a [.I32, .I64, .I64, .I32] [.I32]) (fd atm mt fl : Nat) :
    HCon I S names T 0 a 4 1
      (hW ▸ fun (w : Wasm.Wasi.World) s args => args = [i32v fd, i64v atm, i64v mt, i32v fl] ∧ s.FUNCS[a]? = some fi ∧ allow w (.setTimes fd atm mt fl) : PreT S)
      (hW ▸ fun (w : Wasm.Wasi.World) s _ (w' : Wasm.Wasi.World) s' vs => ∃ e, vs = [i32v e] ∧ e < 2 ^ 32 ∧ s' = s ∧ w' = w.after ⟨.setTimes fd atm mt fl, e, .unit⟩ : PostT S) := by
  one_world
  refine (unit_con (I := I) (T := T) rfl fdFilestatSetTimes rfl (by decide) (pwf rfl) hnm hf hF hm [i32v fd, i64v atm, i64v mt, i32v fl] rfl rfl rfl).mono ?_ ?_
  · rintro w s args ⟨rfl, h1, hal⟩
    exact ⟨rfl, h1, (by intro r hr; simp only [fdFilestatSetTimes, pathFn, pathCreateDirectory, pathRemoveDirectory, pathUnlinkFile, List.not_mem_nil, List.mem_cons, or_false] at hr), hal⟩
  · intro w s args w' s' vs _ h; exact h

/-- **`fd_renumber`** -/
theorem fdRenumber1 (hf : S.find nm = some (hW ▸ SysFn.host fdRenumber allow)) (hF : HostFacts fi a [.I32, .I32] [.I32]) (fd to : Nat) :
    HCon I S names T 0 a 2 1
      (hW ▸ fun (w : Wasm.Wasi.World) s args => args = [i32v fd, i32v to] ∧ s.FUNCS[a]? = some fi ∧ allow w (.renumber fd to) : PreT S)
      (hW ▸ fun (w : Wasm.Wasi.World) s _ (w' : Wasm.Wasi.World) s' vs => ∃ e, vs = [i32v e] ∧ e < 2 ^ 32 ∧ s' = s ∧ w' = w.after ⟨.renumber fd to, e, .unit⟩ : PostT S) := by
  one_world
  refine (unit_con (I := I) (T := T) rfl fdRenumber rfl (by decide) (pwf rfl) hnm hf hF hm [i32v fd, i32v to] rfl rfl rfl).mono ?_ ?_
  · rintro w s args ⟨rfl, h1, hal⟩
    exact ⟨rfl, h1, (by intro r hr; simp only [fdRenumber, pathFn, pathCreateDirectory, pathRemoveDirectory, pathUnlinkFile, List.not_mem_nil, List.mem_cons, or_false] at hr), hal⟩
  · intro w s args w' s' vs _ h; exact h

/-- **`proc_raise`** -/
theorem procRaise1 (hf : S.find nm = some (hW ▸ SysFn.host procRaise allow)) (hF : HostFacts fi a [.I32] [.I32]) (sig : Nat) :
    HCon I S names T 0 a 1 1
      (hW ▸ fun (w : Wasm.Wasi.World) s args => args = [i32v sig] ∧ s.FUNCS[a]? = some fi ∧ allow w (.raise sig) : PreT S)
      (hW ▸ fun (w : Wasm.Wasi.World) s _ (w' : Wasm.Wasi.World) s' vs => ∃ e, vs = [i32v e] ∧ e < 2 ^ 32 ∧ s' = s ∧ w' = w.after ⟨.raise sig, e, .unit⟩ : PostT S) := by
  one_world
  refine (unit_con (I := I) (T := T) rfl procRaise rfl (by decide) (pwf rfl) hnm hf hF hm [i32v sig] rfl rfl rfl).mono ?_ ?_
  · rintro w s args ⟨rfl, h1, hal⟩
    exact ⟨rfl, h1, (by intro r hr; simp only [procRaise, pathFn, pathCreateDirectory, pathRemoveDirectory, pathUnlinkFile, List.not_mem_nil, List.mem_cons, or_false] at hr), hal⟩
  · intro w s args w' s' vs _ h; exact h

/-- **`sched_yield`** -/
theorem schedYield1 (hf : S.find nm = some (hW ▸ SysFn.host schedYield allow)) (hF : HostFacts fi a [] [.I32]) :
    HCon I S names T 0 a 0 1
      (hW ▸ fun (w : Wasm.Wasi.World) s args => args = [] ∧ s.FUNCS[a]? = some fi ∧ allow w (.yield) : PreT S)
      (hW ▸ fun (w : Wasm.Wasi.World) s _ (w' : Wasm.Wasi.World) s' vs => ∃ e, vs = [i32v e] ∧ e < 2 ^ 32 ∧ s' = s ∧ w' = w.after ⟨.yield, e, .unit⟩ : PostT S) := by
  one_world
  refine (unit_con (I := I) (T := T) rfl schedYield rfl (by decide) (pwf rfl) hnm hf hF hm [] rfl rfl rfl).mono ?_ ?_
  · rintro w s args ⟨rfl, h1, hal⟩
    exact ⟨rfl, h1, (by intro r hr; simp only [schedYield, pathFn, pathCreateDirectory, pathRemoveDirectory, pathUnlinkFile, List.not_mem_nil, List.mem_cons, or_false] at hr), hal⟩
  · intro w s args w' s' vs _ h; exact h

/-- **`sock_shutdown`** -/
theorem sockShutdown1 (hf : S.find nm = some (hW ▸ SysFn.host sockShutdown allow)) (hF : HostFacts fi a [.I32, .I32] [.I32]) (fd how : Nat) :
    HCon I S names T 0 a 2 1
      (hW ▸ fun (w : Wasm.Wasi.World) s args => args = [i32v fd, i32v how] ∧ s.FUNCS[a]? = some fi ∧ allow w (.shutdown fd how) : PreT S)
      (hW ▸ fun (w : Wasm.Wasi.World) s _ (w' : Wasm.Wasi.World) s' vs => ∃ e, vs = [i32v e] ∧ e < 2 ^ 32 ∧ s' = s ∧ w' = w.after ⟨.shutdown fd how, e, .unit⟩ : PostT S) := by
  one_world
  refine (unit_con (I := I) (T := T) rfl sockShutdown rfl (by decide) (pwf rfl) hnm hf hF hm [i32v fd, i32v how] rfl rfl rfl).mono ?_ ?_
  · rintro w s args ⟨rfl, h1, hal⟩
    exact ⟨rfl, h1, (by intro r hr; simp only [sockShutdown, pathFn, pathCreateDirectory, pathRemoveDirectory, pathUnlinkFile, List.not_mem_nil, List.mem_cons, or_false] at hr), hal⟩
  · intro w s args w' s' vs _ h; exact h

/-- **`path_create_directory`** -/
theorem pathCreateDirectory1 (hf : S.find nm = some (hW ▸ SysFn.host pathCreateDirectory allow)) (hF : HostFacts fi a [.I32, .I32, .I32] [.I32]) (fd p n : Nat) :
    HCon I S names T 0 a 3 1
      (hW ▸ fun (w : Wasm.Wasi.World) s args => args = [i32v fd, i32v p, i32v n] ∧ s.FUNCS[a]? = some fi ∧ p + n ≤ mlen s m ∧ allow w (.createDir fd (txt s m p n)) : PreT S)
      (hW ▸ fun (w : Wasm.Wasi.World) s _ (w' : Wasm.Wasi.World) s' vs => ∃ e, vs = [i32v e] ∧ e < 2 ^ 32 ∧ s' = s ∧ w' = w.after ⟨.createDir fd (txt s m p n), e, .unit⟩ : PostT S) := by
  one_world
  refine (unit_con (I := I) (T := T) rfl pathCreateDirectory rfl (by decide) (pwf rfl) hnm hf hF hm [i32v fd, i32v p, i32v n] rfl rfl rfl).mono ?_ ?_
  · rintro w s args ⟨rfl, h1, g0, hal⟩
    exact ⟨rfl, h1, (by intro r hr; simp only [pathCreateDirectory, pathFn, pathCreateDirectory, pathRemoveDirectory, pathUnlinkFile, List.not_mem_nil, List.mem_cons, or_false] at hr; subst hr; exact g0), hal⟩
  · intro w s args w' s' vs _ h; exact h

/-- **`path_remove_directory`** -/
theorem pathRemoveDirectory1 (hf : S.find nm = some (hW ▸ SysFn.host pathRemoveDirectory allow)) (hF : HostFacts fi a [.I32, .I32, .I32] [.I32]) (fd p n : Nat) :
    HCon I S names T 0 a 3 1
      (hW ▸ fun (w : Wasm.Wasi.World) s args => args = [i32v fd, i32v p, i32v n] ∧ s.FUNCS[a]? = some fi ∧ p + n ≤ mlen s m ∧ allow w (.removeDir fd (txt s m p n)) : PreT S)
      (hW ▸ fun (w : Wasm.Wasi.World) s _ (w' : Wasm.Wasi.World) s' vs => ∃ e, vs = [i32v e] ∧ e < 2 ^ 32 ∧ s' = s ∧ w' = w.after ⟨.removeDir fd (txt s m p n), e, .unit⟩ : PostT S) := by
  one_world
  refine (unit_con (I := I) (T := T) rfl pathRemoveDirectory rfl (by decide) (pwf rfl) hnm hf hF hm [i32v fd, i32v p, i32v n] rfl rfl rfl).mono ?_ ?_
  · rintro w s args ⟨rfl, h1, g0, hal⟩
    exact ⟨rfl, h1, (by intro r hr; simp only [pathRemoveDirectory, pathFn, pathCreateDirectory, pathRemoveDirectory, pathUnlinkFile, List.not_mem_nil, List.mem_cons, or_false] at hr; subst hr; exact g0), hal⟩
  · intro w s args w' s' vs _ h; exact h

/-- **`path_unlink_file`** -/
theorem pathUnlinkFile1 (hf : S.find nm = some (hW ▸ SysFn.host pathUnlinkFile allow)) (hF : HostFacts fi a [.I32, .I32, .I32] [.I32]) (fd p n : Nat) :
    HCon I S names T 0 a 3 1
      (hW ▸ fun (w : Wasm.Wasi.World) s args => args = [i32v fd, i32v p, i32v n] ∧ s.FUNCS[a]? = some fi ∧ p + n ≤ mlen s m ∧ allow w (.unlink fd (txt s m p n)) : PreT S)
      (hW ▸ fun (w : Wasm.Wasi.World) s _ (w' : Wasm.Wasi.World) s' vs => ∃ e, vs = [i32v e] ∧ e < 2 ^ 32 ∧ s' = s ∧ w' = w.after ⟨.unlink fd (txt s m p n), e, .unit⟩ : PostT S) := by
  one_world
  refine (unit_con (I := I) (T := T) rfl pathUnlinkFile rfl (by decide) (pwf rfl) hnm hf hF hm [i32v fd, i32v p, i32v n] rfl rfl rfl).mono ?_ ?_
  · rintro w s args ⟨rfl, h1, g0, hal⟩
    exact ⟨rfl, h1, (by intro r hr; simp only [pathUnlinkFile, pathFn, pathCreateDirectory, pathRemoveDirectory, pathUnlinkFile, List.not_mem_nil, List.mem_cons, or_false] at hr; subst hr; exact g0), hal⟩
  · intro w s args w' s' vs _ h; exact h

/-- **`path_filestat_set_times`** -/
theorem pathFilestatSetTimes1 (hf : S.find nm = some (hW ▸ SysFn.host pathFilestatSetTimes allow)) (hF : HostFacts fi a [.I32, .I32, .I32, .I32, .I64, .I64, .I32] [.I32]) (fd lf p n atm mt fl : Nat) :
    HCon I S names T 0 a 7 1
      (hW ▸ fun (w : Wasm.Wasi.World) s args => args = [i32v fd, i32v lf, i32v p, i32v n, i64v atm, i64v mt, i32v fl] ∧ s.FUNCS[a]? = some fi ∧ p + n ≤ mlen s m ∧ allow w (.pathSetTimes fd lf (txt s m p n) atm mt fl) : PreT S)
      (hW ▸ fun (w : Wasm.Wasi.World) s _ (w' : Wasm.Wasi.World) s' vs => ∃ e, vs = [i32v e] ∧ e < 2 ^ 32 ∧ s' = s ∧ w' = w.after ⟨.pathSetTimes fd lf (txt s m p n) atm mt fl, e, .unit⟩ : PostT S) := by
  one_world
  refine (unit_con (I := I) (T := T) rfl pathFilestatSetTimes rfl (by decide) (pwf rfl) hnm hf hF hm [i32v fd, i32v lf, i32v p, i32v n, i64v atm, i64v mt, i32v fl] rfl rfl rfl).mono ?_ ?_
  · rintro w s args ⟨rfl, h1, g0, hal⟩
    exact ⟨rfl, h1, (by intro r hr; simp only [pathFilestatSetTimes, pathFn, pathCreateDirectory, pathRemoveDirectory, pathUnlinkFile, List.not_mem_nil, List.mem_cons, or_false] at hr; subst hr; exact g0), hal⟩
  · intro w s args w' s' vs _ h; exact h

/-- **`path_link`** -/
theorem pathLink1 (hf : S.find nm = some (hW ▸ SysFn.host pathLink allow)) (hF : HostFacts fi a [.I32, .I32, .I32, .I32, .I32, .I32, .I32] [.I32]) (fd lf p n fd2 p2 n2 : Nat) :
    HCon I S names T 0 a 7 1
      (hW ▸ fun (w : Wasm.Wasi.World) s args => args = [i32v fd, i32v lf, i32v p, i32v n, i32v fd2, i32v p2, i32v n2] ∧ s.FUNCS[a]? = some fi ∧ p + n ≤ mlen s m ∧ p2 + n2 ≤ mlen s m ∧ allow w (.link fd lf (txt s m p n) fd2 (txt s m p2 n2)) : PreT S)
      (hW ▸ fun (w : Wasm.Wasi.World) s _ (w' : Wasm.Wasi.World) s' vs => ∃ e, vs = [i32v e] ∧ e < 2 ^ 32 ∧ s' = s ∧ w' = w.after ⟨.link fd lf (txt s m p n) fd2 (txt s m p2 n2), e, .unit⟩ : PostT S) := by
  one_world
  refine (unit_con (I := I) (T := T) rfl pathLink rfl (by decide) (pwf rfl) hnm hf hF hm [i32v fd, i32v lf, i32v p, i32v n, i32v fd2, i32v p2, i32v n2] rfl rfl rfl).mono ?_ ?_
  · rintro w s args ⟨rfl, h1, g0, g1, hal⟩
    exact ⟨rfl, h1, (by intro r hr; simp only [pathLink, pathFn, pathCreateDirectory, pathRemoveDirectory, pathUnlinkFile, List.not_mem_nil, List.mem_cons, or_false] at hr; rcases hr with rfl | rfl <;> assumption), hal⟩
  · intro w s args w' s' vs _ h; exact h

/-- **`path_rename`** -/
theorem pathRename1 (hf : S.find nm = some (hW ▸ SysFn.host pathRename allow)) (hF : HostFacts fi a [.I32, .I32, .I32, .I32, .I32, .I32] [.I32]) (fd p n fd2 p2 n2 : Nat) :
    HCon I S names T 0 a 6 1
      (hW ▸ fun (w : Wasm.Wasi.World) s args => args = [i32v fd, i32v p, i32v n, i32v fd2, i32v p2, i32v n2] ∧ s.FUNCS[a]? = some fi ∧ p + n ≤ mlen s m ∧ p2 + n2 ≤ mlen s m ∧ allow w (.rename fd (txt s m p n) fd2 (txt s m p2 n2)) : PreT S)
      (hW ▸ fun (w : Wasm.Wasi.World) s _ (w' : Wasm.Wasi.World) s' vs => ∃ e, vs = [i32v e] ∧ e < 2 ^ 32 ∧ s' = s ∧ w' = w.after ⟨.rename fd (txt s m p n) fd2 (txt s m p2 n2), e, .unit⟩ : PostT S) := by
  one_world
  refine (unit_con (I := I) (T := T) rfl pathRename rfl (by decide) (pwf rfl) hnm hf hF hm [i32v fd, i32v p, i32v n, i32v fd2, i32v p2, i32v n2] rfl rfl rfl).mono ?_ ?_
  · rintro w s args ⟨rfl, h1, g0, g1, hal⟩
    exact ⟨rfl, h1, (by intro r hr; simp only [pathRename, pathFn, pathCreateDirectory, pathRemoveDirectory, pathUnlinkFile, List.not_mem_nil, List.mem_cons, or_false] at hr; rcases hr with rfl | rfl <;> assumption), hal⟩
  · intro w s args w' s' vs _ h; exact h

/-- **`path_symlink`** -/
theorem pathSymlink1 (hf : S.find nm = some (hW ▸ SysFn.host pathSymlink allow)) (hF : HostFacts fi a [.I32, .I32, .I32, .I32, .I32] [.I32]) (p n fd p2 n2 : Nat) :
    HCon I S names T 0 a 5 1
      (hW ▸ fun (w : Wasm.Wasi.World) s args => args = [i32v p, i32v n, i32v fd, i32v p2, i32v n2] ∧ s.FUNCS[a]? = some fi ∧ p + n ≤ mlen s m ∧ p2 + n2 ≤ mlen s m ∧ allow w (.symlink (txt s m p n) fd (txt s m p2 n2)) : PreT S)
      (hW ▸ fun (w : Wasm.Wasi.World) s _ (w' : Wasm.Wasi.World) s' vs => ∃ e, vs = [i32v e] ∧ e < 2 ^ 32 ∧ s' = s ∧ w' = w.after ⟨.symlink (txt s m p n) fd (txt s m p2 n2), e, .unit⟩ : PostT S) := by
  one_world
  refine (unit_con (I := I) (T := T) rfl pathSymlink rfl (by decide) (pwf rfl) hnm hf hF hm [i32v p, i32v n, i32v fd, i32v p2, i32v n2] rfl rfl rfl).mono ?_ ?_
  · rintro w s args ⟨rfl, h1, g0, g1, hal⟩
    exact ⟨rfl, h1, (by intro r hr; simp only [pathSymlink, pathFn, pathCreateDirectory, pathRemoveDirectory, pathUnlinkFile, List.not_mem_nil, List.mem_cons, or_false] at hr; rcases hr with rfl | rfl <;> assumption), hal⟩
  · intro w s args w' s' vs _ h; exact h

/-- **`clock_res_get`** -/
theorem clockResGet1 (hf : S.find nm = some (hW ▸ SysFn.host clockResGet allow)) (hF : HostFacts fi a [.I32, .I32] [.I32]) (id p : Nat) :
    HCon I S names T 0 a 2 1
      (hW ▸ fun (w : Wasm.Wasi.World) s args => args = [i32v id, i32v p] ∧ s.FUNCS[a]? = some fi ∧ p + 8 ≤ mlen s m ∧ allow w (.clockRes id) : PreT S)
      (hW ▸ fun (w : Wasm.Wasi.World) s _ (w' : Wasm.Wasi.World) s' vs => ∃ e t : Nat, vs = [i32v e] ∧ e < 2 ^ 32 ∧ t < 2 ^ 64 ∧ s' = smemSet s m x0 p (leb 8 t) ∧
        (e = 0 → t ≠ 0 ∧ w' = w.after ⟨.clockRes id, 0, .num t⟩) ∧ (e ≠ 0 → w' = w.after ⟨.clockRes id, e, .unit⟩) : PostT S) := by
  one_world
  refine (num_con (I := I) (T := T) rfl clockResGet rfl (by decide) (pwf rfl) hnm hf hF hm [i32v id, i32v p] p 8 rfl rfl (P := fun w t => t ≠ 0) (R := fun t => .num t) ?_).mono ?_ ?_
  · intro w x r d h
    simp only [clockResGet, List.getD_cons_zero, bind, Option.bind_eq_some_iff] at h
    obtain ⟨t, g1, g2⟩ := h
    split at g2
    · cases g2; exact ⟨t, g1, by assumption, rfl⟩
    · cases g2
  · rintro w s args ⟨rfl, h1, k0, hal⟩
    exact ⟨rfl, h1, (by intro r hr; simp only [clockResGet, pathFn, pathCreateDirectory, pathRemoveDirectory, pathUnlinkFile, List.not_mem_nil, List.mem_cons, or_false] at hr), k0, hal⟩
  · rintro w s args w' s' vs - ⟨e, t, h1, h2, h3, h4, h5, h6⟩; exact ⟨e, t, h1, h2, h3, h4, fun h => h5 h, h6⟩

/-- **`fd_seek`** -/
theorem fdSeek1 (hf : S.find nm = some (hW ▸ SysFn.host fdSeek allow)) (hF : HostFacts fi a [.I32, .I64, .I32, .I32] [.I32]) (fd off wh p : Nat) :
    HCon I S names T 0 a 4 1
      (hW ▸ fun (w : Wasm.Wasi.World) s args => args = [i32v fd, i64v off, i32v wh, i32v p] ∧ s.FUNCS[a]? = some fi ∧ p + 8 ≤ mlen s m ∧ allow w (.seek fd off wh) : PreT S)
      (hW ▸ fun (w : Wasm.Wasi.World) s _ (w' : Wasm.Wasi.World) s' vs => ∃ e t : Nat, vs = [i32v e] ∧ e < 2 ^ 32 ∧ t < 2 ^ 64 ∧ s' = smemSet s m x0 p (leb 8 t) ∧
        (e = 0 → w' = w.after ⟨.seek fd off wh, 0, .num t⟩) ∧ (e ≠ 0 → w' = w.after ⟨.seek fd off wh, e, .unit⟩) : PostT S) := by
  one_world
  refine (num_con (I := I) (T := T) rfl fdSeek rfl (by decide) (pwf rfl) hnm hf hF hm [i32v fd, i64v off, i32v wh, i32v p] p 8 rfl rfl (P := fun w t => True) (R := fun t => .num t) ?_).mono ?_ ?_
  · intro w x r d h
    simp only [fdSeek, retNum, List.getD_cons_zero, Functor.map, Option.map_eq_some_iff] at h
    obtain ⟨t, g1, rfl⟩ := h; exact ⟨t, g1, trivial, rfl⟩
  · rintro w s args ⟨rfl, h1, k0, hal⟩
    exact ⟨rfl, h1, (by intro r hr; simp only [fdSeek, pathFn, pathCreateDirectory, pathRemoveDirectory, pathUnlinkFile, List.not_mem_nil, List.mem_cons, or_false] at hr), k0, hal⟩
  · rintro w s args w' s' vs - ⟨e, t, h1, h2, h3, h4, h5, h6⟩; exact ⟨e, t, h1, h2, h3, h4, fun h => (h5 h).2, h6⟩

/-- **`fd_tell`** -/
theorem fdTell1 (hf : S.find nm = some (hW ▸ SysFn.host fdTell allow)) (hF : HostFacts fi a [.I32, .I32] [.I32]) (fd p : Nat) :
    HCon I S names T 0 a 2 1
      (hW ▸ fun (w : Wasm.Wasi.World) s args => args = [i32v fd, i32v p] ∧ s.FUNCS[a]? = some fi ∧ p + 8 ≤ mlen s m ∧ allow w (.tell fd) : PreT S)
      (hW ▸ fun (w : Wasm.Wasi.World) s _ (w' : Wasm.Wasi.World) s' vs => ∃ e t : Nat, vs = [i32v e] ∧ e < 2 ^ 32 ∧ t < 2 ^ 64 ∧ s' = smemSet s m x0 p (leb 8 t) ∧
        (e = 0 → w' = w.after ⟨.tell fd, 0, .num t⟩) ∧ (e ≠ 0 → w' = w.after ⟨.tell fd, e, .unit⟩) : PostT S) := by
  one_world
  refine (num_con (I := I) (T := T) rfl fdTell rfl (by decide) (pwf rfl) hnm hf hF hm [i32v fd, i32v p] p 8 rfl rfl (P := fun w t => True) (R := fun t => .num t) ?_).mono ?_ ?_
  · intro w x r d h
    simp only [fdTell, retNum, List.getD_cons_zero, Functor.map, Option.map_eq_some_iff] at h
    obtain ⟨t, g1, rfl⟩ := h; exact ⟨t, g1, trivial, rfl⟩
  · rintro w s args ⟨rfl, h1, k0, hal⟩
    exact ⟨rfl, h1, (by intro r hr; simp only [fdTell, pathFn, pathCreateDirectory, pathRemoveDirectory, pathUnlinkFile, List.not_mem_nil, List.mem_cons, or_false] at hr), k0, hal⟩
  · rintro w s args w' s' vs - ⟨e, t, h1, h2, h3, h4, h5, h6⟩; exact ⟨e, t, h1, h2, h3, h4, fun h => (h5 h).2, h6⟩

/-- **`path_open`** -/
theorem pathOpen1 (hf : S.find nm = some (hW ▸ SysFn.host pathOpen allow)) (hF : HostFacts fi a [.I32, .I32, .I32, .I32, .I32, .I64, .I64, .I32, .I32] [.I32]) (fd df p n ofl rb ri ff q : Nat) :
    HCon I S names T 0 a 9 1
      (hW ▸ fun (w : Wasm.Wasi.World) s args => args = [i32v fd, i32v df, i32v p, i32v n, i32v ofl, i64v rb, i64v ri, i32v ff, i32v q] ∧ s.FUNCS[a]? = some fi ∧ p + n ≤ mlen s m ∧ q + 4 ≤ mlen s m ∧ allow w (.open fd df (txt s m p n) ofl rb ri ff) : PreT S)
      (hW ▸ fun (w : Wasm.Wasi.World) s _ (w' : Wasm.Wasi.World) s' vs => ∃ e t : Nat, vs = [i32v e] ∧ e < 2 ^ 32 ∧ t < 2 ^ 32 ∧ s' = smemSet s m x0 q (leb 4 t) ∧
        (e = 0 → t < 2 ^ 31 ∧ t ∉ w.fds ∧ w' = w.after ⟨.open fd df (txt s m p n) ofl rb ri ff, 0, .fd t⟩) ∧ (e ≠ 0 → w' = w.after ⟨.open fd df (txt s m p n) ofl rb ri ff, e, .unit⟩) : PostT S) := by
  one_world
  refine (num_con (I := I) (T := T) rfl pathOpen rfl (by decide) (pwf rfl) hnm hf hF hm [i32v fd, i32v df, i32v p, i32v n, i32v ofl, i64v rb, i64v ri, i32v ff, i32v q] q 4 rfl rfl (P := fun w t => t < 2 ^ 31 ∧ t ∉ w.fds) (R := fun t => .fd t) ?_).mono ?_ ?_
  · intro w x r d h
    simp only [pathOpen, retFd, List.getD_cons_zero, bind, Option.bind_eq_some_iff] at h
    obtain ⟨t, g1, g2⟩ := h
    split at g2
    · cases g2; exact ⟨t, g1, by assumption, rfl⟩
    · cases g2
  · rintro w s args ⟨rfl, h1, g0, k0, hal⟩
    exact ⟨rfl, h1, (by intro r hr; simp only [pathOpen, pathFn, pathCreateDirectory, pathRemoveDirectory, pathUnlinkFile, List.not_mem_nil, List.mem_cons, or_false] at hr; subst hr; exact g0), k0, hal⟩
  · rintro w s args w' s' vs - ⟨e, t, h1, h2, h3, h4, h5, h6⟩; exact ⟨e, t, h1, h2, h3, h4, fun h => ⟨(h5 h).1.1, (h5 h).1.2, (h5 h).2⟩, h6⟩

/-- **`sock_accept`** -/
theorem sockAccept1 (hf : S.find nm = some (hW ▸ SysFn.host sockAccept allow)) (hF : HostFacts fi a [.I32, .I32, .I32] [.I32]) (fd fl q : Nat) :
    HCon I S names T 0 a 3 1
      (hW ▸ fun (w : Wasm.Wasi.World) s args => args = [i32v fd, i32v fl, i32v q] ∧ s.FUNCS[a]? = some fi ∧ q + 4 ≤ mlen s m ∧ allow w (.accept fd fl) : PreT S)
      (hW ▸ fun (w : Wasm.Wasi.World) s _ (w' : Wasm.Wasi.World) s' vs => ∃ e t : Nat, vs = [i32v e] ∧ e < 2 ^ 32 ∧ t < 2 ^ 32 ∧ s' = smemSet s m x0 q (leb 4 t) ∧
        (e = 0 → t < 2 ^ 31 ∧ t ∉ w.fds ∧ w' = w.after ⟨.accept fd fl, 0, .fd t⟩) ∧ (e ≠ 0 → w' = w.after ⟨.accept fd fl, e, .unit⟩) : PostT S) := by
  one_world
  refine (num_con (I := I) (T := T) rfl sockAccept rfl (by decide) (pwf rfl) hnm hf hF hm [i32v fd, i32v fl, i32v q] q 4 rfl rfl (P := fun w t => t < 2 ^ 31 ∧ t ∉ w.fds) (R := fun t => .fd t) ?_).mono ?_ ?_
  · intro w x r d h
    simp only [sockAccept, retFd, List.getD_cons_zero, bind, Option.bind_eq_some_iff] at h
    obtain ⟨t, g1, g2⟩ := h
    split at g2
    · cases g2; exact ⟨t, g1, by assumption, rfl⟩
    · cases g2
  · rintro w s args ⟨rfl, h1, k0, hal⟩
    exact ⟨rfl, h1, (by intro r hr; simp only [sockAccept, pathFn, pathCreateDirectory, pathRemoveDirectory, pathUnlinkFile, List.not_mem_nil, List.mem_cons, or_false] at hr), k0, hal⟩
  · rintro w s args w' s' vs - ⟨e, t, h1, h2, h3, h4, h5, h6⟩; exact ⟨e, t, h1, h2, h3, h4, fun h => ⟨(h5 h).1.1, (h5 h).1.2, (h5 h).2⟩, h6⟩

/-- **`clock_time_get`** -/
theorem clockTime1 (hf : S.find nm = some (hW ▸ SysFn.host clockTime allow)) (hF : HostFacts fi a [.I32, .I64, .I32] [.I32]) (id prec p : Nat) :
    HCon I S names T 0 a 3 1
      (hW ▸ fun (w : Wasm.Wasi.World) s args => args = [i32v id, i64v prec, i32v p] ∧ s.FUNCS[a]? = some fi ∧ p + 8 ≤ mlen s m ∧ allow w (.clockTime id prec) : PreT S)
      (hW ▸ fun (w : Wasm.Wasi.World) s _ (w' : Wasm.Wasi.World) s' vs => ∃ e t : Nat, vs = [i32v e] ∧ e < 2 ^ 32 ∧ t < 2 ^ 64 ∧ s' = smemSet s m x0 p (leb 8 t) ∧
        (e = 0 → (id = 1 → ∀ q ∈ w.times, q.1 = 1 → q.2 ≤ t) ∧ w' = w.after ⟨.clockTime id prec, 0, .num t⟩) ∧ (e ≠ 0 → w' = w.after ⟨.clockTime id prec, e, .unit⟩) : PostT S) := by
  one_world
  refine (num_con (I := I) (T := T) rfl clockTime rfl (by decide) (pwf rfl) hnm hf hF hm [i32v id, i64v prec, i32v p] p 8 rfl rfl (P := fun w t => id = 1 → ∀ q ∈ w.times, q.1 = 1 → q.2 ≤ t) (R := fun t => .num t) ?_).mono ?_ ?_
  · intro w x r d h
    change (do let t ← rd ([d].getD 0 []) 0 8; match Op.clockTime id prec with
      | .clockTime 1 _ => if w.times.any fun p => p.1 == 1 && decide (t < p.2) then none else pure (.num t)
      | _ => pure (.num t)) = some r at h
    simp only [List.getD_cons_zero, bind, Option.bind_eq_some_iff] at h
    obtain ⟨t, g1, g2⟩ := h
    refine ⟨t, g1, ?_⟩
    split at g2
    · rename_i heq; cases heq
      split at g2
      · cases g2
      · rename_i hc; cases g2
        refine ⟨fun _ q hq hq1 => Nat.le_of_not_lt fun hlt => hc (List.any_eq_true.mpr ⟨q, hq, by simp [hq1, hlt]⟩), rfl⟩
    · rename_i hne; cases g2
      exact ⟨fun h => (hne prec (by rw [h])).elim, rfl⟩
  · rintro w s args ⟨rfl, h1, k0, hal⟩
    exact ⟨rfl, h1, (by intro r hr; simp only [clockTime, pathFn, pathCreateDirectory, pathRemoveDirectory, pathUnlinkFile, List.not_mem_nil, List.mem_cons, or_false] at hr), k0, hal⟩
  · intro w s args w' s' vs _ h; exact h

/-- **`fd_fdstat_get`** -/
theorem fdFdstatGet1 (hf : S.find nm = some (hW ▸ SysFn.host fdFdstatGet allow)) (hF : HostFacts fi a [.I32, .I32] [.I32]) (fd p : Nat) :
    HCon I S names T 0 a 2 1
      (hW ▸ fun (w : Wasm.Wasi.World) s args => args = [i32v fd, i32v p] ∧ s.FUNCS[a]? = some fi ∧ p + 24 ≤ mlen s m ∧ allow w (.fdstat fd) : PreT S)
      (hW ▸ fun (w : Wasm.Wasi.World) s _ (w' : Wasm.Wasi.World) s' vs => ∃ (e : Nat) (bs : List byte), vs = [i32v e] ∧ e < 2 ^ 32 ∧ bs.length = 24 ∧ (∀ b ∈ bs, Rules.bval b < 256) ∧ s' = smemSet s m x0 p bs ∧
        (e = 0 → w' = w.after ⟨.fdstat fd, 0, .fdstat (sld 1 s' m x0 p) (sld 2 s' m x0 (p + 2)) (sld 8 s' m x0 (p + 8)) (sld 8 s' m x0 (p + 16))⟩) ∧ (e ≠ 0 → w' = w.after ⟨.fdstat fd, e, .unit⟩) : PostT S) := by
  one_world
  refine (one_con (I := I) (T := T) rfl fdFdstatGet rfl (by decide) (pwf rfl) hnm hf hF hm [i32v fd, i32v p] p 24 rfl rfl (R := fun _ bs r => r = .fdstat (ldv ((bs.drop 0).take 1)) (ldv ((bs.drop 2).take 2)) (ldv ((bs.drop 8).take 8)) (ldv ((bs.drop 16).take 8))) ?_).mono ?_ ?_
  · intro w x r d bs h hl ha
    simp only [fdFdstatGet, List.getD_cons_zero, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨v0, g0, ⟨v1, g1, ⟨v2, g2, ⟨v3, g3, rfl⟩⟩⟩⟩ := h
    simp only [ha.rd g0, ha.rd g1, ha.rd g2, ha.rd g3]
  · rintro w s args ⟨rfl, h1, k0, hal⟩
    exact ⟨rfl, h1, (by intro r hr; simp only [fdFdstatGet, pathFn, pathCreateDirectory, pathRemoveDirectory, pathUnlinkFile, List.not_mem_nil, List.mem_cons, or_false] at hr), k0, hal⟩
  · rintro w s args w' s' vs - ⟨e, bs, h1, h2, h3, h4, rfl, h5, h6, h7⟩
    refine ⟨e, bs, h1, h2, h3, h4, rfl, fun h => ?_, h7⟩
    obtain ⟨r, rfl, h8⟩ := h6 h
    useI I, noHost
    simp (disch := omega) only [ldv_part (s := s) (m := m) (p := p) (bs := bs) (by omega), Nat.add_zero] at h8
    exact h8

/-- **`fd_filestat_get`** -/
theorem fdFilestatGet1 (hf : S.find nm = some (hW ▸ SysFn.host fdFilestatGet allow)) (hF : HostFacts fi a [.I32, .I32] [.I32]) (fd p : Nat) :
    HCon I S names T 0 a 2 1
      (hW ▸ fun (w : Wasm.Wasi.World) s args => args = [i32v fd, i32v p] ∧ s.FUNCS[a]? = some fi ∧ p + 64 ≤ mlen s m ∧ allow w (.filestat fd) : PreT S)
      (hW ▸ fun (w : Wasm.Wasi.World) s _ (w' : Wasm.Wasi.World) s' vs => ∃ (e : Nat) (bs : List byte), vs = [i32v e] ∧ e < 2 ^ 32 ∧ bs.length = 64 ∧ (∀ b ∈ bs, Rules.bval b < 256) ∧ s' = smemSet s m x0 p bs ∧
        (e = 0 → w' = w.after ⟨.filestat fd, 0, .filestat (sld 8 s' m x0 p) (sld 8 s' m x0 (p + 8)) (sld 1 s' m x0 (p + 16)) (sld 8 s' m x0 (p + 24)) (sld 8 s' m x0 (p + 32)) (sld 8 s' m x0 (p + 40)) (sld 8 s' m x0 (p + 48)) (sld 8 s' m x0 (p + 56))⟩) ∧ (e ≠ 0 → w' = w.after ⟨.filestat fd, e, .unit⟩) : PostT S) := by
  one_world
  refine (one_con (I := I) (T := T) rfl fdFilestatGet rfl (by decide) (pwf rfl) hnm hf hF hm [i32v fd, i32v p] p 64 rfl rfl (R := fun _ bs r => r = .filestat (ldv ((bs.drop 0).take 8)) (ldv ((bs.drop 8).take 8)) (ldv ((bs.drop 16).take 1)) (ldv ((bs.drop 24).take 8)) (ldv ((bs.drop 32).take 8)) (ldv ((bs.drop 40).take 8)) (ldv ((bs.drop 48).take 8)) (ldv ((bs.drop 56).take 8))) ?_).mono ?_ ?_
  · intro w x r d bs h hl ha
    simp only [fdFilestatGet, retStat, List.getD_cons_zero, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨v0, g0, ⟨v1, g1, ⟨v2, g2, ⟨v3, g3, ⟨v4, g4, ⟨v5, g5, ⟨v6, g6, ⟨v7, g7, rfl⟩⟩⟩⟩⟩⟩⟩⟩ := h
    simp only [ha.rd g0, ha.rd g1, ha.rd g2, ha.rd g3, ha.rd g4, ha.rd g5, ha.rd g6, ha.rd g7]
  · rintro w s args ⟨rfl, h1, k0, hal⟩
    exact ⟨rfl, h1, (by intro r hr; simp only [fdFilestatGet, pathFn, pathCreateDirectory, pathRemoveDirectory, pathUnlinkFile, List.not_mem_nil, List.mem_cons, or_false] at hr), k0, hal⟩
  · rintro w s args w' s' vs - ⟨e, bs, h1, h2, h3, h4, rfl, h5, h6, h7⟩
    refine ⟨e, bs, h1, h2, h3, h4, rfl, fun h => ?_, h7⟩
    obtain ⟨r, rfl, h8⟩ := h6 h
    useI I, noHost
    simp (disch := omega) only [ldv_part (s := s) (m := m) (p := p) (bs := bs) (by omega), Nat.add_zero] at h8
    exact h8

/-- **`path_filestat_get`** -/
theorem pathFilestatGet1 (hf : S.find nm = some (hW ▸ SysFn.host pathFilestatGet allow)) (hF : HostFacts fi a [.I32, .I32, .I32, .I32, .I32] [.I32]) (fd lf p n q : Nat) :
    HCon I S names T 0 a 5 1
      (hW ▸ fun (w : Wasm.Wasi.World) s args => args = [i32v fd, i32v lf, i32v p, i32v n, i32v q] ∧ s.FUNCS[a]? = some fi ∧ p + n ≤ mlen s m ∧ q + 64 ≤ mlen s m ∧ allow w (.pathStat fd lf (txt s m p n)) : PreT S)
      (hW ▸ fun (w : Wasm.Wasi.World) s _ (w' : Wasm.Wasi.World) s' vs => ∃ (e : Nat) (bs : List byte), vs = [i32v e] ∧ e < 2 ^ 32 ∧ bs.length = 64 ∧ (∀ b ∈ bs, Rules.bval b < 256) ∧ s' = smemSet s m x0 q bs ∧
        (e = 0 → w' = w.after ⟨.pathStat fd lf (txt s m p n), 0, .filestat (sld 8 s' m x0 q) (sld 8 s' m x0 (q + 8)) (sld 1 s' m x0 (q + 16)) (sld 8 s' m x0 (q + 24)) (sld 8 s' m x0 (q + 32)) (sld 8 s' m x0 (q + 40)) (sld 8 s' m x0 (q + 48)) (sld 8 s' m x0 (q + 56))⟩) ∧ (e ≠ 0 → w' = w.after ⟨.pathStat fd lf (txt s m p n), e, .unit⟩) : PostT S) := by
  one_world
  refine (one_con (I := I) (T := T) rfl pathFilestatGet rfl (by decide) (pwf rfl) hnm hf hF hm [i32v fd, i32v lf, i32v p, i32v n, i32v q] q 64 rfl rfl (R := fun _ bs r => r = .filestat (ldv ((bs.drop 0).take 8)) (ldv ((bs.drop 8).take 8)) (ldv ((bs.drop 16).take 1)) (ldv ((bs.drop 24).take 8)) (ldv ((bs.drop 32).take 8)) (ldv ((bs.drop 40).take 8)) (ldv ((bs.drop 48).take 8)) (ldv ((bs.drop 56).take 8))) ?_).mono ?_ ?_
  · intro w x r d bs h hl ha
    simp only [pathFilestatGet, retStat, List.getD_cons_zero, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨v0, g0, ⟨v1, g1, ⟨v2, g2, ⟨v3, g3, ⟨v4, g4, ⟨v5, g5, ⟨v6, g6, ⟨v7, g7, rfl⟩⟩⟩⟩⟩⟩⟩⟩ := h
    simp only [ha.rd g0, ha.rd g1, ha.rd g2, ha.rd g3, ha.rd g4, ha.rd g5, ha.rd g6, ha.rd g7]
  · rintro w s args ⟨rfl, h1, g0, k0, hal⟩
    exact ⟨rfl, h1, (by intro r hr; simp only [pathFilestatGet, pathFn, pathCreateDirectory, pathRemoveDirectory, pathUnlinkFile, List.not_mem_nil, List.mem_cons, or_false] at hr; subst hr; exact g0), k0, hal⟩
  · rintro w s args w' s' vs - ⟨e, bs, h1, h2, h3, h4, rfl, h5, h6, h7⟩
    refine ⟨e, bs, h1, h2, h3, h4, rfl, fun h => ?_, h7⟩
    obtain ⟨r, rfl, h8⟩ := h6 h
    useI I, noHost
    simp (disch := omega) only [ldv_part (s := s) (m := m) (p := q) (bs := bs) (by omega), Nat.add_zero] at h8
    exact h8

/-- **`fd_prestat_get`** -/
theorem fdPrestatGet1 (hf : S.find nm = some (hW ▸ SysFn.host fdPrestatGet allow)) (hF : HostFacts fi a [.I32, .I32] [.I32]) (fd p : Nat) :
    HCon I S names T 0 a 2 1
      (hW ▸ fun (w : Wasm.Wasi.World) s args => args = [i32v fd, i32v p] ∧ s.FUNCS[a]? = some fi ∧ p + 8 ≤ mlen s m ∧ allow w (.prestat fd) : PreT S)
      (hW ▸ fun (w : Wasm.Wasi.World) s _ (w' : Wasm.Wasi.World) s' vs => ∃ (e : Nat) (bs : List byte), vs = [i32v e] ∧ e < 2 ^ 32 ∧ bs.length = 8 ∧ (∀ b ∈ bs, Rules.bval b < 256) ∧ s' = smemSet s m x0 p bs ∧
        (e = 0 → w' = w.after ⟨.prestat fd, 0, .prestat (sld 1 s' m x0 p) (sld 4 s' m x0 (p + 4))⟩) ∧ (e ≠ 0 → w' = w.after ⟨.prestat fd, e, .unit⟩) : PostT S) := by
  one_world
  refine (one_con (I := I) (T := T) rfl fdPrestatGet rfl (by decide) (pwf rfl) hnm hf hF hm [i32v fd, i32v p] p 8 rfl rfl (R := fun _ bs r => r = .prestat (ldv ((bs.drop 0).take 1)) (ldv ((bs.drop 4).take 4))) ?_).mono ?_ ?_
  · intro w x r d bs h hl ha
    simp only [fdPrestatGet, List.getD_cons_zero, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨v0, g0, ⟨v1, g1, rfl⟩⟩ := h
    simp only [ha.rd g0, ha.rd g1]
  · rintro w s args ⟨rfl, h1, k0, hal⟩
    exact ⟨rfl, h1, (by intro r hr; simp only [fdPrestatGet, pathFn, pathCreateDirectory, pathRemoveDirectory, pathUnlinkFile, List.not_mem_nil, List.mem_cons, or_false] at hr), k0, hal⟩
  · rintro w s args w' s' vs - ⟨e, bs, h1, h2, h3, h4, rfl, h5, h6, h7⟩
    refine ⟨e, bs, h1, h2, h3, h4, rfl, fun h => ?_, h7⟩
    obtain ⟨r, rfl, h8⟩ := h6 h
    useI I, noHost
    simp (disch := omega) only [ldv_part (s := s) (m := m) (p := p) (bs := bs) (by omega), Nat.add_zero] at h8
    exact h8

/-- **`random_get`** -/
theorem random1 (hf : S.find nm = some (hW ▸ SysFn.host random allow)) (hF : HostFacts fi a [.I32, .I32] [.I32]) (p len : Nat) :
    HCon I S names T 0 a 2 1
      (hW ▸ fun (w : Wasm.Wasi.World) s args => args = [i32v p, i32v len] ∧ s.FUNCS[a]? = some fi ∧ p + len ≤ mlen s m ∧ allow w (.random len) : PreT S)
      (hW ▸ fun (w : Wasm.Wasi.World) s _ (w' : Wasm.Wasi.World) s' vs => ∃ (e : Nat) (bs : List byte), vs = [i32v e] ∧ e < 2 ^ 32 ∧ bs.length = len ∧ (∀ b ∈ bs, Rules.bval b < 256) ∧ s' = smemSet s m x0 p bs ∧
        (e = 0 → w' = w.after ⟨.random len, 0, .bytes (bs.map byteVal)⟩) ∧ (e ≠ 0 → w' = w.after ⟨.random len, e, .unit⟩) : PostT S) := by
  one_world
  refine (one_con (I := I) (T := T) rfl random rfl (by decide) (pwf rfl) hnm hf hF hm [i32v p, i32v len] p len rfl rfl (R := fun _ bs r => r = .bytes (bs.map byteVal)) ?_).mono ?_ ?_
  · intro w x r d bs h hl ha
    simp only [random, List.getD_cons_zero, Functor.map, Option.map_eq_some_iff] at h
    obtain ⟨l, g, rfl⟩ := h
    rw [ha.full g]
  · rintro w s args ⟨rfl, h1, k0, hal⟩
    exact ⟨rfl, h1, (by intro r hr; simp only [random, pathFn, pathCreateDirectory, pathRemoveDirectory, pathUnlinkFile, List.not_mem_nil, List.mem_cons, or_false] at hr), k0, hal⟩
  · rintro w s args w' s' vs - ⟨e, bs, h1, h2, h3, h4, h5, -, h6, h7⟩
    exact ⟨e, bs, h1, h2, h3, h4, h5, fun h => by obtain ⟨r, rfl, h8⟩ := h6 h; exact h8, h7⟩

omit hnm hm in
theorem Agr.some_prefix {d : List (Option Nat)} {bs : List byte} (h : Agr d bs) {l : List Nat} (hx : Wasm.Wasi.full (d.takeWhile (·.isSome)) = some l) :
    ∃ c, c ≤ bs.length ∧ l = (bs.take c).map byteVal := by
  have hp : d.takeWhile (·.isSome) = d.take (d.takeWhile (·.isSome)).length := List.prefix_iff_eq_take.mp (List.takeWhile_prefix _)
  refine ⟨(d.takeWhile (·.isSome)).length, ?_, ?_⟩
  · rw [← h.1]; exact (List.takeWhile_prefix _).length_le
  · rw [hp] at hx; exact (h.take _).full hx

/-- **`fd_prestat_dir_name`** -/
theorem fdPrestatDirName1 (hf : S.find nm = some (hW ▸ SysFn.host fdPrestatDirName allow)) (hF : HostFacts fi a [.I32, .I32, .I32] [.I32]) (fd p len : Nat) :
    HCon I S names T 0 a 3 1
      (hW ▸ fun (w : Wasm.Wasi.World) s args => args = [i32v fd, i32v p, i32v len] ∧ s.FUNCS[a]? = some fi ∧ p + len ≤ mlen s m ∧ allow w (.prestatName fd len) : PreT S)
      (hW ▸ fun (w : Wasm.Wasi.World) s _ (w' : Wasm.Wasi.World) s' vs => ∃ (e : Nat) (bs : List byte), vs = [i32v e] ∧ e < 2 ^ 32 ∧ bs.length = len ∧ (∀ b ∈ bs, Rules.bval b < 256) ∧ s' = smemSet s m x0 p bs ∧
        (e = 0 → ∃ c, c ≤ len ∧ w' = w.after ⟨.prestatName fd len, 0, .bytes ((bs.take c).map byteVal)⟩) ∧ (e ≠ 0 → w' = w.after ⟨.prestatName fd len, e, .unit⟩) : PostT S) := by
  one_world
  refine (one_con (I := I) (T := T) rfl fdPrestatDirName rfl (by decide) (pwf rfl) hnm hf hF hm [i32v fd, i32v p, i32v len] p len rfl rfl (R := fun _ bs r => ∃ c, c ≤ bs.length ∧ r = .bytes ((bs.take c).map byteVal)) ?_).mono ?_ ?_
  · intro w x r d bs h hl ha
    simp only [fdPrestatDirName, List.getD_cons_zero, Functor.map, Option.map_eq_some_iff] at h
    obtain ⟨l, g, rfl⟩ := h
    obtain ⟨c, h1, rfl⟩ := ha.some_prefix g
    exact ⟨c, h1, rfl⟩
  · rintro w s args ⟨rfl, h1, k0, hal⟩
    exact ⟨rfl, h1, (by intro r hr; simp only [fdPrestatDirName, pathFn, pathCreateDirectory, pathRemoveDirectory, pathUnlinkFile, List.not_mem_nil, List.mem_cons, or_false] at hr), k0, hal⟩
  · rintro w s args w' s' vs - ⟨e, bs, h1, h2, h3, h4, h5, -, h6, h7⟩
    exact ⟨e, bs, h1, h2, h3, h4, h5, fun h => by obtain ⟨r, ⟨c, g1, rfl⟩, h8⟩ := h6 h; exact ⟨c, h3 ▸ g1, h8⟩, h7⟩

/-- **`fd_readdir`** -/
theorem fdReaddir1 (hf : S.find nm = some (hW ▸ SysFn.host fdReaddir allow)) (hF : HostFacts fi a [.I32, .I32, .I32, .I64, .I32] [.I32]) (fd p len ck res : Nat) :
    HCon I S names T 0 a 5 1
      (hW ▸ fun (w : Wasm.Wasi.World) s args => args = [i32v fd, i32v p, i32v len, i64v ck, i32v res] ∧ s.FUNCS[a]? = some fi ∧ p + len ≤ mlen s m ∧ res + 4 ≤ mlen s m ∧ allow w (.readdir fd len ck) : PreT S)
      (hW ▸ fun (w : Wasm.Wasi.World) s _ (w' : Wasm.Wasi.World) s' vs => ∃ (e c : Nat) (bs : List byte), vs = [i32v e] ∧ e < 2 ^ 32 ∧ c < 2 ^ 32 ∧ bs.length = len ∧
        (∀ b ∈ bs, Rules.bval b < 256) ∧ s' = smemSet (smemSet s m x0 p bs) m x0 res (leb 4 c) ∧
        (e = 0 → c ≤ len ∧ w' = w.after ⟨.readdir fd len ck, 0, .bytes ((bs.take c).map byteVal)⟩) ∧ (e ≠ 0 → w' = w.after ⟨.readdir fd len ck, e, .unit⟩) : PostT S) := by
  one_world
  refine (buf_con (I := I) (T := T) rfl fdReaddir rfl (by decide) (pwf rfl) hnm hf hF hm [i32v fd, i32v p, i32v len, i64v ck, i32v res] p len res rfl rfl rfl).mono ?_ ?_
  · rintro w s args ⟨rfl, h1, k0, k1, hal⟩
    exact ⟨rfl, h1, (by intro r hr; simp only [fdReaddir, pathFn, pathCreateDirectory, pathRemoveDirectory, pathUnlinkFile, List.not_mem_nil, List.mem_cons, or_false] at hr), k0, k1, hal⟩
  · intro w s args w' s' vs _ h; exact h

/-- **`path_readlink`** -/
theorem pathReadlink1 (hf : S.find nm = some (hW ▸ SysFn.host pathReadlink allow)) (hF : HostFacts fi a [.I32, .I32, .I32, .I32, .I32, .I32] [.I32]) (fd p n q len res : Nat) :
    HCon I S names T 0 a 6 1
      (hW ▸ fun (w : Wasm.Wasi.World) s args => args = [i32v fd, i32v p, i32v n, i32v q, i32v len, i32v res] ∧ s.FUNCS[a]? = some fi ∧ p + n ≤ mlen s m ∧ q + len ≤ mlen s m ∧ res + 4 ≤ mlen s m ∧ allow w (.readlink fd (txt s m p n) len) : PreT S)
      (hW ▸ fun (w : Wasm.Wasi.World) s _ (w' : Wasm.Wasi.World) s' vs => ∃ (e c : Nat) (bs : List byte), vs = [i32v e] ∧ e < 2 ^ 32 ∧ c < 2 ^ 32 ∧ bs.length = len ∧
        (∀ b ∈ bs, Rules.bval b < 256) ∧ s' = smemSet (smemSet s m x0 q bs) m x0 res (leb 4 c) ∧
        (e = 0 → c ≤ len ∧ w' = w.after ⟨.readlink fd (txt s m p n) len, 0, .bytes ((bs.take c).map byteVal)⟩) ∧ (e ≠ 0 → w' = w.after ⟨.readlink fd (txt s m p n) len, e, .unit⟩) : PostT S) := by
  one_world
  refine (buf_con (I := I) (T := T) rfl pathReadlink rfl (by decide) (pwf rfl) hnm hf hF hm [i32v fd, i32v p, i32v n, i32v q, i32v len, i32v res] q len res rfl rfl rfl).mono ?_ ?_
  · rintro w s args ⟨rfl, h1, g0, k0, k1, hal⟩
    exact ⟨rfl, h1, (by intro r hr; simp only [pathReadlink, pathFn, pathCreateDirectory, pathRemoveDirectory, pathUnlinkFile, List.not_mem_nil, List.mem_cons, or_false] at hr; subst hr; exact g0), k0, k1, hal⟩
  · intro w s args w' s' vs _ h; exact h

/-- **`fd_write`, 버퍼 `n`개 ``** -/
theorem fdWriteAnyN (hf : S.find nm = some (hW ▸ SysFn.host fdWriteAny allow)) (hF : HostFacts fi a [.I32, .I32, .I32, .I32] [.I32]) (fd base n res : Nat) :
    HCon I S names T 0 a 4 1
      (hW ▸ fun (w : Wasm.Wasi.World) s args => args = [i32v fd, i32v base, i32v n, i32v res] ∧ s.FUNCS[a]? = some fi ∧ base + 8 * n ≤ mlen s m ∧
        (∀ k, k < n → sld32 s m x0 (base + 8 * k) + sld32 s m x0 (base + 8 * k + 4) ≤ mlen s m) ∧ res + 4 ≤ mlen s m ∧ allow w (.write fd (gather s m base n)) : PreT S)
      (hW ▸ fun (w : Wasm.Wasi.World) s _ (w' : Wasm.Wasi.World) s' vs => ∃ e c, vs = [i32v e] ∧ e < 2 ^ 32 ∧ c < 2 ^ 32 ∧ s' = smemSet s m x0 res (leb 4 c) ∧
        (e = 0 → c ≤ (gather s m base n).length ∧ w' = w.after ⟨.write fd (gather s m base n), 0, .num c⟩) ∧ (e ≠ 0 → w' = w.after ⟨.write fd (gather s m base n), e, .unit⟩) : PostT S) := by
  one_world
  exact (gather_con (I := I) (T := T) rfl fdWriteAny rfl (by decide) (pwf rfl) hnm hf hF hm [i32v fd, i32v base, i32v n, i32v res] base n res rfl rfl rfl rfl (fun _ => rfl))

/-- **`fd_write`, 버퍼 하나**: `p`부터 `len`바이트 -/
theorem fdWriteAny1 (hf : S.find nm = some (hW ▸ SysFn.host fdWriteAny allow)) (hF : HostFacts fi a [.I32, .I32, .I32, .I32] [.I32]) (fd base res p len : Nat) :
    HCon I S names T 0 a 4 1
      (hW ▸ fun (w : Wasm.Wasi.World) s args => args = [i32v fd, i32v base, i32v 1, i32v res] ∧ s.FUNCS[a]? = some fi ∧ sld32 s m x0 base = p ∧ sld32 s m x0 (base + 4) = len ∧
        base + 8 ≤ mlen s m ∧ p + len ≤ mlen s m ∧ res + 4 ≤ mlen s m ∧ allow w (.write fd (txt s m p len)) : PreT S)
      (hW ▸ fun (w : Wasm.Wasi.World) s _ (w' : Wasm.Wasi.World) s' vs => ∃ e c, vs = [i32v e] ∧ e < 2 ^ 32 ∧ c < 2 ^ 32 ∧ s' = smemSet s m x0 res (leb 4 c) ∧
        (e = 0 → c ≤ len ∧ w' = w.after ⟨.write fd (txt s m p len), 0, .num c⟩) ∧ (e ≠ 0 → w' = w.after ⟨.write fd (txt s m p len), e, .unit⟩) : PostT S) := by
  have h := fdWriteAnyN (I := I) (T := T) hW hnm hm hf hF fd base 1 res
  one_world
  have hg : ∀ s, gather s m base 1 = txt s m (sld32 s m x0 base) (sld32 s m x0 (base + 4)) := fun s => by simp [gather, iovs, txt_eq]
  refine h.mono ?_ ?_
  · rintro w s args ⟨rfl, h1, rfl, rfl, h3, h4, h5, h6⟩
    refine ⟨rfl, h1, h3, fun k hk => ?_, h5, by rw [hg]; exact h6⟩
    obtain rfl : k = 0 := by omega
    exact h4
  · rintro w s args w' s' vs ⟨-, -, rfl, rfl, -⟩ hp
    obtain ⟨e, c, h1, h2, h3, h4, h5, h6⟩ := hp
    simp only [hg, txt_len] at h5 h6
    exact ⟨e, c, h1, h2, h3, h4, h5, h6⟩

/-- **`fd_pwrite`, 버퍼 `n`개 ``** -/
theorem fdPwriteN (hf : S.find nm = some (hW ▸ SysFn.host fdPwrite allow)) (hF : HostFacts fi a [.I32, .I32, .I32, .I64, .I32] [.I32]) (fd base n off res : Nat) :
    HCon I S names T 0 a 5 1
      (hW ▸ fun (w : Wasm.Wasi.World) s args => args = [i32v fd, i32v base, i32v n, i64v off, i32v res] ∧ s.FUNCS[a]? = some fi ∧ base + 8 * n ≤ mlen s m ∧
        (∀ k, k < n → sld32 s m x0 (base + 8 * k) + sld32 s m x0 (base + 8 * k + 4) ≤ mlen s m) ∧ res + 4 ≤ mlen s m ∧ allow w (.pwrite fd (gather s m base n) off) : PreT S)
      (hW ▸ fun (w : Wasm.Wasi.World) s _ (w' : Wasm.Wasi.World) s' vs => ∃ e c, vs = [i32v e] ∧ e < 2 ^ 32 ∧ c < 2 ^ 32 ∧ s' = smemSet s m x0 res (leb 4 c) ∧
        (e = 0 → c ≤ (gather s m base n).length ∧ w' = w.after ⟨.pwrite fd (gather s m base n) off, 0, .num c⟩) ∧ (e ≠ 0 → w' = w.after ⟨.pwrite fd (gather s m base n) off, e, .unit⟩) : PostT S) := by
  one_world
  exact (gather_con (I := I) (T := T) rfl fdPwrite rfl (by decide) (pwf rfl) hnm hf hF hm [i32v fd, i32v base, i32v n, i64v off, i32v res] base n res rfl rfl rfl rfl (fun _ => rfl))

/-- **`fd_pwrite`, 버퍼 하나**: `p`부터 `len`바이트 -/
theorem fdPwrite1 (hf : S.find nm = some (hW ▸ SysFn.host fdPwrite allow)) (hF : HostFacts fi a [.I32, .I32, .I32, .I64, .I32] [.I32]) (fd base off res p len : Nat) :
    HCon I S names T 0 a 5 1
      (hW ▸ fun (w : Wasm.Wasi.World) s args => args = [i32v fd, i32v base, i32v 1, i64v off, i32v res] ∧ s.FUNCS[a]? = some fi ∧ sld32 s m x0 base = p ∧ sld32 s m x0 (base + 4) = len ∧
        base + 8 ≤ mlen s m ∧ p + len ≤ mlen s m ∧ res + 4 ≤ mlen s m ∧ allow w (.pwrite fd (txt s m p len) off) : PreT S)
      (hW ▸ fun (w : Wasm.Wasi.World) s _ (w' : Wasm.Wasi.World) s' vs => ∃ e c, vs = [i32v e] ∧ e < 2 ^ 32 ∧ c < 2 ^ 32 ∧ s' = smemSet s m x0 res (leb 4 c) ∧
        (e = 0 → c ≤ len ∧ w' = w.after ⟨.pwrite fd (txt s m p len) off, 0, .num c⟩) ∧ (e ≠ 0 → w' = w.after ⟨.pwrite fd (txt s m p len) off, e, .unit⟩) : PostT S) := by
  have h := fdPwriteN (I := I) (T := T) hW hnm hm hf hF fd base 1 off res
  one_world
  have hg : ∀ s, gather s m base 1 = txt s m (sld32 s m x0 base) (sld32 s m x0 (base + 4)) := fun s => by simp [gather, iovs, txt_eq]
  refine h.mono ?_ ?_
  · rintro w s args ⟨rfl, h1, rfl, rfl, h3, h4, h5, h6⟩
    refine ⟨rfl, h1, h3, fun k hk => ?_, h5, by rw [hg]; exact h6⟩
    obtain rfl : k = 0 := by omega
    exact h4
  · rintro w s args w' s' vs ⟨-, -, rfl, rfl, -⟩ hp
    obtain ⟨e, c, h1, h2, h3, h4, h5, h6⟩ := hp
    simp only [hg, txt_len] at h5 h6
    exact ⟨e, c, h1, h2, h3, h4, h5, h6⟩

/-- **`sock_send`, 버퍼 `n`개 ``** -/
theorem sockSendN (hf : S.find nm = some (hW ▸ SysFn.host sockSend allow)) (hF : HostFacts fi a [.I32, .I32, .I32, .I32, .I32] [.I32]) (fd base n fl res : Nat) :
    HCon I S names T 0 a 5 1
      (hW ▸ fun (w : Wasm.Wasi.World) s args => args = [i32v fd, i32v base, i32v n, i32v fl, i32v res] ∧ s.FUNCS[a]? = some fi ∧ base + 8 * n ≤ mlen s m ∧
        (∀ k, k < n → sld32 s m x0 (base + 8 * k) + sld32 s m x0 (base + 8 * k + 4) ≤ mlen s m) ∧ res + 4 ≤ mlen s m ∧ allow w (.send fd (gather s m base n) fl) : PreT S)
      (hW ▸ fun (w : Wasm.Wasi.World) s _ (w' : Wasm.Wasi.World) s' vs => ∃ e c, vs = [i32v e] ∧ e < 2 ^ 32 ∧ c < 2 ^ 32 ∧ s' = smemSet s m x0 res (leb 4 c) ∧
        (e = 0 → c ≤ (gather s m base n).length ∧ w' = w.after ⟨.send fd (gather s m base n) fl, 0, .num c⟩) ∧ (e ≠ 0 → w' = w.after ⟨.send fd (gather s m base n) fl, e, .unit⟩) : PostT S) := by
  one_world
  exact (gather_con (I := I) (T := T) rfl sockSend rfl (by decide) (pwf rfl) hnm hf hF hm [i32v fd, i32v base, i32v n, i32v fl, i32v res] base n res rfl rfl rfl rfl (fun _ => rfl))

/-- **`sock_send`, 버퍼 하나**: `p`부터 `len`바이트 -/
theorem sockSend1 (hf : S.find nm = some (hW ▸ SysFn.host sockSend allow)) (hF : HostFacts fi a [.I32, .I32, .I32, .I32, .I32] [.I32]) (fd base fl res p len : Nat) :
    HCon I S names T 0 a 5 1
      (hW ▸ fun (w : Wasm.Wasi.World) s args => args = [i32v fd, i32v base, i32v 1, i32v fl, i32v res] ∧ s.FUNCS[a]? = some fi ∧ sld32 s m x0 base = p ∧ sld32 s m x0 (base + 4) = len ∧
        base + 8 ≤ mlen s m ∧ p + len ≤ mlen s m ∧ res + 4 ≤ mlen s m ∧ allow w (.send fd (txt s m p len) fl) : PreT S)
      (hW ▸ fun (w : Wasm.Wasi.World) s _ (w' : Wasm.Wasi.World) s' vs => ∃ e c, vs = [i32v e] ∧ e < 2 ^ 32 ∧ c < 2 ^ 32 ∧ s' = smemSet s m x0 res (leb 4 c) ∧
        (e = 0 → c ≤ len ∧ w' = w.after ⟨.send fd (txt s m p len) fl, 0, .num c⟩) ∧ (e ≠ 0 → w' = w.after ⟨.send fd (txt s m p len) fl, e, .unit⟩) : PostT S) := by
  have h := sockSendN (I := I) (T := T) hW hnm hm hf hF fd base 1 fl res
  one_world
  have hg : ∀ s, gather s m base 1 = txt s m (sld32 s m x0 base) (sld32 s m x0 (base + 4)) := fun s => by simp [gather, iovs, txt_eq]
  refine h.mono ?_ ?_
  · rintro w s args ⟨rfl, h1, rfl, rfl, h3, h4, h5, h6⟩
    refine ⟨rfl, h1, h3, fun k hk => ?_, h5, by rw [hg]; exact h6⟩
    obtain rfl : k = 0 := by omega
    exact h4
  · rintro w s args w' s' vs ⟨-, -, rfl, rfl, -⟩ hp
    obtain ⟨e, c, h1, h2, h3, h4, h5, h6⟩ := hp
    simp only [hg, txt_len] at h5 h6
    exact ⟨e, c, h1, h2, h3, h4, h5, h6⟩

/-- **`fd_read`, 버퍼 여럿**: 자리들 `l`을 차례로 채운다 -/
theorem fdReadAnyN (hf : S.find nm = some (hW ▸ SysFn.host fdReadAny allow)) (hF : HostFacts fi a [.I32, .I32, .I32, .I32] [.I32]) (fd base res : Nat) (l : List (Nat × Nat)) :
    HCon I S names T 0 a 4 1
      (hW ▸ fun (w : Wasm.Wasi.World) s args => args = [i32v fd, i32v base, i32v l.length, i32v res] ∧ s.FUNCS[a]? = some fi ∧ base + 8 * l.length ≤ mlen s m ∧ iovs s m base l.length = l ∧
        (∀ r ∈ l, r.1 + r.2 ≤ mlen s m) ∧ res + 4 ≤ mlen s m ∧ allow w (.read fd (l.map (·.2)).sum) : PreT S)
      (hW ▸ fun (w : Wasm.Wasi.World) s _ (w' : Wasm.Wasi.World) s' vs => ∃ (e c : Nat) (bss : List (List byte)), vs = [i32v e] ∧ e < 2 ^ 32 ∧ c < 2 ^ 32 ∧ bss.map List.length = l.map (·.2) ∧
        (∀ bs ∈ bss, ∀ b ∈ bs, Rules.bval b < 256) ∧ s' = smemSet (fill m s ((l.map (·.1)).zip bss)) m x0 res (leb 4 c) ∧
        (e = 0 → c ≤ bss.flatten.length ∧ w' = w.after ⟨.read fd (l.map (·.2)).sum, 0, .bytes ((bss.flatten.take c).map byteVal)⟩) ∧ (e ≠ 0 → w' = w.after ⟨.read fd (l.map (·.2)).sum, e, .unit⟩) : PostT S) := by
  one_world
  have hop : fdReadAny.op ([i32v fd, i32v base, i32v l.length, i32v res].map natOf) [] (List.replicate (l.map (·.2)).sum 0) = .read fd (l.map (·.2)).sum := by
    show Op.read fd (List.replicate (l.map (·.2)).sum 0).length = _
    rw [List.length_replicate]
  have h := scatter_con (I := I) (T := T) rfl fdReadAny rfl (by decide) (pwf rfl) hnm hf hF hm [i32v fd, i32v base, i32v l.length, i32v res] base l [(res, 4)] rfl rfl rfl
  simp only [hop] at h
  refine h.mono ?_ ?_
  · rintro w s args ⟨rfl, h1, h2, h3, h4, h5, h6⟩
    exact ⟨rfl, h1, h2, h3, h4, fun r hr => by rw [List.mem_singleton] at hr; subst hr; exact h5, h6⟩
  · rintro w s args w' s' vs - ⟨e, bss, cs, h1, h2, h3, hl, hbv, rfl, h0, h7⟩
    obtain ⟨b1, rfl, hl1⟩ := len1 hl
    have hb1 := hbv b1 (by simp)
    have e1 : leb b1.length (ldv b1) = b1 := by useI I, noHost; exact leb_ldv b1 hb1
    have e2 : ldv b1 < 256 ^ b1.length := by useI I, noHost; exact ldv_lt b1 hb1
    rw [hl1] at e1 e2
    refine ⟨e, ldv b1, bss, h1, h2, e2, h3, fun bs h => hbv bs (List.mem_append_left _ h), by rw [e1]; rfl, fun h => ?_, h7⟩
    obtain ⟨d1, d2, r, hr, a1, a2, rfl⟩ := h0 h
    obtain ⟨d, rfl, a3⟩ := agrs1 a2
    simp only [fdReadAny, retRead, List.getLastD_concat, List.dropLast_concat, bind, Option.bind_eq_some_iff, Functor.map, Option.map_eq_some_iff] at hr
    obtain ⟨c, g1, x, g2, rfl⟩ := hr
    obtain rfl := a3.rd0 hl1 g1
    obtain ⟨g3, rfl⟩ := a1.flatten.bytes g2
    exact ⟨g3, rfl⟩

/-- **`fd_read`, 버퍼 하나**: `p`부터 `len`바이트 자리에 `c`개를 읽는다 -/
theorem fdReadAny1 (hf : S.find nm = some (hW ▸ SysFn.host fdReadAny allow)) (hF : HostFacts fi a [.I32, .I32, .I32, .I32] [.I32]) (fd base res p len : Nat) :
    HCon I S names T 0 a 4 1
      (hW ▸ fun (w : Wasm.Wasi.World) s args => args = [i32v fd, i32v base, i32v 1, i32v res] ∧ s.FUNCS[a]? = some fi ∧ sld32 s m x0 base = p ∧ sld32 s m x0 (base + 4) = len ∧
        base + 8 ≤ mlen s m ∧ p + len ≤ mlen s m ∧ res + 4 ≤ mlen s m ∧ allow w (.read fd len) : PreT S)
      (hW ▸ fun (w : Wasm.Wasi.World) s _ (w' : Wasm.Wasi.World) s' vs => ∃ (e c : Nat) (bs : List byte), vs = [i32v e] ∧ e < 2 ^ 32 ∧ c < 2 ^ 32 ∧ bs.length = len ∧
        (∀ b ∈ bs, Rules.bval b < 256) ∧ s' = smemSet (smemSet s m x0 p bs) m x0 res (leb 4 c) ∧
        (e = 0 → c ≤ len ∧ w' = w.after ⟨.read fd len, 0, .bytes ((bs.take c).map byteVal)⟩) ∧ (e ≠ 0 → w' = w.after ⟨.read fd len, e, .unit⟩) : PostT S) := by
  have h := fdReadAnyN (I := I) (T := T) hW hnm hm hf hF fd base res [(p, len)]
  one_world
  refine h.mono ?_ ?_
  · rintro w s args ⟨rfl, h1, rfl, rfl, h3, h4, h5, h6⟩
    exact ⟨rfl, h1, h3, by simp [iovs], fun r hr => by rw [List.mem_singleton] at hr; subst hr; exact h4, h5, by simpa using h6⟩
  · rintro w s args w' s' vs - ⟨e, c, bss, h1, h2, h3, hl, h5, rfl, h7, h8⟩
    obtain ⟨b, rfl, hl2⟩ := len1 hl
    refine ⟨e, c, b, h1, h2, h3, hl2, h5 b (by simp), rfl, fun h => ?_, by simpa using h8⟩
    have := h7 h
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, hl2] at this
    simpa using this

/-- **`fd_pread`, 버퍼 여럿**: 자리들 `l`을 차례로 채운다 -/
theorem fdPreadN (hf : S.find nm = some (hW ▸ SysFn.host fdPread allow)) (hF : HostFacts fi a [.I32, .I32, .I32, .I64, .I32] [.I32]) (fd base off res : Nat) (l : List (Nat × Nat)) :
    HCon I S names T 0 a 5 1
      (hW ▸ fun (w : Wasm.Wasi.World) s args => args = [i32v fd, i32v base, i32v l.length, i64v off, i32v res] ∧ s.FUNCS[a]? = some fi ∧ base + 8 * l.length ≤ mlen s m ∧ iovs s m base l.length = l ∧
        (∀ r ∈ l, r.1 + r.2 ≤ mlen s m) ∧ res + 4 ≤ mlen s m ∧ allow w (.pread fd (l.map (·.2)).sum off) : PreT S)
      (hW ▸ fun (w : Wasm.Wasi.World) s _ (w' : Wasm.Wasi.World) s' vs => ∃ (e c : Nat) (bss : List (List byte)), vs = [i32v e] ∧ e < 2 ^ 32 ∧ c < 2 ^ 32 ∧ bss.map List.length = l.map (·.2) ∧
        (∀ bs ∈ bss, ∀ b ∈ bs, Rules.bval b < 256) ∧ s' = smemSet (fill m s ((l.map (·.1)).zip bss)) m x0 res (leb 4 c) ∧
        (e = 0 → c ≤ bss.flatten.length ∧ w' = w.after ⟨.pread fd (l.map (·.2)).sum off, 0, .bytes ((bss.flatten.take c).map byteVal)⟩) ∧ (e ≠ 0 → w' = w.after ⟨.pread fd (l.map (·.2)).sum off, e, .unit⟩) : PostT S) := by
  one_world
  have hop : fdPread.op ([i32v fd, i32v base, i32v l.length, i64v off, i32v res].map natOf) [] (List.replicate (l.map (·.2)).sum 0) = .pread fd (l.map (·.2)).sum off := by
    show Op.pread fd (List.replicate (l.map (·.2)).sum 0).length off = _
    rw [List.length_replicate]
  have h := scatter_con (I := I) (T := T) rfl fdPread rfl (by decide) (pwf rfl) hnm hf hF hm [i32v fd, i32v base, i32v l.length, i64v off, i32v res] base l [(res, 4)] rfl rfl rfl
  simp only [hop] at h
  refine h.mono ?_ ?_
  · rintro w s args ⟨rfl, h1, h2, h3, h4, h5, h6⟩
    exact ⟨rfl, h1, h2, h3, h4, fun r hr => by rw [List.mem_singleton] at hr; subst hr; exact h5, h6⟩
  · rintro w s args w' s' vs - ⟨e, bss, cs, h1, h2, h3, hl, hbv, rfl, h0, h7⟩
    obtain ⟨b1, rfl, hl1⟩ := len1 hl
    have hb1 := hbv b1 (by simp)
    have e1 : leb b1.length (ldv b1) = b1 := by useI I, noHost; exact leb_ldv b1 hb1
    have e2 : ldv b1 < 256 ^ b1.length := by useI I, noHost; exact ldv_lt b1 hb1
    rw [hl1] at e1 e2
    refine ⟨e, ldv b1, bss, h1, h2, e2, h3, fun bs h => hbv bs (List.mem_append_left _ h), by rw [e1]; rfl, fun h => ?_, h7⟩
    obtain ⟨d1, d2, r, hr, a1, a2, rfl⟩ := h0 h
    obtain ⟨d, rfl, a3⟩ := agrs1 a2
    simp only [fdPread, retRead, List.getLastD_concat, List.dropLast_concat, bind, Option.bind_eq_some_iff, Functor.map, Option.map_eq_some_iff] at hr
    obtain ⟨c, g1, x, g2, rfl⟩ := hr
    obtain rfl := a3.rd0 hl1 g1
    obtain ⟨g3, rfl⟩ := a1.flatten.bytes g2
    exact ⟨g3, rfl⟩

/-- **`fd_pread`, 버퍼 하나**: `p`부터 `len`바이트 자리에 `c`개를 읽는다 -/
theorem fdPread1 (hf : S.find nm = some (hW ▸ SysFn.host fdPread allow)) (hF : HostFacts fi a [.I32, .I32, .I32, .I64, .I32] [.I32]) (fd base off res p len : Nat) :
    HCon I S names T 0 a 5 1
      (hW ▸ fun (w : Wasm.Wasi.World) s args => args = [i32v fd, i32v base, i32v 1, i64v off, i32v res] ∧ s.FUNCS[a]? = some fi ∧ sld32 s m x0 base = p ∧ sld32 s m x0 (base + 4) = len ∧
        base + 8 ≤ mlen s m ∧ p + len ≤ mlen s m ∧ res + 4 ≤ mlen s m ∧ allow w (.pread fd len off) : PreT S)
      (hW ▸ fun (w : Wasm.Wasi.World) s _ (w' : Wasm.Wasi.World) s' vs => ∃ (e c : Nat) (bs : List byte), vs = [i32v e] ∧ e < 2 ^ 32 ∧ c < 2 ^ 32 ∧ bs.length = len ∧
        (∀ b ∈ bs, Rules.bval b < 256) ∧ s' = smemSet (smemSet s m x0 p bs) m x0 res (leb 4 c) ∧
        (e = 0 → c ≤ len ∧ w' = w.after ⟨.pread fd len off, 0, .bytes ((bs.take c).map byteVal)⟩) ∧ (e ≠ 0 → w' = w.after ⟨.pread fd len off, e, .unit⟩) : PostT S) := by
  have h := fdPreadN (I := I) (T := T) hW hnm hm hf hF fd base off res [(p, len)]
  one_world
  refine h.mono ?_ ?_
  · rintro w s args ⟨rfl, h1, rfl, rfl, h3, h4, h5, h6⟩
    exact ⟨rfl, h1, h3, by simp [iovs], fun r hr => by rw [List.mem_singleton] at hr; subst hr; exact h4, h5, by simpa using h6⟩
  · rintro w s args w' s' vs - ⟨e, c, bss, h1, h2, h3, hl, h5, rfl, h7, h8⟩
    obtain ⟨b, rfl, hl2⟩ := len1 hl
    refine ⟨e, c, b, h1, h2, h3, hl2, h5 b (by simp), rfl, fun h => ?_, by simpa using h8⟩
    have := h7 h
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, hl2] at this
    simpa using this

/-- **`sock_recv`, 버퍼 하나**: `p`부터 `len`바이트 자리에 `c`개를 받고 깃발 `g`를 적는다 -/
theorem sockRecv1 (hf : S.find nm = some (hW ▸ SysFn.host sockRecv allow)) (hF : HostFacts fi a [.I32, .I32, .I32, .I32, .I32, .I32] [.I32]) (fd base fl res fres p len : Nat) :
    HCon I S names T 0 a 6 1
      (hW ▸ fun (w : Wasm.Wasi.World) s args => args = [i32v fd, i32v base, i32v 1, i32v fl, i32v res, i32v fres] ∧ s.FUNCS[a]? = some fi ∧ sld32 s m x0 base = p ∧
        sld32 s m x0 (base + 4) = len ∧ base + 8 ≤ mlen s m ∧ p + len ≤ mlen s m ∧ res + 4 ≤ mlen s m ∧ fres + 2 ≤ mlen s m ∧ allow w (.recv fd len fl) : PreT S)
      (hW ▸ fun (w : Wasm.Wasi.World) s _ (w' : Wasm.Wasi.World) s' vs => ∃ (e c g : Nat) (bs : List byte), vs = [i32v e] ∧ e < 2 ^ 32 ∧ c < 2 ^ 32 ∧ g < 2 ^ 16 ∧ bs.length = len ∧
        (∀ b ∈ bs, Rules.bval b < 256) ∧ s' = smemSet (smemSet (smemSet s m x0 p bs) m x0 res (leb 4 c)) m x0 fres (leb 2 g) ∧
        (e = 0 → c ≤ len ∧ w' = w.after ⟨.recv fd len fl, 0, .msg ((bs.take c).map byteVal) g⟩) ∧ (e ≠ 0 → w' = w.after ⟨.recv fd len fl, e, .unit⟩) : PostT S) := by
  one_world
  have hop : sockRecv.op ([i32v fd, i32v base, i32v 1, i32v fl, i32v res, i32v fres].map natOf) [] (List.replicate ([(p, len)].map (·.2)).sum 0) = .recv fd len fl := by
    show Op.recv fd (List.replicate ([(p, len)].map (·.2)).sum 0).length fl = _
    rw [List.length_replicate]; simp
  have h := scatter_con (I := I) (T := T) rfl sockRecv rfl (by decide) (pwf rfl) hnm hf hF hm [i32v fd, i32v base, i32v 1, i32v fl, i32v res, i32v fres] base [(p, len)] [(res, 4), (fres, 2)] rfl rfl rfl
  simp only [hop] at h
  refine h.mono ?_ ?_
  · rintro w s args ⟨rfl, h1, rfl, rfl, h2, h3, h4, h5, h6⟩
    refine ⟨rfl, h1, h2, by simp [iovs], fun r hr => ?_, fun r hr => ?_, h6⟩
    · rw [List.mem_singleton] at hr; subst hr; exact h3
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> assumption
  · rintro w s args w' s' vs - ⟨e, bss, cs, h1, h2, h3, hl, hbv, rfl, h0, h7⟩
    obtain ⟨b, rfl, hlb⟩ := len1 h3
    obtain ⟨b1, b2, rfl, hl1, hl2⟩ := len2 hl
    have hb1 := hbv b1 (by simp); have hb2 := hbv b2 (by simp)
    have e1 : leb b1.length (ldv b1) = b1 := by useI I, noHost; exact leb_ldv b1 hb1
    have e2 : ldv b1 < 256 ^ b1.length := by useI I, noHost; exact ldv_lt b1 hb1
    have e3 : leb b2.length (ldv b2) = b2 := by useI I, noHost; exact leb_ldv b2 hb2
    have e4 : ldv b2 < 256 ^ b2.length := by useI I, noHost; exact ldv_lt b2 hb2
    dsimp only at hl1 hl2
    rw [hl1] at e1 e2; rw [hl2] at e3 e4
    refine ⟨e, ldv b1, ldv b2, b, h1, h2, e2, e4, hlb, hbv b (by simp), by rw [e1, e3]; rfl, fun h => ?_, h7⟩
    obtain ⟨d1, d2, r, hr, a1, a2, rfl⟩ := h0 h
    obtain ⟨d, rfl, a4⟩ := agrs1 a1
    obtain ⟨d2, d3, rfl, a5, a3⟩ := agrs2 a2
    have hr : (do let x ← rdBytes [d].flatten (← rd d2 0 4); pure (Ret.msg x (← rd d3 0 2))) = some r := hr
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hr
    obtain ⟨c, g1, x, g2, g, g3, rfl⟩ := hr
    obtain rfl := a5.rd0 hl1 g1
    obtain rfl := a3.rd0 hl2 g3
    obtain ⟨g4, rfl⟩ := a4.bytes g2
    rw [show b.length = len from hlb] at g4
    exact ⟨g4, rfl⟩

/-- **`poll_oneoff`**: `p`에 기다릴 것 `n`개, `q`에 일어난 것 `c`개 -/
theorem pollOneoff1 (hf : S.find nm = some (hW ▸ SysFn.host pollOneoff allow)) (hF : HostFacts fi a [.I32, .I32, .I32, .I32] [.I32]) (p q n res : Nat) :
    HCon I S names T 0 a 4 1
      (hW ▸ fun (w : Wasm.Wasi.World) s args => args = [i32v p, i32v q, i32v n, i32v res] ∧ s.FUNCS[a]? = some fi ∧ p + 48 * n ≤ mlen s m ∧ q + 32 * n ≤ mlen s m ∧
        res + 4 ≤ mlen s m ∧ allow w (.poll ((List.range n).map fun i => subAt s m (p + 48 * i))) : PreT S)
      (hW ▸ fun (w : Wasm.Wasi.World) s _ (w' : Wasm.Wasi.World) s' vs => ∃ (e c : Nat) (bs : List byte), vs = [i32v e] ∧ e < 2 ^ 32 ∧ c < 2 ^ 32 ∧ bs.length = 32 * n ∧
        (∀ b ∈ bs, Rules.bval b < 256) ∧ s' = smemSet (smemSet s m x0 q bs) m x0 res (leb 4 c) ∧
        (e = 0 → c ≤ n ∧ ∃ l : List Wasm.Wasi.Event, l.length = c ∧ (∀ i v, l[i]? = some v → EvAt (smemSet s m x0 q bs) m (q + 32 * i) v) ∧
          (∀ v ∈ l, ∃ i, i < n ∧ (subAt s m (p + 48 * i)).userdata = v.userdata ∧ (subAt s m (p + 48 * i)).wait.tag = v.type) ∧
          w' = w.after ⟨.poll ((List.range n).map fun i => subAt s m (p + 48 * i)), 0, .events l⟩) ∧
        (e ≠ 0 → w' = w.after ⟨.poll ((List.range n).map fun i => subAt s m (p + 48 * i)), e, .unit⟩) : PostT S) := by
  have h := sys_con (I := I) (T := T) hW pollOneoff rfl (by decide) (pwf rfl) hnm hf hF hm [p, q, n, res]
  one_world
  have hq : ∀ s, p + 48 * n ≤ mlen s m → reqS pollOneoff s m [p, q, n, res] = (.poll ((List.range n).map fun i => subAt s m (p + 48 * i)), [(q, 32 * n), (res, 4)]) := by
    intro s hs
    show (Op.poll ((List.range n).map fun i => subOf ((txt s m p (48 * n)).drop (48 * i))), _) = _
    useI I, noHost
    rw [List.map_congr_left fun i hi => subOf_txt hs (List.mem_range.mp hi)]; rfl
  refine h.mono ?_ ?_
  · rintro w s args ⟨rfl, h1, h2, h3, h4, h5⟩
    refine ⟨h1, rfl, ⟨?_, trivial⟩, by rw [hq s h2]; exact h5⟩
    show ∀ r ∈ [(p, 48 * n), (q, 32 * n), (res, 4)], _
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> assumption
  · rintro w s args w' s' vs ⟨-, -, g2, g3, -⟩ ⟨e, bss, rfl, he, hl, hbv, rfl, h0, h1⟩
    simp only [hq s g2] at hl h0 h1 ⊢
    obtain ⟨b0, b1, rfl, hl0, hl1⟩ := len2 hl
    have hb1 := hbv b1 (by simp)
    have e1 : leb b1.length (ldv b1) = b1 := by useI I, noHost; exact leb_ldv b1 hb1
    have e2 : ldv b1 < 256 ^ b1.length := by useI I, noHost; exact ldv_lt b1 hb1
    dsimp only at hl0 hl1
    rw [hl1] at e1 e2
    refine ⟨e, ldv b1, b0, rfl, he, e2, hl0, hbv b0 (by simp), by rw [e1]; rfl, fun h => ?_, h1⟩
    obtain ⟨ds, r, hr, ha, rfl⟩ := h0 h
    obtain ⟨d0, d1, rfl, a0, a1⟩ := agrs2 ha
    simp only [pollOneoff, List.getD_cons_zero, List.getD_cons_succ, bind, Option.bind_eq_some_iff] at hr
    obtain ⟨c, k1, l, k2, k3⟩ := hr
    obtain rfl := a1.rd0 hl1 k1
    split at k3
    · rename_i hc
      cases k3
      simp only [List.length_map, List.length_range, List.mem_map, List.mem_range] at hc
      obtain ⟨hc, hm'⟩ := hc
      obtain ⟨k4, k5⟩ := mapM_get k2
      refine ⟨hc, l, by simpa using k4, fun i v hv => ?_, fun v hv => ?_, rfl⟩
      · obtain ⟨j, hj, hev⟩ := k5 i v hv
        have hi : i < ldv b1 := by have := (List.getElem?_eq_some_iff.mp hv).1; simp at k4; omega
        obtain rfl : i = j := by rw [List.getElem?_range hi] at hj; simpa using hj
        simp only [eventOf, bind, Option.bind_eq_some_iff] at hev
        obtain ⟨u, j1, x, j2, t, j3, hev⟩ := hev
        have a2 := a0.drop (32 * i)
        have hL : ∀ {o k y : Nat}, rd (d0.drop (32 * i)) o k = some y → o + k ≤ 32 → y = sld k (smemSet s m x0 q b0) m x0 (q + 32 * i + o) := by
          intro o k y hy ho
          useI I, noHost
          rw [a2.rd hy, List.drop_drop, ldv_part (s := s) (m := m) (p := q) (by omega) (by omega), Nat.add_assoc]
        split at hev
        · cases hev
        · rename_i hio
          cases hev
          refine ⟨hL j1 (by omega), hL j2 (by omega), hL j3 (by omega), fun h1 h2 => ?_⟩
          dsimp only at h1 h2 ⊢
          cases h3 : ((rd (d0.drop (32 * i)) 16 8).bind fun a => (rd (d0.drop (32 * i)) 24 2).bind fun b => pure (a, b)) with
          | none => exact (hio ⟨h1, h2, h3⟩).elim
          | some z =>
            simp only [Option.bind_eq_some_iff, pure, Option.some.injEq] at h3
            obtain ⟨a, i1, b, i2, rfl⟩ := h3
            rw [hL i1 (by omega), hL i2 (by omega)]
      · obtain ⟨u, ⟨i, hi, rfl⟩, h1, h2⟩ := hm' v hv
        exact ⟨i, hi, h1, h2⟩
    · cases k3

end

/-! ## 부름이 끝난 뒤의 세상: 목록과 자주 쓰는 말이 어떻게 바뀌는가 -/

theorem after_sys (w : Wasm.Wasi.World) (c : Sys) : (w.after c).sys = w.sys ++ [c] := by
  unfold World.after
  split <;> (try dsimp only) <;> repeat (first | rfl | split)

theorem after_track {α : Type} (w : Wasm.Wasi.World) (c : Sys) (fd : Nat) (i : α) (f : α → Sys → α) :
    (w.after c).track fd i f = track1 fd i f (w.track fd i f) c := by
  unfold World.track; rw [after_sys, List.foldl_append]; rfl

theorem after_got (w : Wasm.Wasi.World) (c : Sys) (fd : Nat) : (w.after c).got fd = track1 fd [] (fun a c => a ++ c.got fd) (w.got fd) c := after_track ..
theorem after_put (w : Wasm.Wasi.World) (c : Sys) (fd : Nat) : (w.after c).put fd = track1 fd [] (fun a c => a ++ c.put fd) (w.put fd) c := after_track ..
theorem after_ended (w : Wasm.Wasi.World) (c : Sys) (fd : Nat) : (w.after c).ended fd = track1 fd false (fun a c => a || c.ended fd) (w.ended fd) c := after_track ..
theorem after_opened (w : Wasm.Wasi.World) (c : Sys) (fd : Nat) : (w.after c).opened fd = opened1 fd (w.opened fd) c := by
  unfold World.opened; rw [after_sys, List.foldl_append]; rfl

theorem after_times (w : Wasm.Wasi.World) (c : Sys) : (w.after c).times = match c with | ⟨.clockTime id _, 0, .num t⟩ => (id, t) :: w.times | _ => w.times := by
  obtain ⟨op, e, r⟩ := c
  cases op <;> first
    | rfl
    | (cases e <;> cases r <;> first
        | rfl
        | (simp only [World.after]; repeat' split
           all_goals rfl))

/-- 연 번호는 열려 있다 -/
theorem after_fds_open (w : Wasm.Wasi.World) {d f o b i g n : Nat} {p : List Nat} : (w.after ⟨.open d f p o b i g, 0, .fd n⟩).fds = n :: w.fds := rfl
theorem after_fds_accept (w : Wasm.Wasi.World) {d f n : Nat} : (w.after ⟨.accept d f, 0, .fd n⟩).fds = n :: w.fds := rfl

/-- `(w.after ⟨부름, 오류, 답⟩)`에 관한 `sys`, `got`, `put`, `ended`, `opened`, `times`를 셈한다 -/
macro "wasi_log" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic|
  simp only [after_sys, after_got, after_put, after_ended, after_opened, after_times, track1, opened1, Sys.got, Sys.put, Sys.ended, List.append_nil, Bool.or_false,
    ite_true, ite_false, if_true, if_false] $(loc)?)

end Jeongbon.Lib.Wasi
