import Jeongbon.Rules.HostRun
import Jeongbon.Trusted.Wasm.Wasi
import Jeongbon.Lib.Mem
import Jeongbon.Rules.MemN
import Jeongbon.Lib.Txt

/-!
# WASI 함수의 계약 (무신뢰, design.md 8.12의 2)

`Trusted/Wasm/Wasi.lean`의 `HostFn`마다 계약 `HCon`을 하나씩 낸다. 바깥이 메모리를 읽는 차례는 `View`가 알려 주는
것이 실제 메모리와 맞다는 불변식(`Cons`) 하나로 지나간다.
-/

namespace Jeongbon.Lib.Wasi
open Jeongbon.Wasm Jeongbon.Wasm.Wasi Jeongbon.Logic Jeongbon.Logic.Conc Jeongbon.Rules Jeongbon.Assemble Jeongbon.Lib
set_option linter.unusedSectionVars false

/-- 바이트 목록 `B`의 `a`부터 `n`개의 값 -/
def bytesAt (B : List byte) (a n : Nat) : List Nat := (List.range n).map fun j => byteVal (B.getD (a + j) (byte.«%» 0))

@[simp] theorem bytesAt_len {B : List byte} {a n : Nat} : (bytesAt B a n).length = n := by simp [bytesAt]

/-- 아는 것이 실제 메모리와 맞다 -/
def Cons (v : View) (B : List byte) : Prop :=
  (∀ a b, v.known a = some b → a < B.length ∧ b = byteVal (B.getD a (byte.«%» 0))) ∧ ∀ n, v.size = some n → n = B.length

theorem mapM_eq {α β : Type} {f : α → Option β} {g : α → β} : ∀ {l : List α} {r : List β}, (∀ x ∈ l, ∀ y, f x = some y → y = g x) → l.mapM f = some r → r = l.map g
  | [], r, _, h => by simp at h; subst h; rfl
  | x :: l, r, hg, h => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨y, h1, ys, h2, rfl⟩ := h
    rw [hg x (.head _) y h1, mapM_eq (fun x hx => hg x (.tail _ hx)) h2]; rfl

theorem mapM_mem {α β : Type} {f : α → Option β} : ∀ {l : List α} {r : List β}, l.mapM f = some r → ∀ x ∈ l, ∃ y, f x = some y
  | [], _, _, _, h => by cases h
  | x :: l, r, h, z, hz => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨y, h1, ys, h2, rfl⟩ := h
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨y, h1⟩
    · exact mapM_mem h2 z hz

theorem Cons.bytes {v : View} {B : List byte} (h : Cons v B) {a n : Nat} {l : List Nat} (hl : v.bytes a n = some l) :
    l = bytesAt B a n ∧ (0 < n → a + n ≤ B.length) := by
  unfold View.bytes at hl
  refine ⟨mapM_eq (fun j _ y hy => (h.1 _ _ hy).2) hl, fun hn => ?_⟩
  obtain ⟨y, hy⟩ := mapM_mem hl (n - 1) (List.mem_range.mpr (by omega))
  have := (h.1 _ _ hy).1; omega

theorem leNat_ldv : ∀ bs : List byte, leNat (bs.map byteVal) = ldv bs
  | [] => rfl
  | b :: bs => by cases b; simp [leNat, ldv, leNat_ldv bs, byteVal, Rules.bval]

theorem bytesAt_eq {B : List byte} {a n : Nat} (h : a + n ≤ B.length) : bytesAt B a n = ((B.drop a).take n).map byteVal := by
  apply List.ext_getElem
  · simp [bytesAt]; omega
  · intro i h1 h2
    simp only [bytesAt_len] at h1
    simp only [bytesAt, List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl

theorem Cons.u32 {v : View} {s : store} {m : moduleinst} (h : Cons v (smbytes s m x0)) {a p : Nat} (hp : v.u32 a = some p) : p = sld32 s m x0 a := by
  unfold View.u32 at hp
  simp only [Option.map_eq_some_iff] at hp
  obtain ⟨l, h1, rfl⟩ := hp
  obtain ⟨rfl, h2⟩ := h.bytes h1
  rw [bytesAt_eq (h2 (by decide)), leNat_ldv]; rfl

/-- 저장소에 적힌 `(포인터, 길이)` 쌍들 -/
def iovs (s : store) (m : moduleinst) (base n : Nat) : List (Nat × Nat) :=
  (List.range n).map fun k => (sld32 s m x0 (base + 8 * k), sld32 s m x0 (base + 8 * k + 4))

/-- 쌍들이 가리키는 바이트 -/
def gather (s : store) (m : moduleinst) (base n : Nat) : List Nat :=
  ((iovs s m base n).map fun (p, l) => bytesAt (smbytes s m x0) p l).flatten

theorem Cons.iovs {v : View} {s : store} {m : moduleinst} (h : Cons v (smbytes s m x0)) {base n : Nat} {l : List (Nat × Nat)} (hl : v.iovs base n = some l) :
    l = Wasi.iovs s m base n := by
  refine mapM_eq (fun k _ y hy => ?_) hl
  simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hy
  obtain ⟨p, h1, q, h2, rfl⟩ := hy
  rw [h.u32 h1, h.u32 h2]

theorem Cons.gather {v : View} {s : store} {m : moduleinst} (h : Cons v (smbytes s m x0)) {base n : Nat} {l : List (Nat × Nat)} {d : List Nat}
    (hl : v.iovs base n = some l) (hd : v.gather l = some d) : d = Wasi.gather s m base n := by
  subst_vars
  obtain rfl := h.iovs hl
  unfold View.gather at hd
  simp only [Option.map_eq_some_iff] at hd
  obtain ⟨r, h1, rfl⟩ := hd
  rw [mapM_eq (g := fun (p, l) => bytesAt (smbytes s m x0) p l) (fun x _ y hy => (h.bytes hy).1) h1]; rfl

/-! ## 접근 하나 -/

theorem smbytes_mem {s : store} {m : moduleinst} {mi : meminst} (hm : m.MEMS[0]? = some 0) (h : s.MEMS[0]? = some mi) : smbytes s m x0 = mi.BYTES := by
  unfold smbytes; rw [show m.MEMS[uval x0]? = some 0 from hm]; simp only [h]

theorem Cons.next {v : View} {s s' : store} {m : moduleinst} (h : Cons v (smbytes s m x0)) (hm : m.MEMS[0]? = some 0) {x : Access}
    (hx : match x with | .memSize a _ | .memRead a _ _ _ => a = 0 | _ => True) (ha : HostAccess s x s') : Cons (v.next x) (smbytes s m x0) := by
  cases x <;> try exact h
  case memSize a n =>
    obtain rfl : a = 0 := hx
    obtain ⟨-, mi, h1, -, h2⟩ := ha
    refine ⟨h.1, fun k hk => ?_⟩
    simp only [View.next, Option.some.injEq] at hk
    rw [smbytes_mem hm h1, ← hk, h2]
  case memRead a i bs k =>
    obtain rfl : a = 0 := hx
    obtain ⟨-, mi, h1, -, h2⟩ := ha
    refine ⟨fun j b hb => ?_, h.2⟩
    simp only [View.next] at hb
    split at hb
    · rename_i hj
      rw [smbytes_mem hm h1]
      unfold listSlice at h2
      split at h2 <;> simp only [Option.some.injEq, reduceCtorEq] at h2
      rename_i hl
      refine ⟨by omega, ?_⟩
      simp only [Option.map_eq_some_iff] at hb
      obtain ⟨c, hc, rfl⟩ := hb
      rw [← h2, List.getElem?_take_of_lt (by omega), List.getElem?_drop, show i + (j - i) = j by omega] at hc
      rw [List.getD_eq_getElem?_getD, hc]; rfl
    · exact h.1 j b hb

theorem memWrite_smemSet {s s' : store} {m : moduleinst} {i : Nat} {bs : List byte} {k : Bool} (hm : m.MEMS[0]? = some 0) (hw : store.wf s) (hn : NoShared s)
    (ha : HostAccess s (.memWrite 0 i bs k) s') : s' = smemSet s m x0 i bs ∧ store.wf s' ∧ NoShared s' ∧ (∀ b ∈ bs, byte.wf b) := by
  obtain ⟨mi, h1, h2, h3, h4, rfl⟩ := ha
  have hmi : mi ∈ s.MEMS := List.mem_of_getElem? h1
  refine ⟨?_, ?_, ?_, h4⟩
  · unfold smemSet setMem splice
    rw [show m.MEMS[uval x0]? = some 0 from hm]; simp only [h1, h3, ite_true]
  · cases hw with
    | mk a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 =>
      refine .mk a1 a2 ?_ a4 a5 a6 a7 a8 a9 a10
      intro x hx
      rcases List.mem_or_eq_of_mem_set hx with hx | rfl
      · exact a3 x hx
      · have := a3 mi hmi
        cases this with
        | mk g1 g2 =>
          refine .mk g1 ?_
          intro b hb
          simp only [List.mem_append] at hb
          rcases hb with (hb | hb) | hb
          · exact g2 b (List.mem_of_mem_take hb)
          · exact h4 b hb
          · exact g2 b (List.mem_of_mem_drop hb)
  · intro x hx
    rcases List.mem_or_eq_of_mem_set hx with hx | rfl
    · exact hn x hx
    · exact h2

/-! ## fd_write -/

/-- 저장소에서 본 `fd_write`의 준비: 버퍼 목록, 버퍼들, 쓴 개수 자리가 모두 메모리 안 -/
def fdPre (m : moduleinst) (a : addr) (fi : funcinst) (_ : Wasm.Wasi.World) (s : store) (args : List val) : Prop :=
  s.FUNCS[a]? = some fi ∧ ∃ fd base n res, args = [i32v fd, i32v base, i32v n, i32v res] ∧ (fd = 1 ∨ fd = 2) ∧ base + 8 * n ≤ mlen s m ∧
    (∀ k, k < n → sld32 s m x0 (base + 8 * k) + sld32 s m x0 (base + 8 * k + 4) ≤ mlen s m) ∧ res + 4 ≤ mlen s m

/-- 돌아온 뒤: 오류 번호 `e`, 쓴 개수 `c` -/
def fdPost (m : moduleinst) (w : Wasm.Wasi.World) (s : store) (args : List val) (w' : Wasm.Wasi.World) (s' : store) (vs : List val) : Prop :=
  ∀ fd base n res, args = [i32v fd, i32v base, i32v n, i32v res] →
    ∃ e c, vs = [i32v e] ∧ e < 2 ^ 32 ∧ c < 2 ^ 32 ∧ s' = smemSet s m x0 res (leb 4 c) ∧
      (e = 0 → c ≤ (gather s m base n).length ∧ w' = { w.write fd ((gather s m base n).take c) with failed := w.failed || (c == 0 && !(gather s m base n).isEmpty) }) ∧
      (e ≠ 0 → w' = { w with failed := true })

theorem byteVal_lt {b : byte} (h : byte.wf b) : Rules.bval b < 256 := by cases h; simp_all [Rules.bval]; omega

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]

theorem set_self {s : store} {m : moduleinst} {e : Nat} (hw : store.wf s) (h : e + 4 ≤ mlen s m) : smemSet s m x0 e (leb 4 (sld32 s m x0 e)) = s := by
  unfold smbytes at h
  unfold smemSet sld32 smbytes
  cases h1 : m.MEMS[uval x0]? with
  | none => rfl
  | some a =>
    simp only [h1] at h ⊢
    cases h2 : s.MEMS[a]? with
    | none => rfl
    | some mi =>
      simp only [h2] at h ⊢
      have hb : ∀ b ∈ (mi.BYTES.drop e).take 4, Rules.bval b < 256 := by
        intro b hb
        cases hw with
        | mk a1 a2 a3 =>
          have := a3 mi (List.mem_of_getElem? h2)
          cases this with
          | mk g1 g2 => exact byteVal_lt (g2 b (List.mem_of_mem_drop (List.mem_of_mem_take hb)))
      have e1 := leb_ldv _ hb
      rw [show ((mi.BYTES.drop e).take 4).length = 4 by simp; omega] at e1
      rw [e1, splice_in (by simp; omega)]
      have : mi.BYTES.take e ++ (mi.BYTES.drop e).take 4 ++ mi.BYTES.drop (e + ((mi.BYTES.drop e).take 4).length) = mi.BYTES := by
        rw [show ((mi.BYTES.drop e).take 4).length = 4 by simp; omega, List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
      rw [this]
      have : s.MEMS.set a mi = s.MEMS := by
        apply List.ext_getElem?
        intro i
        rw [List.getElem?_set]
        split
        · rename_i h3; subst h3; rw [h2]; simp [(List.getElem?_eq_some_iff.mp h2).1]
        · rfl
      cases s; simp only at this ⊢; rw [this]

end

theorem i32v_inj {a b : Nat} (h : i32v a = i32v b) : a = b := by unfold i32v at h; cases h; rfl

theorem i32v_lt {a : Nat} (h : val.wf (i32v a)) : a < 2 ^ 32 := by
  unfold i32v at h
  cases h with
  | CONST h =>
    obtain ⟨b, hb, e⟩ := num_i32 h
    cases e; exact hb

/-- 세상이 `S.W`인 사전조건과 사후조건의 타입 -/
local macro "PreT " S:ident : term => `(($S).W → store → List val → Prop)
local macro "PostT " S:ident : term => `(($S).W → store → List val → ($S).W → store → List val → Prop)

/-- **`fd_write`의 계약** -/
theorem fdWrite_con {I : Impl} {S : ImpSpec} (hW : S.W = Wasm.Wasi.World) {names : Nat → Option String} {T : Prop} {a : addr} {nm : String} {fi : funcinst} {m : moduleinst}
    (hnm : names a = some nm) (hf : S.find nm = some (hW ▸ fdWrite)) (hfiw : funcinst.wf fi) (hcode : fi.CODE = ._HOSTFUNC (toString a))
    (hexp : Expand fi.TYPE (.«FUNC%->%» (list.«%» [.I32, .I32, .I32, .I32]) (list.«%» [.I32]))) (hm : m.MEMS[0]? = some 0) :
    HCon I S names T 0 a 4 1 (hW ▸ fdPre m a fi : PreT S) (hW ▸ fdPost m : PostT S) := by
  obtain ⟨W, init, imports, nms, req, ok, next, mayTrap, depth, reqAcc, okAcc, nextAcc⟩ := S
  dsimp only at hW; subst hW
  refine hcon_host hnm hf hfiw hcode hexp (by intro t ht; simp [fdWrite] at ht; subst ht; exact .I32) (by intro t ht; simp [fdWrite] at ht; subst ht; exact .I32)
    rfl rfl (by decide) (by decide) (fun _ _ _ h => h.1) ?_
  rintro w s args ⟨hfi, fd, base, n, res, rfl, hfd, h1, h2, h3⟩ hw
  refine ⟨⟨fd, base, n, res, rfl, hfd⟩, ?_⟩
  refine ⟨fun p s1 => p.w = w ∧ p.fd = fd ∧ p.base = base ∧ p.n = n ∧ p.res = res ∧ Cons p.v (smbytes s m x0) ∧
    ((p.count = none ∧ s1 = s) ∨ ∃ c, p.count = some c ∧ c < 2 ^ 32 ∧ s1 = smemSet s m x0 res (leb 4 c)),
    ⟨rfl, rfl, rfl, rfl, rfl, ⟨fun _ _ h => (by cases h), fun _ h => (by cases h)⟩, .inl ⟨rfl, rfl⟩⟩, ?_⟩
  rintro ⟨pw, pfd, pb, pn, pr, v, cnt⟩ s1 ⟨h4, h5, h6, h7, h8, hC, hs⟩ hw1 hn1
  dsimp only at h4 h5 h6 h7 h8 hC hs
  subst h4; subst h5; subst h6; subst h7; subst h8
  refine ⟨fun x s2 hr ha => ?_, fun vs hr ht hw2 hvw hl => ?_⟩
  · obtain ⟨hr1, hr2⟩ := hr
    dsimp only at hr1; subst hr1
    obtain rfl : s1 = s := by
      rcases hs with ⟨-, h⟩ | ⟨c, h, -⟩
      · exact h
      · cases h
    have hin : ∀ v', Cons v' (smbytes s1 m x0) → v'.IovsIn pb pn ∧ ∀ sz, v'.size = some sz → pr + 4 ≤ sz := by
      intro v' hC'
      refine ⟨fun sz hsz => ?_, fun sz hsz => ?_⟩
      · obtain rfl := hC'.2 _ hsz
        refine ⟨h1, fun k hk p len hp hlen => ?_⟩
        rw [hC'.u32 hp, hC'.u32 hlen]; exact h2 k hk
      · rw [hC'.2 _ hsz]; exact h3
    cases x <;> first | exact hr2.elim | skip
    case memSize a n =>
      have hC' := hC.next hm (x := .memSize a n) hr2 ha
      obtain rfl := ha.1
      exact ⟨hw1, hn1, hin _ hC', rfl, rfl, rfl, rfl, rfl, hC', .inl ⟨rfl, rfl⟩⟩
    case memRead a i bs k =>
      have hC' := hC.next hm (x := .memRead a i bs k) hr2 ha
      obtain rfl := ha.1
      exact ⟨hw1, hn1, hin _ hC', rfl, rfl, rfl, rfl, rfl, hC', .inl ⟨rfl, rfl⟩⟩
    case memWrite a i bs k =>
      obtain ⟨rfl, hi, hbl⟩ := hr2
      dsimp only at hi; subst hi
      obtain ⟨rfl, g1, g2, g3⟩ := memWrite_smemSet hm hw1 hn1 ha
      have hb : ∀ b ∈ bs, Rules.bval b < 256 := fun b hb => byteVal_lt (g3 b hb)
      have e1 : leb bs.length (ldv bs) = bs := by useI I, noHost; exact leb_ldv bs hb
      have e2 : ldv bs < 256 ^ bs.length := by useI I, noHost; exact ldv_lt bs hb
      rw [hbl] at e1 e2
      refine ⟨g1, g2, hin _ hC, rfl, rfl, rfl, rfl, rfl, hC, .inr ⟨ldv bs, ?_, e2, by rw [e1]⟩⟩
      show some (leNat (bs.map byteVal)) = _
      rw [leNat_ldv]
  · obtain ⟨e, rfl, -, -, hr3⟩ := hr
    have he : e < 2 ^ 32 := i32v_lt (hvw _ (.head _))
    intro fd' base' n' res' ea
    simp only [List.cons.injEq, and_true] at ea
    obtain ⟨e1, e2, e3, e4⟩ := ea
    obtain rfl := i32v_inj e1; obtain rfl := i32v_inj e2; obtain rfl := i32v_inj e3; obtain rfl := i32v_inj e4
    have hdone : e ≠ 0 → fdWrite.done ⟨pw, pfd, pb, pn, pr, v, cnt⟩ [i32v e] = { pw with failed := true } := by
      intro hne
      cases e with
      | zero => exact (hne rfl).elim
      | succ e => rfl
    rcases hs with ⟨rfl, rfl⟩ | ⟨c, rfl, hc, rfl⟩
    · have hne : e ≠ 0 := by
        rintro rfl
        obtain ⟨c, d, h, -⟩ := hr3 rfl; cases h
      refine ⟨e, sld32 s1 m x0 pr, rfl, he, ?_, (by useI I, noHost; exact (set_self hw h3).symm), fun h => (hne h).elim, hdone⟩
      useI I, noHost
      exact sld32_lt (ls := []) (m := { emptyInst with MEMS := m.MEMS }) x0 pr (.«%;%» hw (.mk (by simp) (.mk (by simp [emptyInst]) (by simp [emptyInst]))))
    · refine ⟨e, c, rfl, he, hc, rfl, fun h0 => ?_, hdone⟩
      subst h0
      obtain ⟨c', d, h, hd, hcd⟩ := hr3 rfl
      dsimp only at h; injection h with h; subst h
      simp only [FdWrite.data, Option.bind_eq_some_iff] at hd
      obtain ⟨l, g1, g2⟩ := hd
      have g3 := hC.gather g1 g2
      refine ⟨g3 ▸ hcd, ?_⟩
      have hdat : (FdWrite.data ⟨pw, pfd, pb, pn, pr, v, some c⟩) = some d := by simp only [FdWrite.data, g1, Option.bind_some, g2]
      show ({ (pw.write pfd (((FdWrite.data ⟨pw, pfd, pb, pn, pr, v, some c⟩).getD []).take c)) with failed := _ || (c == 0 && !((FdWrite.data ⟨pw, pfd, pb, pn, pr, v, some c⟩).getD []).isEmpty) } : Wasm.Wasi.World) = _
      rw [hdat, ← g3]
      have : (pw.write pfd (d.take c)).failed = pw.failed := by unfold Wasm.Wasi.World.write; split <;> rfl
      simp only [Option.getD_some, this]

/-! ## 버퍼 하나 (가장 흔한 꼴) -/

theorem txt_eq {s : store} {m : moduleinst} {p n : Nat} : bytesAt (smbytes s m x0) p n = txt s m p n := by
  refine List.map_congr_left fun i _ => ?_
  unfold sld
  rw [List.getD_eq_getElem?_getD]
  cases h : (smbytes s m x0)[p + i]? with
  | none =>
    have := List.getElem?_eq_none_iff.mp h
    rw [List.drop_eq_nil_of_le this]; rfl
  | some b =>
    obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.mp h
    rw [List.drop_eq_getElem_cons h1, h2]
    cases b; simp [ldv, byteVal, Rules.bval]

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]
/-- 바깥이 채운 자리의 글 -/
theorem txt_fill {S : store} {m : moduleinst} {p n : Nat} {bs : List byte} (hn : n ≤ bs.length) (hl : p + bs.length ≤ mlen S m) :
    txt (smemSet S m x0 p bs) m p n = (bs.take n).map byteVal := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < n
  · rw [txt_get hi, List.getElem?_map, List.getElem?_take_of_lt hi]
    have hg := get_set (S := S) (m := m) p bs hl i (by omega)
    rw [List.getElem?_eq_getElem (by omega : i < bs.length)] at hg ⊢
    obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.mp hg
    unfold sld
    rw [List.drop_eq_getElem_cons h1, h2]
    generalize bs[i] = b
    cases b; simp [ldv, byteVal, Rules.bval]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
end

/-- **`fd_write`, 버퍼 하나**: `p`부터 `len`바이트의 앞 `c`개를 쓴다 -/
theorem fdWrite1 {I : Impl} {S : ImpSpec} (hW : S.W = Wasm.Wasi.World) {names : Nat → Option String} {T : Prop} {a : addr} {nm : String} {fi : funcinst} {m : moduleinst}
    (hnm : names a = some nm) (hf : S.find nm = some (hW ▸ fdWrite)) (hF : HostFacts fi a [.I32, .I32, .I32, .I32] [.I32]) (hm : m.MEMS[0]? = some 0)
    (fd base res p len : Nat) :
    HCon I S names T 0 a 4 1
      (hW ▸ fun (_ : Wasm.Wasi.World) s args => args = [i32v fd, i32v base, i32v 1, i32v res] ∧ s.FUNCS[a]? = some fi ∧ (fd = 1 ∨ fd = 2) ∧ sld32 s m x0 base = p ∧
        sld32 s m x0 (base + 4) = len ∧ base + 8 ≤ mlen s m ∧ p + len ≤ mlen s m ∧ res + 4 ≤ mlen s m : PreT S)
      (hW ▸ fun (w : Wasm.Wasi.World) s _ (w' : Wasm.Wasi.World) s' vs => ∃ e c, vs = [i32v e] ∧ e < 2 ^ 32 ∧ c < 2 ^ 32 ∧ s' = smemSet s m x0 res (leb 4 c) ∧
        (e = 0 → c ≤ len ∧ w' = { w.write fd ((txt s m p len).take c) with failed := w.failed || (c == 0 && !(txt s m p len).isEmpty) }) ∧
        (e ≠ 0 → w' = { w with failed := true }) : PostT S) := by
  have h := fdWrite_con (I := I) hW (T := T) hnm hf hF.wf hF.code hF.exp hm
  obtain ⟨W, init, imports, nms, req, ok, next, mayTrap, depth, reqAcc, okAcc, nextAcc⟩ := S
  dsimp only at hW; subst hW
  refine h.mono ?_ ?_
  · rintro w s args ⟨rfl, h1, h2, rfl, rfl, h3, h4, h5⟩
    refine ⟨h1, fd, base, 1, res, rfl, h2, h3, fun k hk => ?_, h5⟩
    obtain rfl : k = 0 := by omega
    exact h4
  · rintro w s args w' s' vs ⟨rfl, h1, h2, rfl, rfl, h3, h4, h5⟩ hp
    have hg : gather s m base 1 = txt s m (sld32 s m x0 base) (sld32 s m x0 (base + 4)) := by simp [gather, iovs, txt_eq]
    have := hp fd base 1 res rfl
    rw [hg] at this
    simpa using this

/-! ## 답을 적어 주는 함수들 (`FillFn`): 계약 하나로 모두 -/

/-- 자리마다 바이트를 덮어쓴 저장소 -/
def fill (m : moduleinst) : store → List (Nat × List byte) → store
  | s, [] => s
  | s, (p, bs) :: l => fill m (smemSet s m x0 p bs) l

/-- `B'`에서 잘라 낸 자리들 -/
def cuts (B' : List byte) (rs : List (Nat × Nat)) : List (Nat × List byte) := rs.map fun r => (r.1, (B'.drop r.1).take r.2)

/-- `rs` 밖에서는 `B`와 `B'`가 같다 -/
def SameOut (B B' : List byte) (rs : List (Nat × Nat)) : Prop :=
  B'.length = B.length ∧ ∀ i, (∀ r ∈ rs, i < r.1 ∨ r.1 + r.2 ≤ i) → B'[i]? = B[i]?

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]

theorem fill_cuts {m : moduleinst} {B' : List byte} : ∀ {rs : List (Nat × Nat)} {s : store}, SameOut (smbytes s m x0) B' rs →
    (∀ r ∈ rs, r.1 + r.2 ≤ mlen s m) → smbytes (fill m s (cuts B' rs)) m x0 = B'
  | [], s, h, _ => (List.ext_getElem? fun i => h.2 i (by simp)).symm
  | (r, n) :: rs, s, h, hin => by
    have hr := hin _ (.head _)
    have hl : ((B'.drop r).take n).length = n := by have := h.1; simp at hr ⊢; omega
    refine fill_cuts (rs := rs) (s := smemSet s m x0 r ((B'.drop r).take n)) ⟨by rw [smbytes_set, splice_length]; exact h.1, fun i hi => ?_⟩ (fun q hq => by rw [smbytes_set, splice_length]; exact hin q (.tail _ hq))
    rw [smbytes_set, splice_get (by rw [hl]; exact hr), hl]
    by_cases h1 : i < r
    · rw [if_pos h1]; exact h.2 i (by simpa [h1] using hi)
    · by_cases h2 : i < r + n
      · rw [if_neg h1, if_pos h2, window_get, if_pos (by omega), show r + (i - r) = i by omega]
      · rw [if_neg h1, if_neg h2]; exact h.2 i (by simpa [h1, Nat.le_of_not_lt h2] using hi)

theorem wf_byte {s : store} {m : moduleinst} (hw : store.wf s) : ∀ b ∈ smbytes s m x0, Rules.bval b < 256 := by
  intro b hb
  unfold smbytes at hb
  split at hb
  · split at hb
    · rename_i mi h
      cases hw with
      | mk a1 a2 a3 =>
        have := a3 mi (List.mem_of_getElem? h)
        cases this with
        | mk g1 g2 => exact byteVal_lt (g2 b hb)
    · cases hb
  · cases hb

theorem smemSet_whole {s : store} {m : moduleinst} {p : Nat} {bs : List byte} :
    smemSet s m x0 p bs = smemSet s m x0 0 (splice (smbytes s m x0) p bs) := by
  unfold smemSet smbytes
  cases h1 : m.MEMS[uval x0]? with
  | none => rfl
  | some a =>
    dsimp only
    cases h2 : s.MEMS[a]? with
    | none => rfl
    | some mi =>
      dsimp only
      rw [splice_in (l := mi.BYTES) (ea := 0) (bs := splice mi.BYTES p bs) (by rw [splice_length]; omega)]; simp

theorem smemSet_twice {s : store} {m : moduleinst} {B : List byte} {p : Nat} {bs : List byte} (hB : B.length = mlen s m) :
    smemSet (smemSet s m x0 0 B) m x0 p bs = smemSet s m x0 0 (splice B p bs) := by
  unfold smbytes at hB
  unfold smemSet
  cases h1 : m.MEMS[uval x0]? with
  | none => rfl
  | some a =>
    simp only [h1] at hB ⊢
    cases h2 : s.MEMS[a]? with
    | none => simp only [h2]
    | some mi =>
      simp only [h2] at hB ⊢
      have hlt := (List.getElem?_eq_some_iff.mp h2).1
      rw [List.getElem?_set_self hlt]
      simp only [List.set_set]
      rw [splice_in (l := mi.BYTES) (ea := 0) (bs := B) (by omega), splice_in (l := mi.BYTES) (ea := 0) (bs := splice B p bs) (by rw [splice_length]; omega)]
      simp [hB]

theorem smemSet_id {s : store} {m : moduleinst} : smemSet s m x0 0 (smbytes s m x0) = s := by
  unfold smemSet smbytes
  cases h1 : m.MEMS[uval x0]? with
  | none => rfl
  | some a =>
    dsimp only
    cases h2 : s.MEMS[a]? with
    | none => rfl
    | some mi =>
      dsimp only
      rw [splice_in (by omega)]
      have : s.MEMS.set a mi = s.MEMS := by
        apply List.ext_getElem?
        intro i
        rw [List.getElem?_set]
        split
        · rename_i h3; subst h3; rw [h2]; simp [(List.getElem?_eq_some_iff.mp h2).1]
        · rfl
      simp only [List.take_zero, List.nil_append, Nat.zero_add, List.drop_length, List.append_nil]
      cases s; simp only at this ⊢; rw [this]

theorem fill_whole {m : moduleinst} : ∀ {l : List (Nat × List byte)} {s : store}, fill m s l = smemSet s m x0 0 (smbytes (fill m s l) m x0)
  | [], s => smemSet_id.symm
  | (p, bs) :: l, s => by
    show fill m (smemSet s m x0 p bs) l = _
    have h := fill_whole (m := m) (l := l) (s := smemSet s m x0 p bs)
    have hl : (smbytes (fill m (smemSet s m x0 p bs) l) m x0).length = mlen s m := by rw [h, smbytes_set, splice_length, smbytes_set, splice_length]
    show _ = smemSet s m x0 0 (smbytes (fill m (smemSet s m x0 p bs) l) m x0)
    generalize smbytes (fill m (smemSet s m x0 p bs) l) m x0 = B at h hl
    rw [h, smemSet_whole (p := p), smemSet_twice (by rw [splice_length]), splice_in (by rw [splice_length]; omega)]
    rw [List.drop_eq_nil_of_le (by rw [splice_length]; omega)]; simp

end

/-- 저장소에서 본 준비. `rs`: 적을 자리들. -/
def fillPre (F : FillFn) (m : moduleinst) (a : addr) (fi : funcinst) (as : List Nat) (rs : List (Nat × Nat)) (w : Wasm.Wasi.World) (s : store) (args : List val) : Prop :=
  s.FUNCS[a]? = some fi ∧ args.map natOf = as ∧ F.okCall w as ∧ (∀ r ∈ F.reads as, r.1 + r.2 ≤ mlen s m) ∧ (∀ r ∈ rs, r.1 + r.2 ≤ mlen s m) ∧
    ∀ v rs', Cons v (smbytes s m x0) → F.regs w as v = some rs' → rs' = rs

/-- 바깥이 적었다고 아는 것이 실제 바이트와 맞다 -/
def Agr (d : List (Option Nat)) (bs : List byte) : Prop := d.length = bs.length ∧ ∀ (j x : Nat), d[j]? = some (some x) → (bs[j]?).map byteVal = some x

inductive Agrs : List (List (Option Nat)) → List (List byte) → Prop
  | nil : Agrs [] []
  | cons {d bs ds bss} : Agr d bs → Agrs ds bss → Agrs (d :: ds) (bs :: bss)

theorem agrs_map {f : Nat × Nat → List (Option Nat)} {g : Nat × Nat → List byte} : ∀ {rs : List (Nat × Nat)}, (∀ r ∈ rs, Agr (f r) (g r)) → Agrs (rs.map f) (rs.map g)
  | [], _ => .nil
  | r :: _, h => .cons (h r (.head _)) (agrs_map fun q hq => h q (.tail _ hq))

theorem Agr.full : ∀ {d : List (Option Nat)} {bs : List byte} {l : List Nat}, Agr d bs → Wasm.Wasi.full d = some l → l = bs.map byteVal
  | [], [], l, _, h => by simp [Wasm.Wasi.full] at h; simp [h]
  | [], b :: bs, _, h, _ => by have := h.1; simp at this
  | _ :: _, [], _, h, _ => by have := h.1; simp at this
  | o :: d, b :: bs, l, ha, h => by
    simp only [Wasm.Wasi.full, List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, id] at h
    obtain ⟨x, rfl, l', h2, rfl⟩ := h
    have h3 : Agr d bs := ⟨by have := ha.1; simpa using this, fun j x hj => by simpa using ha.2 (j + 1) x (by simpa using hj)⟩
    have h4 := ha.2 0 x rfl
    simp at h4
    rw [h3.full h2, ← h4]; rfl

theorem Agr.take {d : List (Option Nat)} {bs : List byte} (h : Agr d bs) (c : Nat) : Agr (d.take c) (bs.take c) := by
  refine ⟨by simp [h.1], fun j x hj => ?_⟩
  rw [List.getElem?_take] at hj ⊢
  split at hj
  · rename_i h1; rw [if_pos h1]; exact h.2 j x hj
  · cases hj

/-- 돌아온 뒤: 자리마다 바이트 `bss`가 적혔고, 성공이면 그것이 답이다 -/
def fillPost (F : FillFn) (m : moduleinst) (as : List Nat) (rs : List (Nat × Nat)) (w : Wasm.Wasi.World) (s : store) (w' : Wasm.Wasi.World) (s' : store) (vs : List val) : Prop :=
  ∃ (e : Nat) (bss : List (List byte)), vs = [i32v e] ∧ e < 2 ^ 32 ∧ bss.map List.length = rs.map (·.2) ∧ (∀ bs ∈ bss, ∀ b ∈ bs, Rules.bval b < 256) ∧ s' = fill m s ((rs.map (·.1)).zip bss) ∧
    (e = 0 → ∃ ds : List (List (Option Nat)), F.next w as ds = some w' ∧ Agrs ds bss) ∧
    (e ≠ 0 → w' = { w with failed := true })

theorem cuts_zip {B : List byte} : ∀ {rs : List (Nat × Nat)}, (rs.map (·.1)).zip (rs.map fun r => (B.drop r.1).take r.2) = cuts B rs
  | [] => rfl
  | r :: rs => by simp [cuts, List.zip_map']

theorem fill_con {I : Impl} {S : ImpSpec} (hW : S.W = Wasm.Wasi.World) (F : FillFn) {k : Nat} (hk : F.params.length = k) (hk32 : k < 2 ^ 32)
    (hp : ∀ t ∈ F.params, valtype.wf t) {names : Nat → Option String} {T : Prop} {a : addr} {nm : String} {fi : funcinst} {m : moduleinst}
    (hnm : names a = some nm) (hf : S.find nm = some (hW ▸ F.host)) (hF : HostFacts fi a F.params [.I32]) (hm : m.MEMS[0]? = some 0)
    (as : List Nat) (rs : List (Nat × Nat)) :
    HCon I S names T 0 a k 1 (hW ▸ fillPre F m a fi as rs : PreT S) (hW ▸ fun (w : Wasm.Wasi.World) s _ w' s' vs => fillPost F m as rs w s w' s' vs : PostT S) := by
  obtain ⟨W, init, imports, nms, req, ok, next, mayTrap, depth, reqAcc, okAcc, nextAcc⟩ := S
  dsimp only at hW; subst hW
  refine hcon_host hnm hf hF.wf hF.code hF.exp hp (by intro t ht; simp [FillFn.host] at ht; subst ht; exact .I32)
    hk rfl hk32 (by decide) (fun _ _ _ h => h.1) ?_
  useI I, noHost
  rintro w s args ⟨hfi, rfl, hok, h1, h2, h3⟩ hw
  refine ⟨hok, ?_⟩
  refine ⟨fun p s1 => p.w = w ∧ p.args = args.map natOf ∧ Cons p.v (smbytes s m x0) ∧
    ∃ B', s1 = smemSet s m x0 0 B' ∧ SameOut (smbytes s m x0) B' rs ∧ (p.began = false → B' = smbytes s m x0) ∧
      (∀ j b, p.wr j = some b → (B'[j]?).map byteVal = some b), ⟨rfl, rfl, ⟨fun _ _ h => (by cases h), fun _ h => (by cases h)⟩,
        _, smemSet_id.symm, ⟨rfl, fun _ _ => rfl⟩, fun _ => rfl, fun _ _ h => by cases h⟩, ?_⟩
  rintro ⟨pw, pas, v, wr, bg⟩ s1 ⟨h4, h5, hC, B', rfl, hB, hbg, hwr⟩ hw1 hn1
  dsimp only at h4 h5 hC hbg hwr
  subst h4; subst h5
  have hB1 : smbytes (smemSet s m x0 0 B') m x0 = B' := by rw [smbytes_set]; unfold splice; simp [hB.1]
  have hin : ∀ v' wr' bg', Cons v' (smbytes s m x0) → F.In ⟨pw, args.map natOf, v, wr', bg'⟩ v' := by
    intro v' _ _ hC' sz hsz
    obtain rfl := hC'.2 _ hsz
    refine ⟨h1, fun rs' hr => ?_⟩
    obtain rfl := h3 _ _ hC' hr
    exact h2
  refine ⟨fun x s2 hr ha => ?_, fun vs hr ht hw2 hvw hl => ?_⟩
  · cases x <;> first | exact hr.elim | skip
    case memSize a n =>
      have hC' : Cons (v.next (.memSize a n)) (smbytes s m x0) := by
        have := (show Cons ⟨v.size, fun _ => none⟩ (smbytes (smemSet s m x0 0 B') m x0) from
          ⟨fun _ _ h => by (cases h), fun n h => by rw [hB1, hB.1]; exact hC.2 n h⟩).next hm (x := .memSize a n) hr ha
        exact ⟨hC.1, fun k hk => by rw [this.2 k hk, hB1, hB.1]⟩
      obtain rfl := ha.1
      exact ⟨hw1, hn1, hin _ _ _ hC', rfl, rfl, hC', B', rfl, hB, hbg, hwr⟩
    case memRead a i bs k =>
      obtain ⟨hr, hbf⟩ := hr
      obtain rfl := hbg hbf
      have hC' := (show Cons v (smbytes (smemSet s m x0 0 (smbytes s m x0)) m x0) by rw [hB1]; exact hC).next hm (x := .memRead a i bs k) hr ha
      rw [hB1] at hC'
      obtain rfl := ha.1
      exact ⟨hw1, hn1, hin _ _ _ hC', rfl, rfl, hC', _, rfl, hB, hbg, hwr⟩
    case memWrite a i bs k =>
      obtain ⟨rfl, rs', hrs, r, hr, hi1, hi2⟩ := hr
      obtain rfl := h3 _ _ hC hrs
      obtain ⟨rfl, g1, g2, g3⟩ := memWrite_smemSet hm hw1 hn1 ha
      have hle : i + bs.length ≤ B'.length := by have := h2 r hr; have := hB.1; omega
      refine ⟨g1, g2, hin _ _ _ hC, rfl, rfl, hC, splice B' i bs, smemSet_twice hB.1, ⟨by rw [splice_length]; exact hB.1, fun j hj => ?_⟩, (fun h => by cases h), fun j b hb => ?_⟩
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
  · obtain ⟨e, rfl, -, rs', hrs, hr3⟩ := hr
    obtain rfl := h3 _ _ hC hrs
    have he : e < 2 ^ 32 := i32v_lt (hvw _ (.head _))
    refine ⟨e, rs'.map fun r => (B'.drop r.1).take r.2, rfl, he, ?_, ?_, ?_, ?_, ?_⟩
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
      obtain ⟨w', hw'⟩ := Option.isSome_iff_exists.mp (hr3 rfl)
      refine ⟨_, ?_, agrs_map (f := written wr) (g := fun r => (B'.drop r.1).take r.2) fun r hr => ⟨?_, fun j x hx => ?_⟩⟩
      · show _ = some ((F.next pw (args.map natOf) (((F.regs pw (args.map natOf) v).getD []).map (written wr))).getD pw)
        rw [show F.regs pw (args.map natOf) v = some rs' from hrs, Option.getD_some, hw', Option.getD_some]
      · have := h2 r hr; have := hB.1; simp [written] <;> omega
      simp only [written, List.getElem?_map, Option.map_eq_some_iff] at hx
      obtain ⟨j', hj, hx⟩ := hx
      obtain ⟨hj1, hj2⟩ := List.getElem?_eq_some_iff.mp hj
      simp at hj1 hj2; subst hj2
      rw [window_get, if_pos hj1]; exact hwr _ _ hx
    · intro hne
      cases e with
      | zero => exact (hne rfl).elim
      | succ e => rfl

/-! ## 함수마다의 계약 -/

theorem len1 {l : List (List byte)} {a : Nat} (h : l.map List.length = [a]) : ∃ b, l = [b] ∧ b.length = a := by
  cases l with
  | nil => simp at h
  | cons b l => cases l with
    | nil => exact ⟨b, rfl, by simpa using h⟩
    | cons c l => simp at h

theorem len2 {l : List (List byte)} {a a' : Nat} (h : l.map List.length = [a, a']) : ∃ b b', l = [b, b'] ∧ b.length = a ∧ b'.length = a' := by
  cases l with
  | nil => simp at h
  | cons b l =>
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨c, rfl, hc⟩ := len1 h.2
    exact ⟨b, c, rfl, h.1, hc⟩

theorem agrs1 {ds : List (List (Option Nat))} {b : List byte} (h : Agrs ds [b]) : ∃ d, ds = [d] ∧ Agr d b := by
  cases h with
  | cons h1 h2 => cases h2; exact ⟨_, rfl, h1⟩

theorem agrs2 {ds : List (List (Option Nat))} {b b' : List byte} (h : Agrs ds [b, b']) : ∃ d d', ds = [d, d'] ∧ Agr d b ∧ Agr d' b' := by
  cases h with
  | cons h1 h2 => obtain ⟨d, rfl, h3⟩ := agrs1 h2; exact ⟨_, _, rfl, h1, h3⟩

theorem leNat_full {d : List (Option Nat)} {bs : List byte} {l : List Nat} (h : Agr d bs) (hl : Wasm.Wasi.full d = some l) : leNat l = ldv bs := by
  rw [h.full hl, leNat_ldv]

def i64v (a : Nat) : val := .CONST .I64 (uN.«%» a)

section
variable {I : Impl} {S : ImpSpec} (hW : S.W = Wasm.Wasi.World) {names : Nat → Option String} {T : Prop} {a : addr} {nm : String} {fi : funcinst} {m : moduleinst}
  (hnm : names a = some nm) (hm : m.MEMS[0]? = some 0)
include hnm hm

/-- **`fd_read`, 버퍼 하나**: `p`부터 `len`바이트 자리에 `c`개를 읽는다 -/
theorem fdRead1 (hf : S.find nm = some (hW ▸ fdRead.host)) (hF : HostFacts fi a [.I32, .I32, .I32, .I32] [.I32]) (base res p len : Nat) :
    HCon I S names T 0 a 4 1
      (hW ▸ fun (_ : Wasm.Wasi.World) s args => args = [i32v 0, i32v base, i32v 1, i32v res] ∧ s.FUNCS[a]? = some fi ∧ sld32 s m x0 base = p ∧
        sld32 s m x0 (base + 4) = len ∧ base + 8 ≤ mlen s m ∧ p + len ≤ mlen s m ∧ res + 4 ≤ mlen s m : PreT S)
      (hW ▸ fun (w : Wasm.Wasi.World) s _ (w' : Wasm.Wasi.World) s' vs => ∃ (e c : Nat) (bs : List byte), vs = [i32v e] ∧ e < 2 ^ 32 ∧ c < 2 ^ 32 ∧ bs.length = len ∧
        (∀ b ∈ bs, Rules.bval b < 256) ∧ s' = smemSet (smemSet s m x0 p bs) m x0 res (leb 4 c) ∧
        (e = 0 → c ≤ len ∧ w' = { w with inp := w.inp ++ (bs.take c).map byteVal, eof := w.eof || (c == 0 && len != 0) }) ∧
        (e ≠ 0 → w' = { w with failed := true }) : PostT S) := by
  have h := fill_con (I := I) hW fdRead rfl (by decide) (by intro t ht; simp [fdRead] at ht; subst ht; exact .I32) (T := T) hnm hf hF hm [0, base, 1, res] [(p, len), (res, 4)]
  obtain ⟨W, init, imports, nms, req, ok, next, mayTrap, depth, reqAcc, okAcc, nextAcc⟩ := S
  dsimp only at hW; subst hW
  refine h.mono ?_ ?_
  · rintro w s args ⟨rfl, h1, rfl, rfl, h2, h3, h4⟩
    refine ⟨h1, rfl, rfl, by simpa [fdRead] using h2, by simp; exact ⟨h3, h4⟩, fun v rs' hC hr => ?_⟩
    simp only [fdRead, Option.map_eq_some_iff] at hr
    obtain ⟨l, h5, rfl⟩ := hr
    rw [hC.iovs h5]; simp [iovs]
  · rintro w s args w' s' vs - ⟨e, bss, rfl, he, hl, hb, rfl, h0, h1⟩
    · obtain ⟨b0, b1, rfl, hl0, hl1⟩ := len2 hl
      clear hl; dsimp only at hl0 hl1
      have hb1 := hb b1 (by simp)
      have e1 : leb b1.length (ldv b1) = b1 := by useI I, noHost; exact leb_ldv b1 hb1
      have e2 : ldv b1 < 256 ^ b1.length := by useI I, noHost; exact ldv_lt b1 hb1
      rw [hl1] at e1 e2
      refine ⟨e, ldv b1, b0, rfl, he, e2, hl0, hb b0 (by simp), by rw [e1]; rfl, fun h => ?_, h1⟩
      obtain ⟨ds, hn, ha⟩ := h0 h
      obtain ⟨d0, d1, rfl, a0, a1⟩ := agrs2 ha
      simp only [fdRead, List.getLastD_cons, List.getLastD_nil, List.dropLast_cons_of_ne_nil, List.dropLast_singleton, List.flatten_cons, List.flatten_nil, List.append_nil, bind,
        Option.bind_eq_some_iff, ne_eq, reduceCtorEq, not_false_eq_true] at hn
      obtain ⟨l1, g1, hn⟩ := hn
      rw [leNat_full a1 g1] at hn
      split at hn
      · rename_i hc
        simp only [Option.bind_eq_some_iff, pure, Option.some.injEq] at hn
        obtain ⟨l0, g0, rfl⟩ := hn
        have hem : (!d0.isEmpty) = (len != 0) := by
          rw [← hl0, ← a0.1]; cases d0 <;> simp
        rw [a0.1, hl0] at hc
        rw [(a0.take _).full g0, hem]
        exact ⟨hc, rfl⟩
      · cases hn

/-- **`random_get`** -/
theorem randomGet1 (hf : S.find nm = some (hW ▸ randomGet.host)) (hF : HostFacts fi a [.I32, .I32] [.I32]) (p len : Nat) :
    HCon I S names T 0 a 2 1
      (hW ▸ fun (_ : Wasm.Wasi.World) s args => args = [i32v p, i32v len] ∧ s.FUNCS[a]? = some fi ∧ p + len ≤ mlen s m : PreT S)
      (hW ▸ fun (w : Wasm.Wasi.World) s _ (w' : Wasm.Wasi.World) s' vs => ∃ (e : Nat) (bs : List byte), vs = [i32v e] ∧ e < 2 ^ 32 ∧ bs.length = len ∧
        (∀ b ∈ bs, Rules.bval b < 256) ∧ s' = smemSet s m x0 p bs ∧
        (e = 0 → w' = { w with rnd := w.rnd ++ bs.map byteVal }) ∧ (e ≠ 0 → w' = { w with failed := true }) : PostT S) := by
  have h := fill_con (I := I) hW randomGet rfl (by decide) (by intro t ht; simp [randomGet] at ht; subst ht; exact .I32) (T := T) hnm hf hF hm [p, len] [(p, len)]
  obtain ⟨W, init, imports, nms, req, ok, next, mayTrap, depth, reqAcc, okAcc, nextAcc⟩ := S
  dsimp only at hW; subst hW
  refine h.mono ?_ ?_
  · rintro w s args ⟨rfl, h1, h2⟩
    exact ⟨h1, rfl, trivial, by simp [randomGet], by simpa using h2, fun v rs' _ hr => by simp [randomGet] at hr; exact hr.symm⟩
  · rintro w s args w' s' vs - ⟨e, bss, rfl, he, hl, hb, rfl, h0, h1⟩
    · obtain ⟨b0, rfl, hl0⟩ := len1 hl
      clear hl; dsimp only at hl0
      refine ⟨e, b0, rfl, he, hl0, hb b0 (by simp), rfl, fun h => ?_, h1⟩
      obtain ⟨ds, hn, ha⟩ := h0 h
      obtain ⟨d0, rfl, a0⟩ := agrs1 ha
      simp only [randomGet, List.flatten_cons, List.flatten_nil, List.append_nil, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hn
      obtain ⟨l0, g0, rfl⟩ := hn
      rw [a0.full g0]

/-- **`clock_time_get`** -/
theorem clockTimeGet1 (hf : S.find nm = some (hW ▸ clockTimeGet.host)) (hF : HostFacts fi a [.I32, .I64, .I32] [.I32]) (id prec p : Nat) :
    HCon I S names T 0 a 3 1
      (hW ▸ fun (_ : Wasm.Wasi.World) s args => args = [i32v id, i64v prec, i32v p] ∧ s.FUNCS[a]? = some fi ∧ p + 8 ≤ mlen s m : PreT S)
      (hW ▸ fun (w : Wasm.Wasi.World) s _ (w' : Wasm.Wasi.World) s' vs => ∃ e t : Nat, vs = [i32v e] ∧ e < 2 ^ 32 ∧ t < 2 ^ 64 ∧ s' = smemSet s m x0 p (leb 8 t) ∧
        (e = 0 → (id = 1 → ∀ q ∈ w.times, q.1 = 1 → q.2 ≤ t) ∧ w' = { w with times := (id, t) :: w.times }) ∧ (e ≠ 0 → w' = { w with failed := true }) : PostT S) := by
  have h := fill_con (I := I) hW clockTimeGet rfl (by decide) (by intro t ht; simp [clockTimeGet] at ht; rcases ht with rfl | rfl | rfl; exact .I32; exact .I64; exact .I32) (T := T) hnm hf hF hm
    [id, prec, p] [(p, 8)]
  obtain ⟨W, init, imports, nms, req, ok, next, mayTrap, depth, reqAcc, okAcc, nextAcc⟩ := S
  dsimp only at hW; subst hW
  refine h.mono ?_ ?_
  · rintro w s args ⟨rfl, h1, h2⟩
    exact ⟨h1, rfl, trivial, by simp [clockTimeGet], by simpa using h2, fun v rs' _ hr => by simp [clockTimeGet] at hr; exact hr.symm⟩
  · rintro w s args w' s' vs - ⟨e, bss, rfl, he, hl, hb, rfl, h0, h1⟩
    · obtain ⟨b0, rfl, hl0⟩ := len1 hl
      clear hl; dsimp only at hl0
      have hb0 := hb b0 (by simp)
      have e1 : leb b0.length (ldv b0) = b0 := by useI I, noHost; exact leb_ldv b0 hb0
      have e2 : ldv b0 < 256 ^ b0.length := by useI I, noHost; exact ldv_lt b0 hb0
      rw [hl0] at e1 e2
      refine ⟨e, ldv b0, rfl, he, e2, by rw [e1]; rfl, fun h => ?_, h1⟩
      obtain ⟨ds, hn, ha⟩ := h0 h
      obtain ⟨d0, rfl, a0⟩ := agrs1 ha
      simp only [clockTimeGet, List.flatten_cons, List.flatten_nil, List.append_nil, bind, Option.bind_eq_some_iff, pure] at hn
      obtain ⟨l0, g0, hn⟩ := hn
      rw [leNat_full a0 g0] at hn
      split at hn
      · cases hn
      · rename_i hc
        simp only [Option.some.injEq] at hn
        refine ⟨fun hid q hq hq1 => ?_, hn.symm⟩
        refine Nat.le_of_not_lt fun hlt => hc ⟨hid, ?_⟩
        exact List.any_eq_true.mpr ⟨q, hq, by simp [hq1, hlt]⟩

/-- **`args_sizes_get`, `environ_sizes_get`** -/
theorem sizesGet1 {get : Wasm.Wasi.World → Option (Nat × Nat)} {set : Wasm.Wasi.World → Nat × Nat → Wasm.Wasi.World}
    (hf : S.find nm = some (hW ▸ (sizesGet get set).host)) (hF : HostFacts fi a [.I32, .I32] [.I32]) (p q : Nat) :
    HCon I S names T 0 a 2 1
      (hW ▸ fun (_ : Wasm.Wasi.World) s args => args = [i32v p, i32v q] ∧ s.FUNCS[a]? = some fi ∧ p + 4 ≤ mlen s m ∧ q + 4 ≤ mlen s m : PreT S)
      (hW ▸ fun (w : Wasm.Wasi.World) s _ (w' : Wasm.Wasi.World) s' vs => ∃ e n k : Nat, vs = [i32v e] ∧ e < 2 ^ 32 ∧ n < 2 ^ 32 ∧ k < 2 ^ 32 ∧
        s' = smemSet (smemSet s m x0 p (leb 4 n)) m x0 q (leb 4 k) ∧
        (e = 0 → (∀ r, get w = some r → r = (n, k)) ∧ w' = set w (n, k)) ∧ (e ≠ 0 → w' = { w with failed := true }) : PostT S) := by
  have h := fill_con (I := I) hW (sizesGet get set) (k := 2) rfl (by decide) (by intro t ht; simp [sizesGet] at ht; subst ht; exact .I32) (T := T) hnm hf hF hm [p, q] [(p, 4), (q, 4)]
  obtain ⟨W, init, imports, nms, req, ok, next, mayTrap, depth, reqAcc, okAcc, nextAcc⟩ := S
  dsimp only at hW; subst hW
  refine h.mono ?_ ?_
  · rintro w s args ⟨rfl, h1, h2, h3⟩
    exact ⟨h1, rfl, trivial, by simp [sizesGet], by simp; exact ⟨h2, h3⟩, fun v rs' _ hr => by simp [sizesGet] at hr; exact hr.symm⟩
  · rintro w s args w' s' vs - ⟨e, bss, rfl, he, hl, hb, rfl, h0, h1⟩
    · obtain ⟨b0, b1, rfl, hl0, hl1⟩ := len2 hl
      clear hl; dsimp only at hl0 hl1
      have hb0 := hb b0 (by simp)
      have hb1 := hb b1 (by simp)
      have e1 : leb b0.length (ldv b0) = b0 := by useI I, noHost; exact leb_ldv b0 hb0
      have e2 : ldv b0 < 256 ^ b0.length := by useI I, noHost; exact ldv_lt b0 hb0
      have e3 : leb b1.length (ldv b1) = b1 := by useI I, noHost; exact leb_ldv b1 hb1
      have e4 : ldv b1 < 256 ^ b1.length := by useI I, noHost; exact ldv_lt b1 hb1
      rw [hl0] at e1 e2; rw [hl1] at e3 e4
      refine ⟨e, ldv b0, ldv b1, rfl, he, e2, e4, by rw [e1, e3]; rfl, fun h => ?_, h1⟩
      obtain ⟨ds, hn, ha⟩ := h0 h
      obtain ⟨d0, d1, rfl, a0, a1⟩ := agrs2 ha
      simp only [sizesGet, List.getD_cons_zero, List.getD_cons_succ, bind, Option.bind_eq_some_iff, pure] at hn
      obtain ⟨l0, g0, l1, g1, hn⟩ := hn
      rw [leNat_full a0 g0, leNat_full a1 g1] at hn
      split at hn
      · rename_i hc
        simp only [Option.some.injEq] at hn
        exact ⟨fun r hr => by rw [hr] at hc; simpa using hc, hn.symm⟩
      · cases hn

/-- **`args_get`, `environ_get`**: `p`에 포인터 `n`개, `q`에 0으로 끝나는 글들 `k`바이트 -/
theorem listGet1 {size : Wasm.Wasi.World → Option (Nat × Nat)} {get : Wasm.Wasi.World → Option (List (List Nat))} {set : Wasm.Wasi.World → List (List Nat) → Wasm.Wasi.World}
    (hf : S.find nm = some (hW ▸ (listGet size get set).host)) (hF : HostFacts fi a [.I32, .I32] [.I32]) (p q n k : Nat) :
    HCon I S names T 0 a 2 1
      (hW ▸ fun (w : Wasm.Wasi.World) s args => args = [i32v p, i32v q] ∧ s.FUNCS[a]? = some fi ∧ size w = some (n, k) ∧ p + 4 * n ≤ mlen s m ∧ q + k ≤ mlen s m : PreT S)
      (hW ▸ fun (w : Wasm.Wasi.World) s _ (w' : Wasm.Wasi.World) s' vs => ∃ (e : Nat) (ps b : List byte), vs = [i32v e] ∧ e < 2 ^ 32 ∧ ps.length = 4 * n ∧ b.length = k ∧
        (∀ x ∈ ps, Rules.bval x < 256) ∧ (∀ x ∈ b, Rules.bval x < 256) ∧ s' = smemSet (smemSet s m x0 p ps) m x0 q b ∧
        (e = 0 → ∃ l, (List.range n).mapM (fun i => cstr q (b.map byteVal) (ldv ((ps.drop (4 * i)).take 4))) = some l ∧ (∀ r, get w = some r → r = l) ∧ w' = set w l) ∧
        (e ≠ 0 → w' = { w with failed := true }) : PostT S) := by
  have h := fill_con (I := I) hW (listGet size get set) (k := 2) rfl (by decide) (by intro t ht; simp [listGet] at ht; subst ht; exact .I32) (T := T) hnm hf hF hm [p, q] [(p, 4 * n), (q, k)]
  obtain ⟨W, init, imports, nms, req, ok, next, mayTrap, depth, reqAcc, okAcc, nextAcc⟩ := S
  dsimp only at hW; subst hW
  refine h.mono ?_ ?_
  · rintro w s args ⟨rfl, h1, hs, h2, h3⟩
    exact ⟨h1, rfl, by simp [listGet, hs], by simp [listGet], by simp; exact ⟨h2, h3⟩, fun v rs' _ hr => by simp [listGet, hs] at hr; exact hr.symm⟩
  · rintro w s args w' s' vs ⟨-, -, hs, -⟩ ⟨e, bss, rfl, he, hl, hb, rfl, h0, h1⟩
    · obtain ⟨b0, b1, rfl, hl0, hl1⟩ := len2 hl
      clear hl; dsimp only at hl0 hl1
      refine ⟨e, b0, b1, rfl, he, hl0, hl1, hb b0 (by simp), hb b1 (by simp), rfl, fun h => ?_, h1⟩
      obtain ⟨ds, hn, ha⟩ := h0 h
      obtain ⟨d0, d1, rfl, a0, a1⟩ := agrs2 ha
      simp only [listGet, hs, List.getD_cons_zero, List.getD_cons_succ, bind, Option.bind_some, Option.bind_eq_some_iff, pure] at hn
      obtain ⟨l0, g0, l1, g1, l, hl, hn⟩ := hn
      rw [a0.full g0, a1.full g1] at hl
      simp only [← List.map_drop, ← List.map_take, leNat_ldv] at hl
      split at hn
      · rename_i hc
        simp only [Option.some.injEq] at hn
        exact ⟨l, hl, fun r hr => by rw [hr] at hc; simpa using hc, hn.symm⟩
      · cases hn

omit hm in
/-- **`proc_exit`**: 돌아오지 않는다 -/
theorem procExit1 {ok : Wasm.Wasi.World → Nat → Prop} (hf : S.find nm = some (hW ▸ procExit ok)) (hF : HostFacts fi a [.I32] []) :
    HCon I S names T 0 a 1 0
      (hW ▸ fun (w : Wasm.Wasi.World) s args => s.FUNCS[a]? = some fi ∧ ∃ c, args = [i32v c] ∧ ok w c : PreT S) (hW ▸ fun (_ : Wasm.Wasi.World) _ _ (_ : Wasm.Wasi.World) _ _ => False : PostT S) := by
  obtain ⟨W, init, imports, nms, req, ok, next, mayTrap, depth, reqAcc, okAcc, nextAcc⟩ := S
  dsimp only at hW; subst hW
  refine hcon_host hnm hf hF.wf hF.code hF.exp (by intro t ht; simp [procExit] at ht; subst ht; exact .I32) (by intro t ht; simp [procExit] at ht)
    rfl rfl (by decide) (by decide) (fun _ _ _ h => h.1) ?_
  rintro w s args ⟨-, h⟩ -
  exact ⟨h, fun _ _ => True, trivial, fun _ _ _ _ _ => ⟨fun _ _ hr => hr.elim, fun _ hr => hr.elim⟩⟩

end

end Jeongbon.Lib.Wasi
