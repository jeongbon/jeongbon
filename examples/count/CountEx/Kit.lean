import CountEx.Spec
import Jeongbon.Tool.Co
import Jeongbon.Assemble.ReactOG

/-! # count의 불변식 -/

namespace CountEx
open Jeongbon Jeongbon.Wasm Jeongbon.Logic Jeongbon.Rules Jeongbon.Assemble Jeongbon.Assemble.React Jeongbon.Lib Jeongbon.Abi

/-- 쓰기를 기다리는 호출의 메모: 스트림의 두 끝, 쓰는 끝의 핸들, 인자, 이미 건너간 개수, 지금 쓰는 개수 -/
structure Gh where
  g : Nat
  h : Nat
  j : Nat
  n : Nat
  i : Nat
  k : Nat

abbrev Kt (_ : List funcinst) (_ : moduleinst) : Contracts := .of []
abbrev World := CW prog (WT Gh)

/-- `count(n)`의 스트림으로 `vs`가 건너가도 된다 / `vs`로 닫아도 된다 -/
def al (n : Nat) (vs : List Val) : Prop := ∃ k ≤ n, vs = upto k
def cl (n : Nat) (vs : List Val) : Prop := vs = upto n

def str (x : Hst Nat) : Str := { n := x.p, took := x.took, want := x.want, seen := x.seen }
def sts (calls : Nat → Option Nat) (f : Hs Nat) : prog.W := ({ calls := calls, strs := fun h => (f h).map str } : St)

theorem set_str (f : Hs Nat) (h : Nat) (l : Option (Hst Nat)) : set (fun h => (f h).map str) h (l.map str) = fun j => ((upd f h l) j).map str := by
  funext j; simp only [set, upd]; split <;> rfl

theorem snk (calls : Nat → Option Nat) : Snk prog al cl (sts calls) where
  read f h p d n hf := by
    show (match (f h).map str with | some x => ({ calls := calls, strs := set (fun h => (f h).map str) h (some { x with want := some n }) } : St) | none => _) = _
    rw [hf]; exact congrArg (St.mk calls) (set_str f h (some ⟨p, d, some n, false⟩))
  copied f h p d n c q vs hf h1 h2 h3 h4 := by
    refine ⟨⟨str ⟨p, d, n, false⟩, by show (f h).map str = _; rw [hf]; rfl, h1, h2, h3, h4⟩, ?_⟩
    show (match (f h).map str with | some x => ({ calls := calls, strs := set (fun h => (f h).map str) h (some { x with took := x.took ++ vs, want := none, seen := decide (q % 16 = 1) }) } : St) | none => _) = _
    rw [hf]; exact congrArg (St.mk calls) (set_str f h (some ⟨p, d ++ vs, none, decide (q % 16 = 1)⟩))
  cancel _ _ _ _ _ _ := rfl
  drop f h p d b _ := congrArg (St.mk calls) (set_str f h none)
  noNew _ _ _ _ _ := id
  noErr _ _ _ := id

/-- 값 `i`, …, `i + k - 1` -/
def seg (i k : Nat) : List Val := (List.range k).map fun j => .int (i + j : Nat)
theorem seg_len {i k : Nat} : (seg i k).length = k := by simp [seg]
theorem upto_seg {i k q : Nat} (h : q ≤ k) : upto i ++ (seg i k).take q = upto (i + q) := by
  unfold upto seg
  rw [← List.map_take, List.take_range, Nat.min_eq_left h, List.range_add, List.map_append, List.map_map]
  rfl

def Mem (m : moduleinst) (s : store) : Prop := MemOk s m x0 ∧ 1114112 ≤ mlen s m ∧ mlen s m ≤ capB
/-- 버퍼에 `i`부터 `k`개가 놓여 있다 -/
def Got (m : moduleinst) (i k : Nat) (s : store) : Prop := Mem m s ∧ Words m 1048576 (seg i k) s
def buf (k : Nat) : Buf := ⟨writes, { writes.cx with direction := .lift }, 1048576, k⟩

/-- 스트림이 없는 바탕 세상. `ob`는 지난 객체들, `L`은 줄을 선 호출들이다. -/
def bas (ob : Nat → Option Obj) (nw : Nat) (L : Nat → Option (WT Gh)) (nt : Nat) (ex : Option Nat) : World := { w := prog.init, V := { ob := ob, nw := nw }, L := L, nt := nt, ex := ex }
/-- 핸들 `j`가 쓰는 끝 `g`인 바탕 세상 -/
def wr (ob : Nat → Option Obj) (nw : Nat) (L : Nat → Option (WT Gh)) (t j g : Nat) : World :=
  { w := prog.init, V := { hd := upd (fun _ => none) j (some g), n := 1, ob := ob, nw := nw }, L := L, nt := 1, ex := some (t + 2) }

def cs (t : Nat) : CS := { task := t, ex := count }
def csr (t : Nat) : CS := (cs t).returned

/-- 자리에 있는 것은 줄을 선 호출뿐이고, 명세는 그 인자를 안다 -/
def Qd (calls : Nat → Option Nat) (L : Nat → Option (WT Gh)) : Prop :=
  ∀ i w, L i = some w → ∃ t gh n, i = t + 2 ∧ w = ⟨gh, cs t, .enter "count" [.int (n : Nat)]⟩ ∧ calls (t + 1) = some n ∧ n < 2 ^ 32
def Subs (ob : Nat → Option Obj) : Prop := ∀ u x, ob u = some (.subtask x) → x.state.resolved = true

/-- 쓰는 중이 아니다 -/
def Rest (m : moduleinst) (nt : Nat) (ex : Option Nat) (W : World) (s : store) : Prop :=
  ∃ calls ob nw L, Qd calls L ∧ Subs ob ∧ RestW (sts calls) al cl (bas ob nw L nt ex) (Mem m) W s

def Gh.Ok (gh : Gh) : Prop := gh.g ≠ gh.h ∧ gh.i + gh.k ≤ gh.n ∧ gh.n < 2 ^ 32 ∧ gh.k ≤ 64
def zz (t : Nat) (gh : Gh) : WT Gh := ⟨gh, csr t, .on (.waitable gh.g)⟩
/-- 호출 `t`가 쓰기 안에서 기다린다 -/
def Sleep (m : moduleinst) (t : Nat) (gh : Gh) (W : World) (s : store) : Prop :=
  ∃ calls ob nw L, Qd calls L ∧ L (t + 2) = none ∧ Subs ob ∧
    OutW (sts calls) al cl .u32 { ix := some gh.j, sw := true } gh.n (wr ob nw (upd L (t + 2) (some (zz t gh))) t gh.j gh.g) gh.g gh.h none (some (buf gh.k, seg gh.i gh.k)) (upto gh.i) (Got m gh.i gh.k) W s

def Inv (m : moduleinst) (W : World) (s : store) : Prop := Rest m 0 none W s ∨ ∃ t gh, gh.Ok ∧ Sleep m t gh W s

theorem lds (I : Impl) {K : Contracts} {m : moduleinst} (h0 : m.MEMS[0]? = some 0) {i k : Nat} : Lds K .u32 (buf k) (seg i k) (Got m i k) := by
  useI I, noHost
  exact lds_words h0 rfl seg_len.symm fun s h => h.2

theorem al_seg {n i k : Nat} (h : i + k ≤ n) : ∀ q ≤ (seg i k).length, al n (upto i ++ (seg i k).take q) := by
  intro q hq; rw [seg_len] at hq
  exact ⟨i + q, by omega, upto_seg hq⟩

section
variable {E : Env0} {K : Contracts}

theorem rest_mv {I : Impl} {F tys names} {m m' : moduleinst} {K : Contracts} {calls ob nw L nt ex} (hn : nt < TMAX) (hq : Subs ob) : Moves (Env0.mk I prog F tys names m) K (RestW (sts calls) al cl (bas ob nw L nt ex) (Mem m')) :=
by
  refine rest_moves' (E := Env0.mk I prog F tys names m) (Wb := bas ob nw L nt ex) (snk calls) (fun _ => .inl hn) ?_
  exact hq

theorem moves {I : Impl} {F tys names} {m : moduleinst} (h0 : m.MEMS[0]? = some 0) {K : Contracts} : Moves (Env0.mk I prog F tys names m) K (Inv m) := by
  useI I, noHost
  refine moves_cover ?_
  rintro W s (⟨calls, ob, nw, L, h1, h2, h3⟩ | ⟨t, gh, h0', calls, ob, nw, L, h1, h2, h3, h4⟩)
  · exact ⟨_, rest_mv (by decide) h2, h3, fun _ _ h => .inl ⟨calls, ob, nw, L, h1, h2, h⟩⟩
  · exact ⟨_, out_moves (E := Env0.mk I prog F tys names m) (Wb := wr ob nw (upd L (t + 2) (some (zz t gh))) t gh.j gh.g) (snk calls) h0'.1 (by rintro _ _ ⟨⟩; exact lds I h0) (by rintro _ _ ⟨⟩; exact al_seg h0'.2.1) (fun _ => .inl (show 1 < TMAX by decide)) h3, h4,
      fun _ _ h => .inr ⟨t, gh, h0', calls, ob, nw, L, h1, h2, h3, h⟩⟩
end

/-- 바깥은 취소하지 않고, 기다리는 자리는 줄과 쓰기 안뿐이다 -/
theorem inv_no {m : moduleinst} {W : World} {s : store} (h : Inv m W s) : (∀ t, W.V.cq t = false) ∧ ∀ i g r k, (∀ o, k ≠ .on o) → (∀ nm a, k ≠ .enter nm a) → W.L i ≠ some ⟨g, r, k⟩ := by
  rcases h with (⟨calls, ob, nw, L, h1, h2, f, ob', -, -, -, rfl⟩ | ⟨t, gh, h0, calls, ob, nw, L, h1, h2, h3, f, ob', V', -, -, ⟨gw, hr, gone, arr, -, -, -, rfl⟩, -, rfl⟩)
  · refine ⟨fun _ => rfl, fun i g r k _ hk h => ?_⟩
    obtain ⟨_, _, _, -, h, -⟩ := h1 i _ h
    cases h; exact hk _ _ rfl
  · refine ⟨fun _ => rfl, fun i g r k hk' hk h => ?_⟩
    simp only [wr, upd] at h
    split at h
    · cases h; exact hk' _ rfl
    · obtain ⟨_, _, _, -, h, -⟩ := h1 i _ h
      cases h; exact hk _ _ rfl

theorem inv_core {m : moduleinst} {t : Nat} {gh : Gh} {W : World} {s : store} (h : Inv m W s) (h1 : W.L (t + 2) = some (zz t gh)) : gh.Ok ∧ Sleep m t gh W s := by
  rcases h with (⟨calls, ob, nw, L, h2, -, f, ob', -, -, -, rfl⟩ | ⟨t', gh', h0, h⟩)
  · obtain ⟨_, _, _, -, h, -⟩ := h2 _ _ h1
    cases h
  · have h' := h
    obtain ⟨calls, ob, nw, L, h2, -, -, f, ob', V', -, -, -, -, rfl⟩ := h'
    simp only [wr, upd] at h1
    split at h1
    · cases h1; exact ⟨h0, h⟩
    · obtain ⟨_, _, _, -, h, -⟩ := h2 _ _ h1
      cases h

/-- 호출 하나가 줄 끝에 선다 -/
theorem Qd.push {calls : Nat → Option Nat} {L : Nat → Option (WT Gh)} (h : Qd calls L) {t n : Nat} (gh : Gh) (hn : n < 2 ^ 32) : Qd (set calls (t + 1) (some n)) (upd L (t + 2) (some ⟨gh, cs t, .enter "count" [.int (n : Nat)]⟩)) := by
  intro i w hi
  simp only [upd] at hi
  split at hi
  · cases hi; exact ⟨t, gh, n, ‹_›, rfl, by simp [set], hn⟩
  · obtain ⟨t', gh', n', rfl, rfl, h3, h4⟩ := h i w hi
    exact ⟨t', gh', n', rfl, rfl, by simp only [set]; rw [if_neg (by omega)]; exact h3, h4⟩

/-- 줄에서 하나를 뺀다 -/
theorem Qd.pop {calls : Nat → Option Nat} {L : Nat → Option (WT Gh)} (h : Qd calls L) (i : Nat) : Qd calls (upd L i none) := by
  intro j w hj
  simp only [upd] at hj
  split at hj
  · cases hj
  · exact h j w hj

/-- 자리가 없는 호출의 기록은 바뀌어도 된다 -/
theorem Qd.set {calls : Nat → Option Nat} {L : Nat → Option (WT Gh)} (h : Qd calls L) {t : Nat} (h1 : L (t + 2) = none) (x : Option Nat) : Qd (set calls (t + 1) x) L := by
  intro i w hi
  obtain ⟨t', gh', n', rfl, rfl, h3, h4⟩ := h i w hi
  refine ⟨t', gh', n', rfl, rfl, ?_, h4⟩
  simp only [CountEx.set]
  rw [if_neg (by rintro h; obtain rfl : t' = t := by omega
                 rw [h1] at hi; cases hi)]
  exact h3

/-- `stream.new`의 답: 아래 32비트가 읽는 끝, 위 32비트가 쓰는 끝 -/
theorem ends_eq {i j : Nat} (hi : i < 2 ^ 28) (hj : j < 2 ^ 28) : ∃ e, i ||| j <<< 32 = e ∧ e < 2 ^ 64 ∧ e % 2 ^ 32 = i ∧ e / 2 ^ 32 = j := by
  refine ⟨_, rfl, ?_⟩
  rw [Nat.or_comm, Nat.shiftLeft_eq, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt (i := 32) (by omega)]
  omega

/-- 두 핸들 가운데 읽는 끝을 건넨 뒤의 바탕 세상 -/
theorem wr_eq {ob nw L t i j g h} (hij : i ≠ j) {V : HV} (hV : V = { ob := ob, nw := nw, n := 2, hd := upd (upd (fun _ => none) i (some h)) j (some g) }) :
    ({ bas ob nw L 1 (some (t + 2)) with V := { V with hd := upd V.hd i none, n := V.n - 1 } } : World) = wr ob nw L t j g := by
  subst hV
  unfold bas wr
  have : upd (upd (upd (fun _ => none) i (some h)) j (some g)) i none = upd (fun _ => none) j (some g) := by
    funext u; simp only [upd]
    by_cases h1 : u = i
    · subst h1; simp [hij]
    · simp [h1]
  dsimp only
  rw [this]

/-- 쓰는 끝까지 버린 뒤의 바탕 세상 -/
theorem bas_eq {ob ob' nw L t j g} : ({ wr ob nw L t j g with V := { (wr ob nw L t j g).V with hd := upd (wr ob nw L t j g).V.hd j none, n := (wr ob nw L t j g).V.n - 1, ob := ob' } } : World) = bas ob' nw L 1 (some (t + 2)) := by
  unfold bas wr
  have : upd (upd (fun _ => none) j (some g)) j none = fun _ : Nat => (none : Option Nat) := by funext u; simp only [upd]; split <;> rfl
  dsimp only
  rw [this]

theorem fin_rest {I : Impl} {F tys names} {m : moduleinst} {t : Nat} {W : World} {s : store} (h : Rest m 1 (some (t + 2)) W s) : Rest m 0 none (fin (Env0.mk I prog F tys names m) count W) s := by
  obtain ⟨calls, ob, nw, L, h1, h2, f, ob', h3, h4, h5, rfl⟩ := h
  exact ⟨calls, ob, nw, L, h1, h2, f, ob', h3, h4, h5, rfl⟩

/-- 저장소가 바뀌어도 두 끝의 모습은 그대로다 -/
theorem out_st {calls : Nat → Option Nat} {R : Rd} {n g h : Nat} {Wb W : World} {mi cur sent} {M M' : store → Prop} {s s' : store} (hW : OutW (sts calls) al cl .u32 R n Wb g h mi cur sent M W s) (hs' : M' s') : OutW (sts calls) al cl .u32 R n Wb g h mi cur sent M' W s' := by
  obtain ⟨F, ob, V', g1, g2, g3, -, rfl⟩ := hW
  exact ⟨F, ob, V', g1, g2, g3, hs', rfl⟩
theorem out_mem {calls : Nat → Option Nat} {R : Rd} {n g h : Nat} {Wb W : World} {mi cur sent} {M : store → Prop} {s : store} (hW : OutW (sts calls) al cl .u32 R n Wb g h mi cur sent M W s) : M s := by
  obtain ⟨F, ob, V', g1, g2, g3, g4, rfl⟩ := hW
  exact g4

theorem back_eq {ob nw L t j g} {w : WT Gh} (hL : L (t + 2) = none) :
    ({ wr ob nw (upd L (t + 2) (some w)) t j g with L := upd (wr ob nw (upd L (t + 2) (some w)) t j g).L (t + 2) none } : World) = wr ob nw L t j g := by
  unfold wr
  have : upd (upd L (t + 2) (some w)) (t + 2) none = L := by
    funext u; simp only [upd]; split
    · subst_vars; exact hL.symm
    · rfl
  dsimp only
  rw [this]

/-- 쓰기 한 번: 기다리는 동안 새 호출들이 줄을 설 수 있다 -/
theorem write_ok {I : Impl} {F tys names} {m : moduleinst} {K : Contracts} {cn : Canon} (h0 : m.MEMS[0]? = some 0) {g h j n k q t : Nat} (hgh : g ≠ h) (hn : n < 2 ^ 32) (hkq : k + q ≤ n) (hq : q ≤ 64)
    {calls ob nw L} (hQ : Qd calls L) (hL : L (t + 2) = none) (hO : Subs ob) {W : World} {s s0 : store} {M0 : store → Prop} {Q : AnsP prog Gh}
    (hW : OutW (sts calls) al cl .u32 { ix := some j } n (wr ob nw L t j g) g h none none (upto k) M0 W s0) (hG : Got m k q s)
    (hk : ∀ gone q' calls ob nw L W s, q' ≤ q → Qd calls L → L (t + 2) = none → Subs ob →
      OutW (sts calls) al cl .u32 { ix := some j, fin := gone } n (wr ob nw L t j g) g h none none (upto (k + q')) (Mem m) W s → Q [(.i32, (if gone then 1 else 0) ||| q' <<< 4)] (csr t) W s) :
    CopyOk (Env0.mk I prog F tys names m) K (Inv m) cn true false (some .u32) writes [(.i32, j), (.i32, 1048576), (.i32, q)] (csr t) W s Q := by
  have cont : ∀ calls ob nw L, Qd calls L → L (t + 2) = none → Subs ob → ContO (E := Env0.mk I prog F tys names m) Q (sts calls) al cl .u32 { ix := some j } n (wr ob nw L t j g) g h none (upto k) (seg k q) (Got m k q) (csr t) := by
    intro calls ob nw L a1 a2 a3 gone q' W s a4 a5
    rw [seg_len] at a4
    rw [upto_seg a4] at a5
    exact hk gone q' calls ob nw L W s a4 a1 a2 a3 (out_st a5 (out_mem a5).1)
  refine out_write_wait (E := Env0.mk I prog F tys names m) (sts := sts calls) (al := al) (fi := cl) (Wb := wr ob nw L t j g) (R := { ix := some j }) (p := n) (g := g) (h := h) (sent := upto k) (xs := seg k q) (M0 := fun _ => True) (Mm := Got m k q)
    h0 hgh (snk _) (by simp [ValType.beqOpt, ValType.beq]) (fun _ => .inl (show 1 < TMAX by decide)) hO rfl rfl rfl rfl rfl ?hh rfl ?h1 ?h2 ?h3 (out_st hW trivial) hG (lds I h0) (al_seg hkq) (cont _ _ _ _ hQ hL hO) (.inl rfl) ⟨g, h, j, n, k, q⟩ ?hin ?hout
  case hh => simp [wr, upd]
  case h1 => exact Nat.le_trans hq (by decide)
  case h2 => decide
  case h3 =>
    show 1048576 + q * 4 ≤ mlen s m
    have := hG.1.2.1; omega
  case hin =>
    intro W s a
    exact .inr ⟨t, ⟨g, h, j, n, k, q⟩, ⟨hgh, hkq, hn, hq⟩, calls, ob, nw, L, hQ, hL, hO, a⟩
  case hout =>
    intro W s a b
    obtain ⟨-, calls, ob, nw, L, a1, a2, a3, a4⟩ := inv_core (gh := ⟨g, h, j, n, k, q⟩) a b
    refine ⟨sts calls, _, a4, ?_⟩
    have := cont calls ob nw L a1 a2 a3
    exact Eq.mp (congrArg (fun w => ContO (E := Env0.mk I prog F tys names m) Q (sts calls) al cl .u32 { ix := some j } n w g h none (upto k) (seg k q) (Got m k q) (csr t)) (back_eq (w := zz t ⟨g, h, j, n, k, q⟩) a2).symm) this

/-- 쓰는 끝을 닫는다: 다 보냈거나 바깥이 버렸다 -/
theorem drop_ok {I : Impl} {F tys names} {m : moduleinst} {K : Contracts} {cn : Canon} {g h j n k t : Nat} (hgh : g ≠ h) {gone : Bool} (hf : gone = false → k = n)
    {calls ob nw L} (hQ : Qd calls L) (hO : Subs ob) {W : World} {s : store} {Q : AnsP prog Gh}
    (hW : OutW (sts calls) al cl .u32 { ix := some j, fin := gone } n (wr ob nw L t j g) g h none none (upto k) (Mem m) W s)
    (hk : ∀ W s, Rest m 1 (some (t + 2)) W s → Q [] (csr t) W s) :
    DropEndOk (Env0.mk I prog F tys names m) K cn true false (some .u32) [(.i32, j)] (csr t) W s Q := by
  refine out_drop (E := Env0.mk I prog F tys names m) (sts := sts calls) (al := al) (fi := cl) (i := j) (Wb := wr ob nw L t j g) hgh (snk _) (by simp [ValType.beqOpt, ValType.beq]) (fun _ => .inl (show 1 < TMAX by decide)) hO rfl ?hh hW (fun a => congrArg upto (hf a)) ?_
  case hh => simp [wr, upd]
  intro ob2 _ hO2 _ W4 s4 hW4
  rw [bas_eq] at hW4
  exact hk _ _ ⟨calls, ob2, nw, L, hQ, hO2, hW4⟩

theorem carr64 {x : Nat} {vs : List val} (h : CarriesAll [(.i64, x)] vs) : vs = [.CONST .I64 (.«%» x)] := by
  obtain ⟨h1, h2⟩ := h
  match vs, h1 with
  | [v], _ => exact congrArg (fun v => [v]) (carries_i64 (h2 ((.i64, x), v) (by simp)))

end CountEx
