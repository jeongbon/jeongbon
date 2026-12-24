import Jeongbon.Rules.Atom
import Jeongbon.Logic.Thread

/-!
# 원자 명령이 하는 일 (무신뢰, design.md 8.6)

`AtF I F l y rd wr W R`: `F; l`의 다음 스텝은 위치 `y`의 원자 접근이고, 읽은 바이트가 `bs`이면 `W bs`를 쓰고
명령 목록은 `R bs`가 된다. 원자 명령 넷(`atF_load`, `atF_store`, `atF_rmw`, `atF_cas`)이 이 꼴을 낸다.
락 같은 규약(`Rules/Lock.lean`)은 이 꼴만 보고 증명하므로 명령마다 되풀이하지 않는다.
-/

namespace Jeongbon.Logic.Conc
open Jeongbon.Wasm Jeongbon.Wasm.ScDrf Relaxed RA Obl Jeongbon.Assemble Jeongbon.Rules Jeongbon.Elab
open Classical

structure AtF (I : Impl) (F : frame) (l : List instr) (y : ILoc) (rd : Bool) (wr : List byte → Bool) (W : List byte → List byte)
    (R : List byte → List instr) : Prop where
  aa : AtomAt F l y rd wr
  act : ∀ S2, store.wf S2 → y.off + y.len ≤ (bytesOf S2 y.a).length → Active l
  al : y.off % y.len = 0
  pos : 0 < y.len
  acc : ∀ x ∈ fpF F l, AccY x
  wlen : ∀ bs, bs.length = y.len → (W bs).length = y.len
  step : ∀ S2, store.wf S2 → y.off + y.len ≤ (bytesOf S2 y.a).length →
    (∃ z' l', IStep I noHost (.«%;%» (.«%;%» S2 F) l) (.«%;%» z' l')) ∧
    ∀ z' l', IStep I noHost (.«%;%» (.«%;%» S2 F) l) (.«%;%» z' l') →
      z' = .«%;%» (putB S2 y.a y.off (W (slice (bytesOf S2 y.a) y.off y.len))) F ∧ l' = R (slice (bytesOf S2 y.a) y.off y.len) ∧
      store.wf (putB S2 y.a y.off (W (slice (bytesOf S2 y.a) y.off y.len)))

theorem smbytes_bytesOf {S : store} {g : frame} {x : idx} {a : Nat} (h : maddr g x = some a) : smbytes S g.MODULE x = bytesOf S a := by
  unfold maddr at h; unfold smbytes bytesOf
  rw [uNval_uval] at h; rw [h]
  simp only; cases S.MEMS[a]? <;> rfl

theorem smemSet_putB {S : store} {g : frame} {x : idx} {a ea : Nat} {bs : List byte} (h : maddr g x = some a)
    (hb : ea + bs.length ≤ (bytesOf S a).length) (hp : 0 < bs.length) : smemSet S g.MODULE x ea bs = putB S a ea bs := by
  unfold maddr at h; unfold smemSet
  rw [uNval_uval] at h; rw [h]
  unfold bytesOf at hb
  cases hm : S.MEMS[a]? with
  | none => rw [hm] at hb; simp only [Option.map_none, Option.getD_none, List.length_nil] at hb; omega
  | some mi =>
    rw [hm] at hb; simp only [Option.map_some, Option.getD_some] at hb
    have : S.MEMS.set a { mi with BYTES := splice mi.BYTES ea bs } = wrM S.MEMS a ea bs := by
      apply List.ext_getElem?
      intro i
      rw [wrM_get, List.getElem?_set]
      by_cases e : a = i
      · subst e
        have hl : a < S.MEMS.length := (List.getElem?_eq_some_iff.mp hm).1
        have e2 : splice mi.BYTES ea bs = mi.BYTES.take ea ++ bs ++ mi.BYTES.drop (ea + bs.length) := by unfold splice; rw [ite_eq_left hb]
        simp only [e2, ite_true, hl, hm, Option.map_some]
      · simp [e]
    simp only [putB, pm, hm, this]

section
variable {I : Impl} {F g : frame} {l V0 : List instr} {t : Inn} {so : Option sz} {x : memidx} {ao : memarg} {k n a : Nat} {K : List instr → List instr}

/-- 원자 접근의 옆조건 (모두 계산으로 닫힌다) -/
structure AtS (t : Inn) (so : Option sz) (ao : memarg) (k n : Nat) : Prop where
  n32 : n < 2 ^ 32
  hsz : «$atomsize» (Inn.to_numtype t) so = 8 * k
  pos : 0 < k
  le : 8 * k ≤ wd t
  al : (n + uval ao.OFFSET) % k = 0

theorem AtS.ok (h : AtS t so ao k n) (hx : maddr g x = some a) {S : store} (hb : n + uval ao.OFFSET + k ≤ (bytesOf S a).length) :
    AtOk S g t so x ao k n := ⟨h.n32, h.hsz, h.pos, h.le, h.al, by rw [smbytes_bytesOf hx]; exact hb⟩

theorem fpF_focus {F g : frame} {l vs : List instr} {i : instr} {k} (h : focus F l = some (g, vs, i, k)) : fpF F l = fpP g vs i := by
  unfold fpF; rw [foc_focusAt l h]

theorem AtS.bytes (h : AtS t so ao k n) : «$atomsize» (Inn.to_numtype t) so / 8 = k := by
  rw [h.hsz]; exact Nat.mul_div_cancel_left _ (by decide)

theorem numNat_cn (t : Inn) (v : Nat) : constNat (.CONST (Inn.to_numtype t) (cn t v)) = some v := by cases t <;> rfl

theorem abs_slice' (hx : maddr g x = some a) (S : store) : abs S g x ao k n = slice (bytesOf S a) (n + uval ao.OFFSET) k := by
  unfold abs slice; rw [smbytes_bytesOf hx]

theorem slice_len {S : store} {a o k : Nat} (h : o + k ≤ (bytesOf S a).length) : (slice (bytesOf S a) o k).length = k := by
  simp [slice]; omega

theorem slice_wf {S : store} (hS : store.wf S) {a o k : Nat} : ∀ b ∈ slice (bytesOf S a) o k, byte.wf b := by
  intro b hb
  have hb := List.mem_of_mem_drop (List.mem_of_mem_take hb)
  unfold bytesOf at hb
  cases hm : S.MEMS[a]? with
  | none => rw [hm] at hb; cases hb
  | some mi =>
    rw [hm] at hb
    cases hS with
    | mk _ _ h2 =>
      have := h2 mi (List.mem_of_getElem? hm)
      cases this with
      | mk _ h => exact h b hb

theorem putB_id {S : store} {a o k : Nat} (hb : o + (slice (bytesOf S a) o k).length ≤ (bytesOf S a).length) :
    putB S a o (slice (bytesOf S a) o k) = S := by
  have h : wrM S.MEMS a o (slice (bytesOf S a) o k) = S.MEMS := by
    apply List.ext_getElem?
    intro i
    rw [wrM_get]
    split
    · rename_i e; subst e
      cases hm : S.MEMS[a]? with
      | none => rfl
      | some mi =>
        rw [bytes_get hm] at hb ⊢
        simp only [Option.map_some, Option.some.injEq]
        have : mi.BYTES.take o ++ slice mi.BYTES o k ++ mi.BYTES.drop (o + (slice mi.BYTES o k).length) = mi.BYTES := by
          have e1 : slice mi.BYTES o k = (mi.BYTES.drop o).take (slice mi.BYTES o k).length := by
            unfold slice; rw [List.length_take]; rw [List.length_drop]; simp [List.take_eq_take_iff]
          rw [List.append_assoc]
          conv => lhs; rhs; lhs; rw [e1]
          rw [← List.drop_drop, List.take_append_drop, List.take_append_drop]
        rw [this]
    · rfl
  unfold putB pm; rw [h]

/-- 공통 틀: redex의 `OneS`에서 `AtF`로 -/
theorem atF_mk {i : instr} {vs : List instr} {rd : Bool} {wr : List byte → Bool} {W : List byte → List byte} {R0 : List byte → List instr}
    (hF : frame.wf F) (hl : WfL l) (hx : maddr g x = some a) (hs : AtS t so ao k n)
    (hfo : focus F l = some (g, vs, i, K)) (hi : ∀ G b, inner g i ≠ some (G, b))
    (haa : AtomAt F l ⟨a, n + uval ao.OFFSET, k⟩ rd wr) (hacc : ∀ x ∈ fpP g vs i, AccY x)
    (hW : ∀ bs, bs.length = k → (W bs).length = k) (hWw : ∀ bs, (∀ b ∈ bs, byte.wf b) → ∀ b ∈ W bs, byte.wf b)
    (one : ∀ S, store.wf S → frame.wf g → AllVal vs → WfL vs → instr.wf i → AtOk S g t so x ao k n →
      @OneS I.nd I.fmadd I.fmin I.fmax I.idot I.idotAdd I.iq15mulr I.truncU I.truncS I.swizzle I.laneselect I.rtrunc noHost
        S g (vs ++ [i]) (fun S' r => S' = smemSet S g.MODULE x (n + uval ao.OFFSET) (W (abs S g x ao k n)) ∧ r = R0 (abs S g x ao k n))) :
    AtF I F l ⟨a, n + uval ao.OFFSET, k⟩ rd wr W (fun bs => K (R0 bs)) := by
  refine ⟨haa, fun S2 hS hb => ?_, hs.al, hs.pos, by rw [fpF_focus hfo]; exact hacc, hW, fun S2 hS hb => ?_⟩
  · useI I, noHost
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := one_focus hS hF hl hfo hi
    exact (h6 (one S2 hS h5 h1 h2 h3 (hs.ok hx hb))).act
  useI I, noHost
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := one_focus hS hF hl hfo hi
  obtain ⟨-, ⟨S', r, hst, hS', -⟩, hn⟩ := h6 (one S2 hS h5 h1 h2 h3 (hs.ok hx hb))
  refine ⟨⟨_, _, hst⟩, fun z' l' hs' => ?_⟩
  obtain ⟨S1, rfl, r1, rfl, e1, rfl⟩ := hn _ _ hs'
  have hlen : (W (abs S2 g x ao k n)).length = k := hW _ (by rw [abs_slice' hx]; exact slice_len hb)
  rw [smemSet_putB hx (by rw [hlen]; exact hb) (by rw [hlen]; exact hs.pos), abs_slice' hx] at e1
  subst e1
  exact ⟨rfl, by rw [abs_slice' hx], putB_wf hS (hWw _ (slice_wf hS))⟩

theorem leb_w : ∀ (k v : Nat), ∀ b ∈ leb k v, byte.wf b
  | 0, _, b, hb => by cases hb
  | k + 1, v, b, hb => by
    simp only [leb, List.mem_cons] at hb
    rcases hb with rfl | hb
    · exact byte.wf.«%» (by simp; omega)
    · exact leb_w k _ b hb

theorem atF_cas {e v : Nat} (hF : frame.wf F) (hl : WfL l) (hx : maddr g x = some a) (hs : AtS t so ao k n)
    (hfo : focus F l = some (g, V0 ++ [.CONST .I32 (uN.«%» n), .CONST (Inn.to_numtype t) (cn t e), .CONST (Inn.to_numtype t) (cn t v)], .«ATOMIC.CMPXCHG» t so x ao, K))
    (he : e < 2 ^ wd t) (hv : v < 2 ^ wd t) :
    AtF I F l ⟨a, n + uval ao.OFFSET, k⟩ true (fun bs => bs == «$ibytes_» («$atomsize» (Inn.to_numtype t) so)
        («$wrap__» («$size» (Inn.to_numtype t)) («$atomsize» (Inn.to_numtype t) so) (uN.«%» e))) (casw k e v)
      (fun bs => K (V0 ++ [.CONST (Inn.to_numtype t) (cn t (ldv bs))])) := by
  have h2 : effAddr (V0 ++ [.CONST .I32 (uN.«%» n), .CONST (Inn.to_numtype t) (cn t e), .CONST (Inn.to_numtype t) (cn t v)]) 2 ao = some (n + uval ao.OFFSET) := by
    simp [effAddr, constNat, numNat, uNval, ← uNval_uval]
  refine atF_mk (W := casw k e v) (R0 := fun bs => V0 ++ [.CONST (Inn.to_numtype t) (cn t (ldv bs))]) hF hl hx hs hfo (by simp [inner]) (.cas hfo hx h2 hs.bytes (by
      simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.bind_some]
      exact numNat_cn t e)) ?_
    (fun bs h => by unfold casw; split <;> first | exact leb_length _ _ | exact h) (fun bs h => by unfold casw; split <;> first | exact leb_w _ _ | exact h) ?_
  · intro y hy
    simp only [fpP, h2, hx, hs.bytes, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · trivial
    · trivial
    · exact hs.al
    · trivial
  · intro S hS hg hVa hV hwi hok
    useI I, noHost
    refine (one_acas hS hg hok hwi he hv (allVal_append.mp hVa).1 (wfL_append.mp hV).1).mono ?_
    rintro S' r ⟨r0, rfl, h, rfl⟩
    exact ⟨h, rfl⟩

theorem atF_store {v : Nat} (hF : frame.wf F) (hl : WfL l) (hx : maddr g x = some a) (hs : AtS t so ao k n)
    (hfo : focus F l = some (g, V0 ++ [.CONST .I32 (uN.«%» n), .CONST (Inn.to_numtype t) (cn t v)], .«ATOMIC.STORE» t so x ao, K)) (hv : v < 2 ^ wd t) :
    AtF I F l ⟨a, n + uval ao.OFFSET, k⟩ false (fun _ => true) (fun _ => leb k v) (fun _ => K V0) := by
  have h2 : effAddr (V0 ++ [.CONST .I32 (uN.«%» n), .CONST (Inn.to_numtype t) (cn t v)]) 1 ao = some (n + uval ao.OFFSET) := effAddr_2' _ _ _ _
  refine atF_mk (R0 := fun _ => V0) hF hl hx hs hfo (by simp [inner]) (.store hfo hx h2 hs.bytes) ?_ (fun bs h => leb_length _ _) (fun bs h => leb_w _ _) ?_
  · intro y hy
    simp only [fpP, h2, hx, hs.bytes, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · trivial
    · exact hs.al
  · intro S hS hg hVa hV hwi hok
    useI I, noHost
    refine (one_astore hS hg hok hwi hv (allVal_append.mp hVa).1 (wfL_append.mp hV).1).mono ?_
    rintro S' r ⟨r0, rfl, h, rfl⟩
    exact ⟨h, by simp⟩

theorem atF_rmw {v : Nat} {op : atomicop} (hF : frame.wf F) (hl : WfL l) (hx : maddr g x = some a) (hs : AtS t so ao k n)
    (hfo : focus F l = some (g, V0 ++ [.CONST .I32 (uN.«%» n), .CONST (Inn.to_numtype t) (cn t v)], .«ATOMIC.RMW» t so op x ao, K)) (hv : v < 2 ^ wd t) :
    AtF I F l ⟨a, n + uval ao.OFFSET, k⟩ true (fun _ => true) (fun bs => leb k (aop t op (ldv bs) v))
      (fun bs => K (V0 ++ [.CONST (Inn.to_numtype t) (cn t (ldv bs))])) := by
  have h2 : effAddr (V0 ++ [.CONST .I32 (uN.«%» n), .CONST (Inn.to_numtype t) (cn t v)]) 1 ao = some (n + uval ao.OFFSET) := effAddr_2' _ _ _ _
  refine atF_mk (R0 := fun bs => V0 ++ [.CONST (Inn.to_numtype t) (cn t (ldv bs))]) hF hl hx hs hfo (by simp [inner]) (.rmw hfo hx h2 hs.bytes) ?_ (fun bs h => leb_length _ _) (fun bs h => leb_w _ _) ?_
  · intro y hy
    simp only [fpP, h2, hx, hs.bytes, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl
    · trivial
    · trivial
    · exact hs.al
  · intro S hS hg hVa hV hwi hok
    useI I, noHost
    refine (one_armw hS hg hok hwi hv (allVal_append.mp hVa).1 (wfL_append.mp hV).1).mono ?_
    rintro S' r ⟨r0, rfl, h, rfl⟩
    exact ⟨h, rfl⟩

theorem atF_load (hF : frame.wf F) (hl : WfL l) (hx : maddr g x = some a) (hs : AtS t so ao k n)
    (hfo : focus F l = some (g, V0 ++ [.CONST .I32 (uN.«%» n)], .«ATOMIC.LOAD» t so x ao, K)) :
    AtF I F l ⟨a, n + uval ao.OFFSET, k⟩ true (fun _ => false) (fun bs => bs)
      (fun bs => K (V0 ++ [.CONST (Inn.to_numtype t) (cn t (ldv bs))])) := by
  have h2 : effAddr (V0 ++ [.CONST .I32 (uN.«%» n)]) 0 ao = some (n + uval ao.OFFSET) := effAddr_1' _ _ _
  refine atF_mk (R0 := fun bs => V0 ++ [.CONST (Inn.to_numtype t) (cn t (ldv bs))]) hF hl hx hs hfo (by simp [inner]) (.load hfo hx h2 hs.bytes) ?_ (fun bs h => h) (fun bs h => h) ?_
  · intro y hy
    simp only [fpP, h2, hx, hs.bytes, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · trivial
    · exact hs.al
  · intro S hS hg hVa hV hwi hok
    useI I, noHost
    refine (one_aload hS hg hok hwi (allVal_append.mp hVa).1 (wfL_append.mp hV).1).mono ?_
    rintro S' r ⟨r0, rfl, h, rfl⟩
    refine ⟨?_, rfl⟩
    have hb := hok.bd
    rw [smbytes_bytesOf hx] at hb
    have hl' : (slice (bytesOf S a) (n + uval ao.OFFSET) k).length = k := slice_len hb
    rw [h, smemSet_putB hx (by rw [abs_slice' hx, hl']; exact hb) (by rw [abs_slice' hx, hl']; exact hs.pos), abs_slice' hx]
    exact (putB_id (by rw [hl']; exact hb)).symm

end
end Jeongbon.Logic.Conc
