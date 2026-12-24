import Jeongbon.Rules.Lock
import Jeongbon.Elab.Go
import Jeongbon.Assemble.Verify
import Jeongbon.Assemble.ParDef

/-!
# 스레드 증명의 걸음 (무신뢰, design.md 8.6)

스레드 증명의 목표는 늘 `TW … r (S; f0) [FRAME n f b]`(함수 하나를 도는 중)이다. 걸음은 둘이다.
- `tw_run`: 다음 원자 명령이나 끝까지 순차 실행기(`wpe`)로 간다. 닿은 곳이 `Land`다.
- 원자 명령 하나: 자기 것(`tw_own_*`), 락 얻기(`tw_lock_cas`), 락 놓기(`tw_unlock_store`), 깨우기(`tw_wake`).
-/

namespace Jeongbon.Logic.Conc
open Jeongbon.Wasm Jeongbon.Wasm.ScDrf Relaxed RA Obl Jeongbon.Assemble Jeongbon.Rules Jeongbon.Elab
set_option linter.unusedSectionVars false

section
variable {S : ConcSpec} {U : Type} [RA U] {I : Impl} {K : Nat → Meaning (GG S.A U)} {busy : Nat → (Nat → Nat) → Prop}
  {kp : Prop} {Φ : TR S.A U → state → List instr → Prop} {c : Option Cls} {r : TR S.A U} {f0 f : frame} {n : Nat} {b : List instr} {S0 S1 : store}

/-- 순차 구간이 끝난 자리에서 스레드 증명이 이어진다 -/
def Land (S : ConcSpec) {U : Type} [RA U] (I : Impl) (K : Nat → Meaning (GG S.A U)) (busy : Nat → (Nat → Nat) → Prop) (kp : Prop)
    (Φ : TR S.A U → state → List instr → Prop) (c : Option Cls) (r : TR S.A U) (f0 : frame) (n : Nat) (S0 : store) (z : state) (b : List instr) : Prop :=
  state.wf z ∧ (KR kp S0 («$sof» z) → (sdepth [.«FRAME_%{%}%» n («$fof» z) b] ≤ S.depth ∨ Mt S r c) →
    TW S I K busy kp Φ c r (.«%;%» («$sof» z) f0) [.«FRAME_%{%}%» n («$fof» z) b])

theorem land_mk (hz : state.wf (.«%;%» S1 f)) (h : KR kp S0 S1 → TW S I K busy kp Φ c r (.«%;%» S1 f0) [.«FRAME_%{%}%» n f b]) :
    Land S I K busy kp Φ c r f0 n S0 (.«%;%» S1 f) b := ⟨hz, fun h1 _ => h h1⟩

/-- 순차 구간을 프레임 안에서 돈다 -/
theorem wpa_frame {R : Foot} {Ψ : state → List instr → Prop} (hf0 : frame.wf f0) (hf : frame.wf f) (hd : 1 ≤ R.dep ∨ R.trap)
    (h : WPA I R.down (fun z b => state.wf z ∧ Ψ (.«%;%» («$sof» z) f0) [.«FRAME_%{%}%» n («$fof» z) b]) (.«%;%» S0 f) b) :
    WPA I R (fun z l => state.wf z ∧ Ψ z l) (.«%;%» S0 f0) [.«FRAME_%{%}%» n f b] := by
  unfold WPA at *
  useI I, noHost
  have := wp_frame (R := R) (Φ := fun z l => state.wf z ∧ Ψ z l) (V := []) (rest := []) (k := n) (fo := f0) (by simp [AllVal]) (by simp [WfL]) (by simp [WfL]) hf0 hd ?_ h S0 _ rfl hf
  · simpa using this
  rintro s' fi' b' ⟨hz', h'⟩
  have hs' : store.wf s' := by cases hz'; assumption
  exact .done ⟨.«%;%» hs' hf0, h'⟩

theorem tw_run (hf0 : frame.wf f0) (hf : frame.wf f) (hd : sdepth b + 1 ≤ S.depth)
    (h : WPA I (Rt S kp r c S0).down (Land S I K busy kp Φ c r f0 n S0) (.«%;%» S0 f) b) :
    TW S I K busy kp Φ c r (.«%;%» S0 f0) [.«FRAME_%{%}%» n f b] := by
  refine tw_of_wp (S0 := S0) ?_ (.refl _ _) (.inl (by simpa [sdepth] using hd))
  exact wpa_frame (R := Rt S kp r c S0) (Ψ := fun z l => KR kp S0 («$sof» z) → (sdepth l ≤ S.depth ∨ Mt S r c) → TW S I K busy kp Φ c r z l)
    hf0 hf (.inl (show 1 ≤ S.depth by omega)) h

/-- 함수가 끝난 자리 -/
theorem land_end {Q : store → List val → Prop} {z : state} (hf0 : frame.wf f0) (h : FnEnd n Q z b)
    (hQ : ∀ S' vs, Q S' vs → store.wf S' → Φ r (.«%;%» S' f0) (vs.map val.to_instr)) : Land S I K busy kp Φ none r f0 n S0 z b := by
  obtain ⟨hz, ws, vs, hws, hvs, hl, hQ', hend⟩ := h
  refine ⟨hz, fun _ hd => ?_⟩
  cases z with
  | «%;%» S1 f1 =>
  have hs' : store.wf S1 := by cases hz; assumption
  have hf1 : frame.wf f1 := by cases hz; assumption
  have hzo : state.wf (.«%;%» S1 f0) := .«%;%» hs' hf0
  refine tw_of_wp (S0 := S1) ?_ (.refl _ _) hd
  useI I, noHost
  have hk : WPK (Rt S kp r none S1) (fun z l => state.wf z ∧ (KR kp S1 («$sof» z) → (sdepth l ≤ S.depth ∨ Mt S r none) → TW S I K busy kp Φ none r z l))
      (.«%;%» S1 f0) ([] ++ vs.map val.to_instr ++ []) := .done ⟨hzo, fun _ _ => tw_done (by simpa using hQ _ _ hQ' hs')⟩
  simp only [«$fof», «$frame»]
  rcases hend with rfl | ⟨instrs, hins, rfl⟩
  · have := wp_frame_vals hzo (by simp [AllVal]) (by simp [WfL]) (by simp [WfL]) hf1 hvs hl hk
    simpa using this
  · have := wp_return_frame hzo (by simp [AllVal]) (by simp [WfL]) (by simp [WfL]) hf1 hws hvs hins hl hk
    simpa using this

/-! ## 함수로 들어가기 -/

/-- `args; ref.func_addr a; call_ref`에서 본문으로 -/
theorem tw_enter_fn {a : addr} {yy : typeuse} {fi : funcinst} {x : idx} {ts : List valtype} {body : List instr} {t1 t2 : List valtype} {ds : List (Option val)}
    {args : List val} (hF : FnFacts fi x ts body t1 t2 ds) (hS : store.wf S0) (hf0 : frame.wf f0) (hfi : S0.FUNCS[a]? = some fi) (hyy : typeuse.wf yy)
    (hargs : ∀ v ∈ args, val.wf v) (hl : args.length = t1.length) (hd : 1 ≤ S.depth)
    (h : state.wf (.«%;%» S0 (callFrame fi args ds)) →
      TW S I K busy kp Φ c r (.«%;%» S0 f0) [.«FRAME_%{%}%» t2.length (callFrame fi args ds) [.«LABEL_%{%}%» t2.length [] body]]) :
    TW S I K busy kp Φ c r (.«%;%» S0 f0) (args.map val.to_instr ++ [.«REF.FUNC_ADDR» a, .CALL_REF yy]) := by
  have hf : frame.wf (callFrame fi args ds) := by
    useI I, noHost
    exact callFrame_wf (args := args) hF.hfiw hargs hF.hdsw
  refine tw_of_wp (S0 := S0) ?_ (.refl _ _) (.inl (by rw [sdepth_append]; simp [sdepth]))
  have h := h (.«%;%» hS hf)
  useI I, noHost
  have := wp_call_ref (R := Rt S kp r c S0) (Φ := fun z l => state.wf z ∧ (KR kp S0 («$sof» z) → (sdepth l ≤ S.depth ∨ Mt S r c) → TW S I K busy kp Φ c r z l))
    (z := .«%;%» S0 f0) (W := []) (rest := []) (.«%;%» hS hf0) (by simp) hargs (by simp [WfL]) hyy (by simpa [«$s», «$store»] using hfi) hF.hfiw hF.hcode hF.hexp hF.ht1 hF.ht2 hF.hts hF.hx
    hF.hbody hl hF.h1 hF.h2 hF.hds hf hF.hflat (.inl hd) (.done ⟨.«%;%» hS hf0, fun _ _ => by simpa using h⟩)
  simpa using this

/-- 시작 함수의 `call x`에서 본문으로 -/
theorem tw_call_fn {a : addr} {fi : funcinst} {x y : idx} {ts : List valtype} {body : List instr} {t1 t2 : List valtype} {ds : List (Option val)}
    (hF : FnFacts fi x ts body t1 t2 ds) (hS : store.wf S0) (hf0 : frame.wf f0) (hy : idx.wf y) (hx : f0.MODULE.FUNCS[uval y]? = some a)
    (hfi : S0.FUNCS[a]? = some fi) (hl : t1.length = 0) (hd : 1 ≤ S.depth)
    (h : state.wf (.«%;%» S0 (callFrame fi [] ds)) →
      TW S I K busy kp Φ c r (.«%;%» S0 f0) [.«FRAME_%{%}%» t2.length (callFrame fi [] ds) [.«LABEL_%{%}%» t2.length [] body]]) :
    TW S I K busy kp Φ c r (.«%;%» S0 f0) [.CALL y] := by
  have hyy : typeuse.wf (deftype.to_typeuse fi.TYPE) := typeuse_wf_of hF.hfiw
  have hz : state.wf (.«%;%» S0 f0) := .«%;%» hS hf0
  refine tw_of_wp (S0 := S0) ?_ (.refl _ _) (.inl (by simp [sdepth]))
  have k := tw_enter_fn (S := S) (I := I) (K := K) (busy := busy) (kp := kp) (Φ := Φ) (c := c) (r := r) (args := []) hF hS hf0 hfi hyy (by simp) hl.symm hd h
  useI I, noHost
  have := wp_ops_e (R := Rt S kp r c S0) (Φ := fun z l => state.wf z ∧ (KR kp S0 («$sof» z) → (sdepth l ≤ S.depth ∨ Mt S r c) → TW S I K busy kp Φ c r z l))
    (z := .«%;%» S0 f0) (V := []) (rest := []) (ops := []) (i := .CALL y) (k := 0) rfl rfl hz (by simp [AllVal]) (by simp [WfL]) (by simp [WfL]) rfl (by simp) (by simp)
    (.CALL hy) ?_ ?_
  · simpa using this
  · have hr : WfL [instr.«REF.FUNC_ADDR» a, .CALL_REF (deftype.to_typeuse fi.TYPE)] := by
      simp only [WfL, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨.«REF.FUNC_ADDR», .CALL_REF hyy⟩
    refine ⟨.«%;%» S0 f0, _, «Base.CALL.sound» (.r_call (a := a) ?_ hz hy ?_ ?_ ?_ hz ?_ hr), hz, hr⟩
    · simp [«$s», «$store», hfi, bind, Option.bind]
    · have := (List.getElem?_eq_some_iff.mp hfi).1; simp [«$s», «$store», this]
    · have := (List.getElem?_eq_some_iff.mp hx).1; cases y; simp [uval] at this; simp [«$f», «$frame», this]
    · cases y; simp [uval] at hx; simp [«$f», «$frame», hx, bind, Option.bind]
    · simp [cfgL, instr.wf.CALL hy]
  · intro V2 z' l'' hb
    obtain ⟨a', fi', rfl, rfl, h1, h2, rfl⟩ := base_call hb
    refine ⟨rfl, fun _ => ⟨keep_refl _, .done ⟨hz, fun _ _ => ?_⟩⟩⟩
    have e1 : a' = a := Option.some.inj ((show f0.MODULE.FUNCS[uval y]? = some a' from h1).symm.trans hx)
    subst e1
    have e2 : fi' = fi := Option.some.inj ((show S0.FUNCS[a']? = some fi' from h2).symm.trans hfi)
    subst e2
    simpa using k

/-! ## 자기 것에 대한 원자 명령 -/

theorem atomAt_fp {F : frame} {l : List instr} {y : ILoc} {rd wr} (h : AtomAt F l y rd wr) : ∀ x ∈ fpF F l, AccY x →
    (∃ w, x = .mem (some y.a) (some y.off) y.len w) ∨ (∀ a ea n w, x ≠ .mem a ea n w) := by
  intro x hx _
  cases h
  case' cas => rename_i h1 h2 h3 h4 _
  case' load => rename_i h1 h2 h3 h4
  case' store => rename_i h1 h2 h3 h4
  case' rmw => rename_i h1 h2 h3 h4
  all_goals
    rw [fpF_focus h1] at hx
    simp only [fpP, h2, h3, h4, List.mem_cons, List.not_mem_nil, or_false] at hx
    (repeat' rcases hx with hx | hx) <;> (try subst hx) <;> first | exact .inl ⟨_, rfl⟩ | exact .inr (by simp)

theorem tw_own {F : frame} {l : List instr} {y : ILoc} {rd : Bool} {wr : List byte → Bool} {W : List byte → List byte} {R : List byte → List instr}
    (h : AtF I F l y rd wr W R) (hS : store.wf S0) (hF : frame.wf F) (hsh : Shr S0 y.a) (hb : y.off + y.len ≤ (bytesOf S0 y.a).length)
    (hπ : ∀ k, inY y k → r.π (y.a, k) = some 1) (hd : sdepth (R (slice (bytesOf S0 y.a) y.off y.len)) ≤ S.depth)
    (k : state.wf (.«%;%» (putB S0 y.a y.off (W (slice (bytesOf S0 y.a) y.off y.len))) F) →
      TW S I K busy kp Φ c r (.«%;%» (putB S0 y.a y.off (W (slice (bytesOf S0 y.a) y.off y.len))) F) (R (slice (bytesOf S0 y.a) y.off y.len))) :
    TW S I K busy kp Φ c r (.«%;%» S0 F) l := by
  obtain ⟨h1, h2⟩ := h.step S0 hS hb
  refine tw_plain ⟨.inl (h.act S0 hS hb), fun x hx => ?_, h1, fun z' l' hs => ?_⟩
  · have hx' : x ∈ fpF F l := hx
    have hy := h.acc x hx'
    rcases atomAt_fp h.aa x hx' hy with ⟨w, rfl⟩ | hn
    · exact .inr fun k h3 h4 _ => ⟨1, hπ k ⟨h3, h4⟩, fun _ => rfl⟩
    · cases x with
      | mem a ea n w => exact (hn a ea n w rfl).elim
      | al ea n => cases ea <;> exact hy
      | wild => exact hy.elim
      | _ => trivial
  · obtain ⟨rfl, rfl, h3⟩ := h2 z' l' hs
    have hz : state.wf (.«%;%» (putB S0 y.a y.off (W (slice (bytesOf S0 y.a) y.off y.len))) F) := .«%;%» h3 hF
    exact ⟨hz, .of_virt (putB_virt hsh (by rw [h.wlen _ (slice_len hb)]; exact hb)), .inl hd, k hz⟩

/-! ## 명령마다: 메모리 꼴(`smemSet`, `sld`)로 -/

variable {g : frame} {V0 : List instr} {t : Inn} {so : Option sz} {x : memidx} {ao : memarg} {k m a : Nat} {k' : List instr → List instr} {F : frame} {l : List instr}

theorem sld_slice (hx : maddr g x = some a) (S : store) (o k : Nat) : ldv (slice (bytesOf S a) o k) = sld k S g.MODULE x o := by
  unfold sld slice; rw [smbytes_bytesOf hx]

/-- 자기 것에 비교 교환 -/
theorem tw_own_cas {e v : Nat} (hS : store.wf S0) (hF : frame.wf F) (hl : WfL l) (hx : maddr g x = some a) (hs : AtS t so ao k m)
    (hfo : focus F l = some (g, V0 ++ [.CONST .I32 (uN.«%» m), .CONST (Inn.to_numtype t) (cn t e), .CONST (Inn.to_numtype t) (cn t v)], .«ATOMIC.CMPXCHG» t so x ao, k'))
    (he : e < 2 ^ (8 * k)) (hv : v < 2 ^ wd t) (hsh : Shr S0 a) (hb : m + uval ao.OFFSET + k ≤ (smbytes S0 g.MODULE x).length)
    (hπ : ∀ i, inY ⟨a, m + uval ao.OFFSET, k⟩ i → r.π (a, i) = some 1)
    (hd : ∀ v, sdepth (k' (V0 ++ [.CONST (Inn.to_numtype t) (cn t v)])) ≤ S.depth)
    (ok : sld k S0 g.MODULE x (m + uval ao.OFFSET) = e → state.wf (.«%;%» (smemSet S0 g.MODULE x (m + uval ao.OFFSET) (leb k v)) F) →
      TW S I K busy kp Φ c r (.«%;%» (smemSet S0 g.MODULE x (m + uval ao.OFFSET) (leb k v)) F) (k' (V0 ++ [.CONST (Inn.to_numtype t) (cn t e)])))
    (no : sld k S0 g.MODULE x (m + uval ao.OFFSET) ≠ e →
      TW S I K busy kp Φ c r (.«%;%» S0 F) (k' (V0 ++ [.CONST (Inn.to_numtype t) (cn t (sld k S0 g.MODULE x (m + uval ao.OFFSET)))]))) :
    TW S I K busy kp Φ c r (.«%;%» S0 F) l := by
  rw [smbytes_bytesOf hx] at hb
  have hsl : (slice (bytesOf S0 a) (m + uval ao.OFFSET) k).length = k := slice_len hb
  refine tw_own (atF_cas hF hl hx hs hfo (Nat.lt_of_lt_of_le he (Nat.pow_le_pow_right (by decide) hs.le)) hv) hS hF hsh hb hπ (hd _) ?_
  simp only [sld_slice hx, casw, Nat.mod_eq_of_lt he]
  split
  · rename_i h1
    rw [← smemSet_putB hx (by rw [leb_length]; exact hb) (by rw [leb_length]; exact hs.pos), h1]
    exact ok h1
  · rename_i h1
    rw [putB_id (by rw [hsl]; exact hb)]
    exact fun _ => no h1

/-- 자기 것에 원자 쓰기 -/
theorem tw_own_store {v : Nat} (hS : store.wf S0) (hF : frame.wf F) (hl : WfL l) (hx : maddr g x = some a) (hs : AtS t so ao k m)
    (hfo : focus F l = some (g, V0 ++ [.CONST .I32 (uN.«%» m), .CONST (Inn.to_numtype t) (cn t v)], .«ATOMIC.STORE» t so x ao, k'))
    (hv : v < 2 ^ wd t) (hsh : Shr S0 a) (hb : m + uval ao.OFFSET + k ≤ (smbytes S0 g.MODULE x).length)
    (hπ : ∀ i, inY ⟨a, m + uval ao.OFFSET, k⟩ i → r.π (a, i) = some 1) (hd : sdepth (k' V0) ≤ S.depth)
    (ok : state.wf (.«%;%» (smemSet S0 g.MODULE x (m + uval ao.OFFSET) (leb k v)) F) →
      TW S I K busy kp Φ c r (.«%;%» (smemSet S0 g.MODULE x (m + uval ao.OFFSET) (leb k v)) F) (k' V0)) :
    TW S I K busy kp Φ c r (.«%;%» S0 F) l := by
  rw [smbytes_bytesOf hx] at hb
  refine tw_own (atF_store hF hl hx hs hfo hv) hS hF hsh hb hπ hd ?_
  rw [← smemSet_putB hx (by rw [leb_length]; exact hb) (by rw [leb_length]; exact hs.pos)]
  exact ok

/-- 깨우기: 깨운 수는 무엇이든 될 수 있다 -/
theorem tw_wake {kk : Nat} (hx : maddr g x = some a) (hsh : Shr S0 a)
    (hfo : focus F l = some (g, V0 ++ [.CONST .I32 (uN.«%» m), .CONST .I32 (uN.«%» kk)], .«MEMORY.ATOMIC.NOTIFY» x ao, k'))
    (hb : m + uval ao.OFFSET + 4 ≤ (smbytes S0 g.MODULE x).length) (hal : (m + uval ao.OFFSET) % 4 = 0)
    (hd : ∀ v, sdepth (k' (V0 ++ [.CONST .I32 (uN.«%» v)])) ≤ S.depth) (hkk : kk < 2 ^ 32)
    (ok : ∀ j, j ≤ kk → TW S I K busy kp Φ c r (.«%;%» S0 F) (k' (V0 ++ [.CONST .I32 (uN.«%» j)]))) :
    TW S I K busy kp Φ c r (.«%;%» S0 F) l := by
  rw [smbytes_bytesOf hx] at hb
  have e : ∀ j, j ≤ kk → mkuN 32 j = uN.«%» j := fun j hj => by unfold mkuN; rw [Nat.mod_eq_of_lt (by omega)]
  exact tw_notify ⟨g, _, V0, x, ao, k', .I32, uN.«%» m, uN.«%» kk, a, hfo, rfl, hx, hsh, by simpa [numNat, uNval, ← uNval_uval] using hb, by simpa [numNat, uNval, ← uNval_uval] using hal,
    fun j hj => by rw [e j hj]; exact ⟨.inl (hd j), ok j hj⟩⟩

end
end Jeongbon.Logic.Conc
