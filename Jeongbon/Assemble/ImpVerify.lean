import Jeongbon.Assemble.Imp
import Jeongbon.Assemble.Verify
import Jeongbon.Assemble.BootMem
import Jeongbon.Rules.HostRun

/-!
# 바깥 함수를 부르는 모듈의 증명 재료 (무신뢰, design.md 8.12의 2)

`ImpProof I m S`: 순차의 `ModProof`에 해당한다. 바깥 함수 `k`번째 import의 이름은 `ims[k]`이다.
-/

set_option linter.unusedSectionVars false

namespace Jeongbon.Assemble
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Rules Jeongbon.Valid Jeongbon.Logic.Conc Jeongbon.Decode

/-- import 이름과 타입으로 만든 호스트 함수 목록 -/
def hostList (ims : List String) (ts : List deftype) : List HostExtern := (ims.zip ts).map fun (n, t) => .func n t

/-- 할당된 이름표 -/
def nameFrom (k : Nat) (ims : List String) (hn : Nat → Option String) : Nat → Option String :=
  fun i => if i < k then hn i else if i < k + ims.length then ims[i - k]? else hn i

theorem alloc_hosts : ∀ (ims : List String) (ts : List deftype) (s : store) (hn : Nat → Option String), ims.length = ts.length →
    ∃ hn', allocExterns s hn (hostList ims ts) = some ({ s with FUNCS := s.FUNCS ++ hostFns s.FUNCS.length ts }, hn',
      (List.range' s.FUNCS.length ts.length).map .FUNC) ∧
      (∀ i, i < ims.length → hn' (s.FUNCS.length + i) = ims[i]?) ∧ ∀ i, i < s.FUNCS.length → hn' i = hn i
  | [], [], s, hn, _ => ⟨hn, by simp [hostList, allocExterns, hostFns], by simp, fun _ _ => rfl⟩
  | n :: ims, t :: ts, s, hn, hl => by
    obtain ⟨hn', h1, h2, h3⟩ := alloc_hosts ims ts { s with FUNCS := s.FUNCS ++ hostFns s.FUNCS.length [t] } (upd hn s.FUNCS.length (some n)) (by simpa using hl)
    refine ⟨hn', ?_, ?_, ?_⟩
    · have e : allocExtern s hn (.func n t) = some ({ s with FUNCS := s.FUNCS ++ hostFns s.FUNCS.length [t] }, upd hn s.FUNCS.length (some n), .FUNC s.FUNCS.length) := by
        cases s; simp [allocExtern, «$allocfunc», hostFns]
      simp only [hostList, List.zip_cons_cons, List.map_cons, allocExterns, e]
      simp only [hostList] at h1
      simp only [h1, bind, Option.bind_some, pure]
      simp [hostFns, List.range'_succ]
    · intro i hi
      cases i with
      | zero => rw [Nat.add_zero, h3 _ (by simp [hostFns])]; simp [upd]
      | succ i =>
        have := h2 i (by simpa using hi)
        simp only [List.length_append, hostFns, List.length_cons, List.length_nil] at this
        rw [show s.FUNCS.length + (i + 1) = s.FUNCS.length + (0 + 1) + i by omega, this]; simp
    · intro i hi
      rw [h3 i (by simp [hostFns]; omega)]; simp [upd, Nat.ne_of_lt hi]

section
variable (I : Impl) (m : module) (S : ImpSpec)

/-- 함수 표의 이름: `k`번째 import -/
def NamesOk (ims : List String) (names : Nat → Option String) : Prop := ∀ i, i < ims.length → names i = ims[i]?

structure ImpProof where
  tys : List (List valtype × List valtype)
  J : S.W → store → Prop
  /-- import 이름들 -/
  ims : List String
  prov : resolve m S.provided = hostList ims (hostTys m)
  imsLen : ims.length = (hostTys m).length
  inst : (cinst (S0 m) (ixOf m) m).isSome = true
  code : cI m = (itemsOf m).flatMap Item.code ++ startInstrs (startOf m)
  bootOk : bootB m = true
  tysOk : tysB m tys = true
  startWf : WfL (startInstrs (startOf m))
  start : ∀ names, NamesOk ims names → state.wf (bootZ m) →
    HW I S names (Ft False S.depth) (fun w => BootPost fun s => s.FUNCS = (cS m).FUNCS ∧ J w s) S.init (bootZ m) (startInstrs (startOf m))
  exports : ∀ nm ∈ S.names, ∃ fa t1 t2, expB (cM m).EXPORTS nm fa = true ∧ tys[fa]? = some (t1, t2) ∧
    ∀ names s w args f0 yy, NamesOk ims names → store.wf s → s.FUNCS = (cS m).FUNCS → J w s → S.req w nm args → ArgsOk s args t1 →
      frame.wf f0 → typeuse.wf yy →
      HW I S names (Ft (S.mayTrap w nm args) S.depth)
        (fun w' => CallPost fun vs s' => S.ok w nm args w' vs ∧ s'.FUNCS = (cS m).FUNCS ∧ J (S.next w nm args w' vs) s')
        w (.«%;%» s f0) (args.map val.to_instr ++ [.«REF.FUNC_ADDR» fa, .CALL_REF yy])
  access : ∀ s w x s', J w s → store.wf s → NoShared s → S.reqAcc w x → HostAccess s x s' →
    store.wf s' ∧ NoShared s' ∧ S.okAcc w x ∧ J (S.nextAcc w x) s' := by intro _ _ _ _ _ _ _ h; exact h.elim

end

/-- 시작 함수가 없으면 부팅 끝 상태가 불변식을 만족하면 된다 -/
theorem startI_none {I : Impl} {m : module} {S : ImpSpec} {J : S.W → store → Prop} {names} (h : startOf m = none) (hJ : J S.init («$sof» (bootZ m)))
    (hz : state.wf (bootZ m)) :
    HW I S names (Ft False S.depth) (fun w => BootPost fun s => s.FUNCS = (cS m).FUNCS ∧ J w s) S.init (bootZ m) (startInstrs (startOf m)) := by
  rw [h]
  refine hw_done ?_
  useI I, noHost
  exact ⟨hz, rfl, runItems_FUNCS _ _, hJ⟩

theorem ImpProof.toMod {I : Impl} {m : module} {S : ImpSpec} (P : ImpProof I m S)
    (hl : IInstantiate I (S0 m) m (xsOf m) ≠ none) : Nonempty (ImpMod I m S) := by
  obtain ⟨names, h1, h2, -⟩ := alloc_hosts P.ims (hostTys m) emptyStore (fun _ => none) P.imsLen
  have hN : NamesOk P.ims names := fun i hi => by have := h2 i hi; simpa [emptyStore] using this
  have hs := cshape P.inst
  refine ⟨{
    names := names
    Inv := fun mi w s => mi = cM m ∧ s.FUNCS = (cS m).FUNCS ∧ P.J w s
    s1 := S0 m
    axs := xsOf m
    alloc := by rw [P.prov, h1]; simp [S0, xsOf, nI, emptyStore, List.range_eq_range']
    link := hl
    boot := ?_, call := ?_, access := ?_ }⟩
  · intro s2 f is h
    unfold IInstantiate at h
    useI I, noHost
    have hc := cinst_sound (xaOf m) hs.hsome h
    obtain ⟨s', f', is', he, hw, hfw⟩ := instantiate_wf h
    simp only [mkConfig, config.«%;%».injEq, state.«%;%».injEq] at he
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := he
    have e1 : s2 = cS m := by unfold cS; rw [← hc]; rfl
    have e2 : f = cF m := by unfold cF; rw [← hc]; rfl
    have e3 : is = cI m := by unfold cI; rw [← hc]; rfl
    subst e1; subst e2; subst e3
    have hb := P.bootOk
    simp only [bootB, Bool.and_eq_true] at hb
    obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hb
    refine ⟨hw, fun mi hm => ?_, ?_, ?_⟩
    · have := List.all_eq_true.mp hb3 mi hm; simpa using this
    · rw [P.code, boot_flat]; exact Nat.zero_le _
    rw [P.code]
    refine hw_run ?_
    refine wp_items (R := Ft False S.depth) (z := cZ m)
      (rest := startInstrs (startOf m)) (fun _ _ => trivial) (fun _ => trivial) P.startWf (itemsOf m) (.«%;%» hw hfw)
      ⟨hs.datas, hs.elems⟩ (fun i hi => okB_sound hs (List.all_eq_true.mp hb1 i hi)) (pairB_sound hb2)
      (fun hz => ?_)
    refine .done ?_
    obtain ⟨X, h3, h4⟩ := P.start names hN hz
    refine ⟨X, h3, fun w z l h5 => ?_⟩
    refine wpa_mono (fun z l h6 => h6.imp (fun h7 => ⟨h7.1, h7.2.1, rfl, h7.2.2⟩) id) (h4 w z l h5)
  · rintro s mi w nm args e fa s' f is ⟨rfl, hfs, hJ⟩ hw hns hnm hrq he hn ha h
    obtain ⟨fa', t1, t2, hx, hty, hE⟩ := P.exports nm hnm
    obtain rfl := expB_sound hx he hn ha
    obtain ⟨fi, hfi, hexp, -, -⟩ := tysAux_get P.tysOk hty
    rw [← hfs] at hfi
    obtain ⟨rfl, rfl, hlen, hty', rfl⟩ := invoke_gen hfi hexp h
    have hyy : typeuse.wf fi.TYPE.to_typeuse := by
      useI I, noHost
      exact typeuse_wf_of (store_func_wf hw hfi)
    refine ⟨hw, hns, by rw [sdepth_append, sdepth_flat (l := args.map val.to_instr) (by simp)]; simp [sdepth], ?_⟩
    obtain ⟨X, h3, h4⟩ := hE names _ w args _ _ hN hw hfs hJ hrq (argsOk_of hlen hty') frame0_wf hyy
    refine ⟨X, h3, fun w z l h5 => ?_⟩
    refine wpa_mono (fun z l h6 => h6.imp ?_ id) (h4 w z l h5)
    rintro ⟨h7, vs, h8, h9, h10, h11⟩
    exact ⟨h7, vs, h8, h9, rfl, h10, h11⟩
  · rintro s mi w x s' ⟨rfl, hfs, hJ⟩ hw hns hrq hacc
    obtain ⟨g1, g2, g3, g4⟩ := P.access s w x s' hJ hw hns hrq hacc
    exact ⟨g1, g2, g3, rfl, (hostAccess_funcs hacc).trans hfs, g4⟩

/-- 함수 계약에서 export 호출로 -/
theorem call_of_hcon {I : Impl} {S : ImpSpec} {names : Nat → Option String} {T : Prop} {m : Nat} {a : addr} {k n : Nat}
    {Pre : S.W → store → List val → Prop} {Post : S.W → store → List val → S.W → store → List val → Prop} {Q : S.W → List val → store → Prop}
    (h : HCon I S names T m a k n Pre Post) {w : S.W} {s : store} {args : List val} {f0 : frame} {yy : typeuse} {D : Nat}
    (hl : args.length = k) (hp : Pre w s args) (hs : store.wf s) (ha : ∀ v ∈ args, val.wf v) (hd : m ≤ D) (hf : frame.wf f0) (hy : typeuse.wf yy)
    (hQ : ∀ w' s' vs, Post w s args w' s' vs → store.wf s' → vs.length = n → Q w' vs s') :
    HW I S names (Ft T D) (fun w' => CallPost (Q w')) w (.«%;%» s f0) (args.map val.to_instr ++ [.«REF.FUNC_ADDR» a, .CALL_REF yy]) := by
  have := h w s args hl hp hs ha D (fun w' => CallPost (Q w')) f0 [] [] yy (.inl hd) hf hy (by simp) (by simp [WfL]) fun w' s' vs h1 h2 h3 h4 => by
    refine hw_done ?_
    exact ⟨.«%;%» h2 hf, vs, by simp, hQ _ _ _ h1 h2 h4⟩
  simpa using this

/-- **바깥 함수를 부르는 모듈의 최종 정리** -/
theorem impVerified {b : Bytes} {bl : List Nat} {m : module} {mt : moduletype} {S : ImpSpec} {build : Build}
    (he : (Bytes.toList b).map (·.toNat) = bl) (hv : decodeModule bl = some m ∧ Module_ok m mt) (hl : linkTB mt m = true)
    (hM : ∀ I, Nonempty (ImpProof I m S)) : Wasm.Verified b (impSpec S build) := by
  intro I
  subst he
  obtain ⟨hB, hu⟩ := decode_spec hv.1 (allB_bytes b)
  obtain ⟨P⟩ := hM I
  obtain ⟨M⟩ := P.toMod (linkT_of hv.2 hl)
  refine ⟨⟨m, hB⟩, fun m' hm => ?_⟩
  obtain rfl := hu m' hm
  refine ⟨⟨_, hv.2⟩, ⟨⟨⟨0, S.depth + 1, .none⟩, quietWorld⟩, ?_, observe_idle _ _⟩, ?_⟩
  · intro a ha
    simp only [impSpec, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · intro h ev hal; exact hal.elim
    · exact Nat.lt_succ_self S.depth
  · intro e he c hc
    have h1 := he _ (List.mem_cons_self ..)
    have h2 := he _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    simp only [impSpec, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact always_imp M h1 h2
    · exact noDiverge_imp M h1 h2

end Jeongbon.Assemble
