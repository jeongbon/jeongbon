import Jeongbon.Assemble.Comp
import Jeongbon.Assemble.HW

/-!
# 컴포넌트의 최종 정리 (무신뢰, design.md 8.12의 3)

`CompProof`는 코어의 계약과 읽기의 WP에서 `Verified b (compSpec C build)`를 만드는 재료이다.
-/

namespace Jeongbon.Assemble
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Logic.Conc Jeongbon.Wasm.ScDrf Jeongbon.Rules Jeongbon.Abi Jeongbon.Decode

theorem memWrite_wf {s s' : store} {a i : Nat} {bs : List byte} {k : Bool} (hw : store.wf s) (hn : NoShared s)
    (ha : HostAccess s (.memWrite a i bs k) s') : store.wf s' ∧ NoShared s' := by
  obtain ⟨mi, h1, h2, h3, h4, rfl⟩ := ha
  have hmi : mi ∈ s.MEMS := List.mem_of_getElem? h1
  refine ⟨?_, ?_⟩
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

section
variable (I : Impl) (m : module) (C : CompSpec)

/-- 코어 export 하나의 증명: `K`의 계약. `P`는 trap이 허락되는가이다. -/
def CoreOk (K : Contracts) (nm : String) (fa : Nat) (t1 : List valtype) : Prop :=
  ∀ s args P, store.wf s → s.FUNCS = (cS m).FUNCS → K.pre nm P s args → ArgsOk s args t1 →
    ∃ (n : Nat) (Pre : store → List val → Prop) (Post : store → List val → store → List val → Prop),
      ContractI I (Ft P C.depth) fa t1.length n Pre Post ∧ Pre s args ∧
      ∀ s' vs, Post s args s' vs → K.post nm s args s' vs ∧ s'.FUNCS = (cS m).FUNCS

structure CompProof where
  K : Contracts
  /-- 쉬는 동안의 불변식 -/
  J : C.A → store → Prop
  tys : List (List valtype × List valtype)
  noImps : importsOf m = [] := by kernel_rfl
  inst : (cinst (S0 m) (ixOf m) m).isSome = true
  code : cI m = (itemsOf m).flatMap Item.code ++ startInstrs (startOf m)
  bootOk : bootB m = true
  tysOk : tysB m tys = true
  startWf : WfL (startInstrs (startOf m))
  start : state.wf (bootZ m) → WPA I (Ft False C.depth) (BootPost fun s => s.FUNCS = (cS m).FUNCS ∧ J C.init s) (bootZ m) (startInstrs (startOf m))
  exports : ∀ nm ∈ K.names, ∃ fa t1 t2, expB (cM m).EXPORTS nm fa = true ∧ tys[fa]? = some (t1, t2) ∧ CoreOk I m C K nm fa t1
  /-- 성분 export를 부르면 끝까지 명세대로 돈다 -/
  begins : Begins C K J
end

theorem compStart_none {I : Impl} {m : module} {d : Nat} {J : store → Prop} (h : startOf m = none) (hJ : J («$sof» (bootZ m))) :
    state.wf (bootZ m) → WPA I (Ft False d) (BootPost fun s => s.FUNCS = (cS m).FUNCS ∧ J s) (bootZ m) (startInstrs (startOf m)) := by
  intro hz
  rw [h]
  useI I, noHost
  exact .done ⟨hz, rfl, runItems_FUNCS _ _, hJ⟩

theorem CompProof.toMod {I : Impl} {m : module} {C : CompSpec} (P : CompProof I m C) :
    ∃ Q : ModProof I m (coreSpec C P.K), Q.J = coreJ C P.K P.J := by
  refine ⟨{ tys := P.tys, J := coreJ C P.K P.J, noImps := P.noImps, inst := P.inst, code := P.code, bootOk := P.bootOk, tysOk := P.tysOk,
            startWf := P.startWf, start := fun hz => ?_, exports := ?_, access := ?_ }, rfl⟩
  · refine wpa_mono ?_ (P.start hz)
    rintro z l ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, coreJ_init P.begins h4⟩
  · intro nm hnm
    obtain ⟨fa, t1, t2, h1, h2, h3⟩ := P.exports nm hnm
    refine ⟨fa, t1, t2, h1, h2, ?_⟩
    rintro s a args hw ⟨hf, hj⟩ hrq hargs
    obtain ⟨r, x, t, i, y, hr, hrx, hs⟩ := hrq
    have key : P.K.pre nm ((coreSpec C P.K).mayTrap a nm args) s args := by
      by_cases hm : (coreSpec C P.K).mayTrap a nm args
      · have h4 := (((hj r hr).sil P.begins hrx).call hs).2.1
        rwa [eq_true hm, ← eq_true (hm r x t i y hr hrx hs).1]
      · have : ∃ r x t i y, a r ∧ C.Run r [] x ∧ C.CStep x (some (.call t i nm args)) y ∧ ¬ trapOk C x.q := by
          refine Classical.byContradiction fun hc => hm ?_
          intro r x t i y h5 h6 h7
          refine ⟨Classical.byContradiction fun h8 => hc ⟨r, x, t, i, y, h5, h6, h7, h8⟩, ?_⟩
          exact (((hj r h5).sil P.begins h6).call h7).2.2.2.1
        obtain ⟨r, x, t, i, y, h5, h6, h7, h8⟩ := this
        have h4 := (((hj r h5).sil P.begins h6).call h7).2.1
        rwa [eq_false hm, ← eq_false h8]
    obtain ⟨n, Pre, Post, h4, h5, h6⟩ := h3 s args _ hw hf key hargs
    refine ⟨n, Pre, Post, h4, h5, fun s' vs hp => ?_⟩
    obtain ⟨h7, h8⟩ := h6 s' vs hp
    exact ⟨P.K.num h7, h8, coreJ_next P.begins hj h7⟩
  · rintro s a x s' ⟨hf, hj⟩ hw hn ⟨r, r', t, y, hr, hrr, hs⟩ ha
    have h1 := coreJ_acc P.begins hj ha
    rcases acc_kind hs with ⟨b, i, bs, rfl⟩ | h2
    · obtain ⟨h3, h4⟩ := memWrite_wf hw hn ha
      exact ⟨h3, h4, trivial, (hostAccess_funcs ha).trans hf, h1⟩
    · obtain rfl := h2 _ _ ha
      exact ⟨hw, hn, trivial, hf, h1⟩

/-- **컴포넌트의 최종 정리** -/
theorem compVerified {b : Bytes} {bl : List Nat} {m : module} {mt : moduletype} {C : CompSpec} {build : Build}
    (he : (Bytes.toList b).map (·.toNat) = bl) (hv : decodeModule bl = some m ∧ Module_ok m mt) (hl : linkTB mt m = true)
    (hM : ∀ I, Nonempty (CompProof I m C)) : Wasm.Verified b (compSpec C build) := by
  intro I
  subst he
  obtain ⟨hB, hu⟩ := decode_spec hv.1 (allB_bytes b)
  obtain ⟨P⟩ := hM I
  refine ⟨⟨m, hB⟩, fun m' hm => ?_⟩
  obtain rfl := hu m' hm
  refine ⟨⟨_, hv.2⟩, ⟨⟨⟨0, C.depth + 1, .none⟩, quietWorld⟩, ?_, observe_idle _ _⟩, ?_⟩
  · intro a ha
    simp only [compSpec, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · intro h ev hal; exact hal.elim
    · exact Nat.lt_succ_self C.depth
  · intro e he c hc
    have h1 := he _ (List.mem_cons_self ..)
    have h2 := he _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    obtain ⟨Q, hQ⟩ := P.toMod
    let M := Q.toSeqMod Q.noImps (linkT_of hv.2 hl)
    have hJ : ∀ mi a s, M.Inv mi a s → coreJ C P.K P.J a s := fun mi a s h => hQ ▸ h.2.2
    have hA := along_comp M P.begins hJ
    have hG := compHost_good M P.begins hJ h1
    simp only [compSpec, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact fun o ho t ht => (always_good M hA hG h2 o ho t ht).ok
    · exact noDiverge_good M hA hG h2

end Jeongbon.Assemble
