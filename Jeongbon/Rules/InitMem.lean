import Jeongbon.Rules.Tab

/-!
# 자기 칸에만 하는 `memory.init` (무신뢰)

`Rules/Init.lean`의 규칙은 발자국에 제한이 없을 때의 것이다. 스레드는 공유 메모리에서 자기 칸만 만질 수 있으므로(design.md 8.12),
쓰는 칸이 발자국 안이라는 것만 요구하는 꼴을 따로 둔다. 새 스레드의 TLS 구역을 채우는 `__wasm_init_tls`가 이 규칙을 쓴다.
-/

namespace Jeongbon.Rules
open Jeongbon.Wasm Jeongbon.Logic

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]

/-- `memory.init` 전체. 쓰는 칸만 발자국 안이면 된다. -/
theorem wp_minit_run {R : Foot} {Φ : state → List instr → Prop} {x y : idx} {F : frame} {P : store → Prop}
    (hR : MayWrite R F.MODULE x P) (hx : idx.wf x) (hy : idx.wf y) :
    ∀ (n : Nat) {S : store} {vals : List val} {rest : List instr} {i j : Nat}, P S → (∀ k, k < n → R.acc (.mem (maddr F x) (some (i + k)) 1 true)) →
      state.wf (.«%;%» S F) → (∀ v ∈ vals, val.wf v) → WfL rest →
      i + n < 2 ^ 32 → j + n < 2 ^ 32 → i + n ≤ (mbytes (.«%;%» S F) x).length → j + n ≤ (segBytes (.«%;%» S F) y).length →
      WPK R Φ (memSet (.«%;%» S F) x i (((segBytes (.«%;%» S F) y).drop j).take n)) (vals.map val.to_instr ++ rest) →
      WPK R Φ (.«%;%» S F) (vals.map val.to_instr ++ [.CONST .I32 (uN.«%» i), .CONST .I32 (uN.«%» j), .CONST .I32 (uN.«%» n)] ++
        [.«MEMORY.INIT» x y] ++ rest) := by
  intro n
  induction n with
  | zero =>
    intro S vals rest i j hP hA hz hvals hrest hi hj h1 h2 hk
    obtain ⟨z, ez⟩ : ∃ z, z = state.«%;%» S F := ⟨_, rfl⟩
    rw [← ez] at hz h1 h2 hk ⊢
    have hz0 : memSet z x i (((segBytes z y).drop j).take 0) = z := by simpa using memSet_nil (by omega)
    rw [hz0] at hk
    refine wp_base hz (allVal_append.mpr ⟨allVal_map _, by simp [AllVal, isValI]⟩)
      (wfL_append.mpr ⟨wfL_vals hvals, by simp [WfL, instr.wf.CONST (u32wf _ (show i < 2 ^ 32 by omega)),
        instr.wf.CONST (u32wf _ (show j < 2 ^ 32 by omega)), instr.wf.CONST (u32wf _ (show 0 < 2 ^ 32 by decide))]⟩)
      rfl (by simp) (by simp) (instr.wf.«MEMORY.INIT» hx hy) hrest ?_ ?_
    · refine ⟨_, vals.map val.to_instr, ?_, hz, wfL_vals hvals⟩
      have := step_ctxt (is1 := []) hz hvals
        (by intro w hw; simp at hw
            rcases hw with rfl | rfl | rfl | rfl
            · exact instr.wf.CONST (u32wf _ (show i < 2 ^ 32 by omega))
            · exact instr.wf.CONST (u32wf _ (show j < 2 ^ 32 by omega))
            · exact instr.wf.CONST (u32wf _ (by decide))
            · exact instr.wf.«MEMORY.INIT» hx hy)
        (by simp) hz (by simp) (step_mi_zero hz (show i < 2 ^ 32 by omega) (show j < 2 ^ 32 by omega) hx hy
          (by omega) (by omega))
      simpa using this
    · intro W V2 z' l'' hV hb'
      obtain ⟨rfl, rfl, h⟩ := base_memory_init hV hb'
      have hW : vals.map val.to_instr = W := List.append_cancel_right hV
      subst hW
      rcases h with ⟨rfl, hc⟩ | ⟨-, rfl⟩ | ⟨k, bt, a', b', hk0, -⟩
      · simp [uval] at hc; omega
      · exact ⟨keep_refl _, by simpa using hk⟩
      · simp [uval] at hk0
  | succ k ih =>
    intro S vals rest i j hP hA hz hvals hrest hi hj h1 h2 hk
    obtain ⟨z, ez⟩ : ∃ z, z = state.«%;%» S F := ⟨_, rfl⟩
    rw [← ez] at hz h1 h2 hk ⊢
    obtain ⟨bt, hbt⟩ : ∃ bt, (segBytes z y)[j]? = some bt :=
      ⟨(segBytes z y)[j]'(by omega), List.getElem?_eq_getElem (by omega)⟩
    have hb256 : bval bt < 256 := data_bytes_lt hz bt (List.mem_of_getElem? hbt)
    have hwi : ∀ m, m < 2 ^ 32 → instr.wf (.CONST .I32 (uN.«%» m)) := fun m hm => instr.wf.CONST (u32wf _ hm)
    have hws : instr.wf (.STORE .I32 (some st8) x ma0) := instr.wf.STORE (by intro w hw; cases hw; exact st8_wf) hx ma0_wf
    refine wp_base hz (allVal_append.mpr ⟨allVal_map _, by simp [AllVal, isValI]⟩)
      (wfL_append.mpr ⟨wfL_vals hvals, by simp [WfL, hwi i (by omega), hwi j (by omega), hwi (k + 1) (by omega)]⟩)
      rfl (by simp) (by simp) (instr.wf.«MEMORY.INIT» hx hy) hrest ?_ ?_
    · refine ⟨_, vals.map val.to_instr ++ [.CONST .I32 (uN.«%» i), .CONST .I32 (uN.«%» (bval bt)),
        .STORE .I32 (some st8) x ma0, .CONST .I32 (uN.«%» (i + 1)), .CONST .I32 (uN.«%» (j + 1)),
        .CONST .I32 (uN.«%» k), .«MEMORY.INIT» x y], ?_, hz, ?_⟩
      · have := step_ctxt (is1 := []) hz hvals
          (by intro w hw; simp at hw
              rcases hw with rfl | rfl | rfl | rfl
              · exact hwi i (by omega)
              · exact hwi j (by omega)
              · exact hwi (k + 1) (by omega)
              · exact instr.wf.«MEMORY.INIT» hx hy)
          (by simp) hz
          (by intro w hw; simp at hw
              rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact hwi i (by omega)
              · exact hwi _ (by omega)
              · exact hws
              · exact hwi (i + 1) (by omega)
              · exact hwi (j + 1) (by omega)
              · exact hwi k (by omega)
              · exact instr.wf.«MEMORY.INIT» hx hy)
          (step_mi_succ hz (by omega) (by omega) hx hy (by omega) (by omega) hbt)
        simpa using this
      · refine wfL_append.mpr ⟨wfL_vals hvals, ?_⟩
        simp [WfL, hwi i (by omega), hwi _ (show bval bt < 2 ^ 32 by omega), hws, hwi (i + 1) (by omega),
          hwi (j + 1) (by omega), hwi k (by omega), instr.wf.«MEMORY.INIT» hx hy]
    · intro W V2 z' l'' hV hb'
      obtain ⟨rfl, hzz, h⟩ := base_memory_init hV hb'
      subst z'
      have hW : vals.map val.to_instr = W := List.append_cancel_right hV
      subst hW
      rcases h with ⟨rfl, hc⟩ | ⟨hc, -⟩ | ⟨k', bt', a', b', hk0, hbt', ha', hb'', rfl⟩
      · simp [uval] at hc; omega
      · simp [uval] at hc
      · simp only [uval, Nat.add_right_cancel_iff] at hk0
        subst hk0
        simp only [uval] at hbt'; rw [hbt] at hbt'; cases hbt'
        simp only [uval] at ha'
        obtain rfl := iadd1_inv (by omega) ha'
        obtain rfl := iadd1_inv (by omega) hb''
        refine ⟨keep_refl _, ?_⟩
        have em : ∀ e bs, memSet z x e bs = .«%;%» (smemSet S F.MODULE x e bs) F := fun _ _ => by rw [ez, memSet_mk]
        have hb1 : i + uval ma0.OFFSET + 1 ≤ (mbytes z x).length := by simp [uval]; omega
        have hbv : (byte.«%» (bval bt)) = bt := by cases bt; rfl
        have hz1 : state.wf (memSet z x i [bt]) := memSet_wf hz (by simpa using hb256) (by simp; omega)
        have hrest' : WfL ([.CONST .I32 (uN.«%» (i + 1)), .CONST .I32 (uN.«%» (j + 1)), .CONST .I32 (uN.«%» k)] ++
            [.«MEMORY.INIT» x y] ++ rest) := by
          simp [WfL, hwi (i + 1) (by omega), hwi (j + 1) (by omega), hwi k (by omega),
            instr.wf.«MEMORY.INIT» hx hy]
          exact hrest
        have hk' : WPK R Φ (memSet z x (i + uval ma0.OFFSET) [byte.«%» (bval bt)])
            (vals.map val.to_instr ++ ([.CONST .I32 (uN.«%» (i + 1)), .CONST .I32 (uN.«%» (j + 1)),
              .CONST .I32 (uN.«%» k)] ++ [.«MEMORY.INIT» x y] ++ rest)) := by
          simp only [uval, Nat.add_zero, hbv]
          rw [em] at hz1 ⊢
          have := ih (hR.step _ _ _ hP) (fun m hm => by have := hA (m + 1) (by omega); rwa [show i + (m + 1) = i + 1 + m by omega] at this) hz1 hvals hrest (i := i + 1) (j := j + 1) (by omega) (by omega) (by rw [← em]; simp; omega)
            (by rw [← em, segBytes_memSet]; omega) (by
              rw [← em, segBytes_memSet, memSet_cons (by simp; omega), ← take_drop_succ hbt]
              exact hk)
          simpa using this
        have key := wp_store8 hz hvals hrest' (by omega) hb256 hx ma0_wf hb1 (by rw [ez]; exact (show R.acc (.mem (maddr F x) (some (i + 0)) 1 true) from hA 0 (by omega))) (by rw [em, ez]; exact .inr (hR.keep _ _ _ hP)) hk'
        simp only [List.append_assoc, List.cons_append, List.nil_append] at key ⊢
        exact key

/-- 저장소 꼴 (엘라보레이터용) -/
theorem wp_minit_e {R : Foot} {Φ : state → List instr → Prop} {S : store} {F : frame} {P : store → Prop} {V rest : List instr} {x y : idx} {i j n : Nat}
    (hops : V.drop (V.length - 3) = [.CONST .I32 (uN.«%» i), .CONST .I32 (uN.«%» j), .CONST .I32 (uN.«%» n)])
    (hR : MayWrite R F.MODULE x P) (hP : P S) (hA : ∀ k, k < n → R.acc (.mem (maddr F x) (some (i + k)) 1 true))
    (hz : state.wf (.«%;%» S F)) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest) (hx : idx.wf x) (hy : idx.wf y)
    (hi : i + n < 2 ^ 32) (hj : j + n < 2 ^ 32)
    (h1 : i + n ≤ (smbytes S F.MODULE x).length) (h2 : j + n ≤ (sdbytes S F.MODULE y).length)
    (hk : state.wf (.«%;%» (smemSet S F.MODULE x i (((sdbytes S F.MODULE y).drop j).take n)) F) →
      WPK R Φ (.«%;%» (smemSet S F.MODULE x i (((sdbytes S F.MODULE y).drop j).take n)) F) (V.take (V.length - 3) ++ rest)) :
    WPK R Φ (.«%;%» S F) (V ++ [.«MEMORY.INIT» x y] ++ rest) := by
  simp only [← segBytes_mk] at h2 hk
  have e := Jeongbon.Elab.take_drop_eq hops
  have hVa' : AllVal (V.take (V.length - 3)) := fun v hv => hVa v (List.mem_of_mem_take hv)
  obtain ⟨vals, e2, hvals⟩ := vals_of_allVal hVa' (Jeongbon.Elab.wfL_take hV _)
  rw [e2] at e hk; rw [e]
  have hz' : state.wf (memSet (.«%;%» S F) x i (((segBytes (.«%;%» S F) y).drop j).take n)) := by
    refine memSet_wf hz (fun b hb => data_bytes_lt hz b (List.mem_of_mem_drop (List.mem_of_mem_take hb))) (by simp; omega)
  exact wp_minit_run hR hx hy n hP hA hz hvals hrest hi hj (by simpa [mbytes_mk] using h1) h2 (by rw [memSet_mk] at hz' ⊢; exact hk hz')

theorem filB_zero (n : Nat) : filB 0 n = leb n 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [filB, List.replicate_succ]; simp only [filB] at ih; rw [ih]; rfl

/-- 0으로 채운 곳을 읽으면 0 -/
theorem sld_fill {S : store} {m : moduleinst} {x : idx} {ea n e : Nat} (k : Nat) (h1 : ea ≤ e) (h2 : e + k ≤ ea + n)
    (h : ea + n ≤ (smbytes S m x).length) : sld k (smemSet S m x ea (filB 0 n)) m x e = 0 := by
  rw [filB_zero, sld_set_in k n (e - ea) (by omega) (by omega) h]; simp

end
end Jeongbon.Rules
