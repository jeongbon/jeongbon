import PerThreadEx.Fn.__wasm_init_memory.Body
import PerThreadEx.Inv
import Jeongbon.Elab.ParInit

/-! 
# 시작 함수의 앞부분: 데이터를 채운다

- `first`: 첫 인스턴스. 메모리는 모두 자기 것이고 깃발이 0이라 TLS의 처음 값과 0을 채우고 깃발을 2로 세운다.
- `later`: 나중 인스턴스. 깃발이 2인 것을 보고 아무것도 하지 않는다.
 -/

namespace PerThreadEx.Fn.__wasm_init_memory
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Logic.Conc Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib Jeongbon.Assemble

-- 두 정리를 나란히 정교화하면 멈출 자리(`stopsRef`)가 섞인다
set_option Elab.async false

set_option maxHeartbeats 0 in
theorem first {I : Impl} {K busy} {m : moduleinst} {Fs} (ι : Ix) (hm0 : ι.mem 0 = x0) (hg0 : ι.g 0 = .«%» 1) (hd0 : ι.data 0 = .«%» 0)
    {Φ c r} {S : store} {f0 : frame} {E : Cx} {dq : Nat} (hE : CxFits E dq perthread.depth) (hd : 1 ≤ dq) (hf0 : frame.wf f0) (hz : state.wf (.«%;%» S ⟨[], m⟩))
    (h : initC1 m Fs [] c r S fun c' r' S' vs => TW perthread I K busy False Φ c' r' (.«%;%» S' f0) (plug E (vs.map val.to_instr))) :
    TW perthread I K busy False Φ c r (.«%;%» S f0) (plug E [.«FRAME_%{%}%» 0 ⟨[], m⟩ [.«LABEL_%{%}%» 0 [] (body ι)]]) := by
  obtain ⟨-, rfl, hπ, hEv, h0, hk⟩ := h
  obtain ⟨⟨hw, hmem, hsh, hlen, hfs⟩, hseg, ⟨v1, hg1⟩, ⟨v0, hg0'⟩, hnd⟩ := id hEv
  have hs2 : (sdbytes S m (.«%» 0)).length = 8 := by rw [hseg]; rfl
  have hπ' : ∀ k, r.π (0, k) = some 1 := hπ
  unfold i32v at *
  unfold body; simp only [hm0, hg0, hd0]
  tw_go
  tw_land
  tw_own_step
  try (case hπ => exact fun i _ => hπ' i)
  case no => exact fun h => absurd h0 h
  intro hz1
  tw_go
  tw_land
  tw_own_step
  try (case hπ => exact fun i _ => hπ' i)
  intro hz2
  tw_go
  tw_land
  tw_own_step
  try case hπ => exact fun i _ => hπ' i
  intro j hj
  tw_go
  tw_end
  rename_i hw9
  rw [sdbytes_sgSet, sdbytes_smemSet, hseg, show List.take 8 seg = leb 8 34359738370 from by decide] at hw9 ⊢
  change TW perthread I K busy False Φ none r _ _
  -- 단계마다 환경을 옮긴다
  have a1 : Env m Fs (smemSet S m x0 68692 (leb 4 1)) := hEv.set (store_of_wf hz1)
  have g1 : ∀ v, sgval (sgSet (smemSet S m x0 68692 (leb 4 1)) m (.«%» 1) v) m (.«%» 1) = some v := fun v => sgval_sgSet_same (by rw [sgval_smemSet, hg1]; rfl)
  have g0 : ∀ v, sgval (sgSet (smemSet S m x0 68692 (leb 4 1)) m (.«%» 1) v) m (.«%» 0) = sgval S m (.«%» 0) := fun v => by
    rw [sgval_sgSet_ne hnd (by decide), sgval_smemSet]
  have hL : ∀ v, (smbytes (sgSet (smemSet S m x0 68692 (leb 4 1)) m (.«%» 1) v) m x0).length = 131072 := fun v => by
    simp only [len_sgSet, len_smemSet', hlen]
  generalize hs3 : sgSet (smemSet S m x0 68692 (leb 4 1)) m (.«%» 1) (.CONST .I32 (.«%» 65536)) = S3 at *
  have a3 : Env m Fs S3 := by
    subst hs3
    exact a1.glob0 (store_of_wf (by assumption)) sgSet_mems (sgSet_FUNCS ..) sgSet_datas ⟨_, g1 _⟩ ⟨_, (g0 _).trans hg0'⟩
  have l3 : (smbytes S3 m x0).length = 131072 := a3.ev.len
  have s4 : Shr (smemSet S3 m x0 65536 (leb 8 34359738370)) 0 := (shr_virt (virt_smemSet a3.ev.mem a3.ev.sh)).2 a3.ev.sh
  have s5 : Shr (smemSet (smemSet S3 m x0 65536 (leb 8 34359738370)) m x0 65552 (filB 0 3140)) 0 := (shr_virt (virt_smemSet a3.ev.mem s4)).2 s4
  have a9 := a3.virt (virt_trans (virt_smemSet a3.ev.mem a3.ev.sh) (virt_trans (virt_smemSet a3.ev.mem s4) (virt_smemSet a3.ev.mem s5))) hw9
  have l4 : ∀ {ea bs}, (smbytes (smemSet S3 m x0 ea bs) m x0).length = 131072 := by intro ea bs; rw [len_smemSet', l3]
  have l5 : ∀ {ea bs ea' bs'}, (smbytes (smemSet (smemSet S3 m x0 ea bs) m x0 ea' bs') m x0).length = 131072 := by intro _ _ _ _; rw [len_smemSet', l4]
  have lf : (filB 0 3140).length = 3140 := List.length_replicate
  have ll : ∀ k v, (leb k v).length = k := leb_length
  refine hk _ a9 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [sgval_smemSet]; rw [← hs3]; exact g0 _
  · simp only [sgval_smemSet]; rw [← hs3]; exact g1 _
  · rw [sld32_set_disj (by rw [l5, ll]; omega) (by omega), sld32_set_disj (by rw [l4, lf]; omega) (by omega), ← sld_four, sld_set_in 4 8 0 rfl (by decide) (by omega)]
  · rw [sld32_set_disj (by rw [l5, ll]; omega) (by omega), sld32_set_disj (by rw [l4, lf]; omega) (by omega), ← sld_four, sld_set_in 4 8 4 rfl (by decide) (by omega)]
  · rw [sld32_set_disj (by rw [l5, ll]; omega) (by omega), ← sld_four]; exact sld_fill 4 (by omega) (by omega) (by rw [l4]; omega)
  · rw [sld32_set_disj (by rw [l5, ll]; omega) (by omega), ← sld_four]; exact sld_fill 4 (by omega) (by omega) (by rw [l4]; omega)
  · exact sld32_set_same (by decide) (by rw [l5]; omega)

set_option maxHeartbeats 0 in
theorem later {I : Impl} {cb : Nat} {m : moduleinst} {Fs} (ι : Ix) (hm0 : ι.mem 0 = x0) (hg0 : ι.g 0 = .«%» 1) (hd0 : ι.data 0 = .«%» 0)
    {Φ c r} {S : store} {f0 : frame} {E : Cx} {dq : Nat} (hE : CxFits E dq perthread.depth) (hd : 1 ≤ dq) (hf0 : frame.wf f0) (hz : state.wf (.«%;%» S ⟨[], m⟩))
    (h : initC2 m Fs cb [] c r S fun c' r' S' vs => TW perthread I K busy False Φ c' r' (.«%;%» S' f0) (plug E (vs.map val.to_instr))) :
    TW perthread I K busy False Φ c r (.«%;%» S f0) (plug E [.«FRAME_%{%}%» 0 ⟨[], m⟩ [.«LABEL_%{%}%» 0 [] (body ι)]]) := by
  obtain ⟨-, rfl, hN, hEv, hk⟩ := h
  obtain ⟨⟨hw, hmem, hsh, hlen, hfs⟩, -⟩ := id hEv
  have hkn := hN.k2
  unfold body; simp only [hm0, hg0, hd0]
  tw_go
  tw_land
  tw_shared cell2
  case πy => exact fun _ _ => hN.π _
  case πs => intro a k q h; rw [hN.π] at h; cases h
  intro S1 w u hR hw hz1 hV hO hl1 hsh1
  obtain ⟨rfl, rfl⟩ := hR
  refine ⟨none, r.st, .inl ⟨rfl, rfl⟩, ⟨rfl, by simp⟩, ?_⟩
  tw_go
  tw_end
  exact hk _ (hEv.virt hV (by assumption)) hV

end PerThreadEx.Fn.__wasm_init_memory
