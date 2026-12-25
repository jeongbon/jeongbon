import Jeongbon.Logic.WSof
import Jeongbon.Logic.ThreadStep

/-!
# 불변식 만들기와 조용한 스텝 (무신뢰, design.md 8.6)

- `siw_create`: 스레드가 온전히 쥔 위치에 불변식을 새로 세운다. 스텝 없이 한다(고스트). 출처는 그 스레드의 마지막 스텝이다.
- `stepW_quiet`: 메모리 데이터 동작이 없는 스텝에서 앎을 얻거나 자원을 버린다(호출, 반환, trap, 준비 끝).
- `stepW_init`: 인스턴스화가 막 만든 공유 메모리를 통째로 갖는다.
-/

namespace Jeongbon.Logic.Conc
open Jeongbon.Wasm Jeongbon.Wasm.ScDrf Relaxed RA

theorem hbTo_lt {acts : Nat → Option (Actor × WAct)} {n j p : Nat} (h : HbTo acts n j p) : j < p :=
  hbMin_lt (h (upd acts n (some (.thread 0, ⟨none, none, 0, []⟩))) (fun i hi => by simp [upd, show i ≠ n by omega]) (by simp [upd]))

theorem lastOf_uniq {acts : Nat → Option (Actor × WAct)} {n p p' : Nat} {u : Option Nat} (h : LastOf acts n u p) (h' : LastOf acts n u p') : p = p' := by
  obtain ⟨h1, ⟨y, h2, h3⟩, h4⟩ := h
  obtain ⟨h1', ⟨y', h2', h3'⟩, h4'⟩ := h'
  rcases Nat.lt_trichotomy p p' with c | c | c
  · exact absurd h3' (h4 p' c h1' y' h2')
  · exact c
  · exact absurd h3 (h4' p c h1 y h2)

section

variable {G : Type} [RA G] {WS : (Nat → Option (Actor × WAct)) → Nat → World G → Prop}
  {acts : Nat → Option (Actor × WAct)} {n t : Nat} {rs : Option Nat → OwnR G} {W : World G}

/-- 불변식 `ι`를 등록한 세계 -/
def World.add (W : World G) (ι : Nat) (p : ILoc × Nat) (ri : SHeap) (gi : G) (ki : Know) : World G :=
  { reg := upd W.reg ι (some p), ri := upd W.ri ι ri, gi := upd W.gi ι gi, ki := upd W.ki ι ki, anc := W.anc }

/-- 칸들이 `h`에서 왔다: 값이 같다 -/
def FromH (h h' : SHeap) : Prop := ∀ a k q v, h' (a, k) = .own q v → ∃ q0, h (a, k) = .own q0 v

theorem fromH_none {h h' : SHeap} (hf : FromH h h') (hv : RA.valid h') {a k : Nat} (h0 : h (a, k) = .none) : h' (a, k) = .none := by
  cases hc : h' (a, k) with
  | none => rfl
  | own q v => obtain ⟨q0, h1⟩ := hf a k q v hc; rw [h0] at h1; cases h1
  | bad => have := hv (a, k); rw [hc] at this; exact this.elim

/-- **불변식 만들기** -/
theorem siw_create (hs : SIw WS acts n rs W) {p : Nat} (hL : LastOf acts n (some t) p) {ι : Nat} {y : ILoc}
    (hnew : W.reg ι = none) (hanc0 : W.anc ι = none) (hri0 : W.ri ι = RA.unit) (hgi0 : W.gi ι = RA.unit)
    {h' ri : SHeap} {ki : Know} {g' gi : G}
    (hfull : ∀ k, inY y k → ∃ v, (rs (some t)).heap (y.a, k) = .own 1 v)
    (hh : Upd (rs (some t)).heap (h' ⊙ ri)) (hg : Upd (rs (some t)).ghost (g' ⊙ gi))
    (hf1 : FromH (rs (some t)).heap h') (hf2 : FromH (rs (some t)).heap ri)
    (hy1 : ∀ k, inY y k → h' (y.a, k) = .none) (hy2 : ∀ k, inY y k → ri (y.a, k) = .none)
    (hki : ∀ ι' p, ki ι' = some p → (rs (some t)).know ι' = some p)
    (hini : ∀ j e x, p < j → j < n → trace acts j = some e → actAt (dataReg y.a) e = some x → ord? x ≠ some .INIT)
    (hws : WS acts n (W.add ι (y, p) ri gi ki)) :
    SIw WS acts n (setR rs (some t) ⟨h', upd (rs (some t)).know ι (some (y, p)), g'⟩) (W.add ι (y, p) ri gi ki) := by
  let W' := W.add ι (y, p) ri gi ki
  let r' : OwnR G := ⟨h', upd (rs (some t)).know ι (some (y, p)), g'⟩
  have hcomp : Compat2 (setR rs (some t) r') W' := by
    have := compat2_move (ι := ι) hs.compat (t := some t) (r' := r') (ri' := ri) (gi' := gi)
      (by rw [hri0, op_unit]; exact hh) (by rw [hgi0, op_unit]; exact hg)
    exact fun L M hL hM => this L M hL hM
  have hvh : RA.valid (rs (some t)).heap := compat2_h hs.compat (some t)
  have hvh2 : RA.valid (h' ⊙ ri) := by have := hh RA.unit (by rw [op_unit]; exact hvh); rwa [op_unit] at this
  have hv1 : RA.valid h' := RA.valid_op _ _ hvh2
  have hv2 : RA.valid ri := RA.valid_op_right _ _ hvh2
  have hshare : ∀ c, fr (h' c) + fr (ri c) ≤ fr ((rs (some t)).heap c) := by
    intro c
    have h1 := upd_fr hvh hh c
    have h2 : fr ((h' ⊙ ri) c) = fr (h' c) + fr (ri c) := fr_op (hvh2 c)
    grind
  have hregO : ∀ ι', ι' ≠ ι → W'.reg ι' = W.reg ι' := fun ι' h => by simp [W', World.add, upd, h]
  have hregI : W'.reg ι = some (y, p) := by simp [W', World.add, upd]
  have hregU : ∀ ι' q, W.reg ι' = some q → W'.reg ι' = some q := fun ι' q h => by
    rw [hregO ι' (fun e => by subst e; rw [hnew] at h; cases h)]; exact h
  have reachp : ∀ j, Reach acts n j (some t) → j = p ∨ HbTo acts n j p := by
    rintro j ⟨p', hl', h⟩; rw [lastOf_uniq hL hl']; exact h
  -- 새 위치에 대한 앞선 접근은 이 스레드의 마지막 스텝에 이른다
  have acc : ∀ j e x k, j < n → trace acts j = some e → actAt (dataReg y.a) e = some x → k ∈ range x → inY y k →
      ord? x ≠ some .INIT → j = p ∨ HbTo acts n j p := by
    intro j e x k hj he hx hk hin hi
    obtain ⟨v, hv⟩ := hfull k hin
    exact reachp j (hs.own t y.a k 1 v hv j e x hj he hx hk hi (.inr rfl))
  have hpn : p < n := hL.1
  have hanc : Anchor acts n y p p := by
    refine .inl ⟨rfl, fun j hpj hj ⟨e, x, k, he, hx, _, hk, hin⟩ => ?_⟩
    rcases acc j e x k hj he hx hk hin (hini j e x hpj hj he hx) with h | h
    · omega
    · have := hbTo_lt h; omega
  have rchO : ∀ {j ι'}, ι' ≠ ι → RchI acts n W j ι' → RchI acts n W' j ι' := by
    rintro j ι' hne (⟨y', c', h1, h2⟩ | h1)
    · exact .inl ⟨y', c', by rw [hregO ι' hne]; exact h1, h2⟩
    · exact .inr h1
  have hpl : ∀ ι' w, W'.anc ι' = some w → W'.reg ι' = none := fun ι' w hw => by
    have hw : W.anc ι' = some w := hw
    rw [hregO ι' (fun e => by rw [e, hanc0] at hw; cases hw)]; exact hs.pool ι' w hw
  have hriO : ∀ ι', ι' ≠ ι → W'.ri ι' = W.ri ι' := fun ι' h => by simp [W', World.add, upd, h]
  have hriI : W'.ri ι = ri := by simp [W', World.add, upd]
  have hkiO : ∀ ι', ι' ≠ ι → W'.ki ι' = W.ki ι' := fun ι' h => by simp [W', World.add, upd, h]
  have hkiI : W'.ki ι = ki := by simp [W', World.add, upd]
  have hset : ∀ u, u ≠ some t → setR rs (some t) r' u = rs u := fun u h => by simp [setR, h]
  have hsetI : setR rs (some t) r' (some t) = r' := by simp [setR]
  have hcov : Cov acts n (setR rs (some t) r') W' := by
    intro j eJ x a k hj he hx hk hi L M hLn hMn hLr hMr
    -- 새 불변식의 내용은 옛 주인 몫에 든다
    have hMo : ∀ ι' ∈ M.erase ι, ι' ≠ ι := fun ι' h1 e => by subst e; exact hMn.not_mem_erase h1
    have e1 : fsum (M.erase ι) (fun ι' => fr (W'.ri ι' (a, k))) = fsum (M.erase ι) (fun ι' => fr (W.ri ι' (a, k))) :=
      fsum_congr fun ι' h1 => by rw [hriO ι' (hMo ι' h1)]
    have hLo : ∀ u ∈ L.erase (some t), u ≠ some t := fun u h1 e => by subst e; exact hLn.not_mem_erase h1
    have e2 : fsum (L.erase (some t)) (fun u => fr ((setR rs (some t) r' u).heap (a, k))) = fsum (L.erase (some t)) (fun u => fr ((rs u).heap (a, k))) :=
      fsum_congr fun u h1 => by rw [hset u (hLo u h1)]
    have hs0 := hshare (a, k)
    have p1 := (fr_nonneg (hv1 (a, k))).1
    have p2 := (fr_nonneg (hv2 (a, k))).1
    have hMr' : ∀ ι' ∈ M.erase ι, ¬ RchI acts n W j ι' := fun ι' h1 h2 => hMr ι' (List.mem_of_mem_erase h1) (rchO (hMo ι' h1) h2)
    have eL : some t ∈ L → fsum L (fun u => fr ((setR rs (some t) r' u).heap (a, k))) =
        fr (h' (a, k)) + fsum (L.erase (some t)) (fun u => fr ((rs u).heap (a, k))) := fun h => by
      rw [fsum_erase h, e2, hsetI]
    have eL' : some t ∉ L → fsum L (fun u => fr ((setR rs (some t) r' u).heap (a, k))) = fsum L (fun u => fr ((rs u).heap (a, k))) := fun h => by
      rw [List.erase_of_not_mem h] at e2; exact e2
    have eM : ι ∈ M → fsum M (fun ι' => fr (W'.ri ι' (a, k))) = fr (ri (a, k)) + fsum (M.erase ι) (fun ι' => fr (W.ri ι' (a, k))) := fun h => by
      rw [fsum_erase h, e1, hriI]
    have eM' : ι ∉ M → fsum M (fun ι' => fr (W'.ri ι' (a, k))) = fsum M (fun ι' => fr (W.ri ι' (a, k))) := fun h => by
      rw [List.erase_of_not_mem h] at e1; exact e1
    by_cases hb : some t ∈ L ∨ ι ∈ M
    · have hnt : ¬ Reach acts n j (some t) := by
        rcases hb with h | h
        · exact hLr _ h
        · exact fun hr => hMr ι h (.inl ⟨y, p, hregI, p, hanc, reachp j hr⟩)
      have hc := hs.cov j eJ x a k hj he hx hk hi (some t :: L.erase (some t)) (M.erase ι)
        (List.nodup_cons.2 ⟨hLn.not_mem_erase, hLn.erase _⟩) (hMn.erase _)
        (fun u hu => by
          cases hu with
          | head => exact hnt
          | tail _ h => exact hLr u (List.mem_of_mem_erase h)) hMr'
      simp only [frS, fsum_cons] at hc ⊢
      by_cases h1 : some t ∈ L <;> by_cases h2 : ι ∈ M
      · rw [eL h1, eM h2]; exact ⟨by grind, fun hw => by have := hc.2 hw; grind⟩
      · rw [eL h1, eM' h2]; rw [List.erase_of_not_mem h2] at hc; exact ⟨by grind, fun hw => by have := hc.2 hw; grind⟩
      · rw [eL' h1, eM h2]; rw [List.erase_of_not_mem h1] at hc; exact ⟨by grind, fun hw => by have := hc.2 hw; grind⟩
      · exact absurd hb (by simp [h1, h2])
    · have h1 : some t ∉ L := fun h => hb (.inl h)
      have h2 : ι ∉ M := fun h => hb (.inr h)
      have hc := hs.cov j eJ x a k hj he hx hk hi L M hLn hMn hLr (by rw [List.erase_of_not_mem h2] at hMr'; exact hMr')
      simp only [frS] at hc ⊢
      rw [eL' h1, eM' h2]; exact hc
  have oldY : ∀ {ι2 y2 c2 k}, W.reg ι2 = some (y2, c2) → inY y2 k → ¬ (y2.a = y.a ∧ inY y k) := by
    rintro ι2 y2 c2 k h1 h2 ⟨h3, h4⟩
    obtain ⟨v, hv⟩ := hfull k h4
    have := (hs.excl ι2 y2 c2 h1 k h2).1 (some t)
    rw [h3, hv] at this; cases this
  refine ⟨hs.none, hs.lenOk, hcomp, own_of_cov hcov hcomp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hcov, hws, hpl⟩
  · -- know
    intro u ι' q hk
    by_cases hu : u = some t
    · subst hu
      rw [hsetI] at hk
      change upd (rs (some t)).know ι (some (y, p)) ι' = some q at hk
      by_cases hι : ι' = ι
      · subst hι; simp [upd] at hk; subst hk
        exact ⟨hregI, p, hL, .inl rfl⟩
      · simp only [upd, hι, ite_false] at hk
        obtain ⟨h1, h2⟩ := hs.know _ ι' q hk
        exact ⟨hregU ι' q h1, h2⟩
    · rw [hset u hu] at hk
      obtain ⟨h1, h2⟩ := hs.know _ ι' q hk
      exact ⟨hregU ι' q h1, h2⟩
  · -- atom
    intro ι' y' c' hreg
    refine ⟨?_, ownInv_of_cov hcov hcomp hreg (hpl ι'), ?_⟩
    · by_cases hι : ι' = ι
      · subst hι; rw [hregI] at hreg; cases hreg
        refine ⟨hpn, fun j e x hj he hx ⟨k, hk, hin⟩ => ?_⟩
        by_cases hi : ord? x = some .INIT
        · exact .inr (.inr (.inr hi))
        · rcases acc j e x k hj he hx hk hin hi with h | h
          · exact .inr (.inl h)
          · exact .inr (.inr (.inl h))
      · rw [hregO ι' hι] at hreg; exact (hs.atom ι' y' c' hreg).1
    · intro ι2 q hk
      by_cases hι : ι' = ι
      · subst hι; rw [hregI] at hreg; cases hreg
        rw [hkiI] at hk
        obtain ⟨h1, h2⟩ := hs.know _ ι2 q (hki ι2 q hk)
        exact ⟨hregU ι2 q h1, p, hanc, reachp _ h2⟩
      · rw [hregO ι' hι] at hreg; rw [hkiO ι' hι] at hk
        obtain ⟨h1, h2⟩ := (hs.atom ι' y' c' hreg).2.2 ι2 q hk
        exact ⟨hregU ι2 q h1, h2⟩
  · -- excl
    intro ι' y' c' hreg k hin
    by_cases hι : ι' = ι
    · subst hι; rw [hregI] at hreg; cases hreg
      obtain ⟨v, hv⟩ := hfull k hin
      refine ⟨fun u => ?_, fun ι2 => ?_⟩
      · by_cases hu : u = some t
        · subst hu; rw [hsetI]; exact hy1 k hin
        · rw [hset u hu]; exact none_of_full hs hu hv
      · by_cases h2 : ι2 = ι'
        · subst h2; rw [hriI]; exact hy2 k hin
        · rw [hriO ι2 h2]
          cases hc : W.ri ι2 (y.a, k) with
          | none => rfl
          | own q v' =>
            have := cellPair (compat2_hi hs.compat (some t) ι2) hv hc
            grind
          | bad =>
            have := compat2_i hs.compat ι2 (y.a, k)
            rw [hc] at this; exact this.elim
    · rw [hregO ι' hι] at hreg
      obtain ⟨h1, h2⟩ := hs.excl ι' y' c' hreg k hin
      refine ⟨fun u => ?_, fun ι2 => ?_⟩
      · by_cases hu : u = some t
        · subst hu; rw [hsetI]; exact fromH_none hf1 hv1 (h1 _)
        · rw [hset u hu]; exact h1 u
      · by_cases h3 : ι2 = ι
        · subst h3; rw [hriI]; exact fromH_none hf2 hv2 (h1 _)
        · rw [hriO ι2 h3]; exact h2 ι2
  · -- disj
    intro ι1 ι2 y1 y2 c1 c2 h1 h2 ha ⟨k, hk1, hk2⟩
    by_cases e1 : ι1 = ι <;> by_cases e2 : ι2 = ι
    · subst e1; subst e2; rw [hregI] at h1 h2; cases h1; cases h2; rfl
    · subst e1; rw [hregI] at h1; cases h1; rw [hregO _ e2] at h2
      exact absurd ⟨ha.symm, hk1⟩ (oldY h2 hk2)
    · subst e2; rw [hregI] at h2; cases h2; rw [hregO _ e1] at h1
      exact absurd ⟨ha, hk2⟩ (oldY h1 hk1)
    · rw [hregO _ e1] at h1; rw [hregO _ e2] at h2
      exact hs.disj ι1 ι2 y1 y2 c1 c2 h1 h2 ha ⟨k, hk1, hk2⟩
  · -- inited
    intro ι' y' c' hreg k hin
    by_cases hι : ι' = ι
    · subst hι; rw [hregI] at hreg; cases hreg
      obtain ⟨v, hv⟩ := hfull k hin
      obtain ⟨j, -, -, ⟨hj, hw, -⟩, -⟩ := hs.agree (some t) y.a k 1 v hv
      exact ⟨j, hj, hw⟩
    · rw [hregO ι' hι] at hreg; exact hs.inited ι' y' c' hreg k hin
  · -- agree
    intro u a k q v hq
    by_cases hu : u = some t
    · subst hu; rw [hsetI] at hq
      obtain ⟨q0, h0⟩ := hf1 a k q v hq
      exact hs.agree _ a k q0 v h0
    · rw [hset u hu] at hq; exact hs.agree u a k q v hq
  · -- agreeI
    intro ι' a k q v hq
    by_cases hι : ι' = ι
    · subst hι; rw [hriI] at hq
      obtain ⟨q0, h0⟩ := hf2 a k q v hq
      exact hs.agree _ a k q0 v h0
    · rw [hriO ι' hι] at hq; exact hs.agreeI ι' a k q v hq

end

end Jeongbon.Logic.Conc
