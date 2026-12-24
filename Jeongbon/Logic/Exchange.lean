import Jeongbon.Logic.Move
import Jeongbon.Logic.Lift

/-!
# 불변식과 교환하는 원자 스텝 (무신뢰, design.md 8.6·8.9)

주인 `t`가 아는 불변식 `ι`(위치 `y`)에 정확히 순차 일관으로 접근하면서, 자기 자원과 `ι`의 내용을
맞바꾸는 스텝(락 획득·해제, 채널 칸 넣기·꺼내기, 신호 올리기)의 `StepW`를 한 번에 낸다(`stepW_exchange`).

- 쓰는 바이트는 `y` 안뿐이다.
- 새 주인 칸과 새 내용 칸은 옛 주인 칸이나(값 그대로, 권한은 줄기만) 연 `ι`의 내용에서 온다.
  `y`를 쓰지 않는(읽기만 하는) 스텝은 내용을 줄이기만 한다.
- 주인 칸 + 내용 칸, 주인 고스트 + 내용 고스트의 합은 프레임 보존 갱신으로 바뀐다(`compat2_move`).
  그래서 몫이 보존된다(`upd_fr`). `ι`를 읽지 않고 쓰기만 하면 옛 내용은 비어 있어야 한다.
- `y`에는 다른 불변식이 없다.
규칙 쪽에 남는 것은 세계 해석 `WS`(불변식의 뜻)뿐이다.
-/

namespace Jeongbon.Logic.Conc

open Jeongbon.Wasm Jeongbon.Wasm.ScDrf Relaxed RA

variable {G : Type} [RA G] {WS : (Nat → Option (Actor × WAct)) → Nat → World G → Prop}
  {acts : Nat → Option (Actor × WAct)} {n t : Nat} {rs : Option Nat → OwnR G} {W : World G}
  {yy : Actor × WAct} {e : Relaxed.Event}

/-- 불변식 `ι`의 내용만 바꾼 세계 -/
def World.swap (W : World G) (ι : Nat) (ri' : SHeap) (gi' : G) (ki' : Know) : World G :=
  { W with ri := upd W.ri ι ri', gi := upd W.gi ι gi', ki := upd W.ki ι ki' }

/-- 칸의 값이 옛 주인 칸이나 연 불변식 내용의 값이다 (몫은 `cons`가 따로 묶는다) -/
def FromTI (rs : Option Nat → OwnR G) (W : World G) (t ι : Nat) (op : Prop) (h : SHeap) : Prop :=
  ∀ a k q v, h (a, k) = .own q v →
    (∃ q0, (rs (some t)).heap (a, k) = .own q0 v) ∨ (op ∧ ∃ q0, W.ri ι (a, k) = .own q0 v)

theorem fromTI_none (hs : SIw WS acts n rs W) {ι ι2 c2 : Nat} {op : Prop} {h : SHeap} {y2 : ILoc}
    (hf : FromTI rs W t ι op h) (hreg2 : W.reg ι2 = some (y2, c2)) {k : Nat} (hin : inY y2 k)
    (hv : RA.valid h) : h (y2.a, k) = .none := by
  obtain ⟨h1, h2⟩ := hs.excl ι2 y2 c2 hreg2 k hin
  cases hc : h (y2.a, k) with
  | none => rfl
  | own q v =>
    rcases hf _ _ q v hc with ⟨q0, hq0⟩ | ⟨-, q0, hq0⟩
    · rw [h1] at hq0; cases hq0
    · rw [h2] at hq0; cases hq0
  | bad => have := hv (y2.a, k); rw [hc] at this; exact this.elim

/-- **교환 스텝** -/
theorem stepW_exchange (hs : SIw WS acts n rs W) (hA : StepA acts n t rs W yy e)
    {ι c : Nat} {y : ILoc} (hreg : W.reg ι = some (y, c)) (hkn : (rs (some t)).know ι = some (y, c))
    (hwr : ∀ a x0 k, actAt (dataReg a) e = some x0 → k ∈ range x0 → writing x0 → a = y.a ∧ inY y k)
    (huniq : ∀ ι' y' c', W.reg ι' = some (y', c') → y'.a = y.a → (∃ k, inY y k ∧ inY y' k) → ι' = ι)
    {r' : OwnR G} {ri' : SHeap} {gi' : G} {ki' : Know}
    (hH : FromTI rs W t ι (Opens rs W t e ι) r'.heap)
    (hI : FromTI rs W t ι (Opens rs W t e ι) ri')
    (hK : ∀ ι' p, r'.know ι' = some p → (rs (some t)).know ι' = some p ∨ (Opens rs W t e ι ∧ W.ki ι ι' = some p))
    (hKI : ∀ ι' p, ki' ι' = some p → (rs (some t)).know ι' = some p ∨ (Opens rs W t e ι ∧ W.ki ι ι' = some p))
    (hshr : ¬ WritesY (upd acts n (some yy)) y n →
      (∀ a k q v, ri' (a, k) = .own q v → ∃ q0, W.ri ι (a, k) = .own q0 v ∧ q ≤ q0) ∧
      ∀ ι' p, ki' ι' = some p → W.ki ι ι' = some p)
    (hemp : ¬ Opens rs W t e ι → ∀ c, W.ri ι c = .none)
    (hh : Upd ((rs (some t)).heap ⊙ W.ri ι) (r'.heap ⊙ ri'))
    (hg : Upd ((rs (some t)).ghost ⊙ W.gi ι) (r'.ghost ⊙ gi'))
    (hws : WS (upd acts n (some yy)) (n + 1) (W.swap ι ri' gi' ki')) :
    StepW WS acts n t rs W yy e none r' (W.swap ι ri' gi' ki') := by
  let W' : World G := W.swap ι ri' gi' ki'
  have hcomp0 := compat2_move hs.compat (t := some t) hh hg
  have hcomp : Compat2 (setR rs (some t) r') W' := fun L M hL hM => hcomp0 L M hL hM
  have hvH : RA.valid r'.heap := by
    have := compat2_h hcomp (some t); simpa [setR] using this
  have hvI : RA.valid ri' := by
    have := compat2_i hcomp ι; simpa [W', World.swap, upd] using this
  -- 이 스텝이 쓰지 않는 칸의 값은 남는다
  have keepMem : ∀ a k v, MemIs acts n a k v → (¬ (a = y.a ∧ inY y k)) →
      MemIs (upd acts n (some yy)) (n + 1) a k v := by
    intro a k v hm hny
    apply memIs_keep hm
    rintro ⟨e', he', x', hx', hw, hk⟩
    rw [hA.he] at he'; cases he'
    exact hny (hwr a x' k hx' hk hw)
  have notY : ∀ a k q v, ((rs (some t)).heap (a, k) = .own q v ∨ W.ri ι (a, k) = .own q v) →
      ¬ (a = y.a ∧ inY y k) := by
    rintro a k q v hc ⟨rfl, hin⟩
    obtain ⟨h1, h2⟩ := hs.excl ι y c hreg k hin
    rcases hc with hc | hc
    · rw [h1] at hc; cases hc
    · rw [h2] at hc; cases hc
  have memOf : ∀ a k q v, ((rs (some t)).heap (a, k) = .own q v ∨ W.ri ι (a, k) = .own q v) →
      MemIs (upd acts n (some yy)) (n + 1) a k v := by
    intro a k q v hc
    refine keepMem a k v ?_ (notY a k q v hc)
    rcases hc with hc | hc
    · exact hs.agree _ a k q v hc
    · exact hs.agreeI ι a k q v hc
  have ksrcOf : ∀ ι' p, ((rs (some t)).know ι' = some p ∨ (Opens rs W t e ι ∧ W.ki ι ι' = some p)) →
      KSrc acts yy rs W t n e none ι' p := by
    intro ι' p h
    rcases h with h | ⟨hop, h⟩
    · exact .inl h
    · exact .inr (.inl ⟨ι, hop, h⟩)
  -- `ι` 밖의 불변식은 이 스텝이 쓰지 않는다
  have notTch : ∀ ι', ι' ≠ ι → ¬ Tch (upd acts n (some yy)) n W W' ι' := by
    rintro ι' hne ⟨y', c', hreg', hw | hn⟩
    · obtain ⟨e', x', k, he', hx', hw', hk, hin⟩ := hw
      rw [hA.he] at he'; cases he'
      obtain ⟨ha, hiny⟩ := hwr _ x' k hx' hk hw'
      exact hne (huniq ι' y' c' hreg' ha ⟨k, hiny, hin⟩)
    · change W.reg ι' = some (y', c') at hreg'
      rw [hreg'] at hn; cases hn
  -- 몫 보존: 주인 몫 + `ι` 몫은 늘지 않는다
  have key : ∀ c, fr (r'.heap c) + fr (ri' c) ≤ fr ((rs (some t)).heap c) + fr (W.ri ι c) := by
    intro c
    have hvA : RA.valid ((rs (some t)).heap ⊙ W.ri ι) := compat2_hi hs.compat _ ι
    have hvB : RA.valid (r'.heap ⊙ ri') := by
      have := hh RA.unit (by rw [RA.op_unit]; exact hvA); rwa [RA.op_unit] at this
    have h1 := upd_fr hvA hh c
    have h2 : fr ((r'.heap ⊙ ri') c) = fr (r'.heap c) + fr (ri' c) := fr_op (hvB c)
    have h3 : fr (((rs (some t)).heap ⊙ W.ri ι) c) = fr ((rs (some t)).heap c) + fr (W.ri ι c) :=
      fr_op (hvA c)
    grind
  have consOf : ∀ a k (M : List Nat), M.Nodup →
      (∀ ι' ∈ M, Opens rs W t e ι' ∨ Tch (upd acts n (some yy)) n W W' ι') →
      ∃ Op : List Nat, Op.Nodup ∧ (∀ ι' ∈ Op, Opens rs W t e ι') ∧
        fr (r'.heap (a, k)) + fsum M (fun ι' => fr (W'.ri ι' (a, k))) ≤
          fr ((rs (some t)).heap (a, k)) + fsum Op (fun ι' => fr (W.ri ι' (a, k))) := by
    intro a k M hM hMo
    have hne : ∀ ι' ∈ M.erase ι, ι' ≠ ι := by
      intro ι' h1 heq; subst heq; exact hM.not_mem_erase h1
    have hop' : ∀ ι' ∈ M.erase ι, Opens rs W t e ι' := by
      intro ι' h1
      rcases hMo ι' (List.mem_of_mem_erase h1) with h2 | h2
      · exact h2
      · exact absurd h2 (notTch ι' (hne ι' h1))
    have e1 : fsum (M.erase ι) (fun ι' => fr (W'.ri ι' (a, k))) =
        fsum (M.erase ι) (fun ι' => fr (W.ri ι' (a, k))) :=
      fsum_congr fun ι' h1 => by simp [W', World.swap, upd, hne ι' h1]
    have hri0 := (fr_nonneg (hvI (a, k))).1
    have e2 : fsum M (fun ι' => fr (W'.ri ι' (a, k))) ≤
        fr (ri' (a, k)) + fsum (M.erase ι) (fun ι' => fr (W'.ri ι' (a, k))) := by
      by_cases hιM : ι ∈ M
      · rw [fsum_erase hιM]; simp [W', World.swap, upd]
      · rw [List.erase_of_not_mem hιM]; grind
    have hk := key (a, k)
    by_cases hop : Opens rs W t e ι
    · refine ⟨ι :: M.erase ι, List.nodup_cons.2 ⟨hM.not_mem_erase, hM.erase _⟩, ?_, ?_⟩
      · intro ι' h1
        cases h1 with
        | head => exact hop
        | tail _ h1 => exact hop' ι' h1
      · simp only [fsum_cons]; grind
    · refine ⟨M.erase ι, hM.erase _, hop', ?_⟩
      have : fr (W.ri ι (a, k)) = 0 := by rw [hemp hop (a, k)]; rfl
      grind
  refine StepW.mk hA.ho hA.he hA.acc hA.fresh hA.len (fun a k M h1 h2 => .inr (consOf a k M h1 h2)) (fun ι' p hp => ksrcOf ι' p (hK ι' p hp))
    (fun _ _ h => h) (fun _ _ h => .inl h) (fun _ _ h => by cases h) (fun _ _ h => by cases h)
    ?keep ?isrc ?excl hcomp ?val ?valI hws
  case keep =>
    intro ι' ht
    by_cases hι : ι' = ι
    · subst hι
      have hnw : ¬ WritesY (upd acts n (some yy)) y n := fun hw => ht ⟨y, c, hreg, .inl hw⟩
      obtain ⟨h1, h2⟩ := hshr hnw
      refine ⟨fun a k q v hq => ?_, fun ι'' p hp => ?_⟩
      · exact h1 a k q v (by simpa [W', World.swap, upd] using hq)
      · exact h2 ι'' p (by simpa [W', World.swap, upd] using hp)
    · refine ⟨fun a k q v hq => ⟨q, by simpa [W', World.swap, upd, hι] using hq, Rat.le_refl⟩, fun ι'' p hp => ?_⟩
      simpa [W', World.swap, upd, hι] using hp
  case isrc =>
    intro ι' ht
    by_cases hι : ι' = ι
    · subst hι
      exact fun ι'' p hp => ksrcOf ι'' p (hKI ι'' p (by simpa [W', World.swap, upd] using hp))
    · exact absurd ht (notTch ι' hι)
  case excl =>
    intro ι2 y2 c2 hreg2 k hin
    change W.reg ι2 = some (y2, c2) at hreg2
    refine ⟨fromTI_none hs hH hreg2 hin hvH, fun ι' => ?_⟩
    by_cases hι : ι' = ι
    · subst hι; simpa [W', World.swap, upd] using fromTI_none hs hI hreg2 hin hvI
    · simpa [W', World.swap, upd, hι] using (hs.excl ι2 y2 c2 hreg2 k hin).2 ι'
  case val =>
    intro a k q v hq
    rcases hH a k q v hq with ⟨q0, hq0⟩ | ⟨-, q0, hq0⟩
    · exact memOf a k q0 v (.inl hq0)
    · exact memOf a k q0 v (.inr hq0)
  case valI =>
    intro ι' ht a k q v hq
    by_cases hι : ι' = ι
    · subst hι
      rcases hI a k q v (by simpa [W', World.swap, upd] using hq) with ⟨q0, hq0⟩ | ⟨-, q0, hq0⟩
      · exact memOf a k q0 v (.inl hq0)
      · exact memOf a k q0 v (.inr hq0)
    · exact absurd ht (notTch ι' hι)

end Jeongbon.Logic.Conc
