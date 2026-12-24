import Jeongbon.Logic.SIInv

/-!
# 구체 상태 해석과 스텝 올리기 (무신뢰, design.md 8.6)

`SIg WS PS`: 세계 `W`가 있어 `SIw WS`가 서고, 지금 설정이 공유되지 않은 상태의 해석 `PS`를 만족한다.
`PS`는 공유되지 않은 상태(공유되지 않은 메모리, 전역, 테이블, 스택 밖 상태)의 칸 소유와 설정의 일치이고,
그 칸은 고스트 자원 `G`에 든다(주인의 스텝만 자기 칸을 바꾼다).

`safe_of_step`: 주인 `u`의 다음 스텝마다
- 접근 규율(`StepA`)을 지키고,
- SC이고 대기 큐가 맞으면 스텝 의무(`StepW`)와 `PS`를 세우고 계속 안전하면,
`u`는 한 스텝 더 안전하다. 명령어 규칙은 이 정리로 `Safe`에 오른다.
-/

namespace Jeongbon.Logic.Conc

open Jeongbon.Wasm Jeongbon.Wasm.ScDrf Relaxed

section

variable {I : Impl} (e : Env (sem I)) {G : Type} [RA G]
  (WS : (Nat → Option (Actor × WAct)) → Nat → World G → Prop)
  (PS : Cfg → (Option Nat → OwnR G) → World G → Prop)

/-- 구체 상태 해석 -/
def SIg (acts : Nat → Option (Actor × WAct)) (cfg : Nat → Cfg) (n : Nat) (rs : Option Nat → OwnR G) :
    Prop :=
  ∃ W, SIw WS acts n rs W ∧ PS (cfg n) rs W

variable {e WS PS}

/-- **스텝 올리기** -/
theorem safe_of_step {u k : Nat} {ws : List Activation} {r : OwnR G}
    (H : ∀ acts (cfg : Nat → Cfg) n rs W, SIw WS acts n rs W → PS (cfg n) rs W → rs (some u) = r →
      stk (some u) (cfg n) = ws →
      ∀ α x c', WStep I e.engine (cfg n) α x c' → owner α x = some u → HostOk e acts n α x →
        ∃ ev, StepA acts n u rs W (α, x) ev ∧
          (ScAt (upd acts n (some (α, x))) n → QueuesOk (upd acts n (some (α, x))) (n + 1) →
            ∃ cre r' W', StepW WS acts n u rs W (α, x) ev cre r' W' ∧ PS c' (setR rs (some u) r') W' ∧
              Safe e (SIg WS PS) (some u) k (stk (some u) c') r')) :
    Safe e (SIg WS PS) (some u) (k + 1) ws r := by
  intro acts cfg n rs ⟨W, hs, hp⟩ hr hw α x c' hst ho hh
  obtain ⟨ev, hA, hB⟩ := H acts cfg n rs W hs hp hr hw α x c' hst ho hh
  refine ⟨siw_race hs hA, fun hsc hq => ?_⟩
  obtain ⟨cre, r', W', hW, hp', hsafe⟩ := hB hsc hq
  refine ⟨r', ⟨W', (siw_step hs hW).2, ?_⟩, hsafe⟩
  simpa [upd] using hp'

end

/-! ## 공유 메모리 데이터를 건드리지 않는 스텝 -/

section silent

variable {G : Type} [RA G] {WS : (Nat → Option (Actor × WAct)) → Nat → World G → Prop}
  {acts : Nat → Option (Actor × WAct)} {n t : Nat} {rs : Option Nat → OwnR G} {W : World G}
  {yy : Actor × WAct} {e : Relaxed.Event}

/-- 공유 메모리 데이터 동작이 없는 스텝은 고스트만 바꾼다: 세계는 그대로, 칸과 앎도 그대로 -/
theorem stepW_silent (hs : SIw WS acts n rs W) (hA : StepA acts n t rs W yy e)
    (hnd : ∀ a, actAt (dataReg a) e = none) {g' : G}
    (hcomp : Compat2 (setR rs (some t) { rs (some t) with ghost := g' }) W)
    (hws : WS (upd acts n (some yy)) (n + 1) W) :
    StepW WS acts n t rs W yy e none { rs (some t) with ghost := g' } W := by
  have hnw : ∀ y, ¬ WritesY (upd acts n (some yy)) y n := by
    rintro y ⟨e', x', k, he', hx', -⟩
    rw [hA.he] at he'; cases he'
    rw [hnd] at hx'; cases hx'
  have hnt : ∀ ι, ¬ Tch (upd acts n (some yy)) n W W ι := by
    rintro ι ⟨y, c, hreg, hw | hn⟩
    · exact hnw y hw
    · rw [hreg] at hn; cases hn
  refine StepW.mk (hA.ho)
    (hA.he)
    (hA.acc)
    (hA.fresh)
    (hA.len)
    (fun a k M _ hM => .inr ⟨[], by simp, by simp, ?cons⟩)
    (fun ι p hp => .inl hp)
    (fun _ _ h => h)
    (fun _ _ h => .inl h)
    (fun _ _ h => by cases h)
    (fun _ _ h => by cases h)
    (fun ι _ => ⟨fun a k q v hq => ⟨q, hq, Rat.le_refl⟩, fun _ _ h => h⟩)
    (fun ι ht => absurd ht (hnt ι))
    (fun ι y c hreg k hin => ⟨(hs.excl ι y c hreg k hin).1 _, (hs.excl ι y c hreg k hin).2⟩)
    (hcomp)
    (fun a k q v hq => ?_)
    (fun ι ht => absurd ht (hnt ι))
    (hws)
  case cons =>
    have h0 : fsum M (fun ι => fr (W.ri ι (a, k))) = 0 := by
      refine fsum_zero fun ι hι => ?_
      exfalso
      rcases hM ι hι with ⟨y, c, b, -, -, hb, -⟩ | ht
      · rw [hnd] at hb; cases hb
      · exact hnt ι ht
    simp only [h0, fsum_nil]; grind
  apply memIs_keep (hs.agree _ a k q v hq)
  rintro ⟨e', he', x', hx', -⟩
  rw [hA.he] at he'; cases he'
  rw [hnd] at hx'; cases hx'

end silent

end Jeongbon.Logic.Conc
