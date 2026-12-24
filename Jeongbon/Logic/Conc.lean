import Jeongbon.Logic.ScDrfProof

/-!
# 동시 실행의 조립 정리 (무신뢰, design.md 8.6 "적합성 정리")

스텝마다 주인이 있다: 스레드 번호 `t`. 스레드 `t`의 스텝, 스레드 `t`에 export 호출을 넣거나
import 결과를 돌려주는 호스트 스텝, 그리고 그 밖의 호스트 `t`의 스텝(인스턴스화, 상태 접근, 끝내기)이다.
주인은 늘 그 스텝의 `agents`에 들고, 스텝은 주인의 스택만 바꾼다. (`none`은 쓰이지 않는 자리다.)
주인마다 자원 하나를 쥐고, 상태 해석 `SI`가 기록과 모든 주인의 자원을 묶는다.

`Safe u k ws r`: 주인 `u`가 지역 상태(스택) `ws`와 자원 `r`로 `k` 스텝 동안 안전하다.
`SI`가 성립하는 어떤 기록에서든 `u`의 다음 스텝은 앞선 스텝과 레이스가 없고, 그 스텝이 SC면
`u`의 자원만 바꿔 `SI`를 다시 세운다. 다른 주인의 자원은 손대지 않으므로 스레드마다 따로 증명한다.

조립 정리(`adequacy`): 처음에 `SI`가 서고 모든 주인이 `N` 스텝 안전하면, 길이 `N` 이하의
모든 SC 앞부분에 레이스가 없고(SC-DRF의 가정), 마지막 스텝 앞의 모든 자리에서 `SI`가 선다.
-/

namespace Jeongbon.Logic.Conc

open Jeongbon.Wasm Jeongbon.Wasm.ScDrf Relaxed

/-- 스텝의 주인 -/
def owner : Actor → WAct → Option Nat
  | .thread t, _ => some t
  | .host h, x => match x.ev with
    | some (.call t _ _ _) => some t
    | some (.callRef t _ _) => some t
    | some (.importRet t _) => some t
    | some (.importExn t _ _) => some t
    | _ => some h

/-- 주인의 지역 상태 -/
def stk : Option Nat → Cfg → List Activation
  | some t, c => c.stacks t
  | none, _ => []

/-- 스텝은 자기 주인의 스택만 바꾼다 -/
theorem step_local {I : Impl} {eb : EngineBounds} {c c' : Cfg} {α : Actor} {x : WAct}
    (h : WStep I eb c α x c') (u : Nat) (hu : owner α x ≠ some u) : c'.stacks u = c.stacks u := by
  cases h <;> simp_all [owner, Cfg.setTop, Cfg.pop, Cfg.setPhase, Cfg.learn, upd] <;> intro h <;> subst h <;> simp_all

theorem stk_local {I : Impl} {eb : EngineBounds} {c c' : Cfg} {α : Actor} {x : WAct}
    (h : WStep I eb c α x c') (u : Option Nat) (hu : owner α x ≠ u) : stk u c' = stk u c := by
  cases u with
  | none => rfl
  | some u => exact step_local h u hu

/-- 새 스텝 `n`이 앞선 스텝과 레이스하지 않는다 -/
def NoRaceAt (acts : Nat → Option (Actor × WAct)) (n : Nat) : Prop := ∀ r j, ¬ Race acts r j n

/-- 대기 큐 사건들이 공식 규칙을 통과하는 목록의 앞부분이다 -/
def QueuesOk (acts : Nat → Option (Actor × WAct)) (n : Nat) : Prop :=
  ∀ r k, ∃ rest, suspensionsconsistentwith r k (suspensions (trace acts) r k n ++ rest) []

/-- 지금까지의 외부 사건 -/
def history (acts : Nat → Option (Actor × WAct)) (n : Nat) : List Ev :=
  (List.range n).filterMap fun j => (acts j).bind (·.2.ev)

/-- 주인 하나의 자원만 바꾼다 -/
def setR {Res : Type} (rs : Option Nat → Res) (u : Option Nat) (r : Res) : Option Nat → Res :=
  fun v => if v = u then r else rs v

section

variable {I : Impl} (e : Env (sem I)) {Res : Type}
  (SI : (Nat → Option (Actor × WAct)) → (Nat → Cfg) → Nat → (Option Nat → Res) → Prop)

/-- 호스트 스텝은 바깥이 허락한 외부 사건이다 -/
def HostOk (acts : Nat → Option (Actor × WAct)) (n : Nat) (α : Actor) (x : WAct) : Prop :=
  ∀ h, α = .host h → ∃ ev, x.ev = some ev ∧ e.world.allows (history acts n) ev

/-- 주인 `u`가 `k` 스텝 동안 안전하다 -/
def Safe (u : Option Nat) : Nat → List Activation → Res → Prop
  | 0, _, _ => True
  | k + 1, ws, r => ∀ acts cfg n rs, SI acts cfg n rs → rs u = r → stk u (cfg n) = ws →
      ∀ α x c', WStep I e.engine (cfg n) α x c' → owner α x = u → HostOk e acts n α x →
        NoRaceAt (upd acts n (some (α, x))) n ∧
        (ScAt (upd acts n (some (α, x))) n → QueuesOk (upd acts n (some (α, x))) (n + 1) →
          ∃ r', SI (upd acts n (some (α, x))) (upd cfg (n + 1) c') (n + 1) (setR rs u r') ∧
            Safe u k (stk u c') r')

theorem Safe.mono {u : Option Nat} {k : Nat} {ws : List Activation} {r : Res}
    (h : Safe e SI u (k + 1) ws r) : Safe e SI u k ws r := by
  induction k generalizing ws r with
  | zero => trivial
  | succ k ih =>
    intro acts cfg n rs hs hr hw α x c' hst ho hh
    obtain ⟨h1, h2⟩ := h acts cfg n rs hs hr hw α x c' hst ho hh
    refine ⟨h1, fun hsc hq => ?_⟩
    obtain ⟨r', h3, h4⟩ := h2 hsc hq
    exact ⟨r', h3, ih h4⟩

end

/-! ## 잘라 낸 실행 -/

section trunc

variable {acts : Nat → Option (Actor × WAct)}

theorem hbEdge_of_trunc {n a b : Nat} (h : HbEdge (trunc acts n) a b) : HbEdge acts a b := by
  cases h with
  | po hab ha hb hl => exact .po hab (trunc_some ha).2 (trunc_some hb).2 hl
  | @sw rg aa bb hab hn ha hb hw hr hs hlw =>
    obtain ⟨ea, hea, haa⟩ := actAt_default ha
    obtain ⟨eb, heb, hbb⟩ := actAt_default hb
    have ⟨hbn, heb'⟩ := trace_trunc_some heb
    have hea' := (trace_trunc_some hea).2
    refine .sw hab ?_ (by rw [hea']; exact haa) (by rw [heb']; exact hbb) hw hr hs
      (fun k hk => (lastWriter_trunc hbn).mp (hlw k hk))
    unfold trunc at hn; split at hn
    · exact hn
    · cases hn
  | init hab ha ho hb hov =>
    obtain ⟨ea, hea, haa⟩ := actAt_default ha
    obtain ⟨eb, heb, hbb⟩ := actAt_default hb
    exact .init hab (by rw [(trace_trunc_some hea).2]; exact haa) ho
      (by rw [(trace_trunc_some heb).2]; exact hbb) hov
  | queue hab ha hb hl =>
    obtain ⟨ea, hea, haa⟩ := suspAt_default ha
    obtain ⟨eb, heb, hbb⟩ := suspAt_default hb
    exact .queue hab (by rw [(trace_trunc_some hea).2]; exact haa)
      (by rw [(trace_trunc_some heb).2]; exact hbb) hl
  | ext hab hx hy hev => exact .ext hab (trunc_some hx).2 (trunc_some hy).2 hev

theorem hbMin_of_trunc {n a b : Nat} (h : hbMin (trunc acts n) a b) : hbMin acts a b := by
  induction h with
  | single h => exact .single (hbEdge_of_trunc h)
  | tail _ h ih => exact .tail ih (hbEdge_of_trunc h)

theorem race_symm {r : Reg} {i j : Nat} (h : Race acts r i j) : Race acts r j i := by
  obtain ⟨hne, eI, eJ, a, b, hI, hJ, ha, hb, ⟨k, hk1, hk2⟩, hw, hs, hla, hlb, h1, h2⟩ := h
  refine ⟨Ne.symm hne, eJ, eI, b, a, hJ, hI, hb, ha, ⟨k, hk2, hk1⟩, hw.symm, ?_, hlb, hla, h2, h1⟩
  intro hh; exact hs ⟨hh.1.symm, hh.2.2, hh.2.1⟩

theorem race_trunc {r : Reg} {n i j : Nat} (h : Race acts r i j) (hi : i < n) (hj : j < n) :
    Race (trunc acts n) r i j := by
  obtain ⟨hne, eI, eJ, a, b, hI, hJ, ha, hb, hov, hw, hs, hla, hlb, h1, h2⟩ := h
  exact ⟨hne, eI, eJ, a, b, (trace_trunc hi).trans hI, (trace_trunc hj).trans hJ, ha, hb, hov, hw, hs,
    hla, hlb, fun hh => h1 (hbMin_of_trunc hh), fun hh => h2 (hbMin_of_trunc hh)⟩

theorem scAt_trunc {k : Nat} (h : ScAt acts k) : ScAt (trunc acts (k + 1)) k := by
  intro eR rg a hR ha hrd p hp
  have hR' : trace acts k = some eR := (trace_trunc (Nat.lt_succ_self k)).symm.trans hR
  obtain ⟨j, eW, ⟨hLen, hLW⟩, hjW, hvc⟩ := h eR rg a hR' ha hrd p hp
  have hjk : j < k := by
    by_cases hl : LenRd rg a
    · exact (hLen hl).1
    · exact (hLW hl).1
  refine ⟨j, eW, ⟨fun hl => ⟨hjk, (writesAt_trunc (by omega)).mpr (hLen hl).2.1, ?_⟩,
    fun hl => (lastWriter_trunc (Nat.lt_succ_self k)).mpr (hLW hl)⟩,
    (trace_trunc (by omega)).trans hjW, hvc⟩
  intro j' hw' h1 h2
  have := hbMin_lt h2
  exact (hLen hl).2.2 j' ((writesAt_trunc (by omega)).mp hw') (hbMin_of_trunc h1) (hbMin_of_trunc h2)

theorem prefix_trunc' {n : Nat} : Trace.prefix (trace (trunc acts n)) n = Trace.prefix (trace acts) n := by
  unfold Trace.prefix
  exact filterMap_congr' fun x hx => trace_trunc (List.mem_range.mp hx)

theorem queues_trunc {N k : Nat} (h : QueuesOk acts N) (hk : k ≤ N) : QueuesOk (trunc acts k) k := by
  intro rg i
  obtain ⟨rest0, hpass⟩ := h rg i
  obtain ⟨rest, hrest⟩ := prefix_add (trace acts) k (N - k)
  refine ⟨rest.filter (fun e => ((suspAt rg e).bind (suspension i)).isSome) ++ rest0, ?_⟩
  unfold suspensions at hpass ⊢
  rw [prefix_trunc', ← List.append_assoc, ← List.filter_append, ← hrest,
    show k + (N - k) = N by omega]
  exact hpass

theorem trunc_snoc {k : Nat} {y : Actor × WAct} (h : acts k = some y) :
    upd (trunc acts k) k (some y) = trunc acts (k + 1) := by
  funext i; simp only [upd, trunc]
  by_cases h1 : i = k
  · subst h1; simp [h]
  · by_cases h2 : i < k
    · simp [h1, h2, show i < k + 1 by omega]
    · simp [h1, h2, show ¬ i < k + 1 by omega]

theorem trunc_zero : trunc acts 0 = fun _ => none := by funext i; simp [trunc]

theorem history_trunc {k n : Nat} (h : n ≤ k) : history (trunc acts k) n = history acts n := by
  unfold history
  exact filterMap_congr' fun j hj => by
    have := List.mem_range.mp hj; simp [trunc, show j < k by omega]

end trunc

theorem upd_self {α : Type} (g : Nat → α) (i : Nat) : upd g i (g i) = g := by
  funext j; simp only [upd]; split <;> simp_all

/-! ## 조립 정리 -/

section

variable {I : Impl} {e : Env (sem I)} {Res : Type}
  {SI : (Nat → Option (Actor × WAct)) → (Nat → Cfg) → Nat → (Option Nat → Res) → Prop}

theorem adequacy_aux {m : module} {N : Nat} {rs0 : Option Nat → Res}
    (h0 : ∀ cfg : Nat → Cfg, cfg 0 = Cfg.init m → SI (fun _ => none) cfg 0 rs0)
    (hsafe : ∀ u, Safe e SI u N (stk u (Cfg.init m)) (rs0 u))
    {acts : Nat → Option (Actor × WAct)} {cfg : Nat → Cfg} {n : Nat}
    (hp : ScPrefix acts I m e cfg n) (hn : n ≤ N) :
    ∀ k, k ≤ n → (∀ j, j < k → NoRaceAt (trunc acts (j + 1)) j) ∧
      (k < n → ∃ rs, SI (trunc acts k) cfg k rs ∧ ∀ u, Safe e SI u (N - k) (stk u (cfg k)) (rs u)) := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨fun j hj => absurd hj (Nat.not_lt_zero _), fun _ => ⟨rs0, ?_, ?_⟩⟩
    · rw [trunc_zero]; exact h0 cfg hp.start
    · intro u; rw [hp.start]; exact hsafe u
  | succ k ih =>
    intro hk
    obtain ⟨ihr, ihs⟩ := ih (by omega)
    obtain ⟨rs, hsi, hsf⟩ := ihs (by omega)
    obtain ⟨α, x, hak, hst⟩ := hp.steps k (by omega)
    have hfuel : N - k = (N - (k + 1)) + 1 := by omega
    have hsf' := hsf (owner α x)
    rw [hfuel] at hsf'
    have hhost : HostOk e (trunc acts k) k α x := by
      intro h hh; subst hh
      obtain ⟨ev, hev, hal⟩ := hp.host k h x hak
      exact ⟨ev, hev, by rw [history_trunc (Nat.le_refl k)]; exact hal⟩
    obtain ⟨hnr, hcont⟩ := hsf' (trunc acts k) cfg k rs hsi rfl rfl α x (cfg (k + 1)) hst rfl hhost
    rw [trunc_snoc hak] at hnr hcont
    refine ⟨fun j hj => ?_, fun hk' => ?_⟩
    · rcases Nat.lt_or_ge j k with c | c
      · exact ihr j c
      · rwa [show j = k by omega]
    · obtain ⟨r', hsi', hsf''⟩ := hcont (scAt_trunc (hp.sc k hk')) (queues_trunc hp.queues (by omega))
      rw [upd_self] at hsi'
      refine ⟨setR rs (owner α x) r', hsi', fun u => ?_⟩
      by_cases hu : u = owner α x
      · subst hu; simp only [setR, ite_true]; exact hsf''
      · simp only [setR, hu, ite_false]
        rw [stk_local hst u (Ne.symm hu)]
        have := hsf u; rw [hfuel] at this; exact Safe.mono e SI this

/-- **조립 정리**: 처음에 `SI`가 서고 모든 주인이 `N` 스텝 안전하면, 길이 `N` 이하의 SC 앞부분에는
레이스가 없고, 마지막 스텝 앞의 모든 자리에서 `SI`가 선다. -/
theorem adequacy {m : module} {N : Nat} {rs0 : Option Nat → Res}
    (h0 : ∀ cfg : Nat → Cfg, cfg 0 = Cfg.init m → SI (fun _ => none) cfg 0 rs0)
    (hsafe : ∀ u, Safe e SI u N (stk u (Cfg.init m)) (rs0 u))
    {acts : Nat → Option (Actor × WAct)} {cfg : Nat → Cfg} {n : Nat}
    (hp : ScPrefix acts I m e cfg n) (hn : n ≤ N) :
    RaceFree acts ∧ ∀ k, k < n → ∃ rs, SI (trunc acts k) cfg k rs := by
  have H := adequacy_aux h0 hsafe hp hn
  refine ⟨fun rg i j hr => ?_, fun k hk => ((H k (by omega)).2 hk).imp fun _ h => h.1⟩
  have hlt : ∀ x, (trace acts x).isSome → x < n := by
    intro x hx
    apply Classical.byContradiction; intro c
    have := hp.stop x (by omega)
    simp [trace, this] at hx
  have key : ∀ i j, i < j → Race acts rg i j → False := by
    intro i j hij hr
    obtain ⟨_, eI, eJ, _, _, hI, hJ, _⟩ := id hr
    have hjn := hlt j (by rw [hJ]; rfl)
    exact (H n (Nat.le_refl n)).1 j hjn rg i (race_trunc hr (by omega) (by omega))
  rcases Nat.lt_trichotomy i j with c | c | c
  · exact key i j c hr
  · exact hr.1 c
  · exact key j i c (race_symm hr)

end

end Jeongbon.Logic.Conc
