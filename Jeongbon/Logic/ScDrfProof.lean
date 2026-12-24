import Jeongbon.Logic.ScDrfCore

/-!
# SC-DRF 정리의 증명 (design.md 8.6)

실행을 다시 늘어놓지 않는다. 나열 순서로 강한 귀납: 앞의 스텝들이 모두 마지막 쓰기를 읽으면,
실행을 스텝 `i`에서 자른 것이 SC 앞부분이므로 가정에서 레이스가 없고, 핵심 보조정리로 스텝 `i`도
마지막 쓰기를 읽는다.
-/

namespace Jeongbon.Wasm.ScDrf

open Relaxed

/-! ## 나열과 트레이스 -/

theorem trace_time {acts : Nat → Option (Actor × WAct)} {n : Nat} {e : Relaxed.Event}
    (h : trace acts n = some e) : time e = n + 1 := by
  unfold trace at h
  cases ha : acts n <;> simp [ha] at h
  subst h; rfl

theorem trace_mem {acts : Nat → Option (Actor × WAct)} {e : Relaxed.Event}
    (h : (trace acts).mem e) : trace acts (time e - 1) = some e := by
  obtain ⟨n, hn⟩ := h
  rw [trace_time hn]; simpa using hn

theorem trace_isSome {acts : Nat → Option (Actor × WAct)} {n : Nat} {e : Relaxed.Event}
    (h : trace acts n = some e) : (acts n).isSome := by
  unfold trace at h
  cases hx : acts n with
  | none => rw [hx] at h; cases h
  | some _ => rfl

theorem tinj {acts : Nat → Option (Actor × WAct)} (e1 e2 : Relaxed.Event) (h1 : (trace acts).mem e1)
    (h2 : (trace acts).mem e2) (h : time e1 = time e2) : e1 = e2 := by
  have := trace_mem h1; rw [h, trace_mem h2] at this; cases this; rfl

theorem tprec {acts : Nat → Option (Actor × WAct)} (e1 e2 : Relaxed.Event) (h1 : (trace acts).mem e1)
    (h2 : (trace acts).mem e2) (h : time e1 < time e2) : prectot (trace acts) e1 e2 := by
  obtain ⟨a, ha⟩ := h1; obtain ⟨b, hb⟩ := h2
  refine ⟨a, b, ?_, ha, hb⟩
  have h1 := trace_time ha; have h2 := trace_time hb; rw [h1, h2] at h; exact Nat.lt_of_succ_lt_succ h

theorem find?_congr {α : Type} {l : List α} {f g : α → Bool} (h : ∀ x ∈ l, f x = g x) :
    l.find? f = l.find? g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have ha := h a List.mem_cons_self
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.find?, ha, ht]

/-! ## 잘라 낸 실행 -/

def trunc (acts : Nat → Option (Actor × WAct)) (n : Nat) : Nat → Option (Actor × WAct) :=
  fun i => if i < n then acts i else none

theorem prevStep_trunc {acts : Nat → Option (Actor × WAct)} {n k : Nat} (hk : k < n) :
    prevStep (trunc acts n) k = prevStep acts k := by
  unfold prevStep
  apply find?_congr
  intro i hi
  have : i < n := by simp at hi; omega
  exact decide_eq_decide.mpr (by simp only [trunc, this, hk, ↓reduceIte])

theorem trace_trunc {acts : Nat → Option (Actor × WAct)} {n k : Nat} (hk : k < n) :
    trace (trunc acts n) k = trace acts k := by
  unfold trace; rw [prevStep_trunc hk]; simp [trunc, hk]

theorem trace_trunc_none {acts : Nat → Option (Actor × WAct)} {n k : Nat} (hk : n ≤ k) :
    trace (trunc acts n) k = none := by
  simp [trace, trunc, Nat.not_lt.mpr hk]

theorem actAt_default {rg : Reg} {a : Act} {o : Option Relaxed.Event}
    (h : actAt rg (o.getD ⟨[], 0, 0⟩) = some a) : ∃ e, o = some e ∧ actAt rg e = some a := by
  cases o with
  | none => simp [actAt] at h
  | some e => exact ⟨e, rfl, h⟩

theorem suspAt_default {rg : Reg} {a : Act} {o : Option Relaxed.Event}
    (h : suspAt rg (o.getD ⟨[], 0, 0⟩) = some a) : ∃ e, o = some e ∧ suspAt rg e = some a := by
  cases o with
  | none => simp [suspAt] at h
  | some e => exact ⟨e, rfl, h⟩

theorem trunc_some {acts : Nat → Option (Actor × WAct)} {n k : Nat} {x : Actor × WAct}
    (h : trunc acts n k = some x) : k < n ∧ acts k = some x := by
  unfold trunc at h; split at h
  · exact ⟨by assumption, h⟩
  · cases h

theorem trace_trunc_some {acts : Nat → Option (Actor × WAct)} {n k : Nat} {e : Relaxed.Event}
    (h : trace (trunc acts n) k = some e) : k < n ∧ trace acts k = some e := by
  rcases Nat.lt_or_ge k n with hk | hk
  · exact ⟨hk, (trace_trunc hk) ▸ h⟩
  · rw [trace_trunc_none hk] at h; cases h

theorem writesAt_trunc {acts : Nat → Option (Actor × WAct)} {n : Nat} {rg : Reg} {k j : Nat} (hj : j < n) :
    WritesAt (trunc acts n) rg k j ↔ WritesAt acts rg k j := by
  unfold WritesAt; rw [trace_trunc hj]

theorem lastWriter_trunc {acts : Nat → Option (Actor × WAct)} {n : Nat} {rg : Reg} {k i j : Nat}
    (hi : i < n) : LastWriter (trunc acts n) rg k i j ↔ LastWriter acts rg k i j := by
  unfold LastWriter
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, (writesAt_trunc (by omega)).mp h2,
      fun j' a b => fun hw => h3 j' a b ((writesAt_trunc (by omega)).mpr hw)⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, (writesAt_trunc (by omega)).mpr h2,
      fun j' a b => fun hw => h3 j' a b ((writesAt_trunc (by omega)).mp hw)⟩

theorem lastWriter_unique {acts : Nat → Option (Actor × WAct)} {rg : Reg} {k i j j' : Nat}
    (h : LastWriter acts rg k i j) (h' : LastWriter acts rg k i j') : j = j' := by
  rcases Nat.lt_trichotomy j j' with c | c | c
  · exact absurd h'.2.1 (h.2.2 j' c h'.1)
  · exact c
  · exact absurd h.2.1 (h'.2.2 j c h.1)

theorem exists_last {P : Nat → Prop} {i : Nat} (h : ∃ j, j < i ∧ P j) :
    ∃ j, j < i ∧ P j ∧ ∀ j', j < j' → j' < i → ¬ P j' := by
  induction i with
  | zero => obtain ⟨j, hj, _⟩ := h; omega
  | succ i ih =>
    by_cases hp : P i
    · exact ⟨i, by omega, hp, fun j' a b => by omega⟩
    · obtain ⟨j, hj, pj⟩ := h
      have hj' : j < i := by
        rcases Nat.lt_or_ge j i with c | c
        · exact c
        · exact absurd (show P i by rwa [show i = j by omega]) hp
      obtain ⟨l, hl, pl, hmax⟩ := ih ⟨j, hj', pj⟩
      refine ⟨l, by omega, pl, fun j' a b => ?_⟩
      rcases Nat.lt_or_ge j' i with c | c
      · exact hmax j' a c
      · rwa [show j' = i by omega]

theorem hbEdge_lt {acts : Nat → Option (Actor × WAct)} {a b : Nat} (h : HbEdge acts a b) : a < b := by
  cases h <;> assumption

theorem hbMin_lt {acts : Nat → Option (Actor × WAct)} {a b : Nat} (h : hbMin acts a b) : a < b := by
  induction h with
  | single e => exact hbEdge_lt e
  | tail _ e ih => exact Nat.lt_trans ih (hbEdge_lt e)

theorem suspAt_suspension {rg : Reg} {e : Relaxed.Event} {a : Act} (h : suspAt rg e = some a) :
    suspension (offset a) a = some a := by
  unfold suspAt at h
  have := List.find?_some h
  cases a <;> simp [isQueue] at this <;> simp [suspension, offset, loc?]

theorem mem_range_of_read {a : Act} {p : Nat} (hl : ∃ l, loc? a = some l)
    (hp : p < (read a).length) : offset a + p ∈ range a := by
  obtain ⟨l, hl⟩ := hl
  simp only [offset, range, hl, List.mem_range'_1]
  omega

/-- 스텝 `i`의 읽기는 바이트마다 마지막 쓰기를 읽는다 (길이 읽기는 앞선 쓰기) -/
def Good (acts : Nat → Option (Actor × WAct)) (w : HB) (i : Nat) : Prop :=
  ∀ eR, trace acts i = some eR → ∀ rg aR, actAt rg eR = some aR → reading aR →
    ∀ p, p < (read aR).length → ∃ j eW,
      (LenRd rg aR → j < i ∧ WritesAt acts rg (offset aR + p) j) ∧
      (¬ LenRd rg aR → LastWriter acts rg (offset aR + p) i j) ∧
      trace acts j = some eW ∧ readsfrom w (trace acts) rg p eR eW

theorem not_lenRd_of_writing {rg : Reg} {a : Act} (h : writing a) : ¬ LenRd rg a := by
  rintro ⟨_, l, v, nt, rfl⟩; exact h rfl

theorem not_lenRd_of_sync {rg : Reg} {a b : Act} (h : sync a b) : ¬ LenRd rg b := by
  rintro ⟨_, l, v, nt, rfl⟩; have := h.2.2; simp [ord?] at this

section run

variable {I : Impl} {m : module} {e : Env (sem I)} {r : Run (sem I)} {w : Relaxed.HB}

theorem prechb_of {a b : Nat} {ea eb : Relaxed.Event} (ha : trace r.act a = some ea)
    (hb : trace r.act b = some eb) (h : w.rel (a + 1) (b + 1)) : prechb w ea eb := by
  unfold prechb; rw [trace_time ha, trace_time hb]; exact h

theorem rel_of {a b : Nat} {ea eb : Relaxed.Event} (ha : trace r.act a = some ea)
    (hb : trace r.act b = some eb) (h : prechb w ea eb) : w.rel (a + 1) (b + 1) := by
  unfold prechb at h; rwa [trace_time ha, trace_time hb] at h

/-- 잘라 낸 실행의 최소 hb는 증인 hb 안에 있다 (앞의 스텝들이 마지막 쓰기를 읽으면) -/
theorem hbEdge_sub (hv : r.Valid m e w) {i : Nat} (good : ∀ j, j < i → Good r.act w j) {a b : Nat}
    (h : HbEdge (trunc r.act (i + 1)) a b) : w.rel (a + 1) (b + 1) := by
  obtain ⟨hcons, hpo, _, hext⟩ := hv.consistent
  cases h with
  | po hab ha hb hl =>
    exact hpo _ _ _ _ hab (trunc_some ha).2 (trunc_some hb).2 hl
  | @sw rg aa bb hab hnext haa hbb hwa hrb hsync hlw =>
    have hbi : b < i := by
      unfold trunc at hnext
      rcases Nat.lt_or_ge (b + 1) (i + 1) with c | c
      · omega
      · simp [Nat.not_lt.mpr c] at hnext
    obtain ⟨ea, hea, haa'⟩ := actAt_default haa
    obtain ⟨eb, heb, hbb'⟩ := actAt_default hbb
    have hea' := (trace_trunc_some hea).2
    have heb' := (trace_trunc_some heb).2
    have hpos : 0 < (read bb).length := by
      unfold reading at hrb; cases h : read bb with
      | nil => exact absurd h hrb
      | cons _ _ => simp
    obtain ⟨j, eW, -, hLW, hjW, hrf⟩ := good b hbi eb heb' rg bb hbb' hrb 0 hpos
    replace hLW := hLW (not_lenRd_of_sync hsync)
    have hlw' := (lastWriter_trunc (by omega)).mp (hlw _ (mem_range_of_read (actAt_loc hbb') hpos))
    have hja : j = a := lastWriter_unique hLW hlw'
    subst hja
    rw [hea'] at hjW; cases hjW
    obtain ⟨_, _, k, _, hc, _⟩ := hrf
    exact rel_of hea' heb' (hc.2.1 ⟨aa, bb, haa', hbb', hsync⟩)
  | @init rg aa bb hab haa hord hbb hov =>
    obtain ⟨ea, hea, haa'⟩ := actAt_default haa
    obtain ⟨eb, heb, hbb'⟩ := actAt_default hbb
    have hea' := (trace_trunc_some hea).2
    have heb' := (trace_trunc_some heb).2
    have hne : ea ≠ eb := by
      intro hh; subst hh; have := trace_time hea'; rw [trace_time heb'] at this; exact absurd (show (b : Nat) + 1 = a + 1 from this) (by omega)
    exact rel_of hea' heb' ((hcons rg).2.2 ea eb ⟨a, hea'⟩ ⟨b, heb'⟩ ⟨aa, haa', hord⟩ hne
      ⟨aa, bb, haa', hbb', hov⟩)
  | @queue rg aa bb hab haa hbb hloc =>
    obtain ⟨ea, hea, haa'⟩ := suspAt_default haa
    obtain ⟨eb, heb, hbb'⟩ := suspAt_default hbb
    have hea' := (trace_trunc_some hea).2
    have heb' := (trace_trunc_some heb).2
    have hoff : offset bb = offset aa := by simp only [offset, hloc]
    have mem : ∀ (x : Nat) (ex : Relaxed.Event) (ax : Act), x < b + 1 → trace r.act x = some ex →
        suspAt rg ex = some ax → offset ax = offset aa →
        ex ∈ suspensions (trace r.act) rg (offset aa) (b + 1) := by
      intro x ex ax hx htx hax hoffx
      unfold suspensions Trace.prefix
      rw [List.mem_filter]
      refine ⟨List.mem_filterMap.mpr ⟨x, List.mem_range.mpr hx, htx⟩, ?_⟩
      rw [hax, ← hoffx]; simp [suspAt_suspension hax]
    exact rel_of hea' heb' ((hcons rg).1 (offset aa) |>.2 (b + 1) ea eb
      (mem a ea aa (by omega) hea' haa' rfl) (mem b eb bb (by omega) heb' hbb' hoff)
      (tprec ea eb ⟨a, hea'⟩ ⟨b, heb'⟩ (by rw [trace_time hea', trace_time heb']; exact Nat.succ_lt_succ hab)))
  | ext hab hx hy hev =>
    exact hext _ _ _ _ _ hab (trunc_some hx).2 (trunc_some hy).2 hev

theorem hbMin_sub (hv : r.Valid m e w) {i : Nat} (good : ∀ j, j < i → Good r.act w j) {a b : Nat}
    (h : hbMin (trunc r.act (i + 1)) a b) : w.rel (a + 1) (b + 1) := by
  induction h with
  | single h => exact hbEdge_sub hv good h
  | tail _ h ih => exact w.trans _ _ _ ih (hbEdge_sub hv good h)

theorem act_some_of_le (hv : r.Valid m e w) {i k : Nat} (hk : k ≤ i) (hi : (r.act i).isSome) :
    (r.act k).isSome := by
  induction i with
  | zero => rwa [show k = 0 by omega]
  | succ i ih =>
    rcases Nat.lt_or_ge k (i + 1) with c | c
    · apply ih (by omega)
      cases h : r.act i with
      | none => rw [hv.closed i h] at hi; simp at hi
      | some _ => rfl
    · rwa [show k = i + 1 by omega]

theorem filterMap_congr' {α β : Type} {l : List α} {f g : α → Option β} (h : ∀ x ∈ l, f x = g x) :
    l.filterMap f = l.filterMap g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.filterMap_cons, h a List.mem_cons_self,
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem prefix_trunc {n : Nat} : Trace.prefix (trace (trunc r.act n)) n = Trace.prefix (trace r.act) n := by
  unfold Trace.prefix
  exact filterMap_congr' fun x hx => trace_trunc (List.mem_range.mp hx)

theorem prefix_add (tr : Relaxed.Trace) (n d : Nat) :
    ∃ rest, Trace.prefix tr (n + d) = Trace.prefix tr n ++ rest := by
  unfold Trace.prefix
  rw [List.range_add, List.filterMap_append]
  exact ⟨_, rfl⟩

/-- 실행을 스텝 `i`까지 자른 것은 SC 앞부분이다 -/
theorem scPrefix_trunc (hv : r.Valid m e w) {i : Nat} (good : ∀ j, j < i → Good r.act w j)
    (hi : (r.act i).isSome) : ScPrefix (trunc r.act (i + 1)) I m e r.cfg (i + 1) where
  start := hv.start
  steps k hk := by
    have := act_some_of_le hv (by omega : k ≤ i) hi
    cases h : r.act k with
    | none => rw [h] at this; simp at this
    | some x =>
      exact ⟨x.1, x.2, by simp [trunc, hk, h]; rfl, hv.steps k x.1 x.2 (by rw [h])⟩
  stop k hk := by simp [trunc, Nat.not_lt.mpr hk]
  host k h x hx := by
    obtain ⟨hk, hx'⟩ := trunc_some hx
    obtain ⟨ev, hev, hal⟩ := hv.host k h x hx'
    refine ⟨ev, hev, ?_⟩
    have : (List.range k).filterMap (fun j => (trunc r.act (i + 1) j).bind (·.2.ev)) = r.history k := by
      unfold Run.history Run.ext
      apply filterMap_congr'
      intro j hj
      have : j < i + 1 := by have := List.mem_range.mp hj; omega
      simp [trunc, this]; rfl
    exact cast (congrArg (fun l => e.world.allows l ev) this).symm hal
  sc k hk := by
    intro eR rg a hR ha hrd p hp
    have hk' : k < i + 1 := by omega
    replace hR := (trace_trunc (acts := r.act) hk').symm.trans hR
    obtain ⟨j, eW, hLen, hLW, hjW, hrf⟩ := good k (by omega) eR hR rg a ha hrd p hp
    have hjk : j < k := by
      by_cases hl : LenRd rg a
      · exact (hLen hl).1
      · exact (hLW hl).1
    refine ⟨j, eW, ⟨fun hl => ⟨(hLen hl).1, (writesAt_trunc (by omega)).mpr (hLen hl).2, ?_⟩,
      fun hl => (lastWriter_trunc hk').mpr (hLW hl)⟩,
      (trace_trunc (acts := r.act) (by omega)).trans hjW, ?_⟩
    · intro j' hw' h1 h2
      have hj'k := hbMin_lt h2
      obtain ⟨eW', hj', aW', haW', hwW', hkW'⟩ := (writesAt_trunc (by omega)).mp hw'
      obtain ⟨_, _, k', hvc, hc, _⟩ := hrf
      obtain ⟨a', aW, ha', haW, j'', v, h1', h2', h3, h4⟩ := hvc
      rw [ha] at ha'; cases ha'
      subst h3
      exact hc.2.2 eW' ⟨⟨j', hj'⟩, aW', haW', hwW'⟩ (prechb_of hjW hj' (hbMin_sub hv good h1))
        (prechb_of hj' hR (hbMin_sub hv good h2)) ⟨aW', haW', hkW'⟩
    obtain ⟨_, _, k', hvc, _⟩ := hrf
    obtain ⟨a', aW, ha', haW, j', v, h1, h2, h3, h4⟩ := hvc
    rw [ha] at ha'; cases ha'
    exact ⟨a, aW, ha, haW, j', v, h1, h2, rfl, h3 ▸ h4⟩
  queues rg k := by
    obtain ⟨hcons, _⟩ := hv.consistent
    obtain ⟨mm, hmm, hpass⟩ := ((hcons rg).1 k).1 (i + 1)
    obtain ⟨rest, hrest⟩ := prefix_add (trace r.act) (i + 1) (mm - (i + 1))
    refine ⟨(rest.filter fun e => ((suspAt rg e).bind (suspension k)).isSome), ?_⟩
    unfold suspensions at hpass ⊢
    rw [prefix_trunc, ← List.filter_append, ← hrest, show i + 1 + (mm - (i + 1)) = mm by omega]
    exact hpass

theorem hbord (hv : r.Valid m e w) (e1 e2 : Relaxed.Event) (h1 : (trace r.act).mem e1)
    (h2 : (trace r.act).mem e2) (h : prechb w e1 e2) : time e1 < time e2 := by
  obtain ⟨a, ha⟩ := h1; obtain ⟨b, hb⟩ := h2
  have hrel := rel_of ha hb h
  have hsa : (r.act a).isSome := trace_isSome ha
  have hsb : (r.act b).isSome := trace_isSome hb
  have hab := hv.ordered a b (Relation.TransGen.single (Or.inl ⟨hsa, hsb, hrel⟩))
  rw [trace_time ha, trace_time hb]; exact Nat.succ_lt_succ hab

/-- 잘라 낸 앞부분에 레이스가 없으면, 겹치는 두 접근(하나 이상 쓰기)은 hb로 잇거나 동기다 -/
theorem ordered_pair (hv : r.Valid m e w) {i : Nat} (good : ∀ j, j < i → Good r.act w j)
    (hrf : RaceFree (trunc r.act (i + 1))) {a b : Nat} {rg : Reg} {ea eb : Relaxed.Event} {xa xb : Act}
    (hab : a < b) (hb : b ≤ i) (hea : trace r.act a = some ea) (heb : trace r.act b = some eb)
    (hxa : actAt rg ea = some xa) (hxb : actAt rg eb = some xb) (hov : overlap xa xb)
    (hwr : writing xa ∨ writing xb) (hla : ¬ LenRd rg xa) (hlb : ¬ LenRd rg xb) :
    prechb w ea eb ∨ lift2 rg sync ea eb := by
  apply Classical.byContradiction; intro hn
  apply hrf rg a b
  refine ⟨by omega, ea, eb, xa, xb, (trace_trunc (acts := r.act) (by omega)).trans hea,
    (trace_trunc (acts := r.act) (by omega)).trans heb, hxa, hxb, hov, hwr, ?_, hla, hlb, ?_, ?_⟩
  · exact fun hs => hn (Or.inr ⟨xa, xb, hxa, hxb, hs⟩)
  · exact fun hh => hn (Or.inl (prechb_of hea heb (hbMin_sub hv good hh)))
  · exact fun hh => absurd (hbMin_lt hh) (by omega)

theorem writesAt_of {acts : Nat → Option (Actor × WAct)} {rg : Reg} {k j : Nat} {eW : Relaxed.Event}
    {a : Act} (h : trace acts j = some eW) (ha : actAt rg eW = some a) (hw : writing a)
    (hk : k ∈ range a) : WritesAt acts rg k j := ⟨eW, h, a, ha, hw, hk⟩

/-- 모든 스텝이 마지막 쓰기를 읽는다 -/
theorem good_all (hv : r.Valid m e w)
    (hyp : ∀ acts cfg n, ScPrefix acts I m e cfg n → RaceFree acts) : ∀ i, Good r.act w i := by
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
  intro eR hR rg aR haR hrd p hp
  obtain ⟨hcons, _, hpastAx, _⟩ := hv.consistent
  have hi : (r.act i).isSome := trace_isSome hR
  have hrf := hyp _ _ _ (scPrefix_trunc hv ih hi)
  obtain ⟨eWs, ⟨⟨aR', haR', hlen⟩, hall, _⟩, hpast⟩ := hpastAx rg eR ⟨⟨i, hR⟩, aR, haR, hrd⟩
  rw [haR] at haR'; cases haR'
  have hpl : p < eWs.length := by omega
  obtain ⟨hne, hWw, k, hvc, hc, hs⟩ := hall p hpl
  have hvc' := hvc
  obtain ⟨aR'', aW, haR'', haW, jj, v, h1, h2, hk1, hk2⟩ := hvc'
  rw [haR] at haR''; cases haR''
  -- 공급 쓰기의 자리
  obtain ⟨jw, hjw⟩ := hWw.1
  have tW := hpast _ (List.getElem_mem hpl)
  rw [trace_time hjw, trace_time hR] at tW
  have hjwi : jw < i := Nat.lt_of_succ_lt_succ tW
  have hwW : writing aW := by
    unfold writing; intro hh; rw [hh] at h2; simp at h2
  have hkW : k ∈ range aW := hk2 ▸ mem_range_of_write (actAt_loc haW) h2
  by_cases hL : LenRd rg aR
  · exact ⟨jw, eWs[p], fun _ => ⟨hjwi, hk1 ▸ writesAt_of hjw haW hwW hkW⟩, fun h => absurd hL h,
      hjw, hall p hpl⟩
  -- 마지막 쓰기
  obtain ⟨jl, hjl, ⟨eL, htl, aL, haL, hwL, hkL⟩, hmax⟩ :=
    exists_last (P := WritesAt r.act rg k) ⟨jw, hjwi, writesAt_of hjw haW hwW hkW⟩
  have hLW : LastWriter r.act rg (offset aR + p) i jl := ⟨hjl, hk1 ▸ ⟨eL, htl, aL, haL, hwL, hkL⟩,
    fun j' a b => hk1 ▸ hmax j' a b⟩
  have hkR : k ∈ range aR := hk1 ▸ mem_range_of_read (actAt_loc haR) (hlen ▸ hpl)
  have hWL : eWs[p] = eL := by
    apply reads_last (hb := w) (tr := trace r.act) (r := rg) (p := p) (k := k) (eR := eR)
      (tinj (acts := r.act)) (tprec (acts := r.act)) (hbord hv) ⟨i, hR⟩ hWw hvc hc hs
      ⟨⟨jl, htl⟩, aL, haL, hwL⟩ ⟨aL, haL, hkL⟩
    · rw [trace_time htl, trace_time hR]; exact Nat.succ_lt_succ hjl
    · intro e' hw' hk' hlt hlt'
      obtain ⟨j', hj'⟩ := hw'.1
      rw [trace_time htl, trace_time hj'] at hlt
      rw [trace_time hj', trace_time hR] at hlt'
      obtain ⟨a1, ha1, hw1⟩ := hw'.2
      obtain ⟨a2, ha2, hk2'⟩ := hk'
      rw [ha1] at ha2; cases ha2
      exact hmax j' (Nat.lt_of_succ_lt_succ hlt) (Nat.lt_of_succ_lt_succ hlt')
        ⟨e', hj', a1, ha1, hw1, hk2'⟩
    · exact ordered_pair hv ih hrf hjl (Nat.le_refl i) htl hR haL haR ⟨k, hkL, hkR⟩ (Or.inl hwL)
        (not_lenRd_of_writing hwL) hL
    · exact ordered_pair hv ih hrf hjwi (Nat.le_refl i) hjw hR haW haR ⟨k, hkW, hkR⟩ (Or.inl hwW)
        (not_lenRd_of_writing hwW) hL
    · intro hlt
      rw [trace_time hjw, trace_time htl] at hlt
      exact ordered_pair hv ih hrf (Nat.lt_of_succ_lt_succ hlt) (by omega) hjw htl haW haL
        ⟨k, hkW, hkL⟩ (Or.inl hwW) (not_lenRd_of_writing hwW) (not_lenRd_of_writing hwL)
  exact ⟨jl, eL, fun h => absurd h hL, fun _ => hLW, htl, hWL ▸ hall p hpl⟩

theorem trunc_lt {acts : Nat → Option (Actor × WAct)} {n k : Nat} (hk : k < n) :
    trunc acts n k = acts k := by simp [trunc, hk]

/-- 실행 전체의 간선은 그 끝 바로 뒤까지 자른 실행의 간선이다 -/
theorem hbEdge_trunc {acts : Nat → Option (Actor × WAct)} {a b : Nat} (h : HbEdge acts a b) :
    HbEdge (trunc acts (b + 2)) a b := by
  cases h with
  | po hab ha hb hl => exact .po hab (by rw [trunc_lt (by omega)]; exact ha) (by rw [trunc_lt (by omega)]; exact hb) hl
  | sw hab hn ha hb hw hr hs hlw =>
    refine .sw hab (by rw [trunc_lt (by omega)]; exact hn) (by rw [trace_trunc (by omega)]; exact ha)
      (by rw [trace_trunc (by omega)]; exact hb) hw hr hs (fun k hk => (lastWriter_trunc (by omega)).mpr (hlw k hk))
  | init hab ha ho hb hov =>
    exact .init hab (by rw [trace_trunc (by omega)]; exact ha) ho (by rw [trace_trunc (by omega)]; exact hb) hov
  | queue hab ha hb hl =>
    exact .queue hab (by rw [trace_trunc (by omega)]; exact ha) (by rw [trace_trunc (by omega)]; exact hb) hl
  | ext hab hx hy hev => exact .ext hab (by rw [trunc_lt (by omega)]; exact hx) (by rw [trunc_lt (by omega)]; exact hy) hev

theorem hbMin_full (hv : r.Valid m e w) (good : ∀ j, Good r.act w j) {a b : Nat}
    (h : hbMin r.act a b) : w.rel (a + 1) (b + 1) := by
  induction h with
  | single h => exact hbEdge_sub (i := _ + 1) hv (fun j _ => good j) (hbEdge_trunc h)
  | tail _ h ih => exact w.trans _ _ _ ih (hbEdge_sub (i := _ + 1) hv (fun j _ => good j) (hbEdge_trunc h))

end run

/-- **SC-DRF 정리** -/
theorem scDrf (I : Impl) (m : module) (e : Env (sem I)) : ScDrf I m e := by
  intro hyp r w hv
  refine ⟨r, w, hv, ?_, rfl⟩
  intro i eR rg a hR ha hrd p hp
  have good := good_all hv hyp
  obtain ⟨j, eW, hLen, hLW, hjW, hrf⟩ := good i eR hR rg a ha hrd p hp
  refine ⟨j, eW, ⟨fun hl => ⟨(hLen hl).1, (hLen hl).2, ?_⟩, hLW⟩, hjW, ?_⟩
  · intro j' hw' h1 h2
    obtain ⟨eW', hj', aW', haW', hwW', hkW'⟩ := hw'
    obtain ⟨_, _, k', hvc, hc, _⟩ := hrf
    obtain ⟨a', aW, ha', haW, j'', v, h1', h2', h3, h4⟩ := hvc
    rw [ha] at ha'; cases ha'
    subst h3
    exact hc.2.2 eW' ⟨⟨j', hj'⟩, aW', haW', hwW'⟩ (prechb_of hjW hj' (hbMin_full hv good h1))
      (prechb_of hj' hR (hbMin_full hv good h2)) ⟨aW', haW', hkW'⟩
  obtain ⟨_, _, k, hvc, _⟩ := hrf
  obtain ⟨a', aW, ha', haW, j', v, h1, h2, h3, h4⟩ := hvc
  rw [ha] at ha'; cases ha'
  exact ⟨a, aW, ha, haW, j', v, h1, h2, rfl, h3 ▸ h4⟩

end Jeongbon.Wasm.ScDrf
