import Jeongbon.Assemble.ReactNR

/-!
# 도는 호출이 하는 일 (무신뢰, design.md 8.12.1의 2)

`Run d m t rs W s`에서 시작해 내장 함수 하나를 부르면 `Run`이 어떻게 바뀌는가.

- `run_new`: `stream.new`, `future.new`. `run_give`: 끝 하나를 `task.return`. `run_ret`: 스칼라를 `task.return`.
- `run_copy`, `run_cancel`: 기다린다. `run_copyA`, `run_cancelA`: `BLOCKED`를 받을 수 있다. `run_drop`: 끝을 버린다. `run_leave`: 더 알 것이 없는 채널을 놓아준다.
- `run_wsnew`, `run_join`, `run_wsdrop`: `waitable-set`. `run_take`: 콜백으로 온 사건.
- `run_exit`, `run_wait`: 끝나거나 콜백을 기다린다. `inv_enter`: 호출이 들어온다. `rinv_cf`: `RInv`.
-/

set_option linter.unusedSectionVars false

namespace Jeongbon.Assemble.React.Multi
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Logic.Conc Jeongbon.Wasm.ScDrf Jeongbon.Rules Jeongbon.Abi Jeongbon.Decode Jeongbon.Assemble Jeongbon.Valid Jeongbon.Lib

section
variable {E : Env0} {K : Contracts} {Λ X D U : Type} {cf : Cf E Λ X D U} {d d' : D} {m m' m1 : Mp} {ex : Option Nat} {Q : List (WT (Gh Λ X D U))} {calls calls' : Nat → Option X}
  {W Wb Wb' : CW E.C (WT (Gh Λ X D U))} {s : store} {t : Nat} {rs rs' : Rs Λ X} {c c1 cw : Chan Λ} {rest : List (Chan Λ)}

variable (K cf) in
/-- 채널 `cs`와, 콜백으로 자는 호출들의 채널이 지켜진다 -/
def Gds (d : D) (m : Mp) (pr : List Nat) (cs : List (Chan Λ)) : Prop := (∀ c ∈ cs, Good K cf d m { cs := [], pr := pr } c) ∧ Fit K cf d m

theorem Good.pr (h : Good K cf d m rs c) (e : rs.pr = rs'.pr) : Good K cf d m rs' c := ⟨fun l g x y hS => by rw [← e]; exact h.1 l g x y hS, fun calls pr h' => h.2 calls pr (by rw [e]; exact h')⟩

theorem Bk.gds (h : Bk K cf d m ex [(t, rs)] Q calls Wb) : Gds K cf d m rs.pr rs.cs := ⟨fun c hc => (h.good _ (List.mem_singleton.mpr rfl) c hc).pr rfl, h.fit⟩

/-- 도는 호출이 가진 것과 공유 상태를 바꾼다 -/
theorem Bk.res (h : Bk K cf d m (some (t + 2)) [(t, rs)] Q calls Wb) (hk : Hk (rs'.hs ++ (Q.map kv).flatMap (·.2.hs)) Wb'.V.hd Wb'.V.n) (sk : Sk (rs'.ws ++ (Q.map kv).flatMap (·.2.ws)) Wb'.V.ob)
    (x1 : calls' (t + 1) = rs'.x) (x2 : ∀ u, u ≠ t + 1 → calls' u = calls u) (p1 : Wb'.V.pr t = rs'.pr) (p2 : ∀ u, u ≠ t → Wb'.V.pr u = Wb.V.pr u)
    (hL : Wb'.L = Wb.L) (hnt : Wb'.nt = Wb.nt) (hex : Wb'.ex = Wb.ex) (hq : Wb'.V.nb = Wb.V.nb ∧ Wb'.V.bp = Wb.V.bp ∧ Wb'.V.cq = Wb.V.cq) (hd : ∀ f ∈ Q, cf.Fk d f → cf.Fk d' f) (hg : Gds K cf d' m' rs'.pr rs'.cs) :
    Bk K cf d' m' (some (t + 2)) [(t, rs')] Q calls' Wb' := by
  have ht : ∀ a ∈ Q.map kv, a.1 ≠ t := by
    intro a ha; obtain ⟨f, hf, rfl⟩ := List.mem_map.mp ha; exact h.nin hf
  refine ⟨hk, sk, h.tk, ?_, ?_, ?_, by rw [hL]; exact h.L, by rw [hL]; exact h.Ln, by rw [hnt]; exact h.nt, by rw [hex]; exact h.exv, by rw [hq.1, hq.2.1, hq.2.2]; exact h.q0, ?_, ?_, hg.2⟩
  · intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact x1
    · rw [x2 _ (by have := ht a ha; omega)]; exact h.xs a (List.mem_cons_of_mem _ ha)
  · intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact p1
    · rw [p2 _ (ht a ha)]; exact h.pr a (List.mem_cons_of_mem _ ha)
  · intro u hu
    have := hu (t, rs') (List.mem_cons_self ..)
    rw [p2 u this]
    exact h.prn u fun a ha => (List.mem_cons.mp ha).elim (fun e => by rw [e]; exact this) fun ha => hu a (List.mem_cons_of_mem _ ha)
  · intro f hf
    have h1 := h.slp f hf
    refine ⟨h1.1, h1.2.1, ?_⟩
    have h2 := h1.2.2
    split at h2
    · exact h2
    · exact (h.nin hf (by simpa using h2.1.symm)).elim
    · exact ⟨h2.1, hd _ hf h2.2.1, h2.2.2⟩
    · exact ⟨h2.1, hd _ hf h2.2⟩
    · exact h2
  · intro a ha c hc
    obtain rfl := List.mem_singleton.mp ha
    exact (hg.1 c hc).pr rfl

/-- 채널과 메모리의 사실만 바꾼다 -/
theorem Bk.chan (h : Bk K cf d m (some (t + 2)) [(t, rs)] Q calls Wb) {cs : List (Chan Λ)} (hg : Gds K cf d m' rs.pr cs) : Bk K cf d m' (some (t + 2)) [(t, { rs with cs := cs })] Q calls Wb :=
  h.res (rs' := { rs with cs := cs }) h.hk h.sk (h.xs _ (List.mem_cons_self ..)) (fun _ _ => rfl) (h.pr _ (List.mem_cons_self ..)) (fun _ _ => rfl) rfl rfl rfl ⟨rfl, rfl, rfl⟩ (fun _ _ => id) hg

theorem Bk.hd1 (h : Bk K cf d m ex [(t, rs)] Q calls Wb) : ∀ p ∈ rs.hs, Wb.V.hd p.1 = some p.2 := fun p hp => h.hk.at_ p (List.mem_append_left _ hp)

/-- 메모리의 사실을 약하게 적는다 -/
theorem Run.mem (h : Run K cf d m t rs W s) {s' : store} (hm : ∀ got, m got s → m' got s') (hg : Gds K cf d m' rs.pr rs.cs) : Run K cf d m' t rs W s' := by
  obtain ⟨Q, calls, Wb, h1, h2⟩ := h
  exact ⟨Q, calls, Wb, h1.chan (cs := rs.cs) hg, h2.mono hm⟩

/-- 저장소에 대한 사실을 꺼낸다 -/
theorem Run.fact (h : Run K cf d m t rs W s) : ∃ got, m got s := by
  obtain ⟨Q, calls, Wb, h1, f, ob, got, os, -, -, -, -, -, -, -, h7, -⟩ := h
  exact ⟨got, h7.2⟩

/-- 채널의 순서를 바꾼다 -/
theorem Run.perm (h : Run K cf d m t rs W s) {cs : List (Chan Λ)} (hp : rs.cs.Perm cs) : Run K cf d m t { rs with cs := cs } W s := by
  obtain ⟨Q, calls, Wb, h1, h2⟩ := h
  exact ⟨Q, calls, Wb, h1.chan ⟨fun c hc => h1.gds.1 c (hp.mem_iff.mpr hc), h1.fit⟩, h2.perm (hp.append_right _)⟩

/-- 핸들의 순서를 바꾼다 -/
theorem Run.permH (h : Run K cf d m t rs W s) {hs : List (Nat × Nat)} (hp : rs.hs.Perm hs) : Run K cf d m t { rs with hs := hs } W s := by
  obtain ⟨Q, calls, Wb, h1, h2⟩ := h
  exact ⟨Q, calls, Wb, h1.res (rs' := { rs with hs := hs }) (h1.hk.perm (hp.append_right _)) h1.sk (h1.xs _ (List.mem_cons_self ..)) (fun _ _ => rfl) (h1.pr _ (List.mem_cons_self ..)) (fun _ _ => rfl) rfl rfl rfl ⟨rfl, rfl, rfl⟩ (fun _ _ => id) h1.gds, h2⟩

/-- 공유 상태를 바꾼다. 명세의 상태는 그대로여야 한다. 자는 다른 호출은 이 호출과 채널을 나누지 않는다 -/
theorem Run.dat (h : Run K cf d m t rs W s) (hs : ∀ calls f, cf.sts d calls f = cf.sts d' calls f) (hd : ∀ f, f.r.task ≠ t → (∀ c ∈ rs.cs, ∀ c' ∈ f.g.rs.cs, c.b ≠ c'.b) → cf.Fk d f → cf.Fk d' f) (hg : Gds K cf d' m rs.pr rs.cs) : Run K cf d' m t rs W s := by
  obtain ⟨Q, calls, Wb, h1, h2⟩ := h
  have hj : ∀ f ∈ Q, ∀ c ∈ rs.cs, ∀ c' ∈ f.g.rs.cs, c.b ≠ c'.b := by
    obtain ⟨_, _, _, os, a1, -⟩ := h2
    intro f hf c hc c' hc' e
    have a2 : (ends (rs.cs ++ (Q.map kv).flatMap (·.2.cs))).Nodup := by
      have : (ends ((rs.cs ++ (Q.map kv).flatMap (·.2.cs)) ++ os)).Nodup := a1
      unfold ends at this ⊢
      rw [List.flatMap_append] at this
      exact (List.nodup_append.mp this).1
    unfold ends at a2
    rw [List.flatMap_append] at a2
    refine (List.nodup_append.mp a2).2.2 c.b (List.mem_flatMap.mpr ⟨c, hc, Chan.es_mem.mpr (.inr rfl)⟩) c'.b (List.mem_flatMap.mpr ⟨c', ?_, Chan.es_mem.mpr (.inr rfl)⟩) e
    exact List.mem_flatMap.mpr ⟨kv f, List.mem_map.mpr ⟨f, hf, rfl⟩, hc'⟩
  refine ⟨Q, calls, Wb, h1.res (rs' := rs) h1.hk h1.sk (h1.xs _ (List.mem_cons_self ..)) (fun _ _ => rfl) (h1.pr _ (List.mem_cons_self ..)) (fun _ _ => rfl) rfl rfl rfl ⟨rfl, rfl, rfl⟩ (fun f hf => hd f (h1.nin hf) (hj f hf)) hg, ?_⟩
  rw [← show cf.sts d calls = cf.sts d' calls from funext (hs calls)]; exact h2

/-- 더 알 것이 없는 채널을 놓아준다 -/
theorem Run.leave (ho : CfOk K cf) (h : Run K cf d m t { rs with cs := c :: rest } W s) {c' : Chan Λ} (h1 : cf.Os c') (ha : c'.a = c.a) (hb : Cb c c') (hS : ∀ l g x y, c.S l g x y → c'.S l g x y)
    (hJ : ∀ J J', c.J = some J → c'.J = some J' → ∀ l g x, J l g x → J' l g x := by (intro _ _ h; cases h)) : Run K cf d m t { rs with cs := rest } W s := by
  obtain ⟨Q, calls, Wb, h2, h3⟩ := h
  have h3 : Chs (cf.sts d calls) cf.Os (c :: (rest ++ (Q.map kv).flatMap (·.2.cs))) Wb m W s := h3
  refine ⟨Q, calls, Wb, h2.chan (rs := { rs with cs := c :: rest }) ⟨fun d hd => h2.gds.1 d (List.mem_cons_of_mem _ hd), h2.fit⟩, ?_⟩
  exact (h3.head (c' := c') ha hb (fun f g x y _ => hS _ g x y) fun _ J J' _ h h' => hJ J J' h h' _).leave h1 ((ho.os d calls (fun _ => [])) c' h1).1

/-- 채널을 더 잘 안다 -/
theorem Run.know (h : Run K cf d m t { rs with cs := c :: rest } W s) {c' : Chan Λ} (hg : Good K cf d m rs c') (ha : c'.a = c.a) (hb : Cb c c') (hS : ∀ l g x y, c.S l g x y → c'.S l g x y)
    (hJ : ∀ J J', c.J = some J → c'.J = some J' → ∀ l g x, J l g x → J' l g x := by (intro _ _ h; cases h)) : Run K cf d m t { rs with cs := c' :: rest } W s := by
  obtain ⟨Q, calls, Wb, h2, h3⟩ := h
  have h3 : Chs (cf.sts d calls) cf.Os (c :: (rest ++ (Q.map kv).flatMap (·.2.cs))) Wb m W s := h3
  refine ⟨Q, calls, Wb, h2.chan (rs := { rs with cs := c :: rest }) ⟨fun d hd => ?_, h2.fit⟩, h3.head (c' := c') ha hb (fun f g x y _ => hS _ g x y) fun _ J J' _ h h' => hJ J J' h h' _⟩
  rcases List.mem_cons.mp hd with rfl | hd
  · exact hg.pr rfl
  · exact h2.gds.1 d (List.mem_cons_of_mem _ hd)

/-- 채널을 다르게 본다. 새로 기대는 것은 이 호출이 쥔 다른 채널이 보증한다 -/
theorem Run.link (h : Run K cf d m t { rs with cs := c :: rest } W s) {c' : Chan Λ} (hg : Good K cf d m rs c') (ha : c'.a = c.a) (hb : c'.b = c.b) (hk : ∀ l, c'.kn l → c.kn l) (hn : Ln rest c'.nd)
    (hS : ∀ l g x y, c.S l g x y → c'.S l g x y) (hj : c'.J.isSome = c.J.isSome := by rfl)
    (hJ : ∀ J J', c.J = some J → c'.J = some J' → ∀ l g x, J l g x → J' l g x := by (intro _ _ h; cases h)) : Run K cf d m t { rs with cs := c' :: rest } W s := by
  obtain ⟨Q, calls, Wb, h2, h3⟩ := h
  have h3 : Chs (cf.sts d calls) cf.Os (c :: (rest ++ (Q.map kv).flatMap (·.2.cs))) Wb m W s := h3
  refine ⟨Q, calls, Wb, h2.chan (rs := { rs with cs := c :: rest }) ⟨fun d hd => ?_, h2.fit⟩, h3.link (c' := c') ha hb hk (fun p hp => .inr (hn.app p hp)) (fun f g x y _ => hS _ g x y) hj fun _ J J' _ h h' => hJ J J' h h' _⟩
  rcases List.mem_cons.mp hd with rfl | hd
  · exact hg.pr rfl
  · exact h2.gds.1 d (List.mem_cons_of_mem _ hd)

/-- 핸들을 `k`개 더 만들어도 된다 -/
theorem Bk.hroom (ho : CfOk K cf) (h : Bk K cf d m (some (t + 2)) [(t, rs)] Q calls Wb) {k : Nat} (hn : rs.hs.length + k ≤ cf.hm + 16 ∧ cf.par = true ∨ cf.par = false ∧ rs.hs.length + k < TMAX) (f : Nat → Option Λ) : E.C.ok (cf.sts d calls f) .trap ∨ Wb.V.n + k < TMAX := by
  cases hp : cf.par with
  | true => exact h.seats ho (hn.elim (·.1) fun h => by rw [hp] at h; cases h.1) hp f
  | false =>
    rw [(h.few1 hp).2]
    rcases hn with hn | hn
    · rw [hp] at hn; cases hn.2
    · exact .inr hn.2

variable {r : CS} {Q0 : AnsP E.C (Gh Λ X D U)} {cn : Canon}

/-- **`stream.new`, `future.new`** -/
theorem run_new (ho : CfOk K cf) (h : Run K cf d m t rs W s) {st : Bool} {ty : Option ValType} {c' : Nat → Nat → Nat → Nat → Chan Λ} (hn : rs.hs.length + 1 ≤ cf.hm + 16 ∧ cf.par = true ∨ cf.par = false ∧ rs.hs.length + 1 < TMAX)
    (hc : ∀ g h i j, (c' g h i j).a = g ∧ (c' g h i j).b = h ∧ Ln rs.cs (c' g h i j).nd ∧ (c' g h i j).S none [] (bornW st ty h j) (bornR st ty g i)) (hg : ∀ g h i j, Good K cf d m rs (c' g h i j))
    (hk : ∀ g h i j W, g ≠ h → 0 < i → i < 2 ^ 28 → 0 < j → j < 2 ^ 28 → i ≠ j → Run K cf d m t { rs with hs := (j, g) :: (i, h) :: rs.hs, cs := c' g h i j :: rs.cs } W s → Q0 [(.i64, i ||| (j <<< 32))] r W s) :
    EndsNewOk E K cn st ty r W s Q0 := by
  useI E.I, noHost
  have hr := run_room ho h
  obtain ⟨Q, calls, Wb, h1, h2⟩ := h
  have hT : CanTrap E W ∨ Wb.V.n + 1 < TMAX := by
    obtain ⟨f, _, _, _, -, -, -, -, -, -, -, -, rfl⟩ := h2
    exact h1.hroom ho hn f
  refine chs_new (c' := c') h2 hr hT (fun g h i j => ⟨(hc g h i j).1, (hc g h i j).2.1, (hc g h i j).2.2.1.app, (hc g h i j).2.2.2⟩) fun g h i j W' a1 a2 a3 a4 a5 a6 a7 a8 a9 => hk g h i j W' a1 a2 a3 a4 a5 a6 ⟨Q, calls, _, ?_, a9⟩
  refine h1.res (rs' := { rs with hs := (j, g) :: (i, h) :: rs.hs, cs := c' g h i j :: rs.cs }) ?_ h1.sk (h1.xs _ (List.mem_cons_self ..)) (fun _ _ => rfl) (h1.pr _ (List.mem_cons_self ..)) (fun _ _ => rfl) rfl rfl rfl ⟨rfl, rfl, rfl⟩ (fun _ _ => id) ⟨?_, h1.fit⟩
  · exact (h1.hk.add (o := h) a7).add (o := g) (by simp [upd, Ne.symm a6, a8])
  · intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact (hg g h i j).pr rfl
    · exact h1.gds.1 e he

/-- **끝 하나를 `task.return`으로 건넨다** -/
theorem run_give (ho : CfOk K cf) {i : Nat} {hs : List (Nat × Nat)} (h : Run K cf d m t { rs with hs := (i, c.b) :: hs, cs := c :: rest } W s) (ht : r.task = t) {st : Bool} {ty : Option ValType} {c0 : Canon} {a : CoreValType} {rts : List ValType} {v : Nat → Val} {x' : Option X}
    (hty : rts = [if st then .stream ty else .future ty] ∧ v = if st then .stream else .future) (hrt : ValType.beqList rts r.ex.ft.result = true) (hft : r.ex.ft.result = rts)
    (h1 : r.ex.canon.cx.async_ = true ∧ c0.cx.stringEncoding = r.ex.canon.cx.stringEncoding ∧ c0.cx.mem = r.ex.canon.cx.mem) (ha : a = .i32) (hrf : r.ret = false) (hso : r.solo = true)
    (hca : c1.a = c.a) (hcb : Cb c c1) {l1 : Option Λ} (hS : ∀ l g x y, c.S l g x y → EndOk y st ty ∧ c1.S l1 g x { y with owned := false, index := none })
    (hok : ∀ calls f, calls (t + 1) = rs.x → (∃ g x y, c.S (f c.b) g x y) → E.C.ok (cf.sts d calls f) (.ret (t + 1) [v c.b]) ∧ E.C.next (cf.sts d calls f) (.ret (t + 1) [v c.b]) = cf.sts d' (upd calls (t + 1) x') (upd f c.b l1))
    (hd : ∀ f, cf.Fk d f → cf.Fk d' f) (hg : Gds K cf d' m rs.pr (c1 :: rest))
    (hk : ∀ W s, Run K cf d' m t { rs with hs := hs, cs := c1 :: rest, x := x' } W s → Q0 [] { r with ret := true } W s) (hj : c.J = none := by rfl) : TaskRetOk E K cn rts c0 [(a, i)] r W s Q0 := by
  useI E.I, noHost
  subst ht
  obtain ⟨Q, calls, Wb, h2, h3⟩ := h
  have hb : Bk K cf d' m (some (r.task + 2)) [(r.task, { rs with hs := hs, cs := c1 :: rest, x := x' })] Q (upd calls (r.task + 1) x') { Wb with V := { Wb.V with hd := upd Wb.V.hd i none, n := Wb.V.n - 1 } } := by
    refine h2.res (rs' := { rs with hs := hs, cs := c1 :: rest, x := x' }) ?_ h2.sk (by simp [upd]) (fun u hu => by simp [upd, hu]) (h2.pr _ (List.mem_cons_self ..)) (fun _ _ => rfl) rfl rfl rfl ⟨rfl, rfl, rfl⟩ (fun f _ => hd f) hg
    exact Hk.rem (o := c.b) h2.hk
  have hx : calls (r.task + 1) = rs.x := h2.xs _ (List.mem_cons_self ..)
  have hR : ([(r.task, ({ rs with hs := (i, c.b) :: hs, cs := c :: rest } : Rs Λ X))] = [] ∨ ∃ t' rs', [(r.task, ({ rs with hs := (i, c.b) :: hs, cs := c :: rest } : Rs Λ X))] = [(t', rs')] ∧ some (r.task + 2) = some (t' + 2)) := .inr ⟨_, _, rfl, rfl⟩
  exact chs_ret (cs := rest ++ (Q.map kv).flatMap (·.2.cs)) (c := c) (c1 := c1) (sts := cf.sts d calls) (sts' := cf.sts d' (upd calls (r.task + 1) x')) (Wb := Wb) (l1 := l1) (v := v) (ho.nw _ _) (ho.os _ _ _) hb.goods hty hrt hft h1 ha (h2.room ho hR)
    (fun f => hb.room ho (.inr ⟨_, _, rfl, rfl⟩) f) (Hk.top (o := c.b) h2.hk) h3 hrf (by rw [h2.q0.1]) hso hj hca hcb hS (hok calls · hx) fun W s h => hk W s ⟨Q, _, _, hb, h⟩

/-- **스칼라를 `task.return`으로 돌려준다**. 명세가 그 결과를 허락하는지는 이 호출의 기록과 쥔 채널의 장부를 보고 안다 -/
theorem run_ret (ho : CfOk K cf) (h : Run K cf d m t rs W s) (ht : r.task = t) (h0 : E.mi.MEMS[0]? = some 0) {c0 : Canon} {rts : List ValType} {xs : List (CoreValType × Nat)} (res : List Val) {x' : Option X} (hrt : ValType.beqList rts r.ex.ft.result = true)
    (h1 : r.ex.canon.cx.async_ = true ∧ c0.cx.stringEncoding = r.ex.canon.cx.stringEncoding ∧ c0.cx.mem = 0 ∧ r.ex.canon.cx.mem = 0) (h2 : r.ex.ft.result.all isOne ∧ r.ex.ft.result.length ≤ 16) (hrf : r.ret = false) (hso : r.solo = true)
    (hx : (List.zipWith Lib.one r.ex.ft.result res).mapM valNat = some xs) (hf : FitsL AnyH r.ex.ft.result res)
    (hok : ∀ calls f, calls (t + 1) = rs.x → (∀ c ∈ rs.cs, ∃ g, c.Sg (f c.b) g) → E.C.ok (cf.sts d calls f) (.ret (t + 1) res) ∧ E.C.next (cf.sts d calls f) (.ret (t + 1) res) = cf.sts d' (upd calls (t + 1) x') f)
    (hd : ∀ f, cf.Fk d f → cf.Fk d' f) (hg : Gds K cf d' m rs.pr rs.cs)
    (hk : ∀ W s, Run K cf d' m t { rs with x := x' } W s → Q0 [] { r with ret := true } W s) : TaskRetOk E K cn rts c0 xs r W s Q0 := by
  useI E.I, noHost
  subst ht
  have hr := run_room ho h
  obtain ⟨Q, calls, Wb, b1, b2⟩ := h
  have hnb := b2.L.2.2.2.1
  obtain ⟨f, ob, got, os, a1, a2, a3, a4, a5, a6, hnl, a7, rfl⟩ := b2
  obtain ⟨o1, o2⟩ := hok calls f (b1.xs _ (List.mem_cons_self ..)) fun c hc => by
    exact ⟨_, (a4 c (List.mem_append_left _ hc)).sg⟩
  refine ret_one h0 res hrt h1 h2 hr hx hf ⟨hrf, by rw [hnb, b1.q0.1], o1⟩ ⟨_, run_moves (d := d') (m := m) (t := r.task) (rs := { rs with x := x' }) ho, ?_, hk⟩ hso
  refine ⟨Q, upd calls (r.task + 1) x', Wb, ?_, f, ob, got, os, a1, a2, a3, a4, a5, a6, hnl, a7, by rw [o2]⟩
  exact b1.res (rs' := { rs with x := x' }) b1.hk b1.sk (by simp [upd]) (fun u hu => by simp [upd, hu]) (b1.pr _ (List.mem_cons_self ..)) (fun _ _ => rfl) rfl rfl rfl ⟨rfl, rfl, rfl⟩ (fun f _ => hd f) hg

/-! ## 읽기, 쓰기, 취소 -/

section
variable {m2 : List Val → Mp} {Nx : Option Λ → List Val → Nat × Nat × Nat → Chan Λ → Prop}

/-- 답을 받고 이어 간다 -/
theorem cont_run (hm : ∀ l got ev c', Nx l got ev c' → ∀ g s, m1 (upd g c1.b got) s → m2 got g s) (h : Bk K cf d m (some (t + 2)) [(t, rs)] Q calls Wb) (gk : ∀ l got ev c', Nx l got ev c' → Gds K cf d (m2 got) rs.pr (c' :: rest))
    (hk : ∀ l got ev c' W s, Nx l got ev c' → Run K cf d (m2 got) t { rs with cs := c' :: rest } W s → Q0 [(.i32, ev.2.2)] r W s) :
    ContN Q0 (cf.sts d calls) cf.Os c1.b (rest ++ (Q.map kv).flatMap (·.2.cs)) Nx Wb m1 r := by
  intro l got ev c' W s h1 h2
  exact hk l got ev c' W s h1 ⟨Q, calls, Wb, h.chan (cs := c' :: rest) (gk l got ev c' h1), h2.mono fun g => hm _ _ _ _ h1 g _⟩

/-- import 안에서 자도 된다 -/
theorem slp_run [Inhabited U] (hS : c1.Slp cw) (hr : r.me = none) (hso : r.solo = true) (has : r.ex.ft.async_ = true) (hm : ∀ l got ev c', Nx l got ev c' → ∀ g s, m1 (upd g c1.b got) s → m2 got g s)
    (h : Bk K cf d m (some (r.task + 2)) [(r.task, rs)] Q calls Wb) (gw : Gds K cf d m1 rs.pr (cw :: rest)) (gk : ∀ l got ev c', Nx l got ev c' → Gds K cf d (m2 got) rs.pr (c' :: rest))
    (hk : ∀ l got ev c' W s, Nx l got ev c' → Run K cf d (m2 got) r.task { rs with cs := c' :: rest } W s → Q0 [(.i32, ev.2.2)] r W s) :
    c1.Slp cw ∧ (r.ex.ft.async_ = true ∨ K.syn) ∧ ∃ gh, (∀ W s, Chs (cf.sts d calls) cf.Os (cw :: (rest ++ (Q.map kv).flatMap (·.2.cs))) { Wb with L := upd Wb.L r.a (some ⟨gh, r, .on (.waitable c1.a)⟩) } m1 W s → Inv K cf W s) ∧
      ∀ W s, Inv K cf W s → W.L r.a = some ⟨gh, r, .on (.waitable c1.a)⟩ → ∃ (sts' : (Nat → Option Λ) → E.C.W) (cs' : _) (Wb' : _) (M' : _), Chs sts' cf.Os (cw :: cs') Wb' M' W s ∧ ContN Q0 sts' cf.Os c1.b cs' Nx { Wb' with L := upd Wb'.L r.a none } M' r := by
  refine ⟨hS, .inl has, ⟨d, { rs with cs := cw :: rest }, m1, default⟩, fun W s h2 => ?_, fun W s h2 h3 => ?_⟩
  · have hb := h.chan (cs := cw :: rest) gw
    have hb' := hb.sleep (g := ⟨d, { rs with cs := cw :: rest }, m1, default⟩) (r := r) (k := .on (.waitable c1.a)) (ex' := some (r.task + 2)) rfl rfl rfl ⟨hr, hso, rfl, rfl, rfl, fun c hc => (gw.1 c hc).pr rfl⟩ (.inl rfl)
    refine ⟨d, m1, some (r.task + 2), _ :: Q, calls, (fun h => by cases h), fun i hi => ⟨_, List.mem_cons_self .., (Option.some.inj hi).symm, _, rfl⟩, _, hb', ?_⟩
    rw [CS.a_main hr] at h2
    rw [← h.exv]
    exact h2
  · obtain ⟨d', m', ex, Q', calls', -, -, h2⟩ := h2
    rw [CS.a_main hr] at h3 ⊢
    obtain ⟨-, Q', Wb', b1, b2⟩ := wd_find h2 h3
    obtain ⟨-, -, e1, e2, e3, e4⟩ := b1.slp _ (List.mem_cons_self ..)
    dsimp only at e1 e2 e3 e4
    subst e2 e3
    refine ⟨cf.sts d calls', _, Wb', m1, b2, ?_⟩
    have hb := b1.wake (.inr e1) rfl e4
    have := cont_run (c1 := c1) (rest := rest) hm hb (fun l got ev c' h => gk l got ev c' h) (hk := hk)
    have e : ({ Wb' with L := upd Wb'.L (r.task + 2) none } : CW E.C (WT (Gh Λ X D U))) = { Wb' with L := upd Wb'.L (r.task + 2) none, ex := some (r.task + 2) } := by rw [← e1, ← b1.exv]
    rw [e]; exact this

/-- **기다리는 읽기와 쓰기** -/
theorem run_copy [Inhabited U] (ho : CfOk K cf) (h : Run K cf d m t { rs with cs := c :: rest } W s) (ht : r.task = t) (hr : r.me = none) (hso : r.solo = true) (has : r.ex.ft.async_ = true) {st rd : Bool} {ty : Option ValType} {cc : Canon} {xs : List (CoreValType × Nat)} (hcc : cc.cx.async_ = false)
    (hG : ∀ hd, (∀ p ∈ rs.hs, hd p.1 = some p.2) → c.Go K cn c1 m m1 hd s (· = c.a) hd id (copyP st rd ty cc xs)) (hT : c1.Tk Nx) (hS : c1.Slp cw) (hm : ∀ l got ev c', Nx l got ev c' → ∀ g s, m1 (upd g c1.b got) s → m2 got g s)
    (g1 : Gds K cf d m1 rs.pr (c1 :: rest)) (gw : Good K cf d m1 rs cw) (gk : ∀ l got ev c', Nx l got ev c' → Gds K cf d (m2 got) rs.pr (c' :: rest))
    (hk : ∀ l got ev c' W s, Nx l got ev c' → Run K cf d (m2 got) t { rs with cs := c' :: rest } W s → Q0 [(.i32, ev.2.2)] r W s) : CopyOk E K (Inv K cf) cn st rd ty cc xs r W s Q0 := by
  subst ht
  obtain ⟨Q, calls, Wb, h1, h2⟩ := h
  have hR : ([(r.task, ({ rs with cs := c :: rest } : Rs Λ X))] = [] ∨ ∃ t' rs', [(r.task, ({ rs with cs := c :: rest } : Rs Λ X))] = [(t', rs')] ∧ some (r.task + 2) = some (t' + 2)) := .inr ⟨_, _, rfl, rfl⟩
  refine chs_copy (cs := rest ++ (Q.map kv).flatMap (·.2.cs)) (c := c) (c1 := c1) (cw := cw) (Wb := Wb) (ho.nw _ _) (ho.os _ _ _) (h1.chan (cs := c1 :: rest) g1).goods (h1.room ho hR) (hG _ h1.hd1) h2 hT (cont_run (rs := { rs with cs := c :: rest }) hm h1 gk hk) ?_
  rw [if_neg (by rw [hcc]; decide)]
  exact slp_run (rs := { rs with cs := c :: rest }) hS hr hso has hm h1 ⟨fun e he => (List.mem_cons.mp he).elim (fun e' => by rw [e']; exact gw.pr rfl) fun he => g1.1 e (List.mem_cons_of_mem _ he), g1.2⟩ gk hk

/-- **기다리지 않는 읽기와 쓰기** -/
theorem run_copyA (ho : CfOk K cf) (h : Run K cf d m t { rs with cs := c :: rest } W s) (ht : r.task = t) {st rd : Bool} {ty : Option ValType} {cc : Canon} {xs : List (CoreValType × Nat)} (hcc : cc.cx.async_ = true)
    (hG : ∀ hd, (∀ p ∈ rs.hs, hd p.1 = some p.2) → c.Go K cn c1 m m1 hd s (· = c.a) hd id (copyP st rd ty cc xs)) (hT : c1.Tk Nx) (hm : ∀ l got ev c', Nx l got ev c' → ∀ g s, m1 (upd g c1.b got) s → m2 got g s)
    (g1 : Gds K cf d m1 rs.pr (c1 :: rest)) (gk : ∀ l got ev c', Nx l got ev c' → Gds K cf d (m2 got) rs.pr (c' :: rest))
    (hb : ∀ W s, Run K cf d m1 t { rs with cs := c1 :: rest } W s → Q0 [(.i32, BLOCKED)] r W s)
    (hk : ∀ l got ev c' W s, Nx l got ev c' → Run K cf d (m2 got) t { rs with cs := c' :: rest } W s → Q0 [(.i32, ev.2.2)] r W s) : CopyOk E K (Inv K cf) cn st rd ty cc xs r W s Q0 := by
  subst ht
  obtain ⟨Q, calls, Wb, h1, h2⟩ := h
  have hR : ([(r.task, ({ rs with cs := c :: rest } : Rs Λ X))] = [] ∨ ∃ t' rs', [(r.task, ({ rs with cs := c :: rest } : Rs Λ X))] = [(t', rs')] ∧ some (r.task + 2) = some (t' + 2)) := .inr ⟨_, _, rfl, rfl⟩
  have b1 := h1.chan (cs := c1 :: rest) g1
  refine chs_copy (cs := rest ++ (Q.map kv).flatMap (·.2.cs)) (c := c) (c1 := c1) (cw := c1) (Wb := Wb) (ho.nw _ _) (ho.os _ _ _) b1.goods (h1.room ho hR) (hG _ h1.hd1) h2 hT (cont_run (rs := { rs with cs := c :: rest }) hm h1 gk hk) ?_
  rw [if_pos hcc]
  exact fun W s h => hb W s ⟨Q, calls, Wb, b1, h⟩

/-- **기다리는 취소** -/
theorem run_cancel [Inhabited U] (ho : CfOk K cf) (h : Run K cf d m t { rs with cs := c :: rest } W s) (ht : r.task = t) (hr : r.me = none) (hso : r.solo = true) (has : r.ex.ft.async_ = true) {st rd : Bool} {ty : Option ValType} {xs : List (CoreValType × Nat)}
    (hG : ∀ hd, (∀ p ∈ rs.hs, hd p.1 = some p.2) → c.Go K cn c1 m m1 hd s (· = c.a) hd id (cancelP st rd ty false xs)) (hT : c1.Tk Nx) (hS : c1.Slp cw) (hm : ∀ l got ev c', Nx l got ev c' → ∀ g s, m1 (upd g c1.b got) s → m2 got g s)
    (g1 : Gds K cf d m1 rs.pr (c1 :: rest)) (gw : Good K cf d m1 rs cw) (gk : ∀ l got ev c', Nx l got ev c' → Gds K cf d (m2 got) rs.pr (c' :: rest))
    (hk : ∀ l got ev c' W s, Nx l got ev c' → Run K cf d (m2 got) t { rs with cs := c' :: rest } W s → Q0 [(.i32, ev.2.2)] r W s) : CancelOk E K (Inv K cf) cn st rd ty false xs r W s Q0 := by
  subst ht
  obtain ⟨Q, calls, Wb, h1, h2⟩ := h
  have hR : ([(r.task, ({ rs with cs := c :: rest } : Rs Λ X))] = [] ∨ ∃ t' rs', [(r.task, ({ rs with cs := c :: rest } : Rs Λ X))] = [(t', rs')] ∧ some (r.task + 2) = some (t' + 2)) := .inr ⟨_, _, rfl, rfl⟩
  refine chs_cancel (cs := rest ++ (Q.map kv).flatMap (·.2.cs)) (c := c) (c1 := c1) (cw := cw) (Wb := Wb) (ho.nw _ _) (ho.os _ _ _) (h1.chan (cs := c1 :: rest) g1).goods (h1.room ho hR) (hG _ h1.hd1) h2 hT (cont_run (rs := { rs with cs := c :: rest }) hm h1 gk hk) ?_
  rw [if_neg (by decide)]
  exact slp_run (rs := { rs with cs := c :: rest }) hS hr hso has hm h1 ⟨fun e he => (List.mem_cons.mp he).elim (fun e' => by rw [e']; exact gw.pr rfl) fun he => g1.1 e (List.mem_cons_of_mem _ he), g1.2⟩ gk hk

/-- **기다리지 않는 취소** -/
theorem run_cancelA (ho : CfOk K cf) (h : Run K cf d m t { rs with cs := c :: rest } W s) (ht : r.task = t) {st rd : Bool} {ty : Option ValType} {xs : List (CoreValType × Nat)}
    (hG : ∀ hd, (∀ p ∈ rs.hs, hd p.1 = some p.2) → c.Go K cn c1 m m1 hd s (· = c.a) hd id (cancelP st rd ty true xs)) (hT : c1.Tk Nx) (hm : ∀ l got ev c', Nx l got ev c' → ∀ g s, m1 (upd g c1.b got) s → m2 got g s)
    (g1 : Gds K cf d m1 rs.pr (c1 :: rest)) (gk : ∀ l got ev c', Nx l got ev c' → Gds K cf d (m2 got) rs.pr (c' :: rest))
    (hb : ∀ W s, Run K cf d m1 t { rs with cs := c1 :: rest } W s → Q0 [(.i32, BLOCKED)] r W s)
    (hk : ∀ l got ev c' W s, Nx l got ev c' → Run K cf d (m2 got) t { rs with cs := c' :: rest } W s → Q0 [(.i32, ev.2.2)] r W s) : CancelOk E K (Inv K cf) cn st rd ty true xs r W s Q0 := by
  subst ht
  obtain ⟨Q, calls, Wb, h1, h2⟩ := h
  have hR : ([(r.task, ({ rs with cs := c :: rest } : Rs Λ X))] = [] ∨ ∃ t' rs', [(r.task, ({ rs with cs := c :: rest } : Rs Λ X))] = [(t', rs')] ∧ some (r.task + 2) = some (t' + 2)) := .inr ⟨_, _, rfl, rfl⟩
  have b1 := h1.chan (cs := c1 :: rest) g1
  refine chs_cancel (cs := rest ++ (Q.map kv).flatMap (·.2.cs)) (c := c) (c1 := c1) (cw := c1) (Wb := Wb) (ho.nw _ _) (ho.os _ _ _) b1.goods (h1.room ho hR) (hG _ h1.hd1) h2 hT (cont_run (rs := { rs with cs := c :: rest }) hm h1 gk hk) ?_
  rw [if_pos rfl]
  exact fun W s h => hb W s ⟨Q, calls, Wb, b1, h⟩

/-- **콜백으로 온 사건을 받는다** -/
theorem run_take (h : Run K cf d m1 t { rs with cs := c1 :: rest } W s) (hT : c1.Tk Nx) (hm : ∀ l got ev c', Nx l got ev c' → ∀ g s, m1 (upd g c1.b got) s → m2 got g s) (gk : ∀ l got ev c', Nx l got ev c' → Gds K cf d (m2 got) rs.pr (c' :: rest))
    {T : Prop} {tk : Nat → Prop} {Q1 : Nat × Nat × Nat → HV → Prop} (hk : ∀ l got ev c' V, Nx l got ev c' → Run K cf d (m2 got) t { rs with cs := c' :: rest } { W with V := V } s → Q1 ev V) : TakeEv W.V T tk c1.a Q1 := by
  obtain ⟨Q, calls, Wb, h1, h2⟩ := h
  exact chs_take (cs := rest ++ (Q.map kv).flatMap (·.2.cs)) hT h2 fun l got ev c' V a1 a2 => hk l got ev c' V a1 ⟨Q, calls, Wb, h1.chan (rs := { rs with cs := c1 :: rest }) (cs := c' :: rest) (gk l got ev c' a1), a2.mono fun g => hm _ _ _ _ a1 g _⟩
end

/-- **끝을 버린다**. 버린 뒤의 채널 `c1`을 아직 쥐고 있다: 명세의 장부에 대해 아는 것이 남는다 -/
theorem run_drop (ho : CfOk K cf) {i o : Nat} {hs : List (Nat × Nat)} (h : Run K cf d m t { rs with hs := (i, o) :: hs, cs := c :: rest } W s) {st rd : Bool} {ty : Option ValType} {xs : List (CoreValType × Nat)}
    (hG : ∀ hd, hd i = some o → c.Go K cn c1 m m hd s (fun _ => True) (upd hd i none) (· - 1) (dropEndP st rd ty xs)) (hg : Good K cf d m rs c1)
    (hk : ∀ W s, Run K cf d m t { rs with hs := hs, cs := c1 :: rest } W s → Q0 [] r W s) : DropEndOk E K cn st rd ty xs r W s Q0 := by
  useI E.I, noHost
  have hr := run_room ho h
  obtain ⟨Q, calls, Wb, h1, h2⟩ := h
  have hb : Bk K cf d m (some (t + 2)) [(t, { rs with hs := hs, cs := c1 :: rest })] Q calls { Wb with V := { Wb.V with hd := upd Wb.V.hd i none, n := Wb.V.n - 1 } } := by
    refine h1.res (rs' := { rs with hs := hs, cs := c1 :: rest }) (Hk.rem (o := o) h1.hk) h1.sk (h1.xs _ (List.mem_cons_self ..)) (fun _ _ => rfl) (h1.pr _ (List.mem_cons_self ..)) (fun _ _ => rfl) rfl rfl rfl ⟨rfl, rfl, rfl⟩ (fun _ _ => id) ⟨fun e he => ?_, h1.fit⟩
    rcases List.mem_cons.mp he with rfl | he
    · exact hg.pr rfl
    · exact h1.gds.1 e (List.mem_cons_of_mem _ he)
  refine ⟨hr, (chs_go (cs := rest ++ (Q.map kv).flatMap (·.2.cs)) (c := c) (c1 := c1) (hG _ (Hk.top (o := o) h1.hk)) h2).mono ?_⟩
  rintro _ V' s' ⟨-, h⟩
  exact ⟨_, run_moves (d := d) (m := m) (t := t) (rs := { rs with hs := hs, cs := c1 :: rest }) ho, ⟨Q, calls, _, hb, h⟩, hk⟩

/-! ## 들어오고 끝난다 -/

/-- **콜백이 0을 돌려준다**: 결과는 이미 돌려주었고, 가진 것이 없다 -/
theorem run_exit (ho : CfOk K cf) (h : Run K cf d m t { x := rs.x } W s) (ht : r.task = t) (hso : r.solo = true) (hrt : r.ret = true) (hcb : IsCb r.ex) (hm : ∀ got, m got s → cf.M d got s) : Back1 E K (Inv K cf) [i32c 0] r W s := by
  subst ht
  refine ⟨0, by decide, rfl, .one hrt hso, ?_⟩
  obtain ⟨Q, calls, Wb, h1, h2⟩ := h
  have he : Exc r.ex = true := by unfold Exc; obtain ⟨cb, h⟩ := hcb.cb; rw [hcb.as, h]; simp
  have hm2 := h2.mono (M' := cf.M d) hm
  obtain ⟨f, ob, got, os, a1, a2, a3, a4, a5, a6, hnl, a7, rfl⟩ := hm2
  refine ⟨d, cf.M d, none, Q, calls, fun _ => rfl, (fun _ h => by cases h), { Wb with nt := Wb.nt - 1, ex := none }, ?_, f, ob, got, os, a1, a2, a3, a4, a5, a6, hnl, a7, ?_⟩
  · refine ⟨h1.hk, h1.sk, (List.nodup_cons.mp h1.tk).2, fun a ha => h1.xs a (List.mem_cons_of_mem _ ha), fun a ha => h1.pr a (List.mem_cons_of_mem _ ha), fun u hu => ?_, h1.L, h1.Ln, ?_, rfl, h1.q0, fun f hf => ?_, (fun a ha => by cases ha), ho.fit d⟩
    · by_cases e : u = r.task
      · subst e; exact h1.pr _ (List.mem_cons_self ..)
      · exact h1.prn u fun a ha => (List.mem_cons.mp ha).elim (fun h => by rw [h]; exact e) (hu a)
    · show Wb.nt - 1 = _; rw [h1.nt]; simp
    · have b1 := h1.slp f hf
      refine ⟨b1.1, b1.2.1, ?_⟩
      have b2 := b1.2.2
      split at b2
      · exact b2
      · exact (h1.nin hf (by simpa using b2.1.symm)).elim
      · exact b2
      · exact b2
      · exact b2
  · unfold fin; rw [he]; rfl

/-- **콜백이 `WAIT`을 돌려준다** -/
theorem run_wait {w i : Nat} {es : List Nat} {k : Nat} {ws : List (Nat × List Nat × Nat)} (h : Run K cf d m t { rs with ws := (w, es, k) :: ws } W s) (ht : r.task = t) (hso : r.solo = true) (hme : r.me = none) (hi : i < 2 ^ 28) (hh : (i, w) ∈ rs.hs) (hp : cf.par = true) (u : U)
    (hF : cf.Fk d ⟨⟨d, { rs with ws := (w, es, k + 1) :: ws }, m, u⟩, r, .set w⟩) (hf : Fit K cf d (cf.M d)) (hm : ∀ got, m got s → cf.M d got s) : Back1 E K (Inv K cf) [i32c (i * 16 + 2)] r W s := by
  subst ht
  refine ⟨i * 16 + 2, by omega, rfl, ?_⟩
  obtain ⟨Q, calls, Wb, h1, h2⟩ := h
  have hq := h2.L
  have hsk : Sk ((w, es, k) :: (ws ++ (Q.map kv).flatMap (·.2.ws))) Wb.V.ob := h1.sk
  have hm2 := h2.mono (M' := cf.M d) hm
  obtain ⟨f, ob, got, os, a1, a2, a3, a4, a5, a6, hnl, a7, rfl⟩ := hm2
  have now : ob w = some (.wset es k) := by
    rcases a3 w with h | ⟨h, -⟩
    · exact h.trans hsk.top
    · rw [hsk.top] at h; rcases h with h | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  unfold After
  rw [show (i * 16 + 2) % 16 = 2 by omega, show (i * 16 + 2) / 16 = i by omega]
  refine ⟨fun h => ?_, fun _ => ?_⟩
  · have := h.2.2; rw [hq.2.2.2.2.2.1, h1.q0.2.2] at this; cases this
  refine ⟨⟨d, { rs with ws := (w, es, k + 1) :: ws }, m, u⟩, w, es, k, h1.hd1 (i, w) hh, now, ?_⟩
  let Wc : CW E.C (WT (Gh Λ X D U)) := { Wb with V := { Wb.V with ob := upd Wb.V.ob w (some (.wset es (k + 1))) } }
  have b1 : Bk K cf d (cf.M d) (some (r.task + 2)) [(r.task, { rs with ws := (w, es, k + 1) :: ws })] Q calls Wc := by
    refine Bk.res (d' := d) h1 (rs' := { rs with ws := (w, es, k + 1) :: ws }) h1.hk (hsk.set) (h1.xs _ (List.mem_cons_self ..)) (fun _ _ => rfl) (h1.pr _ (List.mem_cons_self ..)) (fun _ _ => rfl) rfl rfl rfl ⟨rfl, rfl, rfl⟩ (fun _ _ => id) ⟨fun c hc => ?_, hf⟩
    exact (hf _ hF c hc).pr rfl
  have b2 := b1.sleep (g := ⟨d, { rs with ws := (w, es, k + 1) :: ws }, m, u⟩) (r := r) (k := .set w) (ex' := none) rfl rfl rfl ⟨hme, hso, hp, hF, _, _, _, rfl⟩ (.inr rfl)
  refine ⟨d, cf.M d, none, _ :: Q, calls, fun _ => rfl, (fun _ h => by cases h), _, b2, f, upd ob w (some (.wset es (k + 1))), got, os, a1, a2, ?_, ?_, ?_, ?_, hnl, a7, rfl⟩
  · intro u
    simp only [Wc, upd]
    by_cases hu : u = w
    · simp [hu]
    · simp only [if_neg hu]; exact a3 u
  all_goals
    have nw : ∀ (c : Chan Λ) g, c.At f ob g → c.a ≠ w ∧ c.b ≠ w := fun c g h => by
      constructor <;> (intro e; cases hj : c.J with
        | none => obtain ⟨x, y, a, b, -⟩ := h.e hj; first | (rw [e, now] at a; cases a; done) | (rw [e, now] at b; cases b)
        | some J => obtain ⟨x, a, -⟩ := h.s hj; first | (rw [e, now] at a; cases a; done) | (rw [Chan.ab hj] at e; rw [e, now] at a; cases a))
  · intro c hc
    have h := nw c _ (a4 c hc)
    exact (a4 c hc).keep (by simp only [upd, if_neg h.1]) (by simp only [upd, if_neg h.2]) rfl
  · intro c hc
    have h := nw c _ (a5 c hc)
    exact (a5 c hc).keep (by simp only [upd, if_neg h.1]) (by simp only [upd, if_neg h.2]) rfl
  · intro u x hu hx
    simp only [upd] at hx
    split at hx
    · cases hx; trivial
    · exact a6 u x hu hx
end
end Jeongbon.Assemble.React.Multi
