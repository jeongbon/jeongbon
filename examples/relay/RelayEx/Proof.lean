import RelayEx.Link
import RelayEx.Fn._async_lift_run.Proof
import RelayEx.Fn._callback__async_lift_run.Proof
import Jeongbon.Assemble.BootMem

/-! # relay 컴포넌트의 최종 정리 -/

namespace RelayEx
open Jeongbon Jeongbon.Wasm Jeongbon.Logic Jeongbon.Logic.Conc Jeongbon.Rules Jeongbon.Assemble Jeongbon.Assemble.React Jeongbon.Lib Jeongbon.Tool Jeongbon.Abi Asm

jb_co_link RelayEx

section
variable {I : Impl} {names : Nat → Option String}

theorem kok (I : Impl) (_ : NamesOk Asm.imps names) : KOk.{0} (envOf I M prog tys names) (Kt F m) := kok_of (by simp) (by simp)

theorem only {nm : String} {e : Export} (h : prog.iface.exports nm = some e) : nm = "run" ∧ e = run := by
  have h : (if nm = "run" then some run else none) = some e := h
  split at h <;> cases h
  exact ⟨‹_›, rfl⟩

theorem flight_ok {t x o i ws j : Nat} {st : Bool} {s0 : store} (hx : x < 2 ^ 32) (hm : Mem m s0) :
    FlightOk (envOf I M prog tys names) (base t x o i ws j st) o (sub x i ws st) [.int x] out s0 where
  quiet := by
    constructor
    all_goals
      intro a b h
      simp only [base, wait, picB, upd] at h
      split at h <;> cases h
  ncan := by cases st <;> rfl
  lim := by cases st <;> exact ⟨rfl, rfl⟩
  st := by
    have hl : 1048576 + 4 ≤ mlen s0 m := by rw [hm.2]; decide
    cases st
    · exact .inl ⟨rfl, ⟨⟨rfl, rfl⟩, ⟨rfl, rfl, Nat.le_of_ble_eq_true rfl⟩, Nat.le_of_ble_eq_true rfl, ⟨_, rfl, rfl⟩, ⟨⟨by omega, by omega⟩, trivial⟩, 1048576, rfl, by decide, hl, by decide, hm.1⟩, rfl, _, x, rfl, rfl⟩
    · exact .inr ⟨rfl, rfl, ⟨rfl, rfl⟩, ⟨rfl, Nat.le_of_ble_eq_true rfl⟩, 1048576, rfl, by decide, hl, by decide, hm.1⟩
  room _ := .inl (show 1 < TMAX by decide)

theorem moves (I : Impl) : Moves (envOf I M prog tys names) (Kt F m) (Inv m) := by
  useI I, noHost
  refine moves_cover ?_
  rintro W s (⟨rfl, h⟩ | ⟨t, x, o, i, ws, j, st, s0, h1, h2, h3, h4, h5⟩)
  · exact ⟨fun W s => W = { w := .idle } ∧ Mem m s, moves_quiet closed (by rintro _ _ ⟨rfl, -⟩; exact quiet0), ⟨rfl, h⟩, fun _ _ h => .inl h⟩
  · exact ⟨_, moves_flight closed mem0 (flight_ok h2 h3), h5, fun W s h => .inr ⟨t, x, o, i, ws, j, st, s0, h1, h2, h3, h4, h⟩⟩

theorem back_wait {vs : List val} {t x o i ws j : Nat} {st : Bool} {s : store} (hn : Num o i ws j) (hx : x < 2 ^ 32) (hm : Mem m s) (hs : Saved m i j s) (hv : vs = [i32c (j * 16 + 2)]) :
    Back1 (envOf I M prog tys names) (Kt F m) (Inv m) vs (cs t x) (busy t (ph t x o st) (pic o i ws j 0 (sub x i ws st))) s := by
  have hj := hn.2.2.2.2.2
  refine ⟨_, by omega, hv, ?_⟩
  unfold React.After
  rw [show (j * 16 + 2) % 16 = 2 by omega, show (j * 16 + 2) / 16 = j by omega]
  refine ⟨fun h => (by cases h.2.2), fun _ => ?_⟩
  refine ⟨(), ws, [o], 0, by simp [busy, pic, upd], by simp [busy, pic, upd], ?_⟩
  have h := wait_inv (t := t) (st := st) hn hx hm hs
  have e : ({ pic o i ws j 0 (sub x i ws st) with ob := upd (pic o i ws j 0 (sub x i ws st)).ob ws (some (.wset [o] (0 + 1))) } : HV) = pic o i ws j 1 (sub x i ws st) := by hv_same [pic]
  unfold busy
  dsimp only
  rw [e]
  exact h

theorem back_done {vs : List val} {t : Nat} {r : CS} {s : store} (h1 : r.ret = true ∧ r.solo = true) (h2 : r.ex = run) (hm : Mem m s) (hv : vs = [i32c 0]) :
    Back1 (envOf I M prog tys names) (Kt F m) (Inv m) vs r (busy t .idle {}) s :=
  ⟨0, by decide, hv, .one h1.1 h1.2, .inl ⟨by unfold fin; rw [h2]; rfl, hm⟩⟩

theorem run_ok (hN : NamesOk Asm.imps names) : ExpOk (envOf I M prog tys names) (Kt F m) (Inv m) "run" run := by
  useI I, noHost
  refine exp_cb closed mem0 rfl ⟨rfl, rfl⟩ rfl ⟨rfl, Nat.le_of_ble_eq_true rfl⟩ ?_
  rintro W s t args hI hL hnb hreq hf
  obtain ⟨rfl, hm⟩ : W = { w := .idle } ∧ Mem m s := by
    rcases hI with h | ⟨t, x, o, i, ws, j, st, s0, h1, h2, h3, h4, h5⟩
    · exact h
    · have hw : W.w = .idle := hreq.2
      rcases flight_cases I h1 h3 h4 h5 with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨y, -, rfl, -⟩
      · cases st <;> cases hw
      · cases hw
      · cases hw
  obtain ⟨x, rfl⟩ : ∃ x, args = [.int x] := by
    match args, hf with
    | [v], h => cases v <;> simp [Fits, FitsL, run] at h; exact ⟨_, rfl⟩
  refine ⟨⟨by simp, rfl, rfl⟩, quiet0, .inl (show 0 < TMAX by decide), .inl (show 1 < TMAX by decide), ?_⟩
  simp only [run, FitsL, Fits, and_true] at hf
  co_call at__async_lift_run c__async_lift_run t x.toNat
  · exact ⟨rfl, by omega, rfl, rfl, hm, id⟩
  · rintro _ _ s' _ (⟨h1, rfl, rfl, h4⟩ | ⟨o, i, ws, j, st, hn, h1, rfl, rfl, h4, h5⟩) - - -
    · exact ⟨by rw [h1]; rfl, back_done ⟨rfl, rfl⟩ rfl h4 h1⟩
    · exact ⟨by rw [h1]; rfl, back_wait hn (by omega) h4 h5 h1⟩

/-- 바깥은 취소하지 않고, 줄을 선 호출도 없다 -/
theorem inv_no (I : Impl) {W : World} {s : store} (h : Inv m W s) : (∀ t, W.V.cq t = false) ∧ ∀ i g r k, (∀ ws, k ≠ .set ws) → W.L i ≠ some ⟨g, r, k⟩ := by
  useI I, noHost
  rcases h with ⟨rfl, -⟩ | ⟨t, x, o, i, ws, j, st, s0, h1, h2, h3, h4, h5⟩
  · exact ⟨fun _ => rfl, fun _ _ _ _ _ h => by cases h⟩
  · have hL : W.L = upd (fun _ => none) (t + 2) (some ⟨(), cs t x, .set ws⟩) := by
      rcases flight_cases I h1 h3 h4 h5 with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨y, -, rfl, -⟩ <;> rfl
    have hc : ∀ t, W.V.cq t = false := by
      rcases flight_cases I h1 h3 h4 h5 with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨y, -, rfl, -⟩ <;> exact fun _ => rfl
    refine ⟨hc, fun k' g r k hk h6 => ?_⟩
    rw [hL] at h6
    simp only [upd] at h6
    split at h6 <;> cases h6
    exact hk _ rfl

theorem back_ok (hN : NamesOk Asm.imps names) : CbOk (envOf I M prog tys names) (Kt F m) (Inv m) "[callback][async-lift]run" run := by
  useI I, noHost
  refine cb_ok (fun W s h => ⟨(inv_no I h).1, fun i g r => (inv_no I h).2 i g r .cxl (fun _ h => by cases h)⟩) ?_
  rintro W s ⟨⟩ r (⟨rfl, -⟩ | ⟨t, x, o, i, ws, j, st, s0, hn, hx, h3, h4, h5⟩) hr - hW
  · exact ⟨fun h => (by cases h), fun ws h => (by cases h)⟩
  have hl : ∀ {k}, W.L (r.task + 2) = some ⟨(), r, k⟩ → r = cs t x ∧ k = .set ws := by
    intro k h
    have hL : W.L = upd (fun _ => none) (t + 2) (some ⟨(), cs t x, .set ws⟩) := by
      rcases flight_cases I hn h3 h4 h5 with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨y, -, rfl, -⟩ <;> rfl
    rw [hL] at h
    simp only [upd] at h
    split at h <;> cases h
    exact ⟨rfl, rfl⟩
  refine ⟨fun h => (by cases (hl h).2), fun ws' h => ?_⟩
  obtain ⟨rfl, e⟩ := hl h
  obtain rfl : ws = ws' := by injection e with e; exact e.symm
  clear e
  have go : ∀ {c w V W'}, W' = busy t w V → (c = 1 ∧ w = .asked (t + 1) x o ∧ V = pic o i ws j 0 (sub x i ws true) ∨ c = 2 ∧ ∃ y, y < 2 ^ 32 ∧ sld32 s m x0 1048576 = y ∧ w = .got (t + 1) x y ∧ V = pic o i ws j 0 (subDone i ws)) → Mem m s → Saved m i j s →
      CoreC (envOf I M prog tys names) (Kt F m) (Inv m) "[callback][async-lift]run" [i32c 1, i32c i, i32c c] (cs t x) W' s (Back1 (envOf I M prog tys names) (Kt F m) (Inv m)) := by
    rintro c w V _ rfl hc hm hs
    co_call at__callback__async_lift_run c__callback__async_lift_run t x o i ws j
    · refine ⟨hn, hx, rfl, hm, hs, id, ?_⟩
      rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, y, h1, h2, rfl, rfl⟩
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr ⟨rfl, y, h1, h2, rfl⟩
    · rintro _ _ s' _ (⟨h1, rfl, rfl, h4, h5⟩ | ⟨h1, rfl, rfl, h4⟩) - - -
      · exact ⟨by rw [h1]; rfl, back_wait (st := true) hn hx h4 h5 h1⟩
      · exact ⟨by rw [h1]; rfl, back_done ⟨rfl, rfl⟩ rfl h4 h1⟩
  have now := hn.1
  rcases flight_cases I hn h3 h4 h5 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨y, hy, rfl, hm, hs, hv⟩
  · refine ⟨[o], 1, by simp [wait, pic, upd], fun o' ho => ?_⟩
    obtain rfl := List.mem_singleton.mp ho
    simp only [TakeEv, wait, pic, upd, if_neg now, if_true]
    cases st <;> trivial
  · refine ⟨[o], 1, by simp [wait, pic, upd], fun o' ho => ?_⟩
    obtain rfl := List.mem_singleton.mp ho
    refine take_sub (x := rang (sub x i ws true) i .STARTED) (i := i) (by simp only [wait, pic, upd, if_neg now, if_true]) rfl rfl ?_
    refine go ?_ (.inl ⟨rfl, rfl, rfl⟩) h3 h4
    unfold wait busy; dsimp only [cs]; rw [upd_none]; congr 1
    hv_same [pic, rang]
  · refine ⟨[o], 1, by simp [wait, pic, upd], fun o' ho => ?_⟩
    obtain rfl := List.mem_singleton.mp ho
    refine take_ret (x := rang (sub 0 i ws true) i .RETURNED) (i := i) (by simp only [wait, pic, upd, if_neg now, if_true]) rfl rfl rfl ?_
    refine go ?_ (.inr ⟨rfl, y, hy, hv, rfl, rfl⟩) hm hs
    unfold wait busy; dsimp only [cs]; rw [upd_none]; congr 1
    hv_same [pic, rang]

theorem no_ent (nm : String) : EntOk (envOf I M prog tys names) (Kt F m) (Inv m) nm run ∧ EntCxl (envOf I M prog tys names) (Kt F m) (Inv m) nm run := by
  useI I, noHost
  refine ent_none ?_
  intro W s i g r args h
  exact (inv_no I h).2 i g r (.enter nm args) (fun _ h => by cases h)

theorem rinv (I : Impl) (hN : NamesOk Asm.imps names) : RInv (envOf I M prog tys names) (Kt F m) (Inv m) where
  moves := moves I
  exps nm e h := by obtain ⟨rfl, rfl⟩ := only h; exact run_ok hN
  ents nm e h h1 := by obtain ⟨rfl, rfl⟩ := only h; exact (no_ent _).1
  cxls nm e h h1 := by obtain ⟨rfl, rfl⟩ := only h; exact (no_ent _).2
  cancel W s c _ h := (closed.cancel _ _ h).elim
  cbs nm e cb h h1 _ := by obtain ⟨rfl, rfl⟩ := only h; cases h1; exact back_ok hN

end

theorem pages : bootPages M = 17 := by kernel_rfl

theorem init_ok (I : Impl) (_ : NoShared («$sof» (bootZ M))) : Inv m { w := prog.init } («$sof» (bootZ M)) := by
  useI I, noHost
  have hs := cshape inst
  exact .inl ⟨rfl, (boot_memOk hs (by kernel_rfl)).1, (boot_mlen hs).trans (by rw [pages])⟩

jb_co_module RelayEx

end RelayEx
