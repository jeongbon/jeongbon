import CountEx.Link
import CountEx.Fn._async_lift_count.Proof
import Jeongbon.Assemble.BootMem

/-! # count 컴포넌트의 최종 정리 -/

namespace CountEx
open Jeongbon Jeongbon.Wasm Jeongbon.Logic Jeongbon.Logic.Conc Jeongbon.Rules Jeongbon.Assemble Jeongbon.Assemble.React Jeongbon.Lib Jeongbon.Tool Jeongbon.Abi Asm

jb_co_link CountEx

section
variable {I : Impl} {names : Nat → Option String}

theorem kok (I : Impl) (_ : NamesOk Asm.imps names) : KOk.{0} (envOf I M prog tys names) (Kt F m) := kok_of (by simp) (by simp)

theorem only {nm : String} {e : Export} (h : prog.iface.exports nm = some e) : nm = "count" ∧ e = count := by
  have h : (if nm = "count" then some count else none) = some e := h
  split at h <;> cases h
  exact ⟨‹_›, rfl⟩

/-- 호출 하나가 들어온다: 바로 왔든 줄을 섰다가 왔든 -/
theorem enter (hN : NamesOk Asm.imps names) {t n nw : Nat} {calls ob L} {W : World} {s : store} (hn : n < 2 ^ 32) (hQ : Qd calls L) (hL : L (t + 2) = none) (hc : calls (t + 1) = some n) (hO : Subs ob)
    (hW : RestW (sts calls) al cl (bas ob nw L 0 none) (Mem m) W s) : EnterOk (envOf I M prog tys names) (Kt F m) (Inv m) (cs t) [.int (n : Nat)] W s := by
  useI I, noHost
  have hW1 : RestW (sts calls) al cl (bas ob nw L 1 (some (t + 2))) (Mem m) { W with nt := W.nt + 1, ex := some (t + 2) } s := by
    obtain ⟨f, ob', h3, h4, h5, rfl⟩ := hW
    exact ⟨f, ob', h3, h4, h5, rfl⟩
  have hr : ∀ {nt ex W s}, nt < TMAX → RestW (sts calls) al cl (bas ob nw L nt ex) (Mem m) W s → W.nt < TMAX := by
    rintro nt ex W s h ⟨f, ob', -, -, -, rfl⟩; exact h
  refine enter_cb mem0 (e := count) (cb := "[callback][async-lift]count") rfl ⟨rfl, rfl⟩ rfl ⟨rfl, by decide⟩ ⟨⟨by omega, by omega⟩, trivial⟩ rfl (.inl (hr (by decide) hW)) (rest_mv (by decide) hO) hW1 ?_
  intro W' s' h
  refine ⟨.inl (hr (by decide) h), ?_⟩
  co_call at__async_lift_count c__async_lift_count t n calls ob nw L
  · exact ⟨rfl, hn, rfl, hQ, hL, hc, hO, h, id⟩
  · rintro _ _ s' _ ⟨h7, rfl, h8⟩ - - -
    exact ⟨by rw [h7]; rfl, 0, by decide, h7, rfl, .inl (fin_rest h8)⟩

theorem run_ok (hN : NamesOk Asm.imps names) : ExpOk (envOf I M prog tys names) (Kt F m) (Inv m) "count" count := by
  useI I, noHost
  refine exp_q rfl rfl ?_
  intro W s t args hI hL hnb hreq hfit
  obtain ⟨n, hn, rfl⟩ : ∃ n : Nat, n < 2 ^ 32 ∧ args = [.int (n : Nat)] := by
    match args, hfit with
    | [.int z], ⟨⟨h1, h2⟩, _⟩ => exact ⟨z.toNat, by omega, by rw [Int.toNat_of_nonneg h1]⟩
  have hx : ∀ calls f, prog.next (sts calls f) (.call (t + 1) "count" [.int (n : Nat)]) = sts (CountEx.set calls (t + 1) (some n)) f := fun _ _ => rfl
  rcases hI with (⟨calls, ob, nw, L, h1, h2, h3⟩ | ⟨t', gh, h0, calls, ob, nw, L, h1, h2, h3, h4⟩)
  · have hL' : L (t + 2) = none := by obtain ⟨_, _, _, _, _, rfl⟩ := h3; exact hL
    refine ⟨fun _ => enter hN hn (h1.set hL' (some n)) hL' (by simp [CountEx.set]) h2 ?_, fun _ => ⟨⟨0, 0, 0, 0, 0, 0⟩, .inl ⟨_, ob, nw + 1, _, h1.push (t := t) ⟨0, 0, 0, 0, 0, 0⟩ hn, h2, ?_⟩⟩⟩
    · obtain ⟨f, ob', a, b, c, rfl⟩ := h3
      exact ⟨f, ob', a, b, c, rfl⟩
    · obtain ⟨f, ob', a, b, c, rfl⟩ := h3
      exact ⟨f, ob', a, b, c, rfl⟩
  · -- 다른 호출이 쓰기 안에서 자는 동안: 줄을 선다
    obtain ⟨f, ob', V', a, b, ⟨gw, hr, gone, arr, c1, c2, c3, rfl⟩, c, rfl⟩ := h4
    have hne : t ≠ t' := by rintro rfl; simp [wr, upd] at hL
    have hL' : L (t + 2) = none := by
      have : upd L (t' + 2) (some (zz t' gh)) (t + 2) = none := hL
      simpa [upd, show t + 2 ≠ t' + 2 by omega] using this
    refine ⟨fun h => (h (.inr (.inl ⟨rfl, by simp [wr]⟩))).elim, fun _ => ⟨⟨0, 0, 0, 0, 0, 0⟩, .inr ⟨t', gh, h0, _, ob, nw + 1, _, h1.push (t := t) ⟨0, 0, 0, 0, 0, 0⟩ hn, ?_, h3, ?_⟩⟩⟩
    · simpa [upd, show t' + 2 ≠ t + 2 by omega] using h2
    · have e : ∀ x : WT Gh, upd (upd L (t' + 2) (some (zz t' gh))) (t + 2) (some x) = upd (upd L (t + 2) (some x)) (t' + 2) (some (zz t' gh)) := by
        intro x; funext u; simp only [upd]
        by_cases h1 : u = t + 2
        · subst h1; rw [if_pos rfl, if_neg (by omega), if_pos rfl]
        · rw [if_neg h1, if_neg h1]
      refine ⟨f, ob', _, a, b, ⟨gw, hr, gone, arr, c1, c2, c3, rfl⟩, c, ?_⟩
      show ({ wr ob nw (upd L (t' + 2) (some (zz t' gh))) t' gh.j gh.g with w := _, V := _, L := upd (upd L (t' + 2) (some (zz t' gh))) (t + 2) (some _) } : World) = _
      rw [e]
      rfl

/-- 줄을 섰던 호출이 들어온다 -/
theorem ent_ok (hN : NamesOk Asm.imps names) (nm : String) : EntOk (envOf I M prog tys names) (Kt F m) (Inv m) nm count := by
  useI I, noHost
  rintro W s g r args hI h1 h2 - - - - - hex
  have hex := hex rfl
  rcases hI with (⟨calls, ob, nw, L, a1, a2, f, ob', a, b, c, rfl⟩ | ⟨t', gh, h0, calls, ob, nw, L, -, -, -, _, _, _, -, -, -, -, rfl⟩)
  · obtain ⟨t, gh, n, h3, h4, h5, h6⟩ := a1 _ _ h1
    cases h4
    refine enter hN (nw := nw - 1) h6 (a1.pop (t + 2)) (by simp [upd]) h5 a2 ?_
    exact ⟨f, ob', a, b, c, rfl⟩
  · cases hex

theorem cxl_ok (nm : String) : EntCxl (envOf I M prog tys names) (Kt F m) (Inv m) nm count := by
  useI I, noHost
  intro W s g r args hI _ _ _ _ _ h
  rw [(inv_no hI).1] at h; cases h

/-- 콜백이 받을 사건이 없다: 쓰기는 함수 안에서 기다린다 -/
theorem back_ok : CbOk (envOf I M prog tys names) (Kt F m) (Inv m) "[callback][async-lift]count" count := by
  useI I, noHost
  refine cb_ok (fun W s h => ⟨(inv_no h).1, fun i g r => (inv_no h).2 i g r .cxl (by rintro _ ⟨⟩) (by rintro _ _ ⟨⟩)⟩) ?_
  rintro W s g r h - - -
  exact ⟨fun h1 => ((inv_no h).2 _ _ _ _ (by rintro _ ⟨⟩) (by rintro _ _ ⟨⟩) h1).elim, fun ws h1 => ((inv_no h).2 _ _ _ _ (by rintro _ ⟨⟩) (by rintro _ _ ⟨⟩) h1).elim⟩

theorem rinv (I : Impl) (hN : NamesOk Asm.imps names) : RInv (envOf I M prog tys names) (Kt F m) (Inv m) where
  moves := moves mem0
  exps nm e h := by obtain ⟨rfl, rfl⟩ := only h; exact run_ok hN
  ents nm e h h1 := by obtain ⟨rfl, rfl⟩ := only h; exact ent_ok hN _
  cxls nm e h h1 := by obtain ⟨rfl, rfl⟩ := only h; exact cxl_ok _
  cancel W s c _ h := h.elim
  cbs nm e cb h h1 _ := by obtain ⟨rfl, rfl⟩ := only h; cases h1; exact back_ok

end

theorem pages : bootPages M = 17 := by kernel_rfl

theorem init_ok (I : Impl) (_ : NoShared («$sof» (bootZ M))) : Inv m { w := prog.init } («$sof» (bootZ M)) := by
  useI I, noHost
  have hs := cshape inst
  have hl : mlen («$sof» (bootZ M)) m = 1114112 := (boot_mlen hs).trans (by rw [pages])
  exact .inl ⟨fun _ => none, fun _ => none, 0, fun _ => none, (fun _ _ h => by cases h), (fun _ _ h => by cases h), fun _ => none, fun _ => none, .refl, (fun _ _ _ h => by cases h),
    ⟨(boot_memOk hs (by kernel_rfl)).1, by rw [hl]; decide, by rw [hl]; decide⟩, rfl⟩

jb_co_module CountEx

end CountEx
