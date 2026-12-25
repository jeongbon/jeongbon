import CrewEx.Link
import CrewEx.Fn._async_lift_stackful_run.Proof
import CrewEx.Fn.crew_worker.Proof
import Jeongbon.Assemble.BootMem

/-! # crew 컴포넌트의 최종 정리 -/

namespace CrewEx
open Jeongbon Jeongbon.Wasm Jeongbon.Logic Jeongbon.Logic.Conc Jeongbon.Rules Jeongbon.Assemble Jeongbon.Assemble.React Jeongbon.Lib Jeongbon.Tool Jeongbon.Abi Asm

jb_co_link CrewEx

section
variable {I : Impl} {names : Nat → Option String}

theorem kok (I : Impl) (_ : NamesOk Asm.imps names) : KOk.{0} (envOf I M prog tys names) (Kt F m) := kok_of (by simp) (by simp)

theorem only {nm : String} {e : Export} (h : prog.iface.exports nm = some e) : nm = "run" ∧ e = run := by
  have h : (if nm = "run" then some run else none) = some e := h
  split at h <;> cases h
  exact ⟨‹_›, rfl⟩

/-- 핸들은 하나도 없다 -/
theorem bare {W : World} {s : store} (h : Inv m W s) : W.V = {} := by
  rcases h.2 with ⟨-, h, -⟩ | ⟨_, _, _, _, _, -, -, h, -⟩ | ⟨_, _, _, -, -, h, -⟩ <;> exact h.1

theorem moves (I : Impl) : Moves (envOf I M prog tys names) (Kt F m) (Inv m) :=
  moves_quiet closed fun _ _ h => by rw [bare h]; exact quiet0

/-- 일꾼 스레드의 몸 -/
theorem worker_ok (hN : NamesOk Asm.imps names) : Worker (envOf I M prog tys names) (Kt F m) (Inv m) := by
  useI I, noHost
  refine ⟨ty_crew_worker I names, fun t o x hx W s hI hL hp vs hv => ?_⟩
  have e := carr1 hv
  subst e
  obtain ⟨hm, ⟨-, -, h⟩ | ⟨t', x', i, o1, g, -, hw, hB, hs, hot, hi, htb, hpk, hl⟩ | ⟨t', x', g, -, -, -, -, -, hl⟩⟩ := hI
  · rw [h] at hL; cases hL
  · obtain ⟨e, h⟩ | ⟨-, h⟩ := upd_two (hl ▸ hL)
    · replace e : o = o1 := e
      subst e
      injection h with h1 h2
      subst h1
      obtain rfl : t' = t := congrArg CS.task h2
      co_run ty_crew_worker c_crew_worker t' o x' i g W
      · exact ⟨rfl, hx, rfl, rfl, hm, id, hw, hB, hs, hot, hi, htb, hpk, hl⟩
      · rintro _ _ s' _ ⟨h1, rfl, rfl, h4, h5⟩ - - -
        have hoL : upd W.L o none (t' + 2) = some ⟨g, boss t', .core⟩ := by rw [hl]; simp [upd, Ne.symm hot]
        refine ⟨by rw [h1]; rfl, h1, .inr ⟨.inl rfl, _, _, _, _, hoL, rfl⟩, h4, .inr (.inr ⟨t', x', g, hx, hw, ⟨hB.1, by show W.nt - 1 = 1; rw [hB.2.1], hB.2.2⟩, hs, h5, ?_⟩)⟩
        show upd W.L o none = _
        rw [hl]
        funext k
        by_cases e1 : k = o
        · subst e1; simp [upd, hot]
        · simp [upd, e1]
    · cases h
  · have := (upd_one (hl ▸ hL)).2
    cases this

theorem run_ok (hN : NamesOk Asm.imps names) : ExpOk (envOf I M prog tys names) (Kt F m) (Inv m) "run" run := by
  useI I, noHost
  refine exp_stk closed mem0 rfl ⟨rfl, rfl⟩ rfl ⟨rfl, Nat.le_of_ble_eq_true rfl⟩ ?_
  rintro W s t args ⟨hm, h⟩ hL hnb hreq hf
  obtain ⟨hw, hB, hl⟩ : W.w = .idle ∧ Bare W 0 ∧ W.L = fun _ => none := by
    have hi : W.w = .idle := hreq.2
    rcases h with h | ⟨_, _, _, _, _, -, h, -⟩ | ⟨_, _, _, -, h, -⟩
    · exact h
    · rw [hi] at h; cases h
    · rw [hi] at h; cases h
  obtain ⟨x, rfl⟩ : ∃ x, args = [.int x] := by
    match args, hf with
    | [v], h => cases v <;> simp [Fits, FitsL, run] at h; exact ⟨_, rfl⟩
  refine ⟨⟨by rw [hB.1]; exact Int.le_refl _, by rw [hB.1]⟩, by rw [hB.1]; exact quiet0, .inl (by show W.nt < TMAX; rw [hB.2.1]; decide), .inl (by show W.nt + 1 < TMAX; rw [hB.2.1]; decide), ?_⟩
  simp only [run, FitsL, Fits, and_true] at hf
  co_call at__async_lift_stackful_run c__async_lift_stackful_run t x.toNat
  · exact ⟨rfl, by omega, rfl, hm, id, rfl, ⟨hB.1, by show W.nt + 1 = 1; rw [hB.2.1], hB.2.2⟩, hl, worker_ok hN⟩
  · rintro _ _ s' _ h - - -
    exact ⟨by rw [h.1]; rfl, h⟩

/-- 콜백도, 줄을 선 호출도 없다 -/
theorem inv_no {W : World} {s : store} (h : Inv m W s) {i g r nm args} : W.L i ≠ some ⟨g, r, .enter nm args⟩ := by
  intro h1
  rcases h.2 with ⟨-, -, h⟩ | ⟨_, _, _, _, _, -, -, -, -, -, -, -, -, h⟩ | ⟨_, _, _, -, -, -, -, -, h⟩
  · rw [h] at h1; cases h1
  · rcases upd_two (h ▸ h1) with ⟨-, h⟩ | ⟨-, h⟩ <;> cases h
  · have := (upd_one (h ▸ h1)).2; cases this

theorem no_ent (nm : String) : EntOk (envOf I M prog tys names) (Kt F m) (Inv m) nm run ∧ EntCxl (envOf I M prog tys names) (Kt F m) (Inv m) nm run := by
  useI I, noHost
  exact ent_none fun W s i g r args h => inv_no h

theorem rinv (I : Impl) (hN : NamesOk Asm.imps names) : RInv (envOf I M prog tys names) (Kt F m) (Inv m) where
  moves := moves I
  exps nm e h := by obtain ⟨rfl, rfl⟩ := only h; exact run_ok hN
  ents nm e h h1 := by obtain ⟨rfl, rfl⟩ := only h; exact (no_ent _).1
  cxls nm e h h1 := by obtain ⟨rfl, rfl⟩ := only h; exact (no_ent _).2
  cancel W s c _ h := (closed.cancel _ _ h).elim
  cbs nm e cb h h1 _ := by obtain ⟨rfl, rfl⟩ := only h; cases h1

end

theorem pages : bootPages M = 17 := by kernel_rfl

/-- 처음의 함수 표 -/
theorem table0 : ((bootS M).TABLES[0]?.map fun t => t.REFS.map refFunc) = some [none, some 6] := by kernel_rfl

theorem init_ok (I : Impl) (_ : NoShared («$sof» (bootZ M))) : Inv m { w := prog.init } («$sof» (bootZ M)) := by
  useI I, noHost
  have hs := cshape inst
  obtain ⟨ti, h1, h2⟩ := Option.map_eq_some_iff.mp table0
  exact ⟨⟨⟨(boot_memOk hs (by kernel_rfl)).1, (boot_mlen hs).trans (by rw [pages])⟩, ti, h1, h2⟩, .inl ⟨rfl, ⟨rfl, rfl, rfl⟩, rfl⟩⟩

jb_co_module CrewEx

end CrewEx
