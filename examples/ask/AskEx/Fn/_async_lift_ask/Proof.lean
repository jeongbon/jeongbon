import AskEx.Fn._async_lift_ask.Deps
import AskEx.Fn.ask_answer.Proof
import AskEx.Fn.ask_take.Proof
import AskEx.Kit

/-! # `ask`: 퓨처를 돌려주고, 자리를 얻어 읽기를 시작한다. 자리가 없으면 그 자리에서 기다린다 -/

namespace AskEx
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib Jeongbon.Assemble Jeongbon.Assemble.React Jeongbon.Assemble.React.Multi Jeongbon.Abi

jb_co AskEx.Fn._async_lift_ask (t o e i : Nat) (dm : D)
  requires args = [i32c i] ∧ i < 2 ^ 28 ∧ r = { task := t, ex := ask } ∧ Rn I fs tys names m dm dm [] t { hs := [(i, o)], cs := [Fi o e { ix := some i } .idle none], x := some (o, false) } W S ∧ ¬ T
  ensures Fin I fs tys names m t vs r' W' S'
  by
    jb_split
    subst_vars
    have hW : Rn I S.FUNCS tys names m dm dm [] _r0.task { hs := [(i, o)], cs := [Fi o e { ix := some i } .idle none], x := some (o, false) } W S := by assumption
    have hi0 : i < 2 ^ 28 := by assumption
    have ho : CfOk (Kt S.FUNCS m) (cf I S.FUNCS tys names m) := cfok I (by assumption)
    have hbq : ValType.beqOpt (some .u32) (some .u32) = true := by simp [ValType.beqOpt, ValType.beq]
    have gI : ∀ {d : D} {mm : Mp} {rs' : Rs Lg Call}, Multi.Good (Kt S.FUNCS m) (cf I S.FUNCS tys names m) d mm rs' (Fi o e { ix := some i } .idle none) := good_fIn (fun calls => fil calls o e) plain (.inl ⟨rfl, rfl⟩) (by rintro _ _ ⟨⟩)
    hw_go
    co_imp c__future_new_1_ask
    refine run_new (c' := fun g h k j => Fo o e j none (some k) none False .idle none g h) ho hW (.inl ⟨by simp [cf], rfl⟩)
      (fun _ _ _ _ => ⟨rfl, rfl, fun p hp => ?hl, fOut_born⟩) (fun _ _ _ _ => good_out (.inl ⟨rfl, rfl⟩)) ?_
    case hl =>
      obtain rfl := List.mem_singleton.mp hp
      refine ⟨_, List.mem_singleton.mpr rfl, rfl, ?_⟩
      rintro l ⟨l0, h1, h2, h3⟩
      exact ⟨l0, h1, h2, fun hc => hc.elim⟩
    intro g h k0 j W1 hgh hk0 hk hj0 hj hkj hW1
    obtain ⟨en, he, he0, e1, e2⟩ := ends_eq hk hj
    try rw [he]
    clear he
    refine ⟨by first | exact False.elim | (intro h; simp_all; done), ?_⟩
    rintro vs1 hc1 - wd1 d1 hF1 hd1 hOn1 - - - hz1
    obtain rfl := carr64 hc1
    hw_flat
    -- 제 채널에 남은 옛 기록을 지운다
    obtain ⟨d0, hd0, hs0⟩ : ∃ d0, d0 = upd (upd dm e none) h none ∧ Sub d0 dm := ⟨_, rfl, fun b r si h1 h2 => Sub.clr b r si (Sub.clr b r si h1 h2) h2⟩
    have hde : d0 e = none := by rw [hd0]; simp only [upd]; split <;> simp
    have hdh : d0 h = none := by rw [hd0]; simp [upd]
    have hW1 := to_d (d' := d0) hW1 (fun b => by
      by_cases h1 : b = h
      · exact .inr ⟨_, List.mem_cons_self .., h1.symm⟩
      by_cases h2 : b = e
      · exact .inr ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), h2.symm⟩
      · exact .inl (by rw [hd0]; simp [upd, h1, h2])) (.cons (fun _ _ => good_out (.inl ⟨rfl, rfl⟩)) (.cons (fun _ _ => gI) (gds0 I (by assumption) hs0)))
    have hW1 := hW1.mem (m' := Mx m d0 []) (fun got hx => by rw [hd0]; exact (hx.del e).del h) (.cons (fun _ _ => good_out (.inl ⟨rfl, rfl⟩)) (.cons (fun _ _ => gI) (gds0 I (by assumption) Sub.rfl')))
    clear hd0 hs0
    hw_go
    co_imp c__task_return_ask
    rw [e1]
    refine run_give (c1 := Fo o e j none none none False .idle none g h) (d' := d0) (v := .future) (l1 := some (mko ⟨o, none, false⟩)) (x' := some (o, true)) (r := { task := _r0.task, ex := ask }) (rs := { x := some (o, false) }) (hs := [(j, g), (i, o)])
      (rest := [Fi o e { ix := some i } .idle none]) ho (hW1.permH (List.Perm.swap ..)) rfl (st := false) (ty := some .u32) (rts := [.future (some .u32)]) ⟨rfl, rfl⟩
      (show ValType.beqList [.future (some .u32)] [.future (some .u32)] = true by simp [ValType.beqList, ValType.beqOpt, ValType.beq]) rfl ⟨rfl, rfl, rfl⟩ rfl rfl rfl rfl .id (fOut_give (mk := mko) hbq) ?hok (fun _ => id)
      (.cons (fun _ _ => good_out (.inl ⟨rfl, rfl⟩)) (.cons (fun _ _ => gI) (gds0 I (by assumption) Sub.rfl'))) ?hk
    case hok =>
      rintro calls f hc ⟨_, x, y, hS⟩
      have hf : f h = none := fOut_mine hS
      show _ ∧ _ = sts _ (upd f h _)
      have hc : calls (_r0.task + 1) = some (o, false) := hc
      refine ⟨⟨o, hc⟩, ?_⟩
      refine Eq.trans ?_ (sts_out (some { q := o }) (by rw [hf]; rfl)).symm
      show (match calls (_r0.task + 1) with | some (o, _) => _ | none => _) = _
      rw [hc]; rfl
    intro W2 s2 hW2
    co_back
    obtain ⟨got0, hM2⟩ := hW2.fact
    obtain ⟨hm2, hl2, hl2'⟩ := hM2.1
    clear hM2
    have hle : List.findIdx (fun x => x == 0) (wds s2 m 1048576 64) ≤ 64 := by have := List.findIdx_le_length (p := fun x => x == 0) (xs := wds s2 m 1048576 64); simpa using this
    hw_go
    all_goals simp only [show en / 4294967296 = j from e2] at *
    all_goals generalize hkd : List.findIdx (fun x => x == 0) (wds s2 m 1048576 64) = k at *
    all_goals have hW2 := (hW2.perm (List.Perm.swap ..)).permH (List.Perm.swap ..)
    · -- 자리를 얻었다
      have hk : k < 64 := by omega
      co_imp c__async_lower__future_read_0_ask
      refine run_readS (k := k) (tx := j) (o := o) (e := e) (g := g) (h := h) (x := (o, true)) (d := upd d0 e (some ⟨k, j, none, some []⟩)) I (by assumption) rfl hk (by simp [upd]) (by unfold bB; omega) ?hW ?_ ?_
      case hW => exact run_take I (by assumption) hk hde hkd ⟨hj0, hj⟩ ⟨by assumption, by assumption, by assumption⟩ (by assumption) (by assumption) hW2
      · intro d1 hd1 W3 s3 hW3
        co_back
        hw_go
        co_fn c_ask_sleep _r0.task k j (.rd o e i g h) d1 (o, true)
        · exact ⟨rfl, hk, hi0, rfl, rfl, hd1, hi0, hW3, by assumption⟩
        · obtain ⟨v, rfl, hv⟩ := hQ1.out
          unfold i32c
          hw_go
          co_end
          exact hQ1
      · intro d1 c rcv hc hd1 W3 s3 hW3
        have hc1 : c ≤ 1 := by omega
        co_back
        hw_go
        co_fn c_ask_answer _r0.task k j i c o e g h rcv d1 (o, true)
        · exact ⟨rfl, hk, hi0, hc1, hc, rfl, rfl, rfl, hd1, hW3, by assumption⟩
        · obtain ⟨v, rfl, hv⟩ := hQ1.out
          unfold i32c
          hw_go
          co_end
          exact hQ1
    · -- 자리가 없다: 마지막 버퍼로 그 자리에서 기다린다
      obtain rfl : k = 64 := by assumption
      have hvac : ∀ xs, Ind (Mx m d0 xs) e := fun xs => Mx.ind fun r h => by rw [hde] at h; cases h
      co_imp c__future_read_0_ask
      refine run_readW (tx := j) (o := o) (e := e) (g := g) (h := h) (x := (o, true)) (d := d0) I (by assumption) rfl rfl rfl rfl hde rfl ?hW ?_
      case hW =>
        refine hW2.mem (fun got hx => hx.same ⟨by assumption, by assumption, by assumption⟩ (Eq.trans (by assumption) (List.set_eq_of_length_le (by simp))) (by assumption)) ?_
        exact .cons (fun _ _ => gI) (.cons (fun _ _ => good_out (.inl ⟨rfl, rfl⟩)) (gds0 I (by assumption) Sub.rfl'))
      intro c rcv hc W3 s3 hW3
      have hc1 : c < 2 ^ 32 := by omega
      co_back
      hw_go
      co_imp c__future_drop_readable_0_ask
      refine fut_closeR (rs := { hs := [(j, g)], x := some (o, true) }) (hs := [(j, g)]) (rest := [Fo o e j none none none False .idle none g h]) ho hW3 good_inD hbq ⟨rfl, rfl⟩ (.inr rfl)
        (fun got s hx => (hvac _ _ _ _).mpr hx) ?_
      intro W4 s4 hW4
      co_back
      obtain ⟨_, hM4⟩ := hW4.fact
      obtain ⟨hm4, hl4, hl4'⟩ := hM4.1
      have hcv := rcv_val I hc hM4.2.1
      clear hM4
      hw_go
      have he : 64 * 4 + 1048832 = bB + 256 := rfl
      obtain ⟨n, hn⟩ : ∃ n, n = (if c ≠ 0 then 0 else (sld32 s4 m x0 (64 * 4 + 1048832) * 2 % 2 ^ 32 ||| 1) % 2 ^ 32) := ⟨_, rfl⟩
      have hn32 : n < 2 ^ 32 := by rw [hn]; split <;> omega
      have hal : al o rcv (Ph.fin = Ph.fin ∧ rcv = none) o (.int n) := al_of (x := sld32 s4 m x0 (64 * 4 + 1048832)) (hcv.imp id fun h => ⟨h.1, h.2, rfl, h.2⟩)
        (fun h => by rw [hn, if_neg (by simp [h]), ans_eq]) (fun h => by rw [hn, if_pos h])
      have hW5 := (run_link I (by assumption) Sub.rfl' hW4).mem (fun got hx => hx.last he hn32) (.cons (fun _ _ => good_out (.inl ⟨rfl, rfl⟩)) (gds0 I (by assumption) Sub.rfl'))
      co_imp c__future_write_1_ask
      rw [← hn]
      refine run_writeW (e := e) (h := h) (x := (o, true)) (d := d0) I (by assumption) rfl rfl rfl rfl hdh he hal hW5 ?_
      intro c2 snt hc2 hal2 W6 s6 hW6
      have hc3 : c2 < 2 ^ 32 := by omega
      co_back
      hw_go
      co_imp c__future_drop_writable_1_ask
      refine fut_dropW (rs := { x := some (o, true) }) (hs := []) (rest := []) ho hW6 (.inr (.inr ⟨_, _, _, _, _, _, rfl⟩)) good_outD hbq ⟨rfl, rfl⟩ hal2 ?_
      intro W7 s7 hW7
      co_back
      hw_go
      co_end
      exact ⟨rfl, rfl, .inl ⟨rfl, _, _, hW7.mem (fun got hx => hx.nil) (gds0 I (by assumption) Sub.rfl')⟩⟩

end AskEx
