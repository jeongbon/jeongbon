import AskEx.Fn._callback__async_lift_ask.Deps
import AskEx.Fn.ask_answer.Proof
import AskEx.Kit

/-! # 콜백: 읽기가 끝났으면 답을 보내고, 쓰기가 끝났으면 자리를 비운다 -/

namespace AskEx
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib Jeongbon.Assemble Jeongbon.Assemble.React Jeongbon.Assemble.React.Multi Jeongbon.Abi

jb_co AskEx.Fn._callback__async_lift_ask (t ev i c : Nat)
  requires args = [i32c ev, i32c i, i32c c] ∧ Woke I fs tys names m t ev i c r W S ∧ ¬ T
  ensures Fin I fs tys names m t vs r' W' S'
  by
    jb_split
    have hw : Woke I S.FUNCS tys names m t ev i c r W S := by assumption
    obtain ⟨ht, hrt, hso, hme, hex, hi, hc, dd, k, tx, si, S0, x, hk, htx, hsi, hst, hw⟩ := hw
    have ho : CfOk (Kt S.FUNCS m) (cf I S.FUNCS tys names m) := cfok I (by assumption)
    have hbq : ValType.beqOpt (some .u32) (some .u32) = true := by simp [ValType.beqOpt, ValType.beq]
    subst ht
    rcases hw with ⟨rfl, o, e, g, h, rcv, hcv, hd, hW⟩ | ⟨rfl, rfl, o, e, g, h, rcv, snt, cl, w, hal, hd, hW⟩
    · hw_go
      co_imp c__context_get_0_
      refine ctx_get0 ?_
      rw [hst]
      co_back
      hw_go
      co_imp c__waitable_join_
      refine run_unjoin (rs := { hs := [(si, S0), (i, o), (tx, g)], x := some x }) (ws := []) (c1 := Fi o e { ix := some i } .fin rcv) (rest := [Fo o e tx none none none False .idle none g h]) hW (by simp [fIn]) rfl .id
        (fun l g x y hS => fIn_ws (w := none) hS) (good_fIn (fun calls => fil calls o e) plain (.inl ⟨rfl, rfl⟩) (by rintro _ _ ⟨⟩)) ?_
      intro W1 hW1
      rw [show [o].erase (Fi o e { ix := some i, ws := some S0 } .fin rcv).a = [] from List.erase_cons_head ..] at hW1
      co_back
      obtain ⟨_, hM1⟩ := hW1.fact
      obtain ⟨hm1, hl1, hl1'⟩ := hM1.1
      have hsv := (hM1.2.2.2 _ _ hd).1.2.2.2.2 si rfl
      have htv := (hM1.2.2.2 _ _ hd).1.2.2.2.1
      have hsv : sld32 S m x0 (k * 4 + 1049092) = si := by rw [show k * 4 + 1049092 = sB + 4 * k by unfold sB; omega]; exact hsv
      have htv : sld32 S m x0 (k * 4 + 1048576) = tx := by rw [show k * 4 + 1048576 = tB + 4 * k by unfold tB; omega]; exact htv
      clear hM1
      hw_go
      co_imp c__waitable_set_drop_
      refine run_wsdrop (rs := { cs := [Fi o e { ix := some i } .fin rcv, Fo o e tx none none none False .idle none g h], x := some x }) (ws := []) hW1 ?_
      intro W2 hW2
      co_back
      hw_go
      have hW2 := run_awake I (by assumption) hd ⟨_, List.mem_cons_self .., rfl⟩ (fun d mm rs' c hc => by
        rcases List.mem_cons.mp hc with rfl | hc
        · exact good_fIn (fun calls => fil calls o e) plain (.inl ⟨rfl, rfl⟩) (by rintro _ _ ⟨⟩)
        · obtain rfl := List.mem_singleton.mp hc
          exact good_out (.inl ⟨rfl, rfl⟩)) hW2
      co_fn c_ask_answer r.task k tx i c o e g h rcv (upd dd e (some ⟨k, tx, none, some rcv.toList⟩)) x
      · exact ⟨rfl, hk, hi, hc, hcv, rfl, hrt, hso, by simp [upd], hW2, by assumption⟩
      · obtain ⟨v, rfl, hv⟩ := hQ1.out
        unfold i32c
        hw_go
        co_end
        exact hQ1
    · hw_go
      co_imp c__context_get_0_
      refine ctx_get0 ?_
      rw [hst]
      co_back
      hw_go
      co_imp c__waitable_join_
      refine run_unjoin (rs := { hs := [(si, S0), (i, g)], x := some x }) (ws := []) (c1 := Fo o e i none none rcv cl .fin snt g h) (rest := []) hW (by simp [fOut]) rfl .id
        (fun l g x y hS => fOut_ws (w := none) hS) (good_out (.inr ⟨rfl, hal⟩)) ?_
      intro W1 hW1
      rw [show [g].erase (Fo o e i (some S0) none rcv cl .fin snt g h).a = [] from List.erase_cons_head ..] at hW1
      co_back
      obtain ⟨_, hM1⟩ := hW1.fact
      obtain ⟨hm1, hl1, hl1'⟩ := hM1.1
      have hsv := (hM1.2.2.2 _ _ hd).1.2.2.2.2 si rfl
      have htv := (hM1.2.2.2 _ _ hd).1.2.2.2.1
      have hsv : sld32 S m x0 (k * 4 + 1049092) = si := by rw [show k * 4 + 1049092 = sB + 4 * k by unfold sB; omega]; exact hsv
      have htv : sld32 S m x0 (k * 4 + 1048576) = i := by rw [show k * 4 + 1048576 = tB + 4 * k by unfold tB; omega]; exact htv
      clear hM1
      hw_go
      co_imp c__waitable_set_drop_
      refine run_wsdrop (rs := { cs := [Fo o e i none none rcv cl .fin snt g h], x := some x }) (ws := []) hW1 ?_
      intro W2 hW2
      co_back
      hw_go
      co_imp c__future_drop_writable_1_ask
      refine fut_dropW (rs := { x := some x }) (hs := []) (rest := []) ho hW2 (.inr (.inr ⟨_, _, _, _, _, _, rfl⟩)) good_outD hbq ⟨rfl, rfl⟩ hal ?_
      intro W5 s5 hW5
      co_back
      obtain ⟨_, hM5⟩ := hW5.fact
      obtain ⟨hm5, hl5, hl5'⟩ := hM5.1
      clear hM5
      hw_go
      co_end
      exact ⟨hrt, hso, .inl ⟨rfl, _, x, hW5.mem (fun got hx => hx.drop hd (by unfold tB; omega) (by simp [leb_length])) (gds0 I (by assumption) Sub.rfl')⟩⟩

end AskEx
