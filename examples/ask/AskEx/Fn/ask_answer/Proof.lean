import AskEx.Fn.ask_answer.Deps
import AskEx.Fn.ask_sleep.Proof
import AskEx.Kit

/-! # `answer`: 읽은 끝을 버리고, 받은 값에서 셈한 답을 보내기 시작한다 -/

namespace AskEx
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib Jeongbon.Assemble Jeongbon.Assemble.React Jeongbon.Assemble.React.Multi Jeongbon.Abi

jb_co AskEx.Fn.ask_answer (t k tx i c o e g h : Nat) (rcv : Option Val) (dm : D) (x : Call)
  requires args = [i32c k, i32c i, i32c c] ∧ k < 64 ∧ i < 2 ^ 28 ∧ c ≤ 1 ∧ (c = 0 ∧ rcv.isSome = true ∨ c = 1 ∧ rcv = none) ∧ r.task = t ∧ r.ret = true ∧ r.solo = true ∧ dm e = some ⟨k, tx, none, some rcv.toList⟩ ∧
    Rn I fs tys names m dm dm [] t { hs := [(i, o), (tx, g)], cs := [Fi o e { ix := some i } .fin rcv, Fo o e tx none none none False .idle none g h], x := some x } W S ∧ ¬ T
  ensures Fin I fs tys names m t vs r' W' S'
  by
    jb_split
    have hW : Rn I S.FUNCS tys names m dm dm [] t { hs := [(i, o), (tx, g)], cs := [Fi o e { ix := some i } .fin rcv, Fo o e tx none none none False .idle none g h], x := some x } W S := by assumption
    have hd : dm e = some ⟨k, tx, none, some rcv.toList⟩ := by assumption
    have hk : k < 64 := by assumption
    have hc : c = 0 ∧ rcv.isSome = true ∨ c = 1 ∧ rcv = none := by assumption
    have ho : CfOk (Kt S.FUNCS m) (cf I S.FUNCS tys names m) := cfok I (by assumption)
    have hbq : ValType.beqOpt (some .u32) (some .u32) = true := by simp [ValType.beqOpt, ValType.beq]
    subst_vars
    hw_go
    co_imp c__future_drop_readable_0_ask
    refine fut_closeR (rs := { hs := [(tx, g)], x := some x }) (hs := [(tx, g)]) (rest := [Fo o e tx none none none False .idle none g h]) ho hW good_inD hbq ⟨rfl, rfl⟩ (.inr rfl)
      (fun got s hx => (Mx.ind (fun r hr => by rw [hd] at hr; cases hr; simp) _ _ _).mpr hx) ?_
    intro W1 s1 hW1
    co_back
    obtain ⟨_, hM1⟩ := hW1.fact
    obtain ⟨hm1, hl1, hl1'⟩ := hM1.1
    obtain ⟨⟨-, htx0, htx, htx1, -⟩, hcl⟩ := hM1.2.2.2 _ _ hd
    have hcv := rcv_val I hc hcl
    clear hM1 hcl
    hw_go
    have he : k * 4 + 1048832 = bB + 4 * k := by unfold bB; omega
    have htx1 : sld32 s1 m x0 (k * 4 + 1048576) = tx := by rw [show k * 4 + 1048576 = tB + 4 * k by unfold tB; omega]; exact htx1
    obtain ⟨n, hn⟩ : ∃ n, n = (if c ≠ 0 then 0 else (sld32 s1 m x0 (k * 4 + 1048832) * 2 % 2 ^ 32 ||| 1) % 2 ^ 32) := ⟨_, rfl⟩
    have hn32 : n < 2 ^ 32 := by rw [hn]; split <;> omega
    have hal : al o rcv (Ph.fin = Ph.fin ∧ rcv = none) o (.int n) := al_of (x := sld32 s1 m x0 (k * 4 + 1048832)) (by rw [he]; exact hcv.imp id fun h => ⟨h.1, h.2, rfl, h.2⟩)
      (fun h => by rw [hn, if_neg (by simp [h]), ans_eq]) (fun h => by rw [hn, if_pos h])
    have hW2 := run_turn I (by assumption) hd hW1 he hn32
    have hd2 : upd (upd dm e none) h (some ⟨k, tx, none, some [.int n]⟩) h = some ⟨k, tx, none, some [.int n]⟩ := by simp [upd]
    generalize upd (upd dm e none) h (some ⟨k, tx, none, some [.int n]⟩) = d2 at hW2 hd2
    obtain ⟨_, hM2⟩ := hW2.fact
    obtain ⟨-, hl2, -⟩ := hM2.1
    clear hM2
    co_imp c__async_lower__future_write_1_ask
    rw [← hn, htx1]
    refine fut_writeA (r := r) (rs := { hs := [(tx, g)], x := some x }) (rest := []) (m1 := Mx m d2 []) (v := .int n) ho hJ hW2 rfl rfl (fun calls => fol calls o e rcv _) (fun _ => ⟨_, rfl⟩) (by assumption) hbq rfl (List.mem_singleton.mpr rfl)
      ⟨rfl, ?ha, ?hb⟩ (fun _ h => h) (Mx.ind fun r hr => by rw [hd2] at hr; cases hr; simp) (fun got => ?hL) hal (gds0 I (by assumption) Sub.rfl') ?_ ?_
    case ha => show k * 4 + 1048832 = alignTo (k * 4 + 1048832) 4; unfold alignTo; omega
    case hb => show k * 4 + 1048832 + 4 ≤ mlen _ m; omega
    case hL => rw [he]; exact xf_wr I (by assumption) (c := writes) rfl fun s hs => (hs.2.2.2 _ _ hd2).2
    · -- 바깥이 아직 받지 않는다: 잔다
      intro W3 s3 hW3
      rw [he] at hW3
      co_back
      hw_go
      co_fn c_ask_sleep r.task k tx (.wr o e g h rcv (Ph.fin = Ph.fin ∧ rcv = none) (.int n)) d2 x
      · exact ⟨rfl, hk, htx, by assumption, by assumption, hd2, hal, hW3, by assumption⟩
      · obtain ⟨v, rfl, hv⟩ := hQ1.out
        unfold i32c
        hw_go
        co_end
        exact hQ1
    · -- 건넸거나 바깥이 버렸다: 자리를 비우고 끝낸다
      intro gone W3 s3 hW3
      obtain ⟨_, hM3⟩ := hW3.fact
      obtain ⟨hm3, hl3, hl3'⟩ := hM3.1
      have htx3 := (hM3.2.2.2 _ _ hd2).1.2.2.2.1
      clear hM3
      have htx3 : sld32 s3 m x0 (k * 4 + 1048576) = tx := by rw [show k * 4 + 1048576 = tB + 4 * k by unfold tB; omega]; exact htx3
      have hsn : ∀ v, (if gone = true then none else some (Val.int n)) = some v → al o rcv (Ph.fin = Ph.fin ∧ rcv = none) o v := by cases gone <;> rintro _ ⟨⟩; exact hal
      have hW4 := run_free I (by assumption) Sub.rfl' hsn hW3
      have hg : (if gone = true then 1 else 0) ≤ 1 := by cases gone <;> decide
      generalize (if gone = true then 1 else 0) = cg at hg ⊢
      co_back
      hw_go
      co_imp c__future_drop_writable_1_ask
      refine fut_dropW (rs := { x := some x }) (hs := []) (rest := []) ho hW4 (.inr (.inr ⟨_, _, _, _, _, _, rfl⟩)) good_outD hbq ⟨rfl, rfl⟩ hsn ?_
      intro W5 s5 hW5
      co_back
      obtain ⟨_, hM5⟩ := hW5.fact
      obtain ⟨hm5, hl5, hl5'⟩ := hM5.1
      clear hM5
      hw_go
      co_end
      exact ⟨by assumption, by assumption, .inl ⟨rfl, _, x, hW5.mem (fun got hx => hx.drop hd2 (by unfold tB; omega) (by simp [leb_length])) (gds0 I (by assumption) Sub.rfl')⟩⟩

end AskEx
