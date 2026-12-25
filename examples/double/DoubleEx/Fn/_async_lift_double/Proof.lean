import DoubleEx.Fn._async_lift_double.Deps
import DoubleEx.Kit

/-! # `double`: 스트림을 돌려주고, 읽은 만큼 두 배로 만들어 보내기를 되풀이한다 -/

namespace DoubleEx
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib Jeongbon.Assemble Jeongbon.Assemble.React Jeongbon.Assemble.React.Multi Jeongbon.Abi

set_option hygiene false in
/-- 두 끝을 차례로 닫고 나간다. `hT`: 지금 가진 것, `hdn`: 바깥이 버리지 않았으면 다 보냈다, `hE`: 끝난 뒤 -/
macro "dbl_tail" : tactic => `(tactic| (
  co_imp c__stream_drop_readable_0_double
  refine str_endR (r := csr _r0.task) (rs := {}) (hs := [(j, g)]) (rest := [ChO o e j none cl _ _ _ g h]) ho ((hT.permH (List.Perm.swap ..)).perm (List.Perm.swap ..)) (.inr (.inl ⟨_, _, _, rfl⟩)) (fun _ => .inr (.inr (.inl ⟨_, _, _, rfl⟩))) good_inD hbq (fun _ _ h => h) ?_
  intro W8 s8 hW8
  co_back
  hw_go
  co_imp c__stream_drop_writable_1_double
  refine str_dropW (r := csr _r0.task) (rs := {}) (hs := []) (rest := []) (R := { ix := some j, fin := _ }) ho hW8 (.inr (.inr (.inr ⟨_, _, _, _, _, _, rfl⟩))) good_outD hbq rfl hdn ?_
  intro W9 s9 hW9
  co_back
  hw_go
  refine hw_bind (fun _ _ _ h => hw_done (hE _ _ _ h)) ?_
  co_end
  exact ⟨rfl, hW9⟩))

jb_co DoubleEx.Fn._async_lift_double (t o e i : Nat)
  requires args = [i32c i] ∧ i < 2 ^ 28 ∧ r = cs t ∧ Run (Kt fs m) (cf I fs tys names m) () (fun _ => Mem m) t { hs := [(i, o)], cs := [ChI o e i false []], x := some o } W S ∧ ¬ T
  ensures vs = [i32c 0] ∧ r' = csr t ∧ Run (Kt fs m) (cf I fs tys names m) () (fun _ => Mem m) t {} W' S'
  by
    jb_split
    subst_vars
    have hW : Run (Kt S.FUNCS m) (cf I S.FUNCS tys names m) () (fun _ => Mem m) _r0.task { hs := [(i, o)], cs := [ChI o e i false []], x := some o } W S := by assumption
    have hi0 : i < 2 ^ 28 := by assumption
    have ho := cfok (K := Kt S.FUNCS m) (I := I) (F := S.FUNCS) (tys := tys) (names := names) (m := m)
    have hbq : ValType.beqOpt (some .u32) (some .u32) = true := by simp [ValType.beqOpt, ValType.beq]
    have gIO : ∀ {j g h : Nat} {fin gone : Bool} {rcv sent : List Val}, Gds (Kt S.FUNCS m) (cf I S.FUNCS tys names m) () (fun _ => Mem m) [] [ChO o e j none fin gone rcv sent g h, ChI o e i fin rcv] := Gds.cons (fun _ _ => good_out) (Gds.cons (fun _ _ => good_in) gds0)
    hw_go
    co_imp c__stream_new_1_double
    refine run_new (c' := fun g h k j => ChO o e j (some k) false false [] [] g h) ho hW (.inr ⟨rfl, show 1 + 1 < TMAX by decide⟩)
      (fun _ _ _ _ => ⟨rfl, rfl, fun p hp => ?hl, sOut_born ⟨rfl, List.nil_prefix⟩⟩) (fun _ _ _ _ => good_out) ?_
    case hl =>
      obtain rfl := List.mem_singleton.mp hp
      refine ⟨_, List.mem_singleton.mpr rfl, rfl, ?_⟩
      rintro l ⟨l0, h1, h2, h3⟩
      exact ⟨l0, h1, h2, fun hc => by cases hc⟩
    intro g h k j W1 hgh hk0 hk hj0 hj hkj hW1
    obtain ⟨en, he, he0, e1, e2⟩ := ends_eq hk hj
    try rw [he]
    clear he
    refine ⟨by first | exact False.elim | (intro h; simp_all; done), ?_⟩
    rintro vs1 hc1 - wd1 d1 hF1 hd1 hOn1 - - - hz1
    obtain rfl := carr64 hc1
    hw_flat
    hw_go
    co_imp c__task_return_double
    rw [e1]
    refine run_give (c1 := ChO o e j none false false [] [] g h) (d' := ()) (v := .stream) (l1 := some (mko ⟨o, [], none, false⟩)) (x' := none) (r := cs _r0.task) (rs := { x := some o }) (hs := [(j, g), (i, o)]) (rest := [ChI o e i false []]) ho (hW1.permH (List.Perm.swap ..)) rfl (st := true) (ty := some .u32) (rts := [.stream (some .u32)]) ⟨rfl, rfl⟩
      (show ValType.beqList [.stream (some .u32)] [.stream (some .u32)] = true by simp [ValType.beqList, ValType.beqOpt, ValType.beq]) rfl ⟨rfl, rfl, rfl⟩ rfl rfl rfl rfl .id (sOut_give (mk := mko) hbq) ?hok (fun _ => id)
      (Gds.cons (fun _ _ => good_out) (Gds.cons (fun _ _ => good_in) gds0)) ?hk
    case hok =>
      rintro calls f hc ⟨_, x, y, hS⟩
      have hf : f h = none := sOut_mine hS
      show _ ∧ _ = sts _ (upd f h _)
      have hc : calls (_r0.task + 1) = some o := hc
      refine ⟨by show (calls (_r0.task + 1)).isSome = true; rw [hc]; rfl, ?_⟩
      refine Eq.trans ?_ (sts_out (some { xs := o }) (by rw [hf]; rfl)).symm
      show (match calls (_r0.task + 1) with | some n => _ | none => _) = _
      rw [hc]; rfl
    intro W2 s2 hW2
    co_back
    hw_go
    simp only [show en / 4294967296 = j from e2] at *
    refine hw_stream (fun wd s ls => s.FUNCS = S.FUNCS ∧ ∃ rcv W d x3 x4 x5 x6, (d = true → _d = true) ∧ On _ (Kt S.FUNCS m) (csr _r0.task) W d wd ∧
        ls = [some (i32c i), some (.CONST .I64 (.«%» en)), some (i32c j), some (i32c x3), some (i32c x4), some (i32c x5), some (i32c x6)] ∧
        Run (Kt S.FUNCS m) (cf I S.FUNCS tys names m) () (fun _ => Mem m) _r0.task { hs := [(j, g), (i, o)], cs := [ChI o e i false rcv, ChO o e j none false false rcv (rcv.map dbl) g h] } W s) (by assumption)
      ⟨by assumption, [], W2, _, 0, 0, 0, 0, ?hd, by assumption, rfl, hW2.perm (List.Perm.swap ..)⟩ ?_
    case hd => intro h; simp_all
    rintro Ψ hΨ wd3 s3 _ ⟨hF3, rcv, W3, d3, x3, x4, x5, x6, hd3, hOn3, rfl, hW3⟩ hz3 ih
    unfold i32c at *
    hw_in
    co_imp c__stream_read_0_double
    obtain ⟨-, hM3⟩ := hW3.fact
    refine str_read (r := csr _r0.task) (rs := { hs := [(j, g), (i, o)] }) (rest := [ChO o e j none false false rcv (rcv.map dbl) g h]) (m2 := fun got _ => Got m got) ho hW3 rfl rfl rfl rfl (fun calls => sil calls o e) plain (by assumption) hbq ⟨rfl, rfl⟩ (by simp)
      (by decide) (by decide) ?h3 (fun _ h => ⟨h, rfl⟩) (fun _ _ _ _ => Iff.rfl) (fun _ => dst I (by assumption)) (Gds.cons (fun _ _ => good_out) gds0) (fun _ => Gds.cons (fun _ _ => good_out) gds0) ?_
    case h3 => show 1048576 + 64 * 4 ≤ mlen s3 m; exact Nat.le_trans (by decide) hM3.2.1
    intro cl got W4 s4 hlen hW4
    obtain ⟨-, hM4, hw4⟩ := hW4.fact
    replace hW4 := more (rs := { hs := [(j, g), (i, o)] }) (hW4.mem (m' := fun _ => Mem m) (fun _ h => h.1) (Gds.cons (fun _ _ => good_in) (Gds.cons (fun _ _ => good_out) gds0)))
    co_back
    obtain ⟨hM4, hl4, hl4'⟩ := hM4
    rw [code_eq (by cases cl <;> decide)]
    obtain ⟨c, hc, hc1, hcl⟩ : ∃ c, (if cl = true then 1 else 0) = c ∧ c ≤ 1 ∧ (c = 1 ↔ cl = true) := ⟨_, rfl, by cases cl <;> decide, by cases cl <;> decide⟩
    rw [hc]
    clear hc hW1 hW2 hW3
    have hlen : got.length ≤ 64 := hlen
    hw_go
    all_goals simp only [show (got.length * 16 + c) / 16 = got.length by omega] at *
    all_goals have hw5 := words_dbl hw4 (by assumption)
    all_goals replace hW4 := hW4.mem (m' := fun _ => Got m (got.map dbl)) (fun _ _ => ⟨⟨by assumption, by assumption, by assumption⟩, hw5⟩) (Gds.cons (fun _ _ => good_out) (Gds.cons (fun _ _ => good_in) gds0))
    · -- 읽은 것이 없고 닫히지 않았다: 다시 읽는다
      obtain rfl : got = [] := List.eq_nil_of_length_eq_zero (by assumption)
      obtain rfl : cl = false := by cases cl <;> simp_all
      refine ih _ _ _ ⟨by assumption, rcv ++ [], W4, _, _, _, x5, x6, ?hd, by assumption, rfl, ?hW⟩ (by assumption)
      case hd => intro h; simp_all
      case hW => rw [List.map_append]; simpa using (hW4.mem (fun _ h => h.1) gIO).perm (List.Perm.swap ..)
    rotate_left
    · -- 두 배로 만든 것을 다 보낼 때까지 쓴다
      have hpos : 0 < got.length := by omega
      refine hw_stream (fun wd s ls => s.FUNCS = S.FUNCS ∧ ∃ k W d x6, k < got.length ∧ (d = true → _d = true) ∧ On _ (Kt S.FUNCS m) (csr _r0.task) W d wd ∧
          ls = [some (i32c i), some (.CONST .I64 (.«%» en)), some (i32c j), some (i32c (got.length * 16 + c)), some (i32c got.length), some (i32c k), some (i32c x6)] ∧
          Run (Kt S.FUNCS m) (cf I S.FUNCS tys names m) () (fun _ => Got m (got.map dbl)) _r0.task { hs := [(j, g), (i, o)], cs := [ChO o e j none cl false (rcv ++ got) (rcv.map dbl ++ (got.map dbl).take k) g h, ChI o e i cl (rcv ++ got)] } W s) (by assumption)
        ⟨by assumption, 0, W4, _, _, hpos, ?hd, by assumption, rfl, by simpa using hW4⟩ ?_
      case hd => intro h; simp_all
      rintro Ψ2 hΨ2 wd6 s6 _ ⟨hF6, k, W6, d6, x7, hk6, hd6, hOn6, rfl, hW6⟩ hz6 ih2
      unfold i32c at *
      hw_in
      co_imp c__stream_write_1_double
      obtain ⟨-, hM6, hw6⟩ := hW6.fact
      obtain ⟨hM6, hl6, hl6'⟩ := hM6
      have hdl : (got.map dbl).length = got.length := List.length_map ..
      rw [show k * 4 + 1048576 = 1048576 + 4 * k by omega]
      refine str_write (r := csr _r0.task) (al := al o (rcv ++ got)) (fi := dn (rcv ++ got) cl) (rs := { hs := [(j, g), (i, o)] }) (rest := [ChI o e i cl (rcv ++ got)]) (xs := (got.map dbl).drop k) ho hJ hW6 rfl rfl rfl rfl (fun calls => sol calls o e (rcv ++ got) cl) (fun _ => ⟨_, rfl⟩) (by assumption) hbq ⟨rfl, rfl⟩ (List.mem_cons_self ..)
        (Nat.le_trans (show _ ≤ 64 by omega) (by decide)) ?hal ?hb (fun _ h => h) (fun _ _ _ => Iff.rfl) (fun _ => lds I (by assumption) (by omega) (by omega)) al_seg (Gds.cons (fun _ _ => good_in) gds0) ?_
      case hal => show 1048576 + 4 * k = alignTo (1048576 + 4 * k) 4; unfold alignTo; omega
      case hb => show 1048576 + 4 * k + (got.length - k) * 4 ≤ mlen _ m; omega
      rintro gone q W7 s7 hq hW7
      rw [List.length_drop, hdl] at hq
      rw [sent_add] at hW7
      obtain ⟨-, ⟨hM7, hl7, hl7'⟩, -⟩ := hW7.fact
      rw [code_eq (by cases gone <;> decide)]
      rcases gone with _ | _
      all_goals simp only [Bool.false_eq_true, if_false, if_true, Nat.add_zero]
      all_goals co_back
      all_goals hw_go
      all_goals have hE := fun w z l h => hΨ2 w z l (hΨ w z l h)
      all_goals have hT := hW7.mem (fun _ h => h.1) gIO
      any_goals
        -- 덜 보냈다: 이어서 쓴다
        refine ih2 _ _ _ ⟨by assumption, k + q, W7, _, q * 16, ?h1, ?h2, by assumption, ?h3, hW7⟩ (by assumption)
        case h1 => omega
        case h2 => intro h; simp_all
        case h3 => rw [show q * 16 / 16 + k = k + q by omega]
      any_goals
        -- 다 보냈고 닫히지 않았다: 다시 읽는다
        refine hw_bind (fun _ _ _ h => hw_done (hΨ2 _ _ _ h)) (ih _ _ _ ⟨by assumption, rcv ++ got, W7, _, _, _, _, _, ?h1, by assumption, rfl, ?h2⟩ (by assumption))
        case h1 => intro h; simp_all
        case h2 =>
          have hcl : cl = false := by cases cl <;> simp_all
          subst hcl
          rw [← sent_all (n := k + q) (by omega)]
          exact hT.perm (List.Perm.swap ..)
      all_goals
        first
          | (have hdn : true = false → dn (rcv ++ got) cl o (rcv.map dbl ++ (got.map dbl).take (k + q)) := fun h => by cases h
             dbl_tail)
          | (have hdn : false = false → dn (rcv ++ got) cl o (rcv.map dbl ++ (got.map dbl).take (k + q)) := fun _ => ⟨hcl.mp (by omega), sent_all (by omega)⟩
             dbl_tail)
    · obtain rfl : got = [] := List.eq_nil_of_length_eq_zero (by assumption)
      have hE := hΨ
      have hT := hW4.mem (fun _ h => h.1) gIO
      have hcl : cl = true := hcl.mp (by omega)
      have hdn : false = false → dn (rcv ++ []) cl o (rcv.map dbl) := fun _ => ⟨hcl, by simp⟩
      dbl_tail

end DoubleEx
