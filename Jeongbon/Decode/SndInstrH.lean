import Jeongbon.Decode.Gen2
import Jeongbon.Decode.SndH2

/-! # `Binstr`의 손 갈래(if, i8x16.shuffle)의 건전성: 결과의 적격과 유도 -/

namespace Jeongbon.Decode
open Jeongbon.Wasm

/-! ## Instr의 손 갈래: if -/

theorem snd_pinstr.b4 {pi : P instr} {g : Nat}
    (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v)
    {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b4 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 4 :: s = b ++ r ∧ Binstr b v := by
  unfold pinstr.b4 at h
  split at h
  · rename_i bt s1 e1
    split at h
    · rename_i i1 s2 e2
      cases h
      obtain ⟨hbt, b0, rfl, d0⟩ := snd_Bblocktype e1 hs
      obtain ⟨h1, ws, rfl, E, -⟩ := snd_star' hpi _ _ _ _ e2 (by allb)
      refine ⟨instr.wf.«IF%%ELSE%» hbt h1 (fun _ h => by cases h), [4] ++ b0 ++ ws.flatten ++ [11], by simp, ?_⟩
      exact Binstr.prod7 (v3 := [4]) (v4 := b0) (v5 := ws.flatten) (v6 := [11]) (v7 := [4]) (v8 := b0)
        (v9 := ws.flatten) (v10 := ws) (v13 := [11]) hbt h1 rfl rfl rfl rfl d0 rfl rfl E.1 E.2 rfl rfl
    · rename_i i1 s2 e2
      split at h
      · rename_i i2 s3 e3
        cases h
        obtain ⟨hbt, b0, rfl, d0⟩ := snd_Bblocktype e1 hs
        obtain ⟨h1, ws, rfl, E, -⟩ := snd_star' hpi _ _ _ _ e2 (by allb)
        obtain ⟨h2, ws', rfl, E', -⟩ := snd_star' hpi _ _ _ _ e3 (fun x hx => hs x (by simp [hx]))
        refine ⟨instr.wf.«IF%%ELSE%» hbt h1 h2, [4] ++ b0 ++ ws.flatten ++ [5] ++ ws'.flatten ++ [11], by simp, ?_⟩
        exact Binstr.prod8 (v4 := [4]) (v5 := b0) (v6 := ws.flatten) (v7 := [5]) (v8 := ws'.flatten) (v9 := [11])
          (v10 := [4]) (v11 := b0) (v12 := ws.flatten) (v13 := ws) (v16 := [5]) (v17 := ws'.flatten) (v18 := ws')
          (v21 := [11]) hbt h1 h2 rfl rfl rfl rfl d0 rfl rfl E.1 E.2 rfl rfl rfl rfl E'.1 E'.2 rfl rfl
      · cases h
    · cases h
  · cases h

/-! ## Instr의 손 갈래: shuffle -/

theorem lane_mapM {xs : List laneidx} {w : List (uN 8)}
    (h : List.mapM (fun l => (okc_uN___ok_ 8 l.1).bind fun _ => some (uN.«%» l.1)) (List.map (fun y => (uN.«%» y.1 : labelidx)) xs) = some w) :
    xs = w := by
  induction xs generalizing w with
  | nil => simpa [List.mapM_nil] using h
  | cons x xs ih =>
    simp only [List.map_cons, List.mapM_cons, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨a, ⟨_, _, rfl⟩, bs, hbs, rfl⟩ := h
    rw [ih hbs]

/-! ## Instr의 손 갈래: shuffle -/

set_option hygiene false in
theorem snd_pinstr.b253_13 {pi : P instr} {g : Nat}
    (hpi : ∀ {s : List Nat} {v : instr} {r : List Nat}, pi s = some (v, r) → AllB s → instr.wf v ∧ ∃ b, s = b ++ r ∧ Binstr b v)
    {bu : List Nat} (du : Bu32 bu (.«%» 13))
    {s : List Nat} {v : instr} {r : List Nat} (h : pinstr.b253_13 pi g s = some (v, r)) (hs : AllB s) :
    instr.wf v ∧ ∃ b, 253 :: (bu ++ s) = b ++ r ∧ Binstr b v := by
  unfold pinstr.b253_13 at h
  split_ok
  name_eqs
  cases h
  comp_inv
  unhide v12
  obtain rfl := lane_mapM ‹List.mapM _ _ = some _›
  obtain ⟨hlw, ws, rfl, L0, E0⟩ := snd_rep' (fun h hs => snd_Blaneidx h hs) _ _ _ _ e1 hs
  refine ⟨?_, [253] ++ bu ++ ws.flatten, by simp, ?_⟩
  rotate_left
  refine Binstr.prod332 (v3 := [253]) (v4 := bu) (v5 := ws.flatten) (v6 := [253]) (v7 := bu) (v9 := ws.flatten)
    (v10 := ws) («l*» := v12.map (fun y => (uN.«%» y.1 : labelidx))) (v12 := v12) ?_ ?_ rfl rfl rfl rfl ?_ du rfl rfl
    ?_ ?_ ?_ ?_ ?_
  · compa
  · intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    have := (uwf_iff _ _).mp (hlw y hy)
    exact (uwf_iff _ _).mpr (by omega)
  · rfl
  · simp [E0.1]
  · exact E0.1
  · exact L0
  · intro i hi w l v13 hw hl hv
    simp only [List.getElem?_map, hv, Option.map_some, Option.some.injEq] at hl
    subst hl
    have := (uwf_iff _ _).mp (hlw v13 (List.mem_of_getElem? hv))
    cases v13 with | «%» k =>
    simp only at this
    simp [uN.«%».ok?, intToNat]
    rw [if_pos (by omega)]; rfl
  · intro i hi w l v13 hw _ hv
    exact E0.2 i hi w v13 hw hv
  refine instr.wf.VSHUFFLE ?_ hlw ?_
  · exact bshape.wf.«%» (shape.wf.«%X%» (dim.wf.«%» (by decide)) (by decide)) (by simp [«$lanetype»])
  · have hv := ‹vshuffleOk _ _ = some _›
    unfold vshuffleOk at hv
    have c := ite_some_cond hv
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, decide_eq_true_eq] at c ⊢
    exact c
end Jeongbon.Decode
