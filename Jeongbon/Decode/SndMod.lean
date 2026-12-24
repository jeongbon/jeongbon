import Jeongbon.Decode.SndModH

/-! # 모듈 디코드의 건전성 (생성됨: gen/sndmod.py, 무신뢰)

`decodeModule b = some m`이면 `Bmodule b m`이다. 완전성·유일성(`Module.lean`)과 합치면 디코드 결과는
바이트의 유일한 모듈이다(`decode_spec`). -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace Jeongbon.Decode
open Jeongbon.Wasm

def u32v : u32 → Nat
  | .«%» k => k

theorem mem_zipWith' {α β γ : Type} {f : α → β → γ} : ∀ {l1 : List α} {l2 : List β} {z : γ},
    z ∈ List.zipWith f l1 l2 → ∃ a ∈ l1, ∃ b ∈ l2, z = f a b
  | [], _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | a :: l1, b :: l2, z, h => by
    simp only [List.zipWith_cons_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨a, by simp, b, by simp, rfl⟩
    · obtain ⟨x, hx, y, hy, rfl⟩ := mem_zipWith' h
      exact ⟨x, by simp [hx], y, by simp [hy], rfl⟩

theorem AllB_of_eq {s a r : List Nat} (h : s = a ++ r) (hs : AllB s) : AllB r := by subst h; exact hs.right

theorem zip_codes : ∀ (cs : List code),
    zipMapM2 (fun expr' «local*» => some («local*», expr')) (cs.map Prod.snd) (cs.map Prod.fst) = some cs
  | [] => rfl
  | c :: cs => by simp [zipMapM2, zip_codes cs]

theorem dcnt_opt {b : List Nat} {dcs : List u32} (h : Bsection_ u32 Bdatacnt 12 b dcs) :
    ∃ d, «$opt_» u32 dcs = some d := by
  cases h with
  | prod0 _ _ _ _ _ _ _ _ h9 _ =>
    cases h9 with
    | prod0 h1 _ _ =>
      simp only [bind_some_eq] at h1
      obtain ⟨_, _, h1⟩ := h1
      simp only [Option.some.injEq] at h1
      subst h1
      exact ⟨_, rfl⟩
  | prod1 _ => exact ⟨none, rfl⟩

theorem opt_mem {α : Type} {l : List α} {x : α} (h : «$opt_» α l = some (some x)) : x ∈ l := by
  match l, h with
  | [], h => simp [«$opt_»] at h
  | [y], h => simp [«$opt_»] at h; simp [h]
  | _ :: _ :: _, h => simp [«$opt_»] at h

theorem opt_none {α : Type} {l : List α} (h : «$opt_» α l = some none) : l = [] := by
  match l, h with
  | [], _ => rfl
  | [y], h => simp [«$opt_»] at h
  | _ :: _ :: _, h => simp [«$opt_»] at h

/-- 모듈 디코드의 건전성: 디코드 결과는 바이트의 모듈 유도다. -/
theorem snd_decodeModule {b : List Nat} {m : module} (h : decodeModule b = some m) (hb : AllB b) : Bmodule b m := by
  unfold decodeModule at h
  split at h
  rotate_left; · cases h
  rename_i m' hp
  cases h
  generalize b.length + 1 = F at hp
  unfold pmoduleS pmoduleQ at hp
  split at hp
  rotate_left; · cases hp
  rename_i t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 s13 eA
  split at hp
  rotate_left; · cases hp
  rename_i codes s14 eC
  split at hp
  rotate_left; · cases hp
  rename_i datas s15 eD
  split at hp
  rotate_left; · cases hp
  rename_i st eS
  simp only [] at hp
  split at hp
  rotate_left; · cases hp
  rename_i hcond
  split at hp
  rotate_left; · cases hp
  rename_i m hok
  simp only [Option.some.injEq, Prod.mk.injEq] at hp
  obtain ⟨rfl, hend⟩ := hp
  unfold pmoduleA at eA
  split at eA
  rotate_left; · cases eA
  rename_i u0 s1 e0
  split at eA
  rotate_left; · cases eA
  rename_i u1 s2 e1
  split at eA
  rotate_left; · cases eA
  rename_i tys s3 q1
  split at eA
  rotate_left; · cases eA
  rename_i ims s4 q2
  split at eA
  rotate_left; · cases eA
  rename_i xs s5 q3
  split at eA
  rotate_left; · cases eA
  rename_i tabs s6 q4
  split at eA
  rotate_left; · cases eA
  rename_i mems s7 q5
  split at eA
  rotate_left; · cases eA
  rename_i tags s8 q6
  split at eA
  rotate_left; · cases eA
  rename_i globs s9 q7
  split at eA
  rotate_left; · cases eA
  rename_i exs s10 q8
  split at eA
  rotate_left; · cases eA
  rename_i sts s11 q9
  split at eA
  rotate_left; · cases eA
  rename_i els s12 q10
  split at eA
  rotate_left; · cases eA
  rename_i dcs s13 q11
  simp only [Option.some.injEq, Prod.mk.injEq] at eA
  obtain ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩ := eA
  have a0 := hb
  obtain ⟨bm, hb1, hBm⟩ := snd_Bmagic e0 a0
  have a1 := AllB_of_eq hb1 a0
  obtain ⟨bv, hb2, hBv⟩ := snd_Bversion e1 a1
  have a2 := AllB_of_eq hb2 a1
  obtain ⟨ws0, us0, c0, k0⟩ := snd_skipc s2 a2
  have z0 := AllB_of_eq k0 a2
  obtain ⟨w1, b1, h1, B1⟩ := snd_psec (fun h hs => snd_list' (fun h hs => snd_Btype h hs) h hs) (fun _ h => nomatch h) (by decide) q1 z0
  have a3 := AllB_of_eq h1 z0
  obtain ⟨ws1, us1, c1, k1⟩ := snd_skipc s3 a3
  have z1 := AllB_of_eq k1 a3
  obtain ⟨w2, b2, h2, B2⟩ := snd_psec (fun h hs => snd_list' (fun h hs => snd_Bimport h hs) h hs) (fun _ h => nomatch h) (by decide) q2 z1
  have a4 := AllB_of_eq h2 z1
  obtain ⟨ws2, us2, c2, k2⟩ := snd_skipc s4 a4
  have z2 := AllB_of_eq k2 a4
  obtain ⟨w3, b3, h3, B3⟩ := snd_psec (fun h hs => snd_list' (fun h hs => snd_Btypeidx h hs) h hs) (fun _ h => nomatch h) (by decide) q3 z2
  have a5 := AllB_of_eq h3 z2
  obtain ⟨ws3, us3, c3, k3⟩ := snd_skipc s5 a5
  have z3 := AllB_of_eq k3 a5
  obtain ⟨w4, b4, h4, B4⟩ := snd_psec (fun h hs => snd_list' (fun h hs => snd_Btable h hs) h hs) (fun _ h => nomatch h) (by decide) q4 z3
  have a6 := AllB_of_eq h4 z3
  obtain ⟨ws4, us4, c4, k4⟩ := snd_skipc s6 a6
  have z4 := AllB_of_eq k4 a6
  obtain ⟨w5, b5, h5, B5⟩ := snd_psec (fun h hs => snd_list' (fun h hs => snd_Bmem h hs) h hs) (fun _ h => nomatch h) (by decide) q5 z4
  have a7 := AllB_of_eq h5 z4
  obtain ⟨ws5, us5, c5, k5⟩ := snd_skipc s7 a7
  have z5 := AllB_of_eq k5 a7
  obtain ⟨w6, b6, h6, B6⟩ := snd_psec (fun h hs => snd_list' (fun h hs => snd_Btag h hs) h hs) (fun _ h => nomatch h) (by decide) q6 z5
  have a8 := AllB_of_eq h6 z5
  obtain ⟨ws6, us6, c6, k6⟩ := snd_skipc s8 a8
  have z6 := AllB_of_eq k6 a8
  obtain ⟨w7, b7, h7, B7⟩ := snd_psec (fun h hs => snd_list' (fun h hs => snd_Bglobal h hs) h hs) (fun _ h => nomatch h) (by decide) q7 z6
  have a9 := AllB_of_eq h7 z6
  obtain ⟨ws7, us7, c7, k7⟩ := snd_skipc s9 a9
  have z7 := AllB_of_eq k7 a9
  obtain ⟨w8, b8, h8, B8⟩ := snd_psec (fun h hs => snd_list' (fun h hs => snd_Bexport h hs) h hs) (fun _ h => nomatch h) (by decide) q8 z7
  have a10 := AllB_of_eq h8 z7
  obtain ⟨ws8, us8, c8, k8⟩ := snd_skipc s10 a10
  have z8 := AllB_of_eq k8 a10
  obtain ⟨w9, b9, h9, B9⟩ := snd_psec (fun h hs => snd_Bstart h hs) (fun _ h => nomatch h) (by decide) q9 z8
  have a11 := AllB_of_eq h9 z8
  obtain ⟨ws9, us9, c9, k9⟩ := snd_skipc s11 a11
  have z9 := AllB_of_eq k9 a11
  obtain ⟨w10, b10, h10, B10⟩ := snd_psec (fun h hs => snd_list' (fun h hs => snd_Belem h hs) h hs) (fun _ h => nomatch h) (by decide) q10 z9
  have a12 := AllB_of_eq h10 z9
  obtain ⟨ws10, us10, c10, k10⟩ := snd_skipc s12 a12
  have z10 := AllB_of_eq k10 a12
  obtain ⟨w11, b11, h11, B11⟩ := snd_psec (fun h hs => snd_Bdatacnt h hs) (fun _ h => nomatch h) (by decide) q11 z10
  have a13 := AllB_of_eq h11 z10
  obtain ⟨ws11, us11, c11, k11⟩ := snd_skipc s13 a13
  have z11 := AllB_of_eq k11 a13
  obtain ⟨w12, b12, h12, B12⟩ := snd_psec (fun h hs => snd_list' (fun h hs => snd_BcodeS h hs) h hs) (fun _ h => nomatch h) (by decide) eC z11
  have a14 := AllB_of_eq h12 z11
  obtain ⟨ws12, us12, c12, k12⟩ := snd_skipc s14 a14
  have z12 := AllB_of_eq k12 a14
  obtain ⟨w13, b13, h13, B13⟩ := snd_psec (fun h hs => snd_list' (fun h hs => snd_Bdata h hs) h hs) (fun _ h => nomatch h) (by decide) eD z12
  have a15 := AllB_of_eq h13 z12
  obtain ⟨ws13, us13, c13, k13⟩ := snd_skipc s15 a15
  rw [hend, List.append_nil] at k13
  obtain ⟨dopt, hdopt⟩ := dcnt_opt B11
  obtain ⟨ds, hds, hdsc⟩ := chkData_sound hcond.2.2
  refine @Bmodule.prod0 b tys ims tags globs mems tabs (List.zipWith (fun x c => func.FUNC x c.1 c.2) xs codes) datas els st exs xs (dopt.map u32v) (codes.map Prod.snd) (codes.map Prod.fst) bm bv (ws0.flatten) b1 (ws1.flatten) b2 (ws2.flatten) b3 (ws3.flatten) b4 (ws4.flatten) b5 (ws5.flatten) b6 (ws6.flatten) b7 (ws7.flatten) b8 (ws8.flatten) b9 (ws9.flatten) b10 (ws10.flatten) b11 (ws11.flatten) b12 (ws12.flatten) b13 (ws13.flatten) u0 u1 (ws0.flatten) ws0 us0 b1 (ws1.flatten) ws1 us1 b2 (ws2.flatten) ws2 us2 b3 (ws3.flatten) ws3 us3 b4 (ws4.flatten) ws4 us4 b5 (ws5.flatten) ws5 us5 b6 (ws6.flatten) ws6 us6 b7 (ws7.flatten) ws7 us7 b8 (ws8.flatten) ws8 us8 b9 (ws9.flatten) ws9 us9 b10 (ws10.flatten) ws10 us10 b11 dopt (ws11.flatten) ws11 us11 b12 codes (ws12.flatten) ws12 us12 b13 (ws13.flatten) ws13 us13 m ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · -- 1: (((@list.«%».ok? (type) («type*»)) >>= fun _ => (@list.«%».ok? («impor
    exact hok
  · -- 2: ∀ v1 ∈ «type*», type.wf (v1)
    exact w1
  · -- 3: ∀ v2 ∈ «import*», «import».wf (v2)
    exact w2
  · -- 4: ∀ v3 ∈ «tag*», tag.wf (v3)
    exact w6
  · -- 5: ∀ v4 ∈ «global*», global.wf (v4)
    exact w7
  · -- 6: ∀ v5 ∈ «mem*», mem.wf (v5)
    exact w5
  · -- 7: ∀ v6 ∈ «table*», table.wf (v6)
    exact w4
  · -- 8: ∀ v7 ∈ «func*», func.wf (v7)
    intro v hv
    obtain ⟨x, hx, c, hc, rfl⟩ := mem_zipWith' hv
    exact func.wf.FUNC (w3 x hx) (w12 c hc).1 (w12 c hc).2
  · -- 9: ∀ v8 ∈ «data*», data.wf (v8)
    exact w13
  · -- 10: ∀ v9 ∈ «elem*», elem.wf (v9)
    exact w10
  · -- 11: ∀ v10, «start?» = some v10 → start.wf (v10)
    intro v hv; subst hv; exact w9 v (opt_mem eS)
  · -- 12: ∀ v11 ∈ «export*», «export».wf (v11)
    exact w8
  · -- 13: ∀ v12 ∈ «typeidx*», typeidx.wf (v12)
    exact w3
  · -- 14: ∀ v13 ∈ «expr*», expr.wf (v13)
    intro v hv; simp only [List.mem_map] at hv; obtain ⟨c, hc, rfl⟩ := hv; exact (w12 c hc).2
  · -- 15: ∀ v14 ∈ «local**», ((∀ v15 ∈ v14, «local».wf (v15)))
    intro v hv; simp only [List.mem_map] at hv; obtain ⟨c, hc, rfl⟩ := hv; exact (w12 c hc).1
  · -- 16: v16 = v17 ++ v18 ++ v19 ++ v20 ++ v21 ++ v22 ++ v23 ++ v24 ++ v25 ++ v
    rw [hb1, hb2, k0, h1, k1, h2, k2, h3, k3, h4, k4, h5, k5, h6, k6, h7, k7, h8, k8, h9, k9, h10, k10, h11, k11, h12, k12, h13, k13]; simp only [List.append_assoc]
  · -- 17: Bmagic (v17) (v46)
    exact hBm
  · -- 18: Bversion (v18) (v47)
    exact hBv
  · -- 19: v19 = v48
    rfl
  · -- 20: v48 = List.flatten v49
    rfl
  · -- 21: List.length (v51) = List.length v49
    exact c0.1
  · -- 22: ∀ (v53 : Nat), v53 < List.length v49 → ∀ (v50 : List Nat) (v52 : Unit)
    exact c0.2
  · -- 23: v20 = v54
    rfl
  · -- 24: Btypesec (v54) («type*»)
    exact Btypesec.prod0 w1 B1
  · -- 25: v21 = v55
    rfl
  · -- 26: v55 = List.flatten v56
    rfl
  · -- 27: List.length (v58) = List.length v56
    exact c1.1
  · -- 28: ∀ (v60 : Nat), v60 < List.length v56 → ∀ (v57 : List Nat) (v59 : Unit)
    exact c1.2
  · -- 29: v22 = v61
    rfl
  · -- 30: Bimportsec (v61) («import*»)
    exact Bimportsec.prod0 w2 B2
  · -- 31: v23 = v62
    rfl
  · -- 32: v62 = List.flatten v63
    rfl
  · -- 33: List.length (v65) = List.length v63
    exact c2.1
  · -- 34: ∀ (v67 : Nat), v67 < List.length v63 → ∀ (v64 : List Nat) (v66 : Unit)
    exact c2.2
  · -- 35: v24 = v68
    rfl
  · -- 36: Bfuncsec (v68) («typeidx*»)
    exact Bfuncsec.prod0 w3 B3
  · -- 37: v25 = v69
    rfl
  · -- 38: v69 = List.flatten v70
    rfl
  · -- 39: List.length (v72) = List.length v70
    exact c3.1
  · -- 40: ∀ (v74 : Nat), v74 < List.length v70 → ∀ (v71 : List Nat) (v73 : Unit)
    exact c3.2
  · -- 41: v26 = v75
    rfl
  · -- 42: Btablesec (v75) («table*»)
    exact Btablesec.prod0 w4 B4
  · -- 43: v27 = v76
    rfl
  · -- 44: v76 = List.flatten v77
    rfl
  · -- 45: List.length (v79) = List.length v77
    exact c4.1
  · -- 46: ∀ (v81 : Nat), v81 < List.length v77 → ∀ (v78 : List Nat) (v80 : Unit)
    exact c4.2
  · -- 47: v28 = v82
    rfl
  · -- 48: Bmemsec (v82) («mem*»)
    exact Bmemsec.prod0 w5 B5
  · -- 49: v29 = v83
    rfl
  · -- 50: v83 = List.flatten v84
    rfl
  · -- 51: List.length (v86) = List.length v84
    exact c5.1
  · -- 52: ∀ (v88 : Nat), v88 < List.length v84 → ∀ (v85 : List Nat) (v87 : Unit)
    exact c5.2
  · -- 53: v30 = v89
    rfl
  · -- 54: Btagsec (v89) («tag*»)
    exact Btagsec.prod0 w6 B6
  · -- 55: v31 = v90
    rfl
  · -- 56: v90 = List.flatten v91
    rfl
  · -- 57: List.length (v93) = List.length v91
    exact c6.1
  · -- 58: ∀ (v95 : Nat), v95 < List.length v91 → ∀ (v92 : List Nat) (v94 : Unit)
    exact c6.2
  · -- 59: v32 = v96
    rfl
  · -- 60: Bglobalsec (v96) («global*»)
    exact Bglobalsec.prod0 w7 B7
  · -- 61: v33 = v97
    rfl
  · -- 62: v97 = List.flatten v98
    rfl
  · -- 63: List.length (v100) = List.length v98
    exact c7.1
  · -- 64: ∀ (v102 : Nat), v102 < List.length v98 → ∀ (v99 : List Nat) (v101 : Un
    exact c7.2
  · -- 65: v34 = v103
    rfl
  · -- 66: Bexportsec (v103) («export*»)
    exact Bexportsec.prod0 w8 B8
  · -- 67: v35 = v104
    rfl
  · -- 68: v104 = List.flatten v105
    rfl
  · -- 69: List.length (v107) = List.length v105
    exact c8.1
  · -- 70: ∀ (v109 : Nat), v109 < List.length v105 → ∀ (v106 : List Nat) (v108 : 
    exact c8.2
  · -- 71: v36 = v110
    rfl
  · -- 72: Bstartsec (v110) («start?»)
    exact Bstartsec.prod0 (by rw [eS]; rfl) w9 B9
  · -- 73: v37 = v111
    rfl
  · -- 74: v111 = List.flatten v112
    rfl
  · -- 75: List.length (v114) = List.length v112
    exact c9.1
  · -- 76: ∀ (v116 : Nat), v116 < List.length v112 → ∀ (v113 : List Nat) (v115 : 
    exact c9.2
  · -- 77: v38 = v117
    rfl
  · -- 78: Belemsec (v117) («elem*»)
    exact Belemsec.prod0 w10 B10
  · -- 79: v39 = v118
    rfl
  · -- 80: v118 = List.flatten v119
    rfl
  · -- 81: List.length (v121) = List.length v119
    exact c10.1
  · -- 82: ∀ (v123 : Nat), v123 < List.length v119 → ∀ (v120 : List Nat) (v122 : 
    exact c10.2
  · -- 83: v40 = v124
    rfl
  · -- 84: ((optMapM (fun n' => (@uN.«%».ok? ((32 : Nat)) (n')) >>= fun _ => some
    cases dopt with | none => rfl | some x => (have hx := w11 x (opt_mem hdopt); cases x with | «%» k => (simp only [Option.map, u32v, optMapM, uok' hx]; rfl))
  · -- 85: Bdatacntsec (v124) (v126)
    exact Bdatacntsec.prod0 (by rw [hdopt]; rfl) w11 B11
  · -- 86: v41 = v127
    rfl
  · -- 87: v127 = List.flatten v128
    rfl
  · -- 88: List.length (v130) = List.length v128
    exact c11.1
  · -- 89: ∀ (v132 : Nat), v132 < List.length v128 → ∀ (v129 : List Nat) (v131 : 
    exact c11.2
  · -- 90: v42 = v133
    rfl
  · -- 91: ((zipMapM2 (fun expr' «local*» => some ((«local*», expr'))) («expr*») 
    rw [zip_codes]; rfl
  · -- 92: Bcodesec (v133) (v135)
    exact Bcodesec.prod0 w12 B12
  · -- 93: v43 = v136
    rfl
  · -- 94: v136 = List.flatten v137
    rfl
  · -- 95: List.length (v139) = List.length v137
    exact c12.1
  · -- 96: ∀ (v141 : Nat), v141 < List.length v137 → ∀ (v138 : List Nat) (v140 : 
    exact c12.2
  · -- 97: v44 = v142
    rfl
  · -- 98: Bdatasec (v142) («data*»)
    exact Bdatasec.prod0 w13 B13
  · -- 99: v45 = v143
    rfl
  · -- 100: v143 = List.flatten v144
    rfl
  · -- 101: List.length (v146) = List.length v144
    exact c13.1
  · -- 102: ∀ (v148 : Nat), v148 < List.length v144 → ∀ (v145 : List Nat) (v147 : 
    exact c13.2
  · -- 103: ∀ (n' : n), («n?») = some n' → (decide (n' = List.length («data*»))) =
    intro n' hn; cases dopt with | none => simp at hn | some x => (simp only [Option.map_some, Option.some.injEq] at hn; subst hn; have := hcond.2.1 x (opt_mem hdopt); subst this; simp [u32v])
  · -- 104: (((«$dataidx_funcs» («func*»)) >>= fun v150 => some (decide (v150 = []
    rw [hds]
    rcases hdsc with hd | hd
    · cases dopt with
      | none => exact absurd (opt_none hdopt) hd
      | some x => simp
    · subst hd; simp
  · -- 105: List.length («expr*») = List.length («func*»)
    simp only [List.length_map, List.length_zipWith]; omega
  · -- 106: List.length («expr*») = List.length («local**»)
    simp only [List.length_map]
  · -- 107: List.length («expr*») = List.length («typeidx*»)
    simp only [List.length_map]; exact hcond.1.symm
  · -- 108: ∀ (v152 : Nat), v152 < List.length («expr*») → ∀ (expr' : expr) (func'
    intro i hi e fn l x he hfn hl hx; simp only [List.getElem?_map, List.getElem?_zipWith, Option.map_eq_some_iff] at he hl hfn; obtain ⟨c1, hc1, rfl⟩ := he; obtain ⟨c2, hc2, rfl⟩ := hl; rw [hc1] at hc2; cases hc2; rw [hx, hc1] at hfn; simp at hfn; subst hfn; simp

/-- 디코드 결과는 바이트가 나타내는 유일한 모듈이다. -/
theorem decode_spec {b : List Nat} {m : module} (h : decodeModule b = some m) (hb : AllB b) :
    Bmodule b m ∧ ∀ m', Bmodule b m' → m' = m :=
  ⟨snd_decodeModule h hb, fun _ h' => decode_unique h h'⟩

end Jeongbon.Decode
