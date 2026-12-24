import Jeongbon.Valid.FreeT

/-! # 명세 함수의 계산되는 쌍둥이 (생성됨: gen/fixgen.py, 무신뢰) -/

set_option autoImplicit false
set_option match.ignoreUnusedAlts true
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000

namespace Jeongbon.Valid
open Jeongbon.Wasm Lean.Order

noncomputable section

theorem opt_le_some {α : Type} {x y : Option α} {r : α} (h : x ⊑ y) (e : x = some r) : y = some r := by
  subst e; cases h; rfl

theorem mono_some {α : Type} [PartialOrder α] {β : Type} {F : α → Option β} (hm : monotone F) {a b : α}
    (hab : a ⊑ b) {r : β} (h : F a = some r) : F b = some r := opt_le_some (hm a b hab) h

def fuelF : Nat := 1099511627776

def «cbefore» (typeuse' : typeuse) (nat : Nat) : Option (Bool) :=
  let κ2 := fun (_ : Unit) => (none : Option (Bool))
  let κ1 := fun (_ : Unit) => (match typeuse', nat with | typeuse'', i => (some (true)) | _, _ => κ2 () : Option (Bool))
  let κ0 := fun (_ : Unit) => (match typeuse', nat with | typeuse.REC (j), i => (some (decide (j < i))) | _, _ => κ1 () : Option (Bool))
  κ0 ()

theorem «cbefore».eq : «cbefore» = «$before» := by
  funext typeuse' nat
  rw [«$before».eq_def]
  first
    | rfl
    | (simp only [«cbefore»]; done)
    | (unfold «cbefore»; rw [id]; rfl)
    | (simp only [«cbefore»]; grind)

def «ssubst_typevar» (g0 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (typevar' : typevar) («_» : List (typevar)) (_' : List (typeuse)) : Option (typeuse) :=
  let κ3 := fun (_ : Unit) => (none : Option (typeuse))
  let κ2 := fun (_ : Unit) => (match typevar', «_», _' with | tv, (tv_1) :: («tv'*»), (tu_1) :: («tu'*») => ((g0 (tv) («tv'*») («tu'*»)) >>= fun v445 => some (v445)) | _, _, _ => κ3 () : Option (typeuse))
  let κ1 := fun (_ : Unit) => (match typevar', «_», _' with | tv, (tv_1) :: («tv'*»), (tu_1) :: («tu'*») => (if (decide (tv = tv_1)) = true then (some (tu_1)) else κ2 ()) | _, _, _ => κ2 () : Option (typeuse))
  let κ0 := fun (_ : Unit) => (match typevar', «_», _' with | tv, [], [] => (some (typevar.to_typeuse (tv))) | _, _, _ => κ1 () : Option (typeuse))
  κ0 ()

theorem «ssubst_typevar».mono0  : monotone (fun (g0 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) => «ssubst_typevar» g0) := by
  unfold «ssubst_typevar»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_typevar».eq : «$subst_typevar» = «ssubst_typevar» «$subst_typevar» := by
  funext typevar' «_» _'
  rw [«$subst_typevar».eq_def]
  first
    | rfl
    | (simp only [«ssubst_typevar»]; done)
    | (simp only [«ssubst_typevar»]; grind)

mutual
def «fsubst_typevar» : Nat → (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)
  | 0 => fun _ _ _ => none
  | k + 1 => «ssubst_typevar» («fsubst_typevar» k) 

end

def «csubst_typevar» : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse) := «fsubst_typevar» fuelF

theorem «fsubst_typevar».le : ∀ k, («fsubst_typevar» k ⊑ «$subst_typevar») := by
  intro k
  induction k with
  | zero => exact (by intro _ _ _; exact FlatOrder.rel.bot)
  | succ k ih =>
    have ih0 := ih
    refine ?_
    · show «ssubst_typevar» («fsubst_typevar» k) ⊑ «$subst_typevar»
      rw [«ssubst_typevar».eq]
      refine PartialOrder.rel_trans («ssubst_typevar».mono0  _ _ ih0) ?_
      exact PartialOrder.rel_refl

theorem «csubst_typevar».le : «csubst_typevar» ⊑ «$subst_typevar» := («fsubst_typevar».le fuelF)

def «sminus_recs» (g0 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) («_» : List (typevar)) (_' : List (typeuse)) : Option (Option ((List (typevar)) × (List (typeuse)))) :=
  let κ4 := fun (_ : Unit) => (none : Option (Option ((List (typevar)) × (List (typeuse)))))
  let κ3 := fun (_ : Unit) => (match «_», _' with | x0, x1 => (some (none)) | _, _ => κ4 () : Option (Option ((List (typevar)) × (List (typeuse)))))
  let κ2 := fun (_ : Unit) => (match «_», _' with | (typevar._IDX (x)) :: («tv*»), (tu_1) :: («tu*») => ((((g0 («tv*») («tu*»)) >>= id) >>= fun v463 => some (v463)) >>= fun («tv'*», «tu'*») => some (some (((List.append ([@typevar._IDX (x)]) («tv'*»)), (List.append ([tu_1]) («tu'*»)))))) | _, _ => κ3 () : Option (Option ((List (typevar)) × (List (typeuse)))))
  let κ1 := fun (_ : Unit) => (match «_», _' with | (typevar.REC (n')) :: («tv*»), (tu_1) :: («tu*») => ((((g0 («tv*») («tu*»)) >>= id) >>= fun v461 => some (some (v461))) >>= fun v462 => some (v462)) | _, _ => κ2 () : Option (Option ((List (typevar)) × (List (typeuse)))))
  let κ0 := fun (_ : Unit) => (match «_», _' with | [], [] => (some (some (([], [])))) | _, _ => κ1 () : Option (Option ((List (typevar)) × (List (typeuse)))))
  κ0 ()

theorem «sminus_recs».mono0  : monotone (fun (g0 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) => «sminus_recs» g0) := by
  unfold «sminus_recs»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «sminus_recs».eq : «$minus_recs» = «sminus_recs» «$minus_recs» := by
  funext «_» _'
  rw [«$minus_recs».eq_def]
  first
    | rfl
    | (simp only [«sminus_recs»]; done)
    | (simp only [«sminus_recs»]; grind)

mutual
def «fminus_recs» : Nat → («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))
  | 0 => fun _ _ => none
  | k + 1 => «sminus_recs» («fminus_recs» k) 

end

def «cminus_recs» : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse)))) := «fminus_recs» fuelF

theorem «fminus_recs».le : ∀ k, («fminus_recs» k ⊑ «$minus_recs») := by
  intro k
  induction k with
  | zero => exact (by intro _ _; exact FlatOrder.rel.bot)
  | succ k ih =>
    have ih0 := ih
    refine ?_
    · show «sminus_recs» («fminus_recs» k) ⊑ «$minus_recs»
      rw [«sminus_recs».eq]
      refine PartialOrder.rel_trans («sminus_recs».mono0  _ _ ih0) ?_
      exact PartialOrder.rel_refl

theorem «cminus_recs».le : «cminus_recs» ⊑ «$minus_recs» := («fminus_recs».le fuelF)

def «ssubst_comptype» (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (comptype' : comptype) («_» : List (typevar)) (_' : List (typeuse)) : Option (comptype) :=
  let κ3 := fun (_ : Unit) => (none : Option (comptype))
  let κ2 := fun (_ : Unit) => (match comptype', «_», _' with | comptype.«FUNC%->%» (list.«%» («t_1*»)) (list.«%» («t_2*»)), «tv*», «tu*» => ((((((List.mapM (fun t_1 => g9 (t_1) («tv*») («tu*»)) («t_1*»)) >>= fun v939 => some (v939)) >>= fun v940 => (@list.«%».ok? (valtype) (v940)) >>= fun _ => some (@list.«%» (valtype) (v940))) >>= fun v941 => some (v941)) >>= fun v945 => ((((List.mapM (fun t_2 => g9 (t_2) («tv*») («tu*»)) («t_2*»)) >>= fun v942 => some (v942)) >>= fun v943 => (@list.«%».ok? (valtype) (v943)) >>= fun _ => some (@list.«%» (valtype) (v943))) >>= fun v944 => some (v944)) >>= fun v946 => some (@comptype.«FUNC%->%» (v945) (v946))) >>= fun v947 => some (v947)) | _, _, _ => κ3 () : Option (comptype))
  let κ1 := fun (_ : Unit) => (match comptype', «_», _' with | comptype.ARRAY (ft), «tv*», «tu*» => ((((g2 (ft) («tv*») («tu*»)) >>= fun v936 => some (v936)) >>= fun v937 => some (@comptype.ARRAY (v937))) >>= fun v938 => some (v938)) | _, _, _ => κ2 () : Option (comptype))
  let κ0 := fun (_ : Unit) => (match comptype', «_», _' with | comptype.STRUCT (list.«%» («ft*»)), «tv*», «tu*» => ((((((List.mapM (fun ft => g2 (ft) («tv*») («tu*»)) («ft*»)) >>= fun v931 => some (v931)) >>= fun v932 => (@list.«%».ok? (fieldtype) (v932)) >>= fun _ => some (@list.«%» (fieldtype) (v932))) >>= fun v933 => some (v933)) >>= fun v934 => some (@comptype.STRUCT (v934))) >>= fun v935 => some (v935)) | _, _, _ => κ1 () : Option (comptype))
  κ0 ()

theorem «ssubst_comptype».mono0 (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) => «ssubst_comptype» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_comptype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_comptype».mono1 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) => «ssubst_comptype» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_comptype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_comptype».mono2 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) => «ssubst_comptype» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_comptype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_comptype».mono3 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) => «ssubst_comptype» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_comptype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_comptype».mono4 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) => «ssubst_comptype» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_comptype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_comptype».mono5 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) => «ssubst_comptype» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_comptype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_comptype».mono6 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) => «ssubst_comptype» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_comptype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_comptype».mono7 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) => «ssubst_comptype» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_comptype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_comptype».mono8 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) => «ssubst_comptype» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_comptype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_comptype».mono9 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) => «ssubst_comptype» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_comptype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_comptype».mono10 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) => «ssubst_comptype» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_comptype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_comptype».mono11 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) : monotone (fun (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) => «ssubst_comptype» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_comptype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_comptype».eq : «$subst_comptype» = «ssubst_comptype» «$subst_comptype» «$subst_deftype» «$subst_fieldtype» «$subst_heaptype» «$subst_rectype» «$subst_reftype» «$subst_storagetype» «$subst_subtype» «$subst_typeuse» «$subst_valtype» «$minus_recs» «$subst_typevar» := by
  funext comptype' «_» _'
  rw [«$subst_comptype».eq_def]
  first
    | rfl
    | (simp only [«ssubst_comptype»]; done)
    | (simp only [«ssubst_comptype»]; grind)

def «ssubst_deftype» (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (deftype' : deftype) («_» : List (typevar)) (_' : List (typeuse)) : Option (deftype) :=
  let κ1 := fun (_ : Unit) => (none : Option (deftype))
  let κ0 := fun (_ : Unit) => (match deftype', «_», _' with | deftype._DEF (qt) (i), «tv*», «tu*» => ((((g4 (qt) («tv*») («tu*»)) >>= fun v976 => some (v976)) >>= fun v977 => some (@deftype._DEF (v977) (i))) >>= fun v978 => some (v978)) | _, _, _ => κ1 () : Option (deftype))
  κ0 ()

theorem «ssubst_deftype».mono0 (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) => «ssubst_deftype» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_deftype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_deftype».mono1 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) => «ssubst_deftype» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_deftype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_deftype».mono2 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) => «ssubst_deftype» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_deftype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_deftype».mono3 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) => «ssubst_deftype» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_deftype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_deftype».mono4 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) => «ssubst_deftype» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_deftype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_deftype».mono5 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) => «ssubst_deftype» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_deftype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_deftype».mono6 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) => «ssubst_deftype» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_deftype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_deftype».mono7 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) => «ssubst_deftype» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_deftype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_deftype».mono8 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) => «ssubst_deftype» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_deftype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_deftype».mono9 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) => «ssubst_deftype» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_deftype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_deftype».mono10 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) => «ssubst_deftype» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_deftype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_deftype».mono11 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) : monotone (fun (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) => «ssubst_deftype» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_deftype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_deftype».eq : «$subst_deftype» = «ssubst_deftype» «$subst_comptype» «$subst_deftype» «$subst_fieldtype» «$subst_heaptype» «$subst_rectype» «$subst_reftype» «$subst_storagetype» «$subst_subtype» «$subst_typeuse» «$subst_valtype» «$minus_recs» «$subst_typevar» := by
  funext deftype' «_» _'
  rw [«$subst_deftype».eq_def]
  first
    | rfl
    | (simp only [«ssubst_deftype»]; done)
    | (simp only [«ssubst_deftype»]; grind)

def «ssubst_fieldtype» (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (fieldtype' : fieldtype) («_» : List (typevar)) (_' : List (typeuse)) : Option (fieldtype) :=
  let κ1 := fun (_ : Unit) => (none : Option (fieldtype))
  let κ0 := fun (_ : Unit) => (match fieldtype', «_», _' with | fieldtype.«%%» («mut?») (zt), «tv*», «tu*» => ((((g6 (zt) («tv*») («tu*»)) >>= fun v914 => some (v914)) >>= fun v915 => some (@fieldtype.«%%» («mut?») (v915))) >>= fun v916 => some (v916)) | _, _, _ => κ1 () : Option (fieldtype))
  κ0 ()

theorem «ssubst_fieldtype».mono0 (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) => «ssubst_fieldtype» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_fieldtype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_fieldtype».mono1 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) => «ssubst_fieldtype» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_fieldtype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_fieldtype».mono2 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) => «ssubst_fieldtype» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_fieldtype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_fieldtype».mono3 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) => «ssubst_fieldtype» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_fieldtype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_fieldtype».mono4 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) => «ssubst_fieldtype» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_fieldtype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_fieldtype».mono5 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) => «ssubst_fieldtype» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_fieldtype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_fieldtype».mono6 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) => «ssubst_fieldtype» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_fieldtype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_fieldtype».mono7 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) => «ssubst_fieldtype» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_fieldtype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_fieldtype».mono8 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) => «ssubst_fieldtype» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_fieldtype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_fieldtype».mono9 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) => «ssubst_fieldtype» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_fieldtype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_fieldtype».mono10 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) => «ssubst_fieldtype» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_fieldtype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_fieldtype».mono11 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) : monotone (fun (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) => «ssubst_fieldtype» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_fieldtype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_fieldtype».eq : «$subst_fieldtype» = «ssubst_fieldtype» «$subst_comptype» «$subst_deftype» «$subst_fieldtype» «$subst_heaptype» «$subst_rectype» «$subst_reftype» «$subst_storagetype» «$subst_subtype» «$subst_typeuse» «$subst_valtype» «$minus_recs» «$subst_typevar» := by
  funext fieldtype' «_» _'
  rw [«$subst_fieldtype».eq_def]
  first
    | rfl
    | (simp only [«ssubst_fieldtype»]; done)
    | (simp only [«ssubst_fieldtype»]; grind)

def «ssubst_heaptype» (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (heaptype' : heaptype) («_» : List (typevar)) (_' : List (typeuse)) : Option (heaptype) :=
  let κ4 := fun (_ : Unit) => (none : Option (heaptype))
  let κ3 := fun (_ : Unit) => (match heaptype', «_», _' with | ht, «tv*», «tu*» => (some (ht)) | _, _, _ => κ4 () : Option (heaptype))
  let κ2 := fun (_ : Unit) => (match heaptype', «_», _' with | heaptype._DEF (v829) (v830), «tv*», «tu*» => let dt := deftype._DEF (v829) (v830); (((g1 (dt) («tv*») («tu*»)) >>= fun v841 => some (deftype.to_heaptype (v841))) >>= fun v842 => some (v842)) | _, _, _ => κ3 () : Option (heaptype))
  let κ1 := fun (_ : Unit) => (match heaptype', «_», _' with | heaptype.REC (v824), «tv*», «tu*» => let tv' := typevar.REC (v824); (((g11 (tv') («tv*») («tu*»)) >>= fun v839 => some (typeuse.to_heaptype (v839))) >>= fun v840 => some (v840)) | _, _, _ => κ2 () : Option (heaptype))
  let κ0 := fun (_ : Unit) => (match heaptype', «_», _' with | heaptype._IDX (v823), «tv*», «tu*» => let tv' := typevar._IDX (v823); (((g11 (tv') («tv*») («tu*»)) >>= fun v837 => some (typeuse.to_heaptype (v837))) >>= fun v838 => some (v838)) | _, _, _ => κ1 () : Option (heaptype))
  κ0 ()

theorem «ssubst_heaptype».mono0 (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) => «ssubst_heaptype» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_heaptype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_heaptype».mono1 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) => «ssubst_heaptype» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_heaptype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_heaptype».mono2 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) => «ssubst_heaptype» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_heaptype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_heaptype».mono3 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) => «ssubst_heaptype» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_heaptype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_heaptype».mono4 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) => «ssubst_heaptype» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_heaptype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_heaptype».mono5 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) => «ssubst_heaptype» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_heaptype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_heaptype».mono6 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) => «ssubst_heaptype» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_heaptype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_heaptype».mono7 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) => «ssubst_heaptype» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_heaptype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_heaptype».mono8 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) => «ssubst_heaptype» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_heaptype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_heaptype».mono9 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) => «ssubst_heaptype» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_heaptype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_heaptype».mono10 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) => «ssubst_heaptype» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_heaptype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_heaptype».mono11 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) : monotone (fun (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) => «ssubst_heaptype» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_heaptype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_heaptype».eq : «$subst_heaptype» = «ssubst_heaptype» «$subst_comptype» «$subst_deftype» «$subst_fieldtype» «$subst_heaptype» «$subst_rectype» «$subst_reftype» «$subst_storagetype» «$subst_subtype» «$subst_typeuse» «$subst_valtype» «$minus_recs» «$subst_typevar» := by
  funext heaptype' «_» _'
  rw [«$subst_heaptype».eq_def]
  first
    | rfl
    | (simp only [«ssubst_heaptype»]; done)
    | (simp only [«ssubst_heaptype»]; grind)

def «ssubst_rectype» (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (rectype' : rectype) («_» : List (typevar)) (_' : List (typeuse)) : Option (rectype) :=
  let κ1 := fun (_ : Unit) => (none : Option (rectype))
  let κ0 := fun (_ : Unit) => (match rectype', «_», _' with | rectype.REC (list.«%» («st*»)), «tv*», «tu*» => ((((g10 («tv*») («tu*»)) >>= id) >>= fun v965 => some (v965)) >>= fun («tv'*», «tu'*») => (((((List.mapM (fun st => g7 (st) («tv'*») («tu'*»)) («st*»)) >>= fun v966 => some (v966)) >>= fun v967 => (@list.«%».ok? (subtype) (v967)) >>= fun _ => some (@list.«%» (subtype) (v967))) >>= fun v968 => some (v968)) >>= fun v969 => some (@rectype.REC (v969))) >>= fun v970 => some (v970)) | _, _, _ => κ1 () : Option (rectype))
  κ0 ()

theorem «ssubst_rectype».mono0 (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) => «ssubst_rectype» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_rectype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_rectype».mono1 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) => «ssubst_rectype» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_rectype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_rectype».mono2 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) => «ssubst_rectype» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_rectype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_rectype».mono3 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) => «ssubst_rectype» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_rectype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_rectype».mono4 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) => «ssubst_rectype» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_rectype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_rectype».mono5 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) => «ssubst_rectype» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_rectype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_rectype».mono6 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) => «ssubst_rectype» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_rectype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_rectype».mono7 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) => «ssubst_rectype» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_rectype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_rectype».mono8 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) => «ssubst_rectype» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_rectype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_rectype».mono9 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) => «ssubst_rectype» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_rectype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_rectype».mono10 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) => «ssubst_rectype» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_rectype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_rectype».mono11 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) : monotone (fun (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) => «ssubst_rectype» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_rectype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_rectype».eq : «$subst_rectype» = «ssubst_rectype» «$subst_comptype» «$subst_deftype» «$subst_fieldtype» «$subst_heaptype» «$subst_rectype» «$subst_reftype» «$subst_storagetype» «$subst_subtype» «$subst_typeuse» «$subst_valtype» «$minus_recs» «$subst_typevar» := by
  funext rectype' «_» _'
  rw [«$subst_rectype».eq_def]
  first
    | rfl
    | (simp only [«ssubst_rectype»]; done)
    | (simp only [«ssubst_rectype»]; grind)

def «ssubst_reftype» (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (reftype' : reftype) («_» : List (typevar)) (_' : List (typeuse)) : Option (reftype) :=
  let κ1 := fun (_ : Unit) => (none : Option (reftype))
  let κ0 := fun (_ : Unit) => (match reftype', «_», _' with | reftype.REF («null?») (ht), «tv*», «tu*» => ((((g3 (ht) («tv*») («tu*»)) >>= fun v849 => some (v849)) >>= fun v850 => some (@reftype.REF («null?») (v850))) >>= fun v851 => some (v851)) | _, _, _ => κ1 () : Option (reftype))
  κ0 ()

theorem «ssubst_reftype».mono0 (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) => «ssubst_reftype» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_reftype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_reftype».mono1 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) => «ssubst_reftype» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_reftype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_reftype».mono2 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) => «ssubst_reftype» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_reftype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_reftype».mono3 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) => «ssubst_reftype» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_reftype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_reftype».mono4 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) => «ssubst_reftype» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_reftype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_reftype».mono5 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) => «ssubst_reftype» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_reftype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_reftype».mono6 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) => «ssubst_reftype» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_reftype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_reftype».mono7 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) => «ssubst_reftype» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_reftype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_reftype».mono8 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) => «ssubst_reftype» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_reftype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_reftype».mono9 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) => «ssubst_reftype» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_reftype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_reftype».mono10 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) => «ssubst_reftype» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_reftype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_reftype».mono11 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) : monotone (fun (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) => «ssubst_reftype» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_reftype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_reftype».eq : «$subst_reftype» = «ssubst_reftype» «$subst_comptype» «$subst_deftype» «$subst_fieldtype» «$subst_heaptype» «$subst_rectype» «$subst_reftype» «$subst_storagetype» «$subst_subtype» «$subst_typeuse» «$subst_valtype» «$minus_recs» «$subst_typevar» := by
  funext reftype' «_» _'
  rw [«$subst_reftype».eq_def]
  first
    | rfl
    | (simp only [«ssubst_reftype»]; done)
    | (simp only [«ssubst_reftype»]; grind)

def «ssubst_storagetype» (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (storagetype' : storagetype) («_» : List (typevar)) (_' : List (typeuse)) : Option (storagetype) :=
  let κ9 := fun (_ : Unit) => (none : Option (storagetype))
  let κ8 := fun (_ : Unit) => (match storagetype', «_», _' with | storagetype.I16, «tv*», «tu*» => let pt := packtype.I16; (some (packtype.to_storagetype («$subst_packtype» (pt) («tv*») («tu*»)))) | _, _, _ => κ9 () : Option (storagetype))
  let κ7 := fun (_ : Unit) => (match storagetype', «_», _' with | storagetype.I8, «tv*», «tu*» => let pt := packtype.I8; (some (packtype.to_storagetype («$subst_packtype» (pt) («tv*») («tu*»)))) | _, _, _ => κ8 () : Option (storagetype))
  let κ6 := fun (_ : Unit) => (match storagetype', «_», _' with | storagetype.BOT, «tv*», «tu*» => let t := valtype.BOT; (((g9 (t) («tv*») («tu*»)) >>= fun v906 => some (valtype.to_storagetype (v906))) >>= fun v907 => some (v907)) | _, _, _ => κ7 () : Option (storagetype))
  let κ5 := fun (_ : Unit) => (match storagetype', «_», _' with | storagetype.REF (v872) (v873), «tv*», «tu*» => let t := valtype.REF (v872) (v873); (((g9 (t) («tv*») («tu*»)) >>= fun v904 => some (valtype.to_storagetype (v904))) >>= fun v905 => some (v905)) | _, _, _ => κ6 () : Option (storagetype))
  let κ4 := fun (_ : Unit) => (match storagetype', «_», _' with | storagetype.V128, «tv*», «tu*» => let t := valtype.V128; (((g9 (t) («tv*») («tu*»)) >>= fun v902 => some (valtype.to_storagetype (v902))) >>= fun v903 => some (v903)) | _, _, _ => κ5 () : Option (storagetype))
  let κ3 := fun (_ : Unit) => (match storagetype', «_», _' with | storagetype.F64, «tv*», «tu*» => let t := valtype.F64; (((g9 (t) («tv*») («tu*»)) >>= fun v900 => some (valtype.to_storagetype (v900))) >>= fun v901 => some (v901)) | _, _, _ => κ4 () : Option (storagetype))
  let κ2 := fun (_ : Unit) => (match storagetype', «_», _' with | storagetype.F32, «tv*», «tu*» => let t := valtype.F32; (((g9 (t) («tv*») («tu*»)) >>= fun v898 => some (valtype.to_storagetype (v898))) >>= fun v899 => some (v899)) | _, _, _ => κ3 () : Option (storagetype))
  let κ1 := fun (_ : Unit) => (match storagetype', «_», _' with | storagetype.I64, «tv*», «tu*» => let t := valtype.I64; (((g9 (t) («tv*») («tu*»)) >>= fun v896 => some (valtype.to_storagetype (v896))) >>= fun v897 => some (v897)) | _, _, _ => κ2 () : Option (storagetype))
  let κ0 := fun (_ : Unit) => (match storagetype', «_», _' with | storagetype.I32, «tv*», «tu*» => let t := valtype.I32; (((g9 (t) («tv*») («tu*»)) >>= fun v894 => some (valtype.to_storagetype (v894))) >>= fun v895 => some (v895)) | _, _, _ => κ1 () : Option (storagetype))
  κ0 ()

theorem «ssubst_storagetype».mono0 (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) => «ssubst_storagetype» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_storagetype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_storagetype».mono1 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) => «ssubst_storagetype» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_storagetype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_storagetype».mono2 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) => «ssubst_storagetype» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_storagetype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_storagetype».mono3 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) => «ssubst_storagetype» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_storagetype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_storagetype».mono4 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) => «ssubst_storagetype» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_storagetype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_storagetype».mono5 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) => «ssubst_storagetype» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_storagetype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_storagetype».mono6 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) => «ssubst_storagetype» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_storagetype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_storagetype».mono7 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) => «ssubst_storagetype» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_storagetype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_storagetype».mono8 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) => «ssubst_storagetype» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_storagetype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_storagetype».mono9 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) => «ssubst_storagetype» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_storagetype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_storagetype».mono10 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) => «ssubst_storagetype» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_storagetype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_storagetype».mono11 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) : monotone (fun (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) => «ssubst_storagetype» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_storagetype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_storagetype».eq : «$subst_storagetype» = «ssubst_storagetype» «$subst_comptype» «$subst_deftype» «$subst_fieldtype» «$subst_heaptype» «$subst_rectype» «$subst_reftype» «$subst_storagetype» «$subst_subtype» «$subst_typeuse» «$subst_valtype» «$minus_recs» «$subst_typevar» := by
  funext storagetype' «_» _'
  rw [«$subst_storagetype».eq_def]
  first
    | rfl
    | (simp only [«ssubst_storagetype»]; done)
    | (simp only [«ssubst_storagetype»]; grind)

def «ssubst_subtype» (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (subtype' : subtype) («_» : List (typevar)) (_' : List (typeuse)) : Option (subtype) :=
  let κ1 := fun (_ : Unit) => (none : Option (subtype))
  let κ0 := fun (_ : Unit) => (match subtype', «_», _' with | subtype.SUB («final?») («tu'*») (ct), «tv*», «tu*» => ((((List.mapM (fun tu' => g8 (tu') («tv*») («tu*»)) («tu'*»)) >>= fun v957 => some (v957)) >>= fun v959 => ((g0 (ct) («tv*») («tu*»)) >>= fun v958 => some (v958)) >>= fun v960 => some (@subtype.SUB («final?») (v959) (v960))) >>= fun v961 => some (v961)) | _, _, _ => κ1 () : Option (subtype))
  κ0 ()

theorem «ssubst_subtype».mono0 (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) => «ssubst_subtype» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_subtype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_subtype».mono1 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) => «ssubst_subtype» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_subtype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_subtype».mono2 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) => «ssubst_subtype» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_subtype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_subtype».mono3 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) => «ssubst_subtype» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_subtype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_subtype».mono4 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) => «ssubst_subtype» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_subtype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_subtype».mono5 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) => «ssubst_subtype» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_subtype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_subtype».mono6 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) => «ssubst_subtype» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_subtype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_subtype».mono7 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) => «ssubst_subtype» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_subtype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_subtype».mono8 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) => «ssubst_subtype» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_subtype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_subtype».mono9 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) => «ssubst_subtype» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_subtype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_subtype».mono10 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) => «ssubst_subtype» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_subtype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_subtype».mono11 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) : monotone (fun (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) => «ssubst_subtype» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_subtype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_subtype».eq : «$subst_subtype» = «ssubst_subtype» «$subst_comptype» «$subst_deftype» «$subst_fieldtype» «$subst_heaptype» «$subst_rectype» «$subst_reftype» «$subst_storagetype» «$subst_subtype» «$subst_typeuse» «$subst_valtype» «$minus_recs» «$subst_typevar» := by
  funext subtype' «_» _'
  rw [«$subst_subtype».eq_def]
  first
    | rfl
    | (simp only [«ssubst_subtype»]; done)
    | (simp only [«ssubst_subtype»]; grind)

def «ssubst_typeuse» (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (typeuse' : typeuse) («_» : List (typevar)) (_' : List (typeuse)) : Option (typeuse) :=
  let κ3 := fun (_ : Unit) => (none : Option (typeuse))
  let κ2 := fun (_ : Unit) => (match typeuse', «_», _' with | typeuse._DEF (v814) (v815), «tv*», «tu*» => let dt := deftype._DEF (v814) (v815); (((g1 (dt) («tv*») («tu*»)) >>= fun v821 => some (deftype.to_typeuse (v821))) >>= fun v822 => some (v822)) | _, _, _ => κ3 () : Option (typeuse))
  let κ1 := fun (_ : Unit) => (match typeuse', «_», _' with | typeuse.REC (v809), «tv*», «tu*» => let tv' := typevar.REC (v809); ((g11 (tv') («tv*») («tu*»)) >>= fun v820 => some (v820)) | _, _, _ => κ2 () : Option (typeuse))
  let κ0 := fun (_ : Unit) => (match typeuse', «_», _' with | typeuse._IDX (v808), «tv*», «tu*» => let tv' := typevar._IDX (v808); ((g11 (tv') («tv*») («tu*»)) >>= fun v819 => some (v819)) | _, _, _ => κ1 () : Option (typeuse))
  κ0 ()

theorem «ssubst_typeuse».mono0 (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) => «ssubst_typeuse» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_typeuse»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_typeuse».mono1 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) => «ssubst_typeuse» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_typeuse»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_typeuse».mono2 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) => «ssubst_typeuse» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_typeuse»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_typeuse».mono3 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) => «ssubst_typeuse» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_typeuse»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_typeuse».mono4 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) => «ssubst_typeuse» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_typeuse»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_typeuse».mono5 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) => «ssubst_typeuse» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_typeuse»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_typeuse».mono6 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) => «ssubst_typeuse» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_typeuse»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_typeuse».mono7 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) => «ssubst_typeuse» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_typeuse»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_typeuse».mono8 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) => «ssubst_typeuse» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_typeuse»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_typeuse».mono9 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) => «ssubst_typeuse» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_typeuse»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_typeuse».mono10 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) => «ssubst_typeuse» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_typeuse»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_typeuse».mono11 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) : monotone (fun (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) => «ssubst_typeuse» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_typeuse»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_typeuse».eq : «$subst_typeuse» = «ssubst_typeuse» «$subst_comptype» «$subst_deftype» «$subst_fieldtype» «$subst_heaptype» «$subst_rectype» «$subst_reftype» «$subst_storagetype» «$subst_subtype» «$subst_typeuse» «$subst_valtype» «$minus_recs» «$subst_typevar» := by
  funext typeuse' «_» _'
  rw [«$subst_typeuse».eq_def]
  first
    | rfl
    | (simp only [«ssubst_typeuse»]; done)
    | (simp only [«ssubst_typeuse»]; grind)

def «ssubst_valtype» (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (valtype' : valtype) («_» : List (typevar)) (_' : List (typeuse)) : Option (valtype) :=
  let κ7 := fun (_ : Unit) => (none : Option (valtype))
  let κ6 := fun (_ : Unit) => (match valtype', «_», _' with | valtype.BOT, «tv*», «tu*» => (some (@valtype.BOT)) | _, _, _ => κ7 () : Option (valtype))
  let κ5 := fun (_ : Unit) => (match valtype', «_», _' with | valtype.REF (v862) (v863), «tv*», «tu*» => let rt := reftype.REF (v862) (v863); (((g5 (rt) («tv*») («tu*»)) >>= fun v870 => some (reftype.to_valtype (v870))) >>= fun v871 => some (v871)) | _, _, _ => κ6 () : Option (valtype))
  let κ4 := fun (_ : Unit) => (match valtype', «_», _' with | valtype.V128, «tv*», «tu*» => let vt := vectype.V128; (some (vectype.to_valtype («$subst_vectype» (vt) («tv*») («tu*»)))) | _, _, _ => κ5 () : Option (valtype))
  let κ3 := fun (_ : Unit) => (match valtype', «_», _' with | valtype.F64, «tv*», «tu*» => let nt := numtype.F64; (some (numtype.to_valtype («$subst_numtype» (nt) («tv*») («tu*»)))) | _, _, _ => κ4 () : Option (valtype))
  let κ2 := fun (_ : Unit) => (match valtype', «_», _' with | valtype.F32, «tv*», «tu*» => let nt := numtype.F32; (some (numtype.to_valtype («$subst_numtype» (nt) («tv*») («tu*»)))) | _, _, _ => κ3 () : Option (valtype))
  let κ1 := fun (_ : Unit) => (match valtype', «_», _' with | valtype.I64, «tv*», «tu*» => let nt := numtype.I64; (some (numtype.to_valtype («$subst_numtype» (nt) («tv*») («tu*»)))) | _, _, _ => κ2 () : Option (valtype))
  let κ0 := fun (_ : Unit) => (match valtype', «_», _' with | valtype.I32, «tv*», «tu*» => let nt := numtype.I32; (some (numtype.to_valtype («$subst_numtype» (nt) («tv*») («tu*»)))) | _, _, _ => κ1 () : Option (valtype))
  κ0 ()

theorem «ssubst_valtype».mono0 (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) => «ssubst_valtype» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_valtype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_valtype».mono1 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) => «ssubst_valtype» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_valtype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_valtype».mono2 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) => «ssubst_valtype» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_valtype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_valtype».mono3 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) => «ssubst_valtype» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_valtype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_valtype».mono4 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) => «ssubst_valtype» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_valtype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_valtype».mono5 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) => «ssubst_valtype» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_valtype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_valtype».mono6 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) => «ssubst_valtype» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_valtype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_valtype».mono7 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) => «ssubst_valtype» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_valtype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_valtype».mono8 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) => «ssubst_valtype» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_valtype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_valtype».mono9 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) => «ssubst_valtype» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_valtype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_valtype».mono10 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) => «ssubst_valtype» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_valtype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_valtype».mono11 (g0 : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)) (g1 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (g2 : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)) (g3 : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)) (g4 : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)) (g5 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (g6 : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)) (g7 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (g8 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (g9 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (g10 : («_» : List (typevar)) → (_' : List (typeuse)) → Option (Option ((List (typevar)) × (List (typeuse))))) : monotone (fun (g11 : (typevar' : typevar) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) => «ssubst_valtype» g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11) := by
  unfold «ssubst_valtype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_valtype».eq : «$subst_valtype» = «ssubst_valtype» «$subst_comptype» «$subst_deftype» «$subst_fieldtype» «$subst_heaptype» «$subst_rectype» «$subst_reftype» «$subst_storagetype» «$subst_subtype» «$subst_typeuse» «$subst_valtype» «$minus_recs» «$subst_typevar» := by
  funext valtype' «_» _'
  rw [«$subst_valtype».eq_def]
  first
    | rfl
    | (simp only [«ssubst_valtype»]; done)
    | (simp only [«ssubst_valtype»]; grind)

mutual
def «fsubst_comptype» : Nat → (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype)
  | 0 => fun _ _ _ => none
  | k + 1 => «ssubst_comptype» («fsubst_comptype» k) («fsubst_deftype» k) («fsubst_fieldtype» k) («fsubst_heaptype» k) («fsubst_rectype» k) («fsubst_reftype» k) («fsubst_storagetype» k) («fsubst_subtype» k) («fsubst_typeuse» k) («fsubst_valtype» k) «cminus_recs» «csubst_typevar»

def «fsubst_deftype» : Nat → (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)
  | 0 => fun _ _ _ => none
  | k + 1 => «ssubst_deftype» («fsubst_comptype» k) («fsubst_deftype» k) («fsubst_fieldtype» k) («fsubst_heaptype» k) («fsubst_rectype» k) («fsubst_reftype» k) («fsubst_storagetype» k) («fsubst_subtype» k) («fsubst_typeuse» k) («fsubst_valtype» k) «cminus_recs» «csubst_typevar»

def «fsubst_fieldtype» : Nat → (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype)
  | 0 => fun _ _ _ => none
  | k + 1 => «ssubst_fieldtype» («fsubst_comptype» k) («fsubst_deftype» k) («fsubst_fieldtype» k) («fsubst_heaptype» k) («fsubst_rectype» k) («fsubst_reftype» k) («fsubst_storagetype» k) («fsubst_subtype» k) («fsubst_typeuse» k) («fsubst_valtype» k) «cminus_recs» «csubst_typevar»

def «fsubst_heaptype» : Nat → (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype)
  | 0 => fun _ _ _ => none
  | k + 1 => «ssubst_heaptype» («fsubst_comptype» k) («fsubst_deftype» k) («fsubst_fieldtype» k) («fsubst_heaptype» k) («fsubst_rectype» k) («fsubst_reftype» k) («fsubst_storagetype» k) («fsubst_subtype» k) («fsubst_typeuse» k) («fsubst_valtype» k) «cminus_recs» «csubst_typevar»

def «fsubst_rectype» : Nat → (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype)
  | 0 => fun _ _ _ => none
  | k + 1 => «ssubst_rectype» («fsubst_comptype» k) («fsubst_deftype» k) («fsubst_fieldtype» k) («fsubst_heaptype» k) («fsubst_rectype» k) («fsubst_reftype» k) («fsubst_storagetype» k) («fsubst_subtype» k) («fsubst_typeuse» k) («fsubst_valtype» k) «cminus_recs» «csubst_typevar»

def «fsubst_reftype» : Nat → (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)
  | 0 => fun _ _ _ => none
  | k + 1 => «ssubst_reftype» («fsubst_comptype» k) («fsubst_deftype» k) («fsubst_fieldtype» k) («fsubst_heaptype» k) («fsubst_rectype» k) («fsubst_reftype» k) («fsubst_storagetype» k) («fsubst_subtype» k) («fsubst_typeuse» k) («fsubst_valtype» k) «cminus_recs» «csubst_typevar»

def «fsubst_storagetype» : Nat → (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype)
  | 0 => fun _ _ _ => none
  | k + 1 => «ssubst_storagetype» («fsubst_comptype» k) («fsubst_deftype» k) («fsubst_fieldtype» k) («fsubst_heaptype» k) («fsubst_rectype» k) («fsubst_reftype» k) («fsubst_storagetype» k) («fsubst_subtype» k) («fsubst_typeuse» k) («fsubst_valtype» k) «cminus_recs» «csubst_typevar»

def «fsubst_subtype» : Nat → (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)
  | 0 => fun _ _ _ => none
  | k + 1 => «ssubst_subtype» («fsubst_comptype» k) («fsubst_deftype» k) («fsubst_fieldtype» k) («fsubst_heaptype» k) («fsubst_rectype» k) («fsubst_reftype» k) («fsubst_storagetype» k) («fsubst_subtype» k) («fsubst_typeuse» k) («fsubst_valtype» k) «cminus_recs» «csubst_typevar»

def «fsubst_typeuse» : Nat → (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)
  | 0 => fun _ _ _ => none
  | k + 1 => «ssubst_typeuse» («fsubst_comptype» k) («fsubst_deftype» k) («fsubst_fieldtype» k) («fsubst_heaptype» k) («fsubst_rectype» k) («fsubst_reftype» k) («fsubst_storagetype» k) («fsubst_subtype» k) («fsubst_typeuse» k) («fsubst_valtype» k) «cminus_recs» «csubst_typevar»

def «fsubst_valtype» : Nat → (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)
  | 0 => fun _ _ _ => none
  | k + 1 => «ssubst_valtype» («fsubst_comptype» k) («fsubst_deftype» k) («fsubst_fieldtype» k) («fsubst_heaptype» k) («fsubst_rectype» k) («fsubst_reftype» k) («fsubst_storagetype» k) («fsubst_subtype» k) («fsubst_typeuse» k) («fsubst_valtype» k) «cminus_recs» «csubst_typevar»

end

def «csubst_comptype» : (comptype' : comptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (comptype) := «fsubst_comptype» fuelF

def «csubst_deftype» : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype) := «fsubst_deftype» fuelF

def «csubst_fieldtype» : (fieldtype' : fieldtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (fieldtype) := «fsubst_fieldtype» fuelF

def «csubst_heaptype» : (heaptype' : heaptype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (heaptype) := «fsubst_heaptype» fuelF

def «csubst_rectype» : (rectype' : rectype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (rectype) := «fsubst_rectype» fuelF

def «csubst_reftype» : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype) := «fsubst_reftype» fuelF

def «csubst_storagetype» : (storagetype' : storagetype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (storagetype) := «fsubst_storagetype» fuelF

def «csubst_subtype» : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype) := «fsubst_subtype» fuelF

def «csubst_typeuse» : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse) := «fsubst_typeuse» fuelF

def «csubst_valtype» : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype) := «fsubst_valtype» fuelF

theorem «fsubst_comptype».le : ∀ k, («fsubst_comptype» k ⊑ «$subst_comptype») ∧ («fsubst_deftype» k ⊑ «$subst_deftype») ∧ («fsubst_fieldtype» k ⊑ «$subst_fieldtype») ∧ («fsubst_heaptype» k ⊑ «$subst_heaptype») ∧ («fsubst_rectype» k ⊑ «$subst_rectype») ∧ («fsubst_reftype» k ⊑ «$subst_reftype») ∧ («fsubst_storagetype» k ⊑ «$subst_storagetype») ∧ («fsubst_subtype» k ⊑ «$subst_subtype») ∧ («fsubst_typeuse» k ⊑ «$subst_typeuse») ∧ («fsubst_valtype» k ⊑ «$subst_valtype») := by
  intro k
  induction k with
  | zero => exact ⟨(by intro _ _ _; exact FlatOrder.rel.bot), (by intro _ _ _; exact FlatOrder.rel.bot), (by intro _ _ _; exact FlatOrder.rel.bot), (by intro _ _ _; exact FlatOrder.rel.bot), (by intro _ _ _; exact FlatOrder.rel.bot), (by intro _ _ _; exact FlatOrder.rel.bot), (by intro _ _ _; exact FlatOrder.rel.bot), (by intro _ _ _; exact FlatOrder.rel.bot), (by intro _ _ _; exact FlatOrder.rel.bot), (by intro _ _ _; exact FlatOrder.rel.bot)⟩
  | succ k ih =>
    obtain ⟨ih0, ih1, ih2, ih3, ih4, ih5, ih6, ih7, ih8, ih9⟩ := ih
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show «ssubst_comptype» («fsubst_comptype» k) («fsubst_deftype» k) («fsubst_fieldtype» k) («fsubst_heaptype» k) («fsubst_rectype» k) («fsubst_reftype» k) («fsubst_storagetype» k) («fsubst_subtype» k) («fsubst_typeuse» k) («fsubst_valtype» k) «cminus_recs» «csubst_typevar» ⊑ «$subst_comptype»
      rw [«ssubst_comptype».eq]
      refine PartialOrder.rel_trans («ssubst_comptype».mono0 («fsubst_deftype» k) («fsubst_fieldtype» k) («fsubst_heaptype» k) («fsubst_rectype» k) («fsubst_reftype» k) («fsubst_storagetype» k) («fsubst_subtype» k) («fsubst_typeuse» k) («fsubst_valtype» k) «cminus_recs» «csubst_typevar» _ _ ih0) ?_
      refine PartialOrder.rel_trans («ssubst_comptype».mono1 «$subst_comptype» («fsubst_fieldtype» k) («fsubst_heaptype» k) («fsubst_rectype» k) («fsubst_reftype» k) («fsubst_storagetype» k) («fsubst_subtype» k) («fsubst_typeuse» k) («fsubst_valtype» k) «cminus_recs» «csubst_typevar» _ _ ih1) ?_
      refine PartialOrder.rel_trans («ssubst_comptype».mono2 «$subst_comptype» «$subst_deftype» («fsubst_heaptype» k) («fsubst_rectype» k) («fsubst_reftype» k) («fsubst_storagetype» k) («fsubst_subtype» k) («fsubst_typeuse» k) («fsubst_valtype» k) «cminus_recs» «csubst_typevar» _ _ ih2) ?_
      refine PartialOrder.rel_trans («ssubst_comptype».mono3 «$subst_comptype» «$subst_deftype» «$subst_fieldtype» («fsubst_rectype» k) («fsubst_reftype» k) («fsubst_storagetype» k) («fsubst_subtype» k) («fsubst_typeuse» k) («fsubst_valtype» k) «cminus_recs» «csubst_typevar» _ _ ih3) ?_
      refine PartialOrder.rel_trans («ssubst_comptype».mono4 «$subst_comptype» «$subst_deftype» «$subst_fieldtype» «$subst_heaptype» («fsubst_reftype» k) («fsubst_storagetype» k) («fsubst_subtype» k) («fsubst_typeuse» k) («fsubst_valtype» k) «cminus_recs» «csubst_typevar» _ _ ih4) ?_
      refine PartialOrder.rel_trans («ssubst_comptype».mono5 «$subst_comptype» «$subst_deftype» «$subst_fieldtype» «$subst_heaptype» «$subst_rectype» («fsubst_storagetype» k) («fsubst_subtype» k) («fsubst_typeuse» k) («fsubst_valtype» k) «cminus_recs» «csubst_typevar» _ _ ih5) ?_
      refine PartialOrder.rel_trans («ssubst_comptype».mono6 «$subst_comptype» «$subst_deftype» «$subst_fieldtype» «$subst_heaptype» «$subst_rectype» «$subst_reftype» («fsubst_subtype» k) («fsubst_typeuse» k) («fsubst_valtype» k) «cminus_recs» «csubst_typevar» _ _ ih6) ?_
      refine PartialOrder.rel_trans («ssubst_comptype».mono7 «$subst_comptype» «$subst_deftype» «$subst_fieldtype» «$subst_heaptype» «$subst_rectype» «$subst_reftype» «$subst_storagetype» («fsubst_typeuse» k) («fsubst_valtype» k) «cminus_recs» «csubst_typevar» _ _ ih7) ?_
      refine PartialOrder.rel_trans («ssubst_comptype».mono8 «$subst_comptype» «$subst_deftype» «$subst_fieldtype» «$subst_heaptype» «$subst_rectype» «$subst_reftype» «$subst_storagetype» «$subst_subtype» («fsubst_valtype» k) «cminus_recs» «csubst_typevar» _ _ ih8) ?_
      refine PartialOrder.rel_trans («ssubst_comptype».mono9 «$subst_comptype» «$subst_deftype» «$subst_fieldtype» «$subst_heaptype» «$subst_rectype» «$subst_reftype» «$subst_storagetype» «$subst_subtype» «$subst_typeuse» «cminus_recs» «csubst_typevar» _ _ ih9) ?_
      refine PartialOrder.rel_trans («ssubst_comptype».mono10 «$subst_comptype» «$subst_deftype» «$subst_fieldtype» «$subst_heaptype» «$subst_rectype» «$subst_reftype» «$subst_storagetype» «$subst_subtype» «$subst_typeuse» «$subst_valtype» «csubst_typevar» _ _ «cminus_recs».le) ?_
      refine PartialOrder.rel_trans («ssubst_comptype».mono11 «$subst_comptype» «$subst_deftype» «$subst_fieldtype» «$subst_heaptype» «$subst_rectype» «$subst_reftype» «$subst_storagetype» «$subst_subtype» «$subst_typeuse» «$subst_valtype» «$minus_recs» _ _ «csubst_typevar».le) ?_
      exact PartialOrder.rel_refl
    · show «ssubst_deftype» («fsubst_comptype» k) («fsubst_deftype» k) («fsubst_fieldtype» k) («fsubst_heaptype» k) («fsubst_rectype» k) («fsubst_reftype» k) («fsubst_storagetype» k) («fsubst_subtype» k) («fsubst_typeuse» k) («fsubst_valtype» k) «cminus_recs» «csubst_typevar» ⊑ «$subst_deftype»
      rw [«ssubst_deftype».eq]
      refine PartialOrder.rel_trans («ssubst_deftype».mono0 («fsubst_deftype» k) («fsubst_fieldtype» k) («fsubst_heaptype» k) («fsubst_rectype» k) («fsubst_reftype» k) («fsubst_storagetype» k) («fsubst_subtype» k) («fsubst_typeuse» k) («fsubst_valtype» k) «cminus_recs» «csubst_typevar» _ _ ih0) ?_
      refine PartialOrder.rel_trans («ssubst_deftype».mono1 «$subst_comptype» («fsubst_fieldtype» k) («fsubst_heaptype» k) («fsubst_rectype» k) («fsubst_reftype» k) («fsubst_storagetype» k) («fsubst_subtype» k) («fsubst_typeuse» k) («fsubst_valtype» k) «cminus_recs» «csubst_typevar» _ _ ih1) ?_
      refine PartialOrder.rel_trans («ssubst_deftype».mono2 «$subst_comptype» «$subst_deftype» («fsubst_heaptype» k) («fsubst_rectype» k) («fsubst_reftype» k) («fsubst_storagetype» k) («fsubst_subtype» k) («fsubst_typeuse» k) («fsubst_valtype» k) «cminus_recs» «csubst_typevar» _ _ ih2) ?_
      refine PartialOrder.rel_trans («ssubst_deftype».mono3 «$subst_comptype» «$subst_deftype» «$subst_fieldtype» («fsubst_rectype» k) («fsubst_reftype» k) («fsubst_storagetype» k) («fsubst_subtype» k) («fsubst_typeuse» k) («fsubst_valtype» k) «cminus_recs» «csubst_typevar» _ _ ih3) ?_
      refine PartialOrder.rel_trans («ssubst_deftype».mono4 «$subst_comptype» «$subst_deftype» «$subst_fieldtype» «$subst_heaptype» («fsubst_reftype» k) («fsubst_storagetype» k) («fsubst_subtype» k) («fsubst_typeuse» k) («fsubst_valtype» k) «cminus_recs» «csubst_typevar» _ _ ih4) ?_
      refine PartialOrder.rel_trans («ssubst_deftype».mono5 «$subst_comptype» «$subst_deftype» «$subst_fieldtype» «$subst_heaptype» «$subst_rectype» («fsubst_storagetype» k) («fsubst_subtype» k) («fsubst_typeuse» k) («fsubst_valtype» k) «cminus_recs» «csubst_typevar» _ _ ih5) ?_
      refine PartialOrder.rel_trans («ssubst_deftype».mono6 «$subst_comptype» «$subst_deftype» «$subst_fieldtype» «$subst_heaptype» «$subst_rectype» «$subst_reftype» («fsubst_subtype» k) («fsubst_typeuse» k) («fsubst_valtype» k) «cminus_recs» «csubst_typevar» _ _ ih6) ?_
      refine PartialOrder.rel_trans («ssubst_deftype».mono7 «$subst_comptype» «$subst_deftype» «$subst_fieldtype» «$subst_heaptype» «$subst_rectype» «$subst_reftype» «$subst_storagetype» («fsubst_typeuse» k) («fsubst_valtype» k) «cminus_recs» «csubst_typevar» _ _ ih7) ?_
      refine PartialOrder.rel_trans («ssubst_deftype».mono8 «$subst_comptype» «$subst_deftype» «$subst_fieldtype» «$subst_heaptype» «$subst_rectype» «$subst_reftype» «$subst_storagetype» «$subst_subtype» («fsubst_valtype» k) «cminus_recs» «csubst_typevar» _ _ ih8) ?_
      refine PartialOrder.rel_trans («ssubst_deftype».mono9 «$subst_comptype» «$subst_deftype» «$subst_fieldtype» «$subst_heaptype» «$subst_rectype» «$subst_reftype» «$subst_storagetype» «$subst_subtype» «$subst_typeuse» «cminus_recs» «csubst_typevar» _ _ ih9) ?_
      refine PartialOrder.rel_trans («ssubst_deftype».mono10 «$subst_comptype» «$subst_deftype» «$subst_fieldtype» «$subst_heaptype» «$subst_rectype» «$subst_reftype» «$subst_storagetype» «$subst_subtype» «$subst_typeuse» «$subst_valtype» «csubst_typevar» _ _ «cminus_recs».le) ?_
      refine PartialOrder.rel_trans («ssubst_deftype».mono11 «$subst_comptype» «$subst_deftype» «$subst_fieldtype» «$subst_heaptype» «$subst_rectype» «$subst_reftype» «$subst_storagetype» «$subst_subtype» «$subst_typeuse» «$subst_valtype» «$minus_recs» _ _ «csubst_typevar».le) ?_
      exact PartialOrder.rel_refl
    · show «ssubst_fieldtype» («fsubst_comptype» k) («fsubst_deftype» k) («fsubst_fieldtype» k) («fsubst_heaptype» k) («fsubst_rectype» k) («fsubst_reftype» k) («fsubst_storagetype» k) («fsubst_subtype» k) («fsubst_typeuse» k) («fsubst_valtype» k) «cminus_recs» «csubst_typevar» ⊑ «$subst_fieldtype»
      rw [«ssubst_fieldtype».eq]
      refine PartialOrder.rel_trans («ssubst_fieldtype».mono0 («fsubst_deftype» k) («fsubst_fieldtype» k) («fsubst_heaptype» k) («fsubst_rectype» k) («fsubst_reftype» k) («fsubst_storagetype» k) («fsubst_subtype» k) («fsubst_typeuse» k) («fsubst_valtype» k) «cminus_recs» «csubst_typevar» _ _ ih0) ?_
      refine PartialOrder.rel_trans («ssubst_fieldtype».mono1 «$subst_comptype» («fsubst_fieldtype» k) («fsubst_heaptype» k) («fsubst_rectype» k) («fsubst_reftype» k) («fsubst_storagetype» k) («fsubst_subtype» k) («fsubst_typeuse» k) («fsubst_valtype» k) «cminus_recs» «csubst_typevar» _ _ ih1) ?_
      refine PartialOrder.rel_trans («ssubst_fieldtype».mono2 «$subst_comptype» «$subst_deftype» («fsubst_heaptype» k) («fsubst_rectype» k) («fsubst_reftype» k) («fsubst_storagetype» k) («fsubst_subtype» k) («fsubst_typeuse» k) («fsubst_valtype» k) «cminus_recs» «csubst_typevar» _ _ ih2) ?_
      refine PartialOrder.rel_trans («ssubst_fieldtype».mono3 «$subst_comptype» «$subst_deftype» «$subst_fieldtype» («fsubst_rectype» k) («fsubst_reftype» k) («fsubst_storagetype» k) («fsubst_subtype» k) («fsubst_typeuse» k) («fsubst_valtype» k) «cminus_recs» «csubst_typevar» _ _ ih3) ?_
      refine PartialOrder.rel_trans («ssubst_fieldtype».mono4 «$subst_comptype» «$subst_deftype» «$subst_fieldtype» «$subst_heaptype» («fsubst_reftype» k) («fsubst_storagetype» k) («fsubst_subtype» k) («fsubst_typeuse» k) («fsubst_valtype» k) «cminus_recs» «csubst_typevar» _ _ ih4) ?_
      refine PartialOrder.rel_trans («ssubst_fieldtype».mono5 «$subst_comptype» «$subst_deftype» «$subst_fieldtype» «$subst_heaptype» «$subst_rectype» («fsubst_storagetype» k) («fsubst_subtype» k) («fsubst_typeuse» k) («fsubst_valtype» k) «cminus_recs» «csubst_typevar» _ _ ih5) ?_
      refine PartialOrder.rel_trans («ssubst_fieldtype».mono6 «$subst_comptype» «$subst_deftype» «$subst_fieldtype» «$subst_heaptype» «$subst_rectype» «$subst_reftype» («fsubst_subtype» k) («fsubst_typeuse» k) («fsubst_valtype» k) «cminus_recs» «csubst_typevar» _ _ ih6) ?_
      refine PartialOrder.rel_trans («ssubst_fieldtype».mono7 «$subst_comptype» «$subst_deftype» «$subst_fieldtype» «$subst_heaptype» «$subst_rectype» «$subst_reftype» «$subst_storagetype» («fsubst_typeuse» k) («fsubst_valtype» k) «cminus_recs» «csubst_typevar» _ _ ih7) ?_
      refine PartialOrder.rel_trans («ssubst_fieldtype».mono8 «$subst_comptype» «$subst_deftype» «$subst_fieldtype» «$subst_heaptype» «$subst_rectype» «$subst_reftype» «$subst_storagetype» «$subst_subtype» («fsubst_valtype» k) «cminus_recs» «csubst_typevar» _ _ ih8) ?_
      refine PartialOrder.rel_trans («ssubst_fieldtype».mono9 «$subst_comptype» «$subst_deftype» «$subst_fieldtype» «$subst_heaptype» «$subst_rectype» «$subst_reftype» «$subst_storagetype» «$subst_subtype» «$subst_typeuse» «cminus_recs» «csubst_typevar» _ _ ih9) ?_
      refine PartialOrder.rel_trans («ssubst_fieldtype».mono10 «$subst_comptype» «$subst_deftype» «$subst_fieldtype» «$subst_heaptype» «$subst_rectype» «$subst_reftype» «$subst_storagetype» «$subst_subtype» «$subst_typeuse» «$subst_valtype» «csubst_typevar» _ _ «cminus_recs».le) ?_
      refine PartialOrder.rel_trans («ssubst_fieldtype».mono11 «$subst_comptype» «$subst_deftype» «$subst_fieldtype» «$subst_heaptype» «$subst_rectype» «$subst_reftype» «$subst_storagetype» «$subst_subtype» «$subst_typeuse» «$subst_valtype» «$minus_recs» _ _ «csubst_typevar».le) ?_
      exact PartialOrder.rel_refl
    · show «ssubst_heaptype» («fsubst_comptype» k) («fsubst_deftype» k) («fsubst_fieldtype» k) («fsubst_heaptype» k) («fsubst_rectype» k) («fsubst_reftype» k) («fsubst_storagetype» k) («fsubst_subtype» k) («fsubst_typeuse» k) («fsubst_valtype» k) «cminus_recs» «csubst_typevar» ⊑ «$subst_heaptype»
      rw [«ssubst_heaptype».eq]
      refine PartialOrder.rel_trans («ssubst_heaptype».mono0 («fsubst_deftype» k) («fsubst_fieldtype» k) («fsubst_heaptype» k) («fsubst_rectype» k) («fsubst_reftype» k) («fsubst_storagetype» k) («fsubst_subtype» k) («fsubst_typeuse» k) («fsubst_valtype» k) «cminus_recs» «csubst_typevar» _ _ ih0) ?_
      refine PartialOrder.rel_trans («ssubst_heaptype».mono1 «$subst_comptype» («fsubst_fieldtype» k) («fsubst_heaptype» k) («fsubst_rectype» k) («fsubst_reftype» k) («fsubst_storagetype» k) («fsubst_subtype» k) («fsubst_typeuse» k) («fsubst_valtype» k) «cminus_recs» «csubst_typevar» _ _ ih1) ?_
      refine PartialOrder.rel_trans («ssubst_heaptype».mono2 «$subst_comptype» «$subst_deftype» («fsubst_heaptype» k) («fsubst_rectype» k) («fsubst_reftype» k) («fsubst_storagetype» k) («fsubst_subtype» k) («fsubst_typeuse» k) («fsubst_valtype» k) «cminus_recs» «csubst_typevar» _ _ ih2) ?_
      refine PartialOrder.rel_trans («ssubst_heaptype».mono3 «$subst_comptype» «$subst_deftype» «$subst_fieldtype» («fsubst_rectype» k) («fsubst_reftype» k) («fsubst_storagetype» k) («fsubst_subtype» k) («fsubst_typeuse» k) («fsubst_valtype» k) «cminus_recs» «csubst_typevar» _ _ ih3) ?_
      refine PartialOrder.rel_trans («ssubst_heaptype».mono4 «$subst_comptype» «$subst_deftype» «$subst_fieldtype» «$subst_heaptype» («fsubst_reftype» k) («fsubst_storagetype» k) («fsubst_subtype» k) («fsubst_typeuse» k) («fsubst_valtype» k) «cminus_recs» «csubst_typevar» _ _ ih4) ?_
      refine PartialOrder.rel_trans («ssubst_heaptype».mono5 «$subst_comptype» «$subst_deftype» «$subst_fieldtype» «$subst_heaptype» «$subst_rectype» («fsubst_storagetype» k) («fsubst_subtype» k) («fsubst_typeuse» k) («fsubst_valtype» k) «cminus_recs» «csubst_typevar» _ _ ih5) ?_
      refine PartialOrder.rel_trans («ssubst_heaptype».mono6 «$subst_comptype» «$subst_deftype» «$subst_fieldtype» «$subst_heaptype» «$subst_rectype» «$subst_reftype» («fsubst_subtype» k) («fsubst_typeuse» k) («fsubst_valtype» k) «cminus_recs» «csubst_typevar» _ _ ih6) ?_
      refine PartialOrder.rel_trans («ssubst_heaptype».mono7 «$subst_comptype» «$subst_deftype» «$subst_fieldtype» «$subst_heaptype» «$subst_rectype» «$subst_reftype» «$subst_storagetype» («fsubst_typeuse» k) («fsubst_valtype» k) «cminus_recs» «csubst_typevar» _ _ ih7) ?_
      refine PartialOrder.rel_trans («ssubst_heaptype».mono8 «$subst_comptype» «$subst_deftype» «$subst_fieldtype» «$subst_heaptype» «$subst_rectype» «$subst_reftype» «$subst_storagetype» «$subst_subtype» («fsubst_valtype» k) «cminus_recs» «csubst_typevar» _ _ ih8) ?_
      refine PartialOrder.rel_trans («ssubst_heaptype».mono9 «$subst_comptype» «$subst_deftype» «$subst_fieldtype» «$subst_heaptype» «$subst_rectype» «$subst_reftype» «$subst_storagetype» «$subst_subtype» «$subst_typeuse» «cminus_recs» «csubst_typevar» _ _ ih9) ?_
      refine PartialOrder.rel_trans («ssubst_heaptype».mono10 «$subst_comptype» «$subst_deftype» «$subst_fieldtype» «$subst_heaptype» «$subst_rectype» «$subst_reftype» «$subst_storagetype» «$subst_subtype» «$subst_typeuse» «$subst_valtype» «csubst_typevar» _ _ «cminus_recs».le) ?_
      refine PartialOrder.rel_trans («ssubst_heaptype».mono11 «$subst_comptype» «$subst_deftype» «$subst_fieldtype» «$subst_heaptype» «$subst_rectype» «$subst_reftype» «$subst_storagetype» «$subst_subtype» «$subst_typeuse» «$subst_valtype» «$minus_recs» _ _ «csubst_typevar».le) ?_
      exact PartialOrder.rel_refl
    · show «ssubst_rectype» («fsubst_comptype» k) («fsubst_deftype» k) («fsubst_fieldtype» k) («fsubst_heaptype» k) («fsubst_rectype» k) («fsubst_reftype» k) («fsubst_storagetype» k) («fsubst_subtype» k) («fsubst_typeuse» k) («fsubst_valtype» k) «cminus_recs» «csubst_typevar» ⊑ «$subst_rectype»
      rw [«ssubst_rectype».eq]
      refine PartialOrder.rel_trans («ssubst_rectype».mono0 («fsubst_deftype» k) («fsubst_fieldtype» k) («fsubst_heaptype» k) («fsubst_rectype» k) («fsubst_reftype» k) («fsubst_storagetype» k) («fsubst_subtype» k) («fsubst_typeuse» k) («fsubst_valtype» k) «cminus_recs» «csubst_typevar» _ _ ih0) ?_
      refine PartialOrder.rel_trans («ssubst_rectype».mono1 «$subst_comptype» («fsubst_fieldtype» k) («fsubst_heaptype» k) («fsubst_rectype» k) («fsubst_reftype» k) («fsubst_storagetype» k) («fsubst_subtype» k) («fsubst_typeuse» k) («fsubst_valtype» k) «cminus_recs» «csubst_typevar» _ _ ih1) ?_
      refine PartialOrder.rel_trans («ssubst_rectype».mono2 «$subst_comptype» «$subst_deftype» («fsubst_heaptype» k) («fsubst_rectype» k) («fsubst_reftype» k) («fsubst_storagetype» k) («fsubst_subtype» k) («fsubst_typeuse» k) («fsubst_valtype» k) «cminus_recs» «csubst_typevar» _ _ ih2) ?_
      refine PartialOrder.rel_trans («ssubst_rectype».mono3 «$subst_comptype» «$subst_deftype» «$subst_fieldtype» («fsubst_rectype» k) («fsubst_reftype» k) («fsubst_storagetype» k) («fsubst_subtype» k) («fsubst_typeuse» k) («fsubst_valtype» k) «cminus_recs» «csubst_typevar» _ _ ih3) ?_
      refine PartialOrder.rel_trans («ssubst_rectype».mono4 «$subst_comptype» «$subst_deftype» «$subst_fieldtype» «$subst_heaptype» («fsubst_reftype» k) («fsubst_storagetype» k) («fsubst_subtype» k) («fsubst_typeuse» k) («fsubst_valtype» k) «cminus_recs» «csubst_typevar» _ _ ih4) ?_
      refine PartialOrder.rel_trans («ssubst_rectype».mono5 «$subst_comptype» «$subst_deftype» «$subst_fieldtype» «$subst_heaptype» «$subst_rectype» («fsubst_storagetype» k) («fsubst_subtype» k) («fsubst_typeuse» k) («fsubst_valtype» k) «cminus_recs» «csubst_typevar» _ _ ih5) ?_
      refine PartialOrder.rel_trans («ssubst_rectype».mono6 «$subst_comptype» «$subst_deftype» «$subst_fieldtype» «$subst_heaptype» «$subst_rectype» «$subst_reftype» («fsubst_subtype» k) («fsubst_typeuse» k) («fsubst_valtype» k) «cminus_recs» «csubst_typevar» _ _ ih6) ?_
      refine PartialOrder.rel_trans («ssubst_rectype».mono7 «$subst_comptype» «$subst_deftype» «$subst_fieldtype» «$subst_heaptype» «$subst_rectype» «$subst_reftype» «$subst_storagetype» («fsubst_typeuse» k) («fsubst_valtype» k) «cminus_recs» «csubst_typevar» _ _ ih7) ?_
      refine PartialOrder.rel_trans («ssubst_rectype».mono8 «$subst_comptype» «$subst_deftype» «$subst_fieldtype» «$subst_heaptype» «$subst_rectype» «$subst_reftype» «$subst_storagetype» «$subst_subtype» («fsubst_valtype» k) «cminus_recs» «csubst_typevar» _ _ ih8) ?_
      refine PartialOrder.rel_trans («ssubst_rectype».mono9 «$subst_comptype» «$subst_deftype» «$subst_fieldtype» «$subst_heaptype» «$subst_rectype» «$subst_reftype» «$subst_storagetype» «$subst_subtype» «$subst_typeuse» «cminus_recs» «csubst_typevar» _ _ ih9) ?_
      refine PartialOrder.rel_trans («ssubst_rectype».mono10 «$subst_comptype» «$subst_deftype» «$subst_fieldtype» «$subst_heaptype» «$subst_rectype» «$subst_reftype» «$subst_storagetype» «$subst_subtype» «$subst_typeuse» «$subst_valtype» «csubst_typevar» _ _ «cminus_recs».le) ?_
      refine PartialOrder.rel_trans («ssubst_rectype».mono11 «$subst_comptype» «$subst_deftype» «$subst_fieldtype» «$subst_heaptype» «$subst_rectype» «$subst_reftype» «$subst_storagetype» «$subst_subtype» «$subst_typeuse» «$subst_valtype» «$minus_recs» _ _ «csubst_typevar».le) ?_
      exact PartialOrder.rel_refl
    · show «ssubst_reftype» («fsubst_comptype» k) («fsubst_deftype» k) («fsubst_fieldtype» k) («fsubst_heaptype» k) («fsubst_rectype» k) («fsubst_reftype» k) («fsubst_storagetype» k) («fsubst_subtype» k) («fsubst_typeuse» k) («fsubst_valtype» k) «cminus_recs» «csubst_typevar» ⊑ «$subst_reftype»
      rw [«ssubst_reftype».eq]
      refine PartialOrder.rel_trans («ssubst_reftype».mono0 («fsubst_deftype» k) («fsubst_fieldtype» k) («fsubst_heaptype» k) («fsubst_rectype» k) («fsubst_reftype» k) («fsubst_storagetype» k) («fsubst_subtype» k) («fsubst_typeuse» k) («fsubst_valtype» k) «cminus_recs» «csubst_typevar» _ _ ih0) ?_
      refine PartialOrder.rel_trans («ssubst_reftype».mono1 «$subst_comptype» («fsubst_fieldtype» k) («fsubst_heaptype» k) («fsubst_rectype» k) («fsubst_reftype» k) («fsubst_storagetype» k) («fsubst_subtype» k) («fsubst_typeuse» k) («fsubst_valtype» k) «cminus_recs» «csubst_typevar» _ _ ih1) ?_
      refine PartialOrder.rel_trans («ssubst_reftype».mono2 «$subst_comptype» «$subst_deftype» («fsubst_heaptype» k) («fsubst_rectype» k) («fsubst_reftype» k) («fsubst_storagetype» k) («fsubst_subtype» k) («fsubst_typeuse» k) («fsubst_valtype» k) «cminus_recs» «csubst_typevar» _ _ ih2) ?_
      refine PartialOrder.rel_trans («ssubst_reftype».mono3 «$subst_comptype» «$subst_deftype» «$subst_fieldtype» («fsubst_rectype» k) («fsubst_reftype» k) («fsubst_storagetype» k) («fsubst_subtype» k) («fsubst_typeuse» k) («fsubst_valtype» k) «cminus_recs» «csubst_typevar» _ _ ih3) ?_
      refine PartialOrder.rel_trans («ssubst_reftype».mono4 «$subst_comptype» «$subst_deftype» «$subst_fieldtype» «$subst_heaptype» («fsubst_reftype» k) («fsubst_storagetype» k) («fsubst_subtype» k) («fsubst_typeuse» k) («fsubst_valtype» k) «cminus_recs» «csubst_typevar» _ _ ih4) ?_
      refine PartialOrder.rel_trans («ssubst_reftype».mono5 «$subst_comptype» «$subst_deftype» «$subst_fieldtype» «$subst_heaptype» «$subst_rectype» («fsubst_storagetype» k) («fsubst_subtype» k) («fsubst_typeuse» k) («fsubst_valtype» k) «cminus_recs» «csubst_typevar» _ _ ih5) ?_
      refine PartialOrder.rel_trans («ssubst_reftype».mono6 «$subst_comptype» «$subst_deftype» «$subst_fieldtype» «$subst_heaptype» «$subst_rectype» «$subst_reftype» («fsubst_subtype» k) («fsubst_typeuse» k) («fsubst_valtype» k) «cminus_recs» «csubst_typevar» _ _ ih6) ?_
      refine PartialOrder.rel_trans («ssubst_reftype».mono7 «$subst_comptype» «$subst_deftype» «$subst_fieldtype» «$subst_heaptype» «$subst_rectype» «$subst_reftype» «$subst_storagetype» («fsubst_typeuse» k) («fsubst_valtype» k) «cminus_recs» «csubst_typevar» _ _ ih7) ?_
      refine PartialOrder.rel_trans («ssubst_reftype».mono8 «$subst_comptype» «$subst_deftype» «$subst_fieldtype» «$subst_heaptype» «$subst_rectype» «$subst_reftype» «$subst_storagetype» «$subst_subtype» («fsubst_valtype» k) «cminus_recs» «csubst_typevar» _ _ ih8) ?_
      refine PartialOrder.rel_trans («ssubst_reftype».mono9 «$subst_comptype» «$subst_deftype» «$subst_fieldtype» «$subst_heaptype» «$subst_rectype» «$subst_reftype» «$subst_storagetype» «$subst_subtype» «$subst_typeuse» «cminus_recs» «csubst_typevar» _ _ ih9) ?_
      refine PartialOrder.rel_trans («ssubst_reftype».mono10 «$subst_comptype» «$subst_deftype» «$subst_fieldtype» «$subst_heaptype» «$subst_rectype» «$subst_reftype» «$subst_storagetype» «$subst_subtype» «$subst_typeuse» «$subst_valtype» «csubst_typevar» _ _ «cminus_recs».le) ?_
      refine PartialOrder.rel_trans («ssubst_reftype».mono11 «$subst_comptype» «$subst_deftype» «$subst_fieldtype» «$subst_heaptype» «$subst_rectype» «$subst_reftype» «$subst_storagetype» «$subst_subtype» «$subst_typeuse» «$subst_valtype» «$minus_recs» _ _ «csubst_typevar».le) ?_
      exact PartialOrder.rel_refl
    · show «ssubst_storagetype» («fsubst_comptype» k) («fsubst_deftype» k) («fsubst_fieldtype» k) («fsubst_heaptype» k) («fsubst_rectype» k) («fsubst_reftype» k) («fsubst_storagetype» k) («fsubst_subtype» k) («fsubst_typeuse» k) («fsubst_valtype» k) «cminus_recs» «csubst_typevar» ⊑ «$subst_storagetype»
      rw [«ssubst_storagetype».eq]
      refine PartialOrder.rel_trans («ssubst_storagetype».mono0 («fsubst_deftype» k) («fsubst_fieldtype» k) («fsubst_heaptype» k) («fsubst_rectype» k) («fsubst_reftype» k) («fsubst_storagetype» k) («fsubst_subtype» k) («fsubst_typeuse» k) («fsubst_valtype» k) «cminus_recs» «csubst_typevar» _ _ ih0) ?_
      refine PartialOrder.rel_trans («ssubst_storagetype».mono1 «$subst_comptype» («fsubst_fieldtype» k) («fsubst_heaptype» k) («fsubst_rectype» k) («fsubst_reftype» k) («fsubst_storagetype» k) («fsubst_subtype» k) («fsubst_typeuse» k) («fsubst_valtype» k) «cminus_recs» «csubst_typevar» _ _ ih1) ?_
      refine PartialOrder.rel_trans («ssubst_storagetype».mono2 «$subst_comptype» «$subst_deftype» («fsubst_heaptype» k) («fsubst_rectype» k) («fsubst_reftype» k) («fsubst_storagetype» k) («fsubst_subtype» k) («fsubst_typeuse» k) («fsubst_valtype» k) «cminus_recs» «csubst_typevar» _ _ ih2) ?_
      refine PartialOrder.rel_trans («ssubst_storagetype».mono3 «$subst_comptype» «$subst_deftype» «$subst_fieldtype» («fsubst_rectype» k) («fsubst_reftype» k) («fsubst_storagetype» k) («fsubst_subtype» k) («fsubst_typeuse» k) («fsubst_valtype» k) «cminus_recs» «csubst_typevar» _ _ ih3) ?_
      refine PartialOrder.rel_trans («ssubst_storagetype».mono4 «$subst_comptype» «$subst_deftype» «$subst_fieldtype» «$subst_heaptype» («fsubst_reftype» k) («fsubst_storagetype» k) («fsubst_subtype» k) («fsubst_typeuse» k) («fsubst_valtype» k) «cminus_recs» «csubst_typevar» _ _ ih4) ?_
      refine PartialOrder.rel_trans («ssubst_storagetype».mono5 «$subst_comptype» «$subst_deftype» «$subst_fieldtype» «$subst_heaptype» «$subst_rectype» («fsubst_storagetype» k) («fsubst_subtype» k) («fsubst_typeuse» k) («fsubst_valtype» k) «cminus_recs» «csubst_typevar» _ _ ih5) ?_
      refine PartialOrder.rel_trans («ssubst_storagetype».mono6 «$subst_comptype» «$subst_deftype» «$subst_fieldtype» «$subst_heaptype» «$subst_rectype» «$subst_reftype» («fsubst_subtype» k) («fsubst_typeuse» k) («fsubst_valtype» k) «cminus_recs» «csubst_typevar» _ _ ih6) ?_
      refine PartialOrder.rel_trans («ssubst_storagetype».mono7 «$subst_comptype» «$subst_deftype» «$subst_fieldtype» «$subst_heaptype» «$subst_rectype» «$subst_reftype» «$subst_storagetype» («fsubst_typeuse» k) («fsubst_valtype» k) «cminus_recs» «csubst_typevar» _ _ ih7) ?_
      refine PartialOrder.rel_trans («ssubst_storagetype».mono8 «$subst_comptype» «$subst_deftype» «$subst_fieldtype» «$subst_heaptype» «$subst_rectype» «$subst_reftype» «$subst_storagetype» «$subst_subtype» («fsubst_valtype» k) «cminus_recs» «csubst_typevar» _ _ ih8) ?_
      refine PartialOrder.rel_trans («ssubst_storagetype».mono9 «$subst_comptype» «$subst_deftype» «$subst_fieldtype» «$subst_heaptype» «$subst_rectype» «$subst_reftype» «$subst_storagetype» «$subst_subtype» «$subst_typeuse» «cminus_recs» «csubst_typevar» _ _ ih9) ?_
      refine PartialOrder.rel_trans («ssubst_storagetype».mono10 «$subst_comptype» «$subst_deftype» «$subst_fieldtype» «$subst_heaptype» «$subst_rectype» «$subst_reftype» «$subst_storagetype» «$subst_subtype» «$subst_typeuse» «$subst_valtype» «csubst_typevar» _ _ «cminus_recs».le) ?_
      refine PartialOrder.rel_trans («ssubst_storagetype».mono11 «$subst_comptype» «$subst_deftype» «$subst_fieldtype» «$subst_heaptype» «$subst_rectype» «$subst_reftype» «$subst_storagetype» «$subst_subtype» «$subst_typeuse» «$subst_valtype» «$minus_recs» _ _ «csubst_typevar».le) ?_
      exact PartialOrder.rel_refl
    · show «ssubst_subtype» («fsubst_comptype» k) («fsubst_deftype» k) («fsubst_fieldtype» k) («fsubst_heaptype» k) («fsubst_rectype» k) («fsubst_reftype» k) («fsubst_storagetype» k) («fsubst_subtype» k) («fsubst_typeuse» k) («fsubst_valtype» k) «cminus_recs» «csubst_typevar» ⊑ «$subst_subtype»
      rw [«ssubst_subtype».eq]
      refine PartialOrder.rel_trans («ssubst_subtype».mono0 («fsubst_deftype» k) («fsubst_fieldtype» k) («fsubst_heaptype» k) («fsubst_rectype» k) («fsubst_reftype» k) («fsubst_storagetype» k) («fsubst_subtype» k) («fsubst_typeuse» k) («fsubst_valtype» k) «cminus_recs» «csubst_typevar» _ _ ih0) ?_
      refine PartialOrder.rel_trans («ssubst_subtype».mono1 «$subst_comptype» («fsubst_fieldtype» k) («fsubst_heaptype» k) («fsubst_rectype» k) («fsubst_reftype» k) («fsubst_storagetype» k) («fsubst_subtype» k) («fsubst_typeuse» k) («fsubst_valtype» k) «cminus_recs» «csubst_typevar» _ _ ih1) ?_
      refine PartialOrder.rel_trans («ssubst_subtype».mono2 «$subst_comptype» «$subst_deftype» («fsubst_heaptype» k) («fsubst_rectype» k) («fsubst_reftype» k) («fsubst_storagetype» k) («fsubst_subtype» k) («fsubst_typeuse» k) («fsubst_valtype» k) «cminus_recs» «csubst_typevar» _ _ ih2) ?_
      refine PartialOrder.rel_trans («ssubst_subtype».mono3 «$subst_comptype» «$subst_deftype» «$subst_fieldtype» («fsubst_rectype» k) («fsubst_reftype» k) («fsubst_storagetype» k) («fsubst_subtype» k) («fsubst_typeuse» k) («fsubst_valtype» k) «cminus_recs» «csubst_typevar» _ _ ih3) ?_
      refine PartialOrder.rel_trans («ssubst_subtype».mono4 «$subst_comptype» «$subst_deftype» «$subst_fieldtype» «$subst_heaptype» («fsubst_reftype» k) («fsubst_storagetype» k) («fsubst_subtype» k) («fsubst_typeuse» k) («fsubst_valtype» k) «cminus_recs» «csubst_typevar» _ _ ih4) ?_
      refine PartialOrder.rel_trans («ssubst_subtype».mono5 «$subst_comptype» «$subst_deftype» «$subst_fieldtype» «$subst_heaptype» «$subst_rectype» («fsubst_storagetype» k) («fsubst_subtype» k) («fsubst_typeuse» k) («fsubst_valtype» k) «cminus_recs» «csubst_typevar» _ _ ih5) ?_
      refine PartialOrder.rel_trans («ssubst_subtype».mono6 «$subst_comptype» «$subst_deftype» «$subst_fieldtype» «$subst_heaptype» «$subst_rectype» «$subst_reftype» («fsubst_subtype» k) («fsubst_typeuse» k) («fsubst_valtype» k) «cminus_recs» «csubst_typevar» _ _ ih6) ?_
      refine PartialOrder.rel_trans («ssubst_subtype».mono7 «$subst_comptype» «$subst_deftype» «$subst_fieldtype» «$subst_heaptype» «$subst_rectype» «$subst_reftype» «$subst_storagetype» («fsubst_typeuse» k) («fsubst_valtype» k) «cminus_recs» «csubst_typevar» _ _ ih7) ?_
      refine PartialOrder.rel_trans («ssubst_subtype».mono8 «$subst_comptype» «$subst_deftype» «$subst_fieldtype» «$subst_heaptype» «$subst_rectype» «$subst_reftype» «$subst_storagetype» «$subst_subtype» («fsubst_valtype» k) «cminus_recs» «csubst_typevar» _ _ ih8) ?_
      refine PartialOrder.rel_trans («ssubst_subtype».mono9 «$subst_comptype» «$subst_deftype» «$subst_fieldtype» «$subst_heaptype» «$subst_rectype» «$subst_reftype» «$subst_storagetype» «$subst_subtype» «$subst_typeuse» «cminus_recs» «csubst_typevar» _ _ ih9) ?_
      refine PartialOrder.rel_trans («ssubst_subtype».mono10 «$subst_comptype» «$subst_deftype» «$subst_fieldtype» «$subst_heaptype» «$subst_rectype» «$subst_reftype» «$subst_storagetype» «$subst_subtype» «$subst_typeuse» «$subst_valtype» «csubst_typevar» _ _ «cminus_recs».le) ?_
      refine PartialOrder.rel_trans («ssubst_subtype».mono11 «$subst_comptype» «$subst_deftype» «$subst_fieldtype» «$subst_heaptype» «$subst_rectype» «$subst_reftype» «$subst_storagetype» «$subst_subtype» «$subst_typeuse» «$subst_valtype» «$minus_recs» _ _ «csubst_typevar».le) ?_
      exact PartialOrder.rel_refl
    · show «ssubst_typeuse» («fsubst_comptype» k) («fsubst_deftype» k) («fsubst_fieldtype» k) («fsubst_heaptype» k) («fsubst_rectype» k) («fsubst_reftype» k) («fsubst_storagetype» k) («fsubst_subtype» k) («fsubst_typeuse» k) («fsubst_valtype» k) «cminus_recs» «csubst_typevar» ⊑ «$subst_typeuse»
      rw [«ssubst_typeuse».eq]
      refine PartialOrder.rel_trans («ssubst_typeuse».mono0 («fsubst_deftype» k) («fsubst_fieldtype» k) («fsubst_heaptype» k) («fsubst_rectype» k) («fsubst_reftype» k) («fsubst_storagetype» k) («fsubst_subtype» k) («fsubst_typeuse» k) («fsubst_valtype» k) «cminus_recs» «csubst_typevar» _ _ ih0) ?_
      refine PartialOrder.rel_trans («ssubst_typeuse».mono1 «$subst_comptype» («fsubst_fieldtype» k) («fsubst_heaptype» k) («fsubst_rectype» k) («fsubst_reftype» k) («fsubst_storagetype» k) («fsubst_subtype» k) («fsubst_typeuse» k) («fsubst_valtype» k) «cminus_recs» «csubst_typevar» _ _ ih1) ?_
      refine PartialOrder.rel_trans («ssubst_typeuse».mono2 «$subst_comptype» «$subst_deftype» («fsubst_heaptype» k) («fsubst_rectype» k) («fsubst_reftype» k) («fsubst_storagetype» k) («fsubst_subtype» k) («fsubst_typeuse» k) («fsubst_valtype» k) «cminus_recs» «csubst_typevar» _ _ ih2) ?_
      refine PartialOrder.rel_trans («ssubst_typeuse».mono3 «$subst_comptype» «$subst_deftype» «$subst_fieldtype» («fsubst_rectype» k) («fsubst_reftype» k) («fsubst_storagetype» k) («fsubst_subtype» k) («fsubst_typeuse» k) («fsubst_valtype» k) «cminus_recs» «csubst_typevar» _ _ ih3) ?_
      refine PartialOrder.rel_trans («ssubst_typeuse».mono4 «$subst_comptype» «$subst_deftype» «$subst_fieldtype» «$subst_heaptype» («fsubst_reftype» k) («fsubst_storagetype» k) («fsubst_subtype» k) («fsubst_typeuse» k) («fsubst_valtype» k) «cminus_recs» «csubst_typevar» _ _ ih4) ?_
      refine PartialOrder.rel_trans («ssubst_typeuse».mono5 «$subst_comptype» «$subst_deftype» «$subst_fieldtype» «$subst_heaptype» «$subst_rectype» («fsubst_storagetype» k) («fsubst_subtype» k) («fsubst_typeuse» k) («fsubst_valtype» k) «cminus_recs» «csubst_typevar» _ _ ih5) ?_
      refine PartialOrder.rel_trans («ssubst_typeuse».mono6 «$subst_comptype» «$subst_deftype» «$subst_fieldtype» «$subst_heaptype» «$subst_rectype» «$subst_reftype» («fsubst_subtype» k) («fsubst_typeuse» k) («fsubst_valtype» k) «cminus_recs» «csubst_typevar» _ _ ih6) ?_
      refine PartialOrder.rel_trans («ssubst_typeuse».mono7 «$subst_comptype» «$subst_deftype» «$subst_fieldtype» «$subst_heaptype» «$subst_rectype» «$subst_reftype» «$subst_storagetype» («fsubst_typeuse» k) («fsubst_valtype» k) «cminus_recs» «csubst_typevar» _ _ ih7) ?_
      refine PartialOrder.rel_trans («ssubst_typeuse».mono8 «$subst_comptype» «$subst_deftype» «$subst_fieldtype» «$subst_heaptype» «$subst_rectype» «$subst_reftype» «$subst_storagetype» «$subst_subtype» («fsubst_valtype» k) «cminus_recs» «csubst_typevar» _ _ ih8) ?_
      refine PartialOrder.rel_trans («ssubst_typeuse».mono9 «$subst_comptype» «$subst_deftype» «$subst_fieldtype» «$subst_heaptype» «$subst_rectype» «$subst_reftype» «$subst_storagetype» «$subst_subtype» «$subst_typeuse» «cminus_recs» «csubst_typevar» _ _ ih9) ?_
      refine PartialOrder.rel_trans («ssubst_typeuse».mono10 «$subst_comptype» «$subst_deftype» «$subst_fieldtype» «$subst_heaptype» «$subst_rectype» «$subst_reftype» «$subst_storagetype» «$subst_subtype» «$subst_typeuse» «$subst_valtype» «csubst_typevar» _ _ «cminus_recs».le) ?_
      refine PartialOrder.rel_trans («ssubst_typeuse».mono11 «$subst_comptype» «$subst_deftype» «$subst_fieldtype» «$subst_heaptype» «$subst_rectype» «$subst_reftype» «$subst_storagetype» «$subst_subtype» «$subst_typeuse» «$subst_valtype» «$minus_recs» _ _ «csubst_typevar».le) ?_
      exact PartialOrder.rel_refl
    · show «ssubst_valtype» («fsubst_comptype» k) («fsubst_deftype» k) («fsubst_fieldtype» k) («fsubst_heaptype» k) («fsubst_rectype» k) («fsubst_reftype» k) («fsubst_storagetype» k) («fsubst_subtype» k) («fsubst_typeuse» k) («fsubst_valtype» k) «cminus_recs» «csubst_typevar» ⊑ «$subst_valtype»
      rw [«ssubst_valtype».eq]
      refine PartialOrder.rel_trans («ssubst_valtype».mono0 («fsubst_deftype» k) («fsubst_fieldtype» k) («fsubst_heaptype» k) («fsubst_rectype» k) («fsubst_reftype» k) («fsubst_storagetype» k) («fsubst_subtype» k) («fsubst_typeuse» k) («fsubst_valtype» k) «cminus_recs» «csubst_typevar» _ _ ih0) ?_
      refine PartialOrder.rel_trans («ssubst_valtype».mono1 «$subst_comptype» («fsubst_fieldtype» k) («fsubst_heaptype» k) («fsubst_rectype» k) («fsubst_reftype» k) («fsubst_storagetype» k) («fsubst_subtype» k) («fsubst_typeuse» k) («fsubst_valtype» k) «cminus_recs» «csubst_typevar» _ _ ih1) ?_
      refine PartialOrder.rel_trans («ssubst_valtype».mono2 «$subst_comptype» «$subst_deftype» («fsubst_heaptype» k) («fsubst_rectype» k) («fsubst_reftype» k) («fsubst_storagetype» k) («fsubst_subtype» k) («fsubst_typeuse» k) («fsubst_valtype» k) «cminus_recs» «csubst_typevar» _ _ ih2) ?_
      refine PartialOrder.rel_trans («ssubst_valtype».mono3 «$subst_comptype» «$subst_deftype» «$subst_fieldtype» («fsubst_rectype» k) («fsubst_reftype» k) («fsubst_storagetype» k) («fsubst_subtype» k) («fsubst_typeuse» k) («fsubst_valtype» k) «cminus_recs» «csubst_typevar» _ _ ih3) ?_
      refine PartialOrder.rel_trans («ssubst_valtype».mono4 «$subst_comptype» «$subst_deftype» «$subst_fieldtype» «$subst_heaptype» («fsubst_reftype» k) («fsubst_storagetype» k) («fsubst_subtype» k) («fsubst_typeuse» k) («fsubst_valtype» k) «cminus_recs» «csubst_typevar» _ _ ih4) ?_
      refine PartialOrder.rel_trans («ssubst_valtype».mono5 «$subst_comptype» «$subst_deftype» «$subst_fieldtype» «$subst_heaptype» «$subst_rectype» («fsubst_storagetype» k) («fsubst_subtype» k) («fsubst_typeuse» k) («fsubst_valtype» k) «cminus_recs» «csubst_typevar» _ _ ih5) ?_
      refine PartialOrder.rel_trans («ssubst_valtype».mono6 «$subst_comptype» «$subst_deftype» «$subst_fieldtype» «$subst_heaptype» «$subst_rectype» «$subst_reftype» («fsubst_subtype» k) («fsubst_typeuse» k) («fsubst_valtype» k) «cminus_recs» «csubst_typevar» _ _ ih6) ?_
      refine PartialOrder.rel_trans («ssubst_valtype».mono7 «$subst_comptype» «$subst_deftype» «$subst_fieldtype» «$subst_heaptype» «$subst_rectype» «$subst_reftype» «$subst_storagetype» («fsubst_typeuse» k) («fsubst_valtype» k) «cminus_recs» «csubst_typevar» _ _ ih7) ?_
      refine PartialOrder.rel_trans («ssubst_valtype».mono8 «$subst_comptype» «$subst_deftype» «$subst_fieldtype» «$subst_heaptype» «$subst_rectype» «$subst_reftype» «$subst_storagetype» «$subst_subtype» («fsubst_valtype» k) «cminus_recs» «csubst_typevar» _ _ ih8) ?_
      refine PartialOrder.rel_trans («ssubst_valtype».mono9 «$subst_comptype» «$subst_deftype» «$subst_fieldtype» «$subst_heaptype» «$subst_rectype» «$subst_reftype» «$subst_storagetype» «$subst_subtype» «$subst_typeuse» «cminus_recs» «csubst_typevar» _ _ ih9) ?_
      refine PartialOrder.rel_trans («ssubst_valtype».mono10 «$subst_comptype» «$subst_deftype» «$subst_fieldtype» «$subst_heaptype» «$subst_rectype» «$subst_reftype» «$subst_storagetype» «$subst_subtype» «$subst_typeuse» «$subst_valtype» «csubst_typevar» _ _ «cminus_recs».le) ?_
      refine PartialOrder.rel_trans («ssubst_valtype».mono11 «$subst_comptype» «$subst_deftype» «$subst_fieldtype» «$subst_heaptype» «$subst_rectype» «$subst_reftype» «$subst_storagetype» «$subst_subtype» «$subst_typeuse» «$subst_valtype» «$minus_recs» _ _ «csubst_typevar».le) ?_
      exact PartialOrder.rel_refl

theorem «csubst_comptype».le : «csubst_comptype» ⊑ «$subst_comptype» := («fsubst_comptype».le fuelF).1

theorem «csubst_deftype».le : «csubst_deftype» ⊑ «$subst_deftype» := («fsubst_comptype».le fuelF).2.1

theorem «csubst_fieldtype».le : «csubst_fieldtype» ⊑ «$subst_fieldtype» := («fsubst_comptype».le fuelF).2.2.1

theorem «csubst_heaptype».le : «csubst_heaptype» ⊑ «$subst_heaptype» := («fsubst_comptype».le fuelF).2.2.2.1

theorem «csubst_rectype».le : «csubst_rectype» ⊑ «$subst_rectype» := («fsubst_comptype».le fuelF).2.2.2.2.1

theorem «csubst_reftype».le : «csubst_reftype» ⊑ «$subst_reftype» := («fsubst_comptype».le fuelF).2.2.2.2.2.1

theorem «csubst_storagetype».le : «csubst_storagetype» ⊑ «$subst_storagetype» := («fsubst_comptype».le fuelF).2.2.2.2.2.2.1

theorem «csubst_subtype».le : «csubst_subtype» ⊑ «$subst_subtype» := («fsubst_comptype».le fuelF).2.2.2.2.2.2.2.1

theorem «csubst_typeuse».le : «csubst_typeuse» ⊑ «$subst_typeuse» := («fsubst_comptype».le fuelF).2.2.2.2.2.2.2.2.1

theorem «csubst_valtype».le : «csubst_valtype» ⊑ «$subst_valtype» := («fsubst_comptype».le fuelF).2.2.2.2.2.2.2.2.2

def «ssubst_all_deftype» (g0 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) (deftype' : deftype) («_» : List (typeuse)) : Option (deftype) :=
  let κ1 := fun (_ : Unit) => (none : Option (deftype))
  let κ0 := fun (_ : Unit) => (match deftype', «_» with | dt, «tu*» => let n' := List.length («tu*»); ((((List.mapM (fun i => ((@uN.«%».ok? ((32 : Nat)) (i))) >>= fun _ => some (@typevar._IDX (@uN.«%» ((32 : Nat)) (i)))) (List.range (n'))) >>= fun v1061 => some (v1061)) >>= fun v1062 => ((if List.length («tu*») = n' then some () else none)) >>= fun _ => g0 (dt) (v1062) («tu*»)) >>= fun v1063 => some (v1063)) | _, _ => κ1 () : Option (deftype))
  κ0 ()

theorem «ssubst_all_deftype».mono0  : monotone (fun (g0 : (deftype' : deftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (deftype)) => «ssubst_all_deftype» g0) := by
  unfold «ssubst_all_deftype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_all_deftype».eq : «$subst_all_deftype» = «ssubst_all_deftype» «$subst_deftype» := by
  funext deftype' «_»
  rw [«$subst_all_deftype».eq_def]
  first
    | rfl
    | (simp only [«ssubst_all_deftype»]; done)
    | (simp only [«ssubst_all_deftype»]; grind)

def «csubst_all_deftype» : (deftype' : deftype) → («_» : List (typeuse)) → Option (deftype) := «ssubst_all_deftype» «csubst_deftype»

theorem «csubst_all_deftype».le : «csubst_all_deftype» ⊑ «$subst_all_deftype» := by
  show «ssubst_all_deftype» «csubst_deftype» ⊑ «$subst_all_deftype»
  rw [«ssubst_all_deftype».eq]
  refine PartialOrder.rel_trans («ssubst_all_deftype».mono0  _ _ «csubst_deftype».le) ?_
  exact PartialOrder.rel_refl

def «sclos_deftypes» (g0 : («_» : List (deftype)) → Option (List (deftype))) (g1 : (deftype' : deftype) → («_» : List (typeuse)) → Option (deftype)) («_» : List (deftype)) : Option (List (deftype)) :=
  let κ2 := fun (_ : Unit) => (none : Option (List (deftype)))
  let κ1 := fun (_ : Unit) => (match «_» with | v1606 => let «dt*» := List.take (List.length v1606 - 1) v1606; (match List.drop (List.length v1606 - 1) v1606 with | [dt_n] => ((((g0 («dt*»)) >>= fun v1607 => some (v1607)) >>= fun «dt'*» => ((((g1 (dt_n) (List.map (fun dt' => deftype.to_typeuse (dt')) («dt'*»))) >>= fun v1608 => some ([v1608])) >>= fun v1609 => some (v1609)) >>= fun v1610 => some ((List.append («dt'*») (v1610)))) >>= fun v1611 => some (v1611))) | _ => κ2 ()) | _ => κ2 () : Option (List (deftype)))
  let κ0 := fun (_ : Unit) => (match «_» with | [] => (some ([])) | _ => κ1 () : Option (List (deftype)))
  κ0 ()

theorem «sclos_deftypes».mono0 (g1 : (deftype' : deftype) → («_» : List (typeuse)) → Option (deftype)) : monotone (fun (g0 : («_» : List (deftype)) → Option (List (deftype))) => «sclos_deftypes» g0 g1) := by
  unfold «sclos_deftypes»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «sclos_deftypes».mono1 (g0 : («_» : List (deftype)) → Option (List (deftype))) : monotone (fun (g1 : (deftype' : deftype) → («_» : List (typeuse)) → Option (deftype)) => «sclos_deftypes» g0 g1) := by
  unfold «sclos_deftypes»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «sclos_deftypes».eq : «$clos_deftypes» = «sclos_deftypes» «$clos_deftypes» «$subst_all_deftype» := by
  funext «_»
  rw [«$clos_deftypes».eq_def]
  first
    | rfl
    | (simp only [«sclos_deftypes»]; done)
    | (simp only [«sclos_deftypes»]; grind)

mutual
def «fclos_deftypes» : Nat → («_» : List (deftype)) → Option (List (deftype))
  | 0 => fun _ => none
  | k + 1 => «sclos_deftypes» («fclos_deftypes» k) «csubst_all_deftype»

end

def «cclos_deftypes» : («_» : List (deftype)) → Option (List (deftype)) := «fclos_deftypes» fuelF

theorem «fclos_deftypes».le : ∀ k, («fclos_deftypes» k ⊑ «$clos_deftypes») := by
  intro k
  induction k with
  | zero => exact (by intro _; exact FlatOrder.rel.bot)
  | succ k ih =>
    have ih0 := ih
    refine ?_
    · show «sclos_deftypes» («fclos_deftypes» k) «csubst_all_deftype» ⊑ «$clos_deftypes»
      rw [«sclos_deftypes».eq]
      refine PartialOrder.rel_trans («sclos_deftypes».mono0 «csubst_all_deftype» _ _ ih0) ?_
      refine PartialOrder.rel_trans («sclos_deftypes».mono1 «$clos_deftypes» _ _ «csubst_all_deftype».le) ?_
      exact PartialOrder.rel_refl

theorem «cclos_deftypes».le : «cclos_deftypes» ⊑ «$clos_deftypes» := («fclos_deftypes».le fuelF)

def «sclos_deftype» (g0 : («_» : List (deftype)) → Option (List (deftype))) (g1 : (deftype' : deftype) → («_» : List (typeuse)) → Option (deftype)) (context' : context) (deftype' : deftype) : Option (deftype) :=
  let κ1 := fun (_ : Unit) => (none : Option (deftype))
  let κ0 := fun (_ : Unit) => (match context', deftype' with | C, dt => (((g0 ((C).TYPES)) >>= fun v1614 => some (v1614)) >>= fun «dt'*» => (g1 (dt) (List.map (fun dt' => deftype.to_typeuse (dt')) («dt'*»))) >>= fun v1615 => some (v1615)) | _, _ => κ1 () : Option (deftype))
  κ0 ()

theorem «sclos_deftype».mono0 (g1 : (deftype' : deftype) → («_» : List (typeuse)) → Option (deftype)) : monotone (fun (g0 : («_» : List (deftype)) → Option (List (deftype))) => «sclos_deftype» g0 g1) := by
  unfold «sclos_deftype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «sclos_deftype».mono1 (g0 : («_» : List (deftype)) → Option (List (deftype))) : monotone (fun (g1 : (deftype' : deftype) → («_» : List (typeuse)) → Option (deftype)) => «sclos_deftype» g0 g1) := by
  unfold «sclos_deftype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «sclos_deftype».eq : «$clos_deftype» = «sclos_deftype» «$clos_deftypes» «$subst_all_deftype» := by
  funext context' deftype'
  rw [«$clos_deftype».eq_def]
  first
    | rfl
    | (simp only [«sclos_deftype»]; done)
    | (simp only [«sclos_deftype»]; grind)

def «cclos_deftype» : (context' : context) → (deftype' : deftype) → Option (deftype) := «sclos_deftype» «cclos_deftypes» «csubst_all_deftype»

theorem «cclos_deftype».le : «cclos_deftype» ⊑ «$clos_deftype» := by
  show «sclos_deftype» «cclos_deftypes» «csubst_all_deftype» ⊑ «$clos_deftype»
  rw [«sclos_deftype».eq]
  refine PartialOrder.rel_trans («sclos_deftype».mono0 «csubst_all_deftype» _ _ «cclos_deftypes».le) ?_
  refine PartialOrder.rel_trans («sclos_deftype».mono1 «$clos_deftypes» _ _ «csubst_all_deftype».le) ?_
  exact PartialOrder.rel_refl

def «ssubst_globaltype» (g0 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) (globaltype' : globaltype) («_» : List (typevar)) (_' : List (typeuse)) : Option (globaltype) :=
  let κ1 := fun (_ : Unit) => (none : Option (globaltype))
  let κ0 := fun (_ : Unit) => (match globaltype', «_», _' with | globaltype.«%%» («mut?») (t), «tv*», «tu*» => ((((g0 (t) («tv*») («tu*»)) >>= fun v991 => some (v991)) >>= fun v992 => some (@globaltype.«%%» («mut?») (v992))) >>= fun v993 => some (v993)) | _, _, _ => κ1 () : Option (globaltype))
  κ0 ()

theorem «ssubst_globaltype».mono0  : monotone (fun (g0 : (valtype' : valtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (valtype)) => «ssubst_globaltype» g0) := by
  unfold «ssubst_globaltype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_globaltype».eq : «$subst_globaltype» = «ssubst_globaltype» «$subst_valtype» := by
  funext globaltype' «_» _'
  rw [«$subst_globaltype».eq_def]
  first
    | rfl
    | (simp only [«ssubst_globaltype»]; done)
    | (simp only [«ssubst_globaltype»]; grind)

def «csubst_globaltype» : (globaltype' : globaltype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (globaltype) := «ssubst_globaltype» «csubst_valtype»

theorem «csubst_globaltype».le : «csubst_globaltype» ⊑ «$subst_globaltype» := by
  show «ssubst_globaltype» «csubst_valtype» ⊑ «$subst_globaltype»
  rw [«ssubst_globaltype».eq]
  refine PartialOrder.rel_trans («ssubst_globaltype».mono0  _ _ «csubst_valtype».le) ?_
  exact PartialOrder.rel_refl

def «ssubst_tabletype» (g0 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) (tabletype' : tabletype) («_» : List (typevar)) (_' : List (typeuse)) : Option (tabletype) :=
  let κ1 := fun (_ : Unit) => (none : Option (tabletype))
  let κ0 := fun (_ : Unit) => (match tabletype', «_», _' with | tabletype.«%%%» («at») (lim) (rt), «tv*», «tu*» => ((((g0 (rt) («tv*») («tu*»)) >>= fun v1001 => some (v1001)) >>= fun v1002 => some (@tabletype.«%%%» («at») (lim) (v1002))) >>= fun v1003 => some (v1003)) | _, _, _ => κ1 () : Option (tabletype))
  κ0 ()

theorem «ssubst_tabletype».mono0  : monotone (fun (g0 : (reftype' : reftype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (reftype)) => «ssubst_tabletype» g0) := by
  unfold «ssubst_tabletype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_tabletype».eq : «$subst_tabletype» = «ssubst_tabletype» «$subst_reftype» := by
  funext tabletype' «_» _'
  rw [«$subst_tabletype».eq_def]
  first
    | rfl
    | (simp only [«ssubst_tabletype»]; done)
    | (simp only [«ssubst_tabletype»]; grind)

def «csubst_tabletype» : (tabletype' : tabletype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (tabletype) := «ssubst_tabletype» «csubst_reftype»

theorem «csubst_tabletype».le : «csubst_tabletype» ⊑ «$subst_tabletype» := by
  show «ssubst_tabletype» «csubst_reftype» ⊑ «$subst_tabletype»
  rw [«ssubst_tabletype».eq]
  refine PartialOrder.rel_trans («ssubst_tabletype».mono0  _ _ «csubst_reftype».le) ?_
  exact PartialOrder.rel_refl

def «ssubst_tagtype» (g0 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (tagtype' : tagtype) («_» : List (typevar)) (_' : List (typeuse)) : Option (tagtype) :=
  let κ1 := fun (_ : Unit) => (none : Option (tagtype))
  let κ0 := fun (_ : Unit) => (match tagtype', «_», _' with | tu', «tv*», «tu*» => ((g0 (tu') («tv*») («tu*»)) >>= fun v984 => some (v984)) | _, _, _ => κ1 () : Option (tagtype))
  κ0 ()

theorem «ssubst_tagtype».mono0  : monotone (fun (g0 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) => «ssubst_tagtype» g0) := by
  unfold «ssubst_tagtype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_tagtype».eq : «$subst_tagtype» = «ssubst_tagtype» «$subst_typeuse» := by
  funext tagtype' «_» _'
  rw [«$subst_tagtype».eq_def]
  first
    | rfl
    | (simp only [«ssubst_tagtype»]; done)
    | (simp only [«ssubst_tagtype»]; grind)

def «csubst_tagtype» : (tagtype' : tagtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (tagtype) := «ssubst_tagtype» «csubst_typeuse»

theorem «csubst_tagtype».le : «csubst_tagtype» ⊑ «$subst_tagtype» := by
  show «ssubst_tagtype» «csubst_typeuse» ⊑ «$subst_tagtype»
  rw [«ssubst_tagtype».eq]
  refine PartialOrder.rel_trans («ssubst_tagtype».mono0  _ _ «csubst_typeuse».le) ?_
  exact PartialOrder.rel_refl

def «ssubst_externtype» (g0 : (globaltype' : globaltype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (globaltype)) (g1 : (tabletype' : tabletype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (tabletype)) (g2 : (tagtype' : tagtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (tagtype)) (g3 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) (externtype' : externtype) («_» : List (typevar)) (_' : List (typeuse)) : Option (externtype) :=
  let κ5 := fun (_ : Unit) => (none : Option (externtype))
  let κ4 := fun (_ : Unit) => (match externtype', «_», _' with | externtype.FUNC (tu'), «tv*», «tu*» => ((((g3 (tu') («tv*») («tu*»)) >>= fun v1026 => some (v1026)) >>= fun v1027 => some (@externtype.FUNC (v1027))) >>= fun v1028 => some (v1028)) | _, _, _ => κ5 () : Option (externtype))
  let κ3 := fun (_ : Unit) => (match externtype', «_», _' with | externtype.MEM (mt), «tv*», «tu*» => (some (@externtype.MEM («$subst_memtype» (mt) («tv*») («tu*»)))) | _, _, _ => κ4 () : Option (externtype))
  let κ2 := fun (_ : Unit) => (match externtype', «_», _' with | externtype.TABLE (tt), «tv*», «tu*» => ((((g1 (tt) («tv*») («tu*»)) >>= fun v1023 => some (v1023)) >>= fun v1024 => some (@externtype.TABLE (v1024))) >>= fun v1025 => some (v1025)) | _, _, _ => κ3 () : Option (externtype))
  let κ1 := fun (_ : Unit) => (match externtype', «_», _' with | externtype.GLOBAL (gt), «tv*», «tu*» => ((((g0 (gt) («tv*») («tu*»)) >>= fun v1020 => some (v1020)) >>= fun v1021 => some (@externtype.GLOBAL (v1021))) >>= fun v1022 => some (v1022)) | _, _, _ => κ2 () : Option (externtype))
  let κ0 := fun (_ : Unit) => (match externtype', «_», _' with | externtype.TAG (jt), «tv*», «tu*» => ((((g2 (jt) («tv*») («tu*»)) >>= fun v1017 => some (v1017)) >>= fun v1018 => some (@externtype.TAG (v1018))) >>= fun v1019 => some (v1019)) | _, _, _ => κ1 () : Option (externtype))
  κ0 ()

theorem «ssubst_externtype».mono0 (g1 : (tabletype' : tabletype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (tabletype)) (g2 : (tagtype' : tagtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (tagtype)) (g3 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g0 : (globaltype' : globaltype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (globaltype)) => «ssubst_externtype» g0 g1 g2 g3) := by
  unfold «ssubst_externtype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_externtype».mono1 (g0 : (globaltype' : globaltype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (globaltype)) (g2 : (tagtype' : tagtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (tagtype)) (g3 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g1 : (tabletype' : tabletype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (tabletype)) => «ssubst_externtype» g0 g1 g2 g3) := by
  unfold «ssubst_externtype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_externtype».mono2 (g0 : (globaltype' : globaltype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (globaltype)) (g1 : (tabletype' : tabletype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (tabletype)) (g3 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) : monotone (fun (g2 : (tagtype' : tagtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (tagtype)) => «ssubst_externtype» g0 g1 g2 g3) := by
  unfold «ssubst_externtype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_externtype».mono3 (g0 : (globaltype' : globaltype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (globaltype)) (g1 : (tabletype' : tabletype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (tabletype)) (g2 : (tagtype' : tagtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (tagtype)) : monotone (fun (g3 : (typeuse' : typeuse) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (typeuse)) => «ssubst_externtype» g0 g1 g2 g3) := by
  unfold «ssubst_externtype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_externtype».eq : «$subst_externtype» = «ssubst_externtype» «$subst_globaltype» «$subst_tabletype» «$subst_tagtype» «$subst_typeuse» := by
  funext externtype' «_» _'
  rw [«$subst_externtype».eq_def]
  first
    | rfl
    | (simp only [«ssubst_externtype»]; done)
    | (simp only [«ssubst_externtype»]; grind)

def «csubst_externtype» : (externtype' : externtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (externtype) := «ssubst_externtype» «csubst_globaltype» «csubst_tabletype» «csubst_tagtype» «csubst_typeuse»

theorem «csubst_externtype».le : «csubst_externtype» ⊑ «$subst_externtype» := by
  show «ssubst_externtype» «csubst_globaltype» «csubst_tabletype» «csubst_tagtype» «csubst_typeuse» ⊑ «$subst_externtype»
  rw [«ssubst_externtype».eq]
  refine PartialOrder.rel_trans («ssubst_externtype».mono0 «csubst_tabletype» «csubst_tagtype» «csubst_typeuse» _ _ «csubst_globaltype».le) ?_
  refine PartialOrder.rel_trans («ssubst_externtype».mono1 «$subst_globaltype» «csubst_tagtype» «csubst_typeuse» _ _ «csubst_tabletype».le) ?_
  refine PartialOrder.rel_trans («ssubst_externtype».mono2 «$subst_globaltype» «$subst_tabletype» «csubst_typeuse» _ _ «csubst_tagtype».le) ?_
  refine PartialOrder.rel_trans («ssubst_externtype».mono3 «$subst_globaltype» «$subst_tabletype» «$subst_tagtype» _ _ «csubst_typeuse».le) ?_
  exact PartialOrder.rel_refl

def «ssubst_all_externtype» (g0 : (externtype' : externtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (externtype)) (externtype' : externtype) («_» : List (typeuse)) : Option (externtype) :=
  let κ1 := fun (_ : Unit) => (none : Option (externtype))
  let κ0 := fun (_ : Unit) => (match externtype', «_» with | xt, «tu*» => let n' := List.length («tu*»); ((((List.mapM (fun i => ((@uN.«%».ok? ((32 : Nat)) (i))) >>= fun _ => some (@typevar._IDX (@uN.«%» ((32 : Nat)) (i)))) (List.range (n'))) >>= fun v1096 => some (v1096)) >>= fun v1097 => ((if List.length («tu*») = n' then some () else none)) >>= fun _ => g0 (xt) (v1097) («tu*»)) >>= fun v1098 => some (v1098)) | _, _ => κ1 () : Option (externtype))
  κ0 ()

theorem «ssubst_all_externtype».mono0  : monotone (fun (g0 : (externtype' : externtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (externtype)) => «ssubst_all_externtype» g0) := by
  unfold «ssubst_all_externtype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_all_externtype».eq : «$subst_all_externtype» = «ssubst_all_externtype» «$subst_externtype» := by
  funext externtype' «_»
  rw [«$subst_all_externtype».eq_def]
  first
    | rfl
    | (simp only [«ssubst_all_externtype»]; done)
    | (simp only [«ssubst_all_externtype»]; grind)

def «csubst_all_externtype» : (externtype' : externtype) → («_» : List (typeuse)) → Option (externtype) := «ssubst_all_externtype» «csubst_externtype»

theorem «csubst_all_externtype».le : «csubst_all_externtype» ⊑ «$subst_all_externtype» := by
  show «ssubst_all_externtype» «csubst_externtype» ⊑ «$subst_all_externtype»
  rw [«ssubst_all_externtype».eq]
  refine PartialOrder.rel_trans («ssubst_all_externtype».mono0  _ _ «csubst_externtype».le) ?_
  exact PartialOrder.rel_refl

def «sclos_externtype» (g0 : («_» : List (deftype)) → Option (List (deftype))) (g1 : (externtype' : externtype) → («_» : List (typeuse)) → Option (externtype)) (context' : context) (externtype' : externtype) : Option (externtype) :=
  let κ1 := fun (_ : Unit) => (none : Option (externtype))
  let κ0 := fun (_ : Unit) => (match context', externtype' with | C, xt => (((g0 ((C).TYPES)) >>= fun v1618 => some (v1618)) >>= fun «dt*» => (g1 (xt) (List.map (fun dt => deftype.to_typeuse (dt)) («dt*»))) >>= fun v1619 => some (v1619)) | _, _ => κ1 () : Option (externtype))
  κ0 ()

theorem «sclos_externtype».mono0 (g1 : (externtype' : externtype) → («_» : List (typeuse)) → Option (externtype)) : monotone (fun (g0 : («_» : List (deftype)) → Option (List (deftype))) => «sclos_externtype» g0 g1) := by
  unfold «sclos_externtype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «sclos_externtype».mono1 (g0 : («_» : List (deftype)) → Option (List (deftype))) : monotone (fun (g1 : (externtype' : externtype) → («_» : List (typeuse)) → Option (externtype)) => «sclos_externtype» g0 g1) := by
  unfold «sclos_externtype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «sclos_externtype».eq : «$clos_externtype» = «sclos_externtype» «$clos_deftypes» «$subst_all_externtype» := by
  funext context' externtype'
  rw [«$clos_externtype».eq_def]
  first
    | rfl
    | (simp only [«sclos_externtype»]; done)
    | (simp only [«sclos_externtype»]; grind)

def «cclos_externtype» : (context' : context) → (externtype' : externtype) → Option (externtype) := «sclos_externtype» «cclos_deftypes» «csubst_all_externtype»

theorem «cclos_externtype».le : «cclos_externtype» ⊑ «$clos_externtype» := by
  show «sclos_externtype» «cclos_deftypes» «csubst_all_externtype» ⊑ «$clos_externtype»
  rw [«sclos_externtype».eq]
  refine PartialOrder.rel_trans («sclos_externtype».mono0 «csubst_all_externtype» _ _ «cclos_deftypes».le) ?_
  refine PartialOrder.rel_trans («sclos_externtype».mono1 «$clos_deftypes» _ _ «csubst_all_externtype».le) ?_
  exact PartialOrder.rel_refl

def «ssubst_moduletype» (g0 : (externtype' : externtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (externtype)) (moduletype' : moduletype) («_» : List (typevar)) (_' : List (typeuse)) : Option (moduletype) :=
  let κ1 := fun (_ : Unit) => (none : Option (moduletype))
  let κ0 := fun (_ : Unit) => (match moduletype', «_», _' with | moduletype.«%->%» («xt_1*») («xt_2*»), «tv*», «tu*» => ((((List.mapM (fun xt_1 => g0 (xt_1) («tv*») («tu*»)) («xt_1*»)) >>= fun v1038 => some (v1038)) >>= fun v1040 => ((List.mapM (fun xt_2 => g0 (xt_2) («tv*») («tu*»)) («xt_2*»)) >>= fun v1039 => some (v1039)) >>= fun v1041 => some (@moduletype.«%->%» (v1040) (v1041))) >>= fun v1042 => some (v1042)) | _, _, _ => κ1 () : Option (moduletype))
  κ0 ()

theorem «ssubst_moduletype».mono0  : monotone (fun (g0 : (externtype' : externtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (externtype)) => «ssubst_moduletype» g0) := by
  unfold «ssubst_moduletype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_moduletype».eq : «$subst_moduletype» = «ssubst_moduletype» «$subst_externtype» := by
  funext moduletype' «_» _'
  rw [«$subst_moduletype».eq_def]
  first
    | rfl
    | (simp only [«ssubst_moduletype»]; done)
    | (simp only [«ssubst_moduletype»]; grind)

def «csubst_moduletype» : (moduletype' : moduletype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (moduletype) := «ssubst_moduletype» «csubst_externtype»

theorem «csubst_moduletype».le : «csubst_moduletype» ⊑ «$subst_moduletype» := by
  show «ssubst_moduletype» «csubst_externtype» ⊑ «$subst_moduletype»
  rw [«ssubst_moduletype».eq]
  refine PartialOrder.rel_trans («ssubst_moduletype».mono0  _ _ «csubst_externtype».le) ?_
  exact PartialOrder.rel_refl

def «ssubst_all_moduletype» (g0 : (moduletype' : moduletype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (moduletype)) (moduletype' : moduletype) («_» : List (typeuse)) : Option (moduletype) :=
  let κ1 := fun (_ : Unit) => (none : Option (moduletype))
  let κ0 := fun (_ : Unit) => (match moduletype', «_» with | mmt, «tu*» => let n' := List.length («tu*»); ((((List.mapM (fun i => ((@uN.«%».ok? ((32 : Nat)) (i))) >>= fun _ => some (@typevar._IDX (@uN.«%» ((32 : Nat)) (i)))) (List.range (n'))) >>= fun v1103 => some (v1103)) >>= fun v1104 => ((if List.length («tu*») = n' then some () else none)) >>= fun _ => g0 (mmt) (v1104) («tu*»)) >>= fun v1105 => some (v1105)) | _, _ => κ1 () : Option (moduletype))
  κ0 ()

theorem «ssubst_all_moduletype».mono0  : monotone (fun (g0 : (moduletype' : moduletype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (moduletype)) => «ssubst_all_moduletype» g0) := by
  unfold «ssubst_all_moduletype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_all_moduletype».eq : «$subst_all_moduletype» = «ssubst_all_moduletype» «$subst_moduletype» := by
  funext moduletype' «_»
  rw [«$subst_all_moduletype».eq_def]
  first
    | rfl
    | (simp only [«ssubst_all_moduletype»]; done)
    | (simp only [«ssubst_all_moduletype»]; grind)

def «csubst_all_moduletype» : (moduletype' : moduletype) → («_» : List (typeuse)) → Option (moduletype) := «ssubst_all_moduletype» «csubst_moduletype»

theorem «csubst_all_moduletype».le : «csubst_all_moduletype» ⊑ «$subst_all_moduletype» := by
  show «ssubst_all_moduletype» «csubst_moduletype» ⊑ «$subst_all_moduletype»
  rw [«ssubst_all_moduletype».eq]
  refine PartialOrder.rel_trans («ssubst_all_moduletype».mono0  _ _ «csubst_moduletype».le) ?_
  exact PartialOrder.rel_refl

def «sclos_moduletype» (g0 : («_» : List (deftype)) → Option (List (deftype))) (g1 : (moduletype' : moduletype) → («_» : List (typeuse)) → Option (moduletype)) (context' : context) (moduletype' : moduletype) : Option (moduletype) :=
  let κ1 := fun (_ : Unit) => (none : Option (moduletype))
  let κ0 := fun (_ : Unit) => (match context', moduletype' with | C, mmt => (((g0 ((C).TYPES)) >>= fun v1620 => some (v1620)) >>= fun «dt*» => (g1 (mmt) (List.map (fun dt => deftype.to_typeuse (dt)) («dt*»))) >>= fun v1621 => some (v1621)) | _, _ => κ1 () : Option (moduletype))
  κ0 ()

theorem «sclos_moduletype».mono0 (g1 : (moduletype' : moduletype) → («_» : List (typeuse)) → Option (moduletype)) : monotone (fun (g0 : («_» : List (deftype)) → Option (List (deftype))) => «sclos_moduletype» g0 g1) := by
  unfold «sclos_moduletype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «sclos_moduletype».mono1 (g0 : («_» : List (deftype)) → Option (List (deftype))) : monotone (fun (g1 : (moduletype' : moduletype) → («_» : List (typeuse)) → Option (moduletype)) => «sclos_moduletype» g0 g1) := by
  unfold «sclos_moduletype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «sclos_moduletype».eq : «$clos_moduletype» = «sclos_moduletype» «$clos_deftypes» «$subst_all_moduletype» := by
  funext context' moduletype'
  rw [«$clos_moduletype».eq_def]
  first
    | rfl
    | (simp only [«sclos_moduletype»]; done)
    | (simp only [«sclos_moduletype»]; grind)

def «cclos_moduletype» : (context' : context) → (moduletype' : moduletype) → Option (moduletype) := «sclos_moduletype» «cclos_deftypes» «csubst_all_moduletype»

theorem «cclos_moduletype».le : «cclos_moduletype» ⊑ «$clos_moduletype» := by
  show «sclos_moduletype» «cclos_deftypes» «csubst_all_moduletype» ⊑ «$clos_moduletype»
  rw [«sclos_moduletype».eq]
  refine PartialOrder.rel_trans («sclos_moduletype».mono0 «csubst_all_moduletype» _ _ «cclos_deftypes».le) ?_
  refine PartialOrder.rel_trans («sclos_moduletype».mono1 «$clos_deftypes» _ _ «csubst_all_moduletype».le) ?_
  exact PartialOrder.rel_refl

def «ssubst_all_tagtype» (g0 : (tagtype' : tagtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (tagtype)) (tagtype' : tagtype) («_» : List (typeuse)) : Option (tagtype) :=
  let κ1 := fun (_ : Unit) => (none : Option (tagtype))
  let κ0 := fun (_ : Unit) => (match tagtype', «_» with | jt, «tu*» => let n' := List.length («tu*»); ((((List.mapM (fun i => ((@uN.«%».ok? ((32 : Nat)) (i))) >>= fun _ => some (@typevar._IDX (@uN.«%» ((32 : Nat)) (i)))) (List.range (n'))) >>= fun v1068 => some (v1068)) >>= fun v1069 => ((if List.length («tu*») = n' then some () else none)) >>= fun _ => g0 (jt) (v1069) («tu*»)) >>= fun v1070 => some (v1070)) | _, _ => κ1 () : Option (tagtype))
  κ0 ()

theorem «ssubst_all_tagtype».mono0  : monotone (fun (g0 : (tagtype' : tagtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (tagtype)) => «ssubst_all_tagtype» g0) := by
  unfold «ssubst_all_tagtype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «ssubst_all_tagtype».eq : «$subst_all_tagtype» = «ssubst_all_tagtype» «$subst_tagtype» := by
  funext tagtype' «_»
  rw [«$subst_all_tagtype».eq_def]
  first
    | rfl
    | (simp only [«ssubst_all_tagtype»]; done)
    | (simp only [«ssubst_all_tagtype»]; grind)

def «csubst_all_tagtype» : (tagtype' : tagtype) → («_» : List (typeuse)) → Option (tagtype) := «ssubst_all_tagtype» «csubst_tagtype»

theorem «csubst_all_tagtype».le : «csubst_all_tagtype» ⊑ «$subst_all_tagtype» := by
  show «ssubst_all_tagtype» «csubst_tagtype» ⊑ «$subst_all_tagtype»
  rw [«ssubst_all_tagtype».eq]
  refine PartialOrder.rel_trans («ssubst_all_tagtype».mono0  _ _ «csubst_tagtype».le) ?_
  exact PartialOrder.rel_refl

def «sclos_tagtype» (g0 : («_» : List (deftype)) → Option (List (deftype))) (g1 : (tagtype' : tagtype) → («_» : List (typeuse)) → Option (tagtype)) (context' : context) (tagtype' : tagtype) : Option (tagtype) :=
  let κ1 := fun (_ : Unit) => (none : Option (tagtype))
  let κ0 := fun (_ : Unit) => (match context', tagtype' with | C, jt => (((g0 ((C).TYPES)) >>= fun v1616 => some (v1616)) >>= fun «dt*» => (g1 (jt) (List.map (fun dt => deftype.to_typeuse (dt)) («dt*»))) >>= fun v1617 => some (v1617)) | _, _ => κ1 () : Option (tagtype))
  κ0 ()

theorem «sclos_tagtype».mono0 (g1 : (tagtype' : tagtype) → («_» : List (typeuse)) → Option (tagtype)) : monotone (fun (g0 : («_» : List (deftype)) → Option (List (deftype))) => «sclos_tagtype» g0 g1) := by
  unfold «sclos_tagtype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «sclos_tagtype».mono1 (g0 : («_» : List (deftype)) → Option (List (deftype))) : monotone (fun (g1 : (tagtype' : tagtype) → («_» : List (typeuse)) → Option (tagtype)) => «sclos_tagtype» g0 g1) := by
  unfold «sclos_tagtype»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «sclos_tagtype».eq : «$clos_tagtype» = «sclos_tagtype» «$clos_deftypes» «$subst_all_tagtype» := by
  funext context' tagtype'
  rw [«$clos_tagtype».eq_def]
  first
    | rfl
    | (simp only [«sclos_tagtype»]; done)
    | (simp only [«sclos_tagtype»]; grind)

def «cclos_tagtype» : (context' : context) → (tagtype' : tagtype) → Option (tagtype) := «sclos_tagtype» «cclos_deftypes» «csubst_all_tagtype»

theorem «cclos_tagtype».le : «cclos_tagtype» ⊑ «$clos_tagtype» := by
  show «sclos_tagtype» «cclos_deftypes» «csubst_all_tagtype» ⊑ «$clos_tagtype»
  rw [«sclos_tagtype».eq]
  refine PartialOrder.rel_trans («sclos_tagtype».mono0 «csubst_all_tagtype» _ _ «cclos_deftypes».le) ?_
  refine PartialOrder.rel_trans («sclos_tagtype».mono1 «$clos_deftypes» _ _ «csubst_all_tagtype».le) ?_
  exact PartialOrder.rel_refl

def «cdefault_» (valtype' : valtype) : Option (Option (val)) :=
  let κ7 := fun (_ : Unit) => (none : Option (Option (val)))
  let κ6 := fun (_ : Unit) => (match valtype' with | valtype.REF (none) (ht) => (some (none)) | _ => κ7 () : Option (Option (val)))
  let κ5 := fun (_ : Unit) => (match valtype' with | valtype.REF (some (null.NULL)) (ht) => (some (some (@val.«REF.NULL_ADDR»))) | _ => κ6 () : Option (Option (val)))
  let κ4 := fun (_ : Unit) => (match valtype' with | valtype.V128 => (((@uN.«%».ok? ((128 : Nat)) ((0 : Nat)))) >>= fun _ => some (some (@val.VCONST (@vectype.V128) (@uN.«%» ((128 : Nat)) ((0 : Nat)))))) | _ => κ5 () : Option (Option (val)))
  let κ3 := fun (_ : Unit) => (match valtype' with | valtype.F64 => (((((«cfzero» («$size» (Fnn.to_numtype (@Fnn.F64)))) >>= fun v8 => some (v8)) >>= fun v9 => some (@val.CONST (Fnn.to_numtype (@Fnn.F64)) (v9))) >>= fun v10 => some (some (v10))) >>= fun v11 => some (v11)) | _ => κ4 () : Option (Option (val)))
  let κ2 := fun (_ : Unit) => (match valtype' with | valtype.F32 => (((((«cfzero» («$size» (Fnn.to_numtype (@Fnn.F32)))) >>= fun v4 => some (v4)) >>= fun v5 => some (@val.CONST (Fnn.to_numtype (@Fnn.F32)) (v5))) >>= fun v6 => some (some (v6))) >>= fun v7 => some (v7)) | _ => κ3 () : Option (Option (val)))
  let κ1 := fun (_ : Unit) => (match valtype' with | valtype.I64 => (((@uN.«%».ok? ((64 : Nat)) ((0 : Nat)))) >>= fun _ => some (some (@val.CONST (Inn.to_numtype (@Inn.I64)) (@uN.«%» ((64 : Nat)) ((0 : Nat)))))) | _ => κ2 () : Option (Option (val)))
  let κ0 := fun (_ : Unit) => (match valtype' with | valtype.I32 => (((@uN.«%».ok? ((32 : Nat)) ((0 : Nat)))) >>= fun _ => some (some (@val.CONST (Inn.to_numtype (@Inn.I32)) (@uN.«%» ((32 : Nat)) ((0 : Nat)))))) | _ => κ1 () : Option (Option (val)))
  κ0 ()

theorem «cdefault_».eq : «cdefault_» = «$default_» := by
  funext valtype'
  rw [«$default_».eq_def]
  first
    | rfl
    | (simp only [«cdefault_», «cfzero».eq]; done)
    | (unfold «cdefault_»; rw [«cfzero».eq]; rfl)
    | (simp only [«cdefault_», «cfzero».eq]; grind)

def «cfree_blocktype» (blocktype' : blocktype) : free :=
  match blocktype' with
  | blocktype._RESULT («valtype?») => «$free_opt» (Option.map (fun valtype' => «cfree_valtype» (valtype')) («valtype?»))
  | blocktype._IDX (typeidx') => «$free_typeidx» (typeidx')

theorem «cfree_blocktype».eq : «cfree_blocktype» = «$free_blocktype» := by
  funext blocktype'
  rw [«$free_blocktype».eq_def]
  first
    | rfl
    | (simp only [«cfree_blocktype», «cfree_valtype».eq]; done)
    | (unfold «cfree_blocktype»; rw [«cfree_valtype».eq]; rfl)
    | (simp only [«cfree_blocktype», «cfree_valtype».eq]; grind)

def «sshift_labelidxs» (g0 : («_» : List (labelidx)) → Option (List (labelidx))) («_» : List (labelidx)) : Option (List (labelidx)) :=
  let κ3 := fun (_ : Unit) => (none : Option (List (labelidx)))
  let κ2 := fun (_ : Unit) => (match «_» with | (labelidx') :: («labelidx'*») => (((((((intToNat ((((((match labelidx' with | uN.«%» x0 => x0)) : Nat) : Int) - (((1 : Nat) : Nat) : Int)))) >>= fun v1255 => some (v1255)) >>= fun v1256 => (@uN.«%».ok? ((32 : Nat)) (v1256)) >>= fun _ => some (@uN.«%» ((32 : Nat)) (v1256))) >>= fun v1257 => some ([v1257])) >>= fun v1258 => some (v1258)) >>= fun v1259 => ((g0 («labelidx'*»)) >>= fun v1254 => some (v1254)) >>= fun v1260 => some ((List.append (v1259) (v1260)))) >>= fun v1261 => some (v1261)) | _ => κ3 () : Option (List (labelidx)))
  let κ1 := fun (_ : Unit) => (match «_» with | (uN.«%» (0)) :: («labelidx'*») => ((g0 («labelidx'*»)) >>= fun v1253 => some (v1253)) | _ => κ2 () : Option (List (labelidx)))
  let κ0 := fun (_ : Unit) => (match «_» with | [] => (some ([])) | _ => κ1 () : Option (List (labelidx)))
  κ0 ()

theorem «sshift_labelidxs».mono0  : monotone (fun (g0 : («_» : List (labelidx)) → Option (List (labelidx))) => «sshift_labelidxs» g0) := by
  unfold «sshift_labelidxs»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «sshift_labelidxs».eq : «$shift_labelidxs» = «sshift_labelidxs» «$shift_labelidxs» := by
  funext «_»
  rw [«$shift_labelidxs».eq_def]
  first
    | rfl
    | (simp only [«sshift_labelidxs»]; done)
    | (simp only [«sshift_labelidxs»]; grind)

mutual
def «fshift_labelidxs» : Nat → («_» : List (labelidx)) → Option (List (labelidx))
  | 0 => fun _ => none
  | k + 1 => «sshift_labelidxs» («fshift_labelidxs» k) 

end

def «cshift_labelidxs» : («_» : List (labelidx)) → Option (List (labelidx)) := «fshift_labelidxs» fuelF

theorem «fshift_labelidxs».le : ∀ k, («fshift_labelidxs» k ⊑ «$shift_labelidxs») := by
  intro k
  induction k with
  | zero => exact (by intro _; exact FlatOrder.rel.bot)
  | succ k ih =>
    have ih0 := ih
    refine ?_
    · show «sshift_labelidxs» («fshift_labelidxs» k) ⊑ «$shift_labelidxs»
      rw [«sshift_labelidxs».eq]
      refine PartialOrder.rel_trans («sshift_labelidxs».mono0  _ _ ih0) ?_
      exact PartialOrder.rel_refl

theorem «cshift_labelidxs».le : «cshift_labelidxs» ⊑ «$shift_labelidxs» := («fshift_labelidxs».le fuelF)

def «sfree_block» (g0 : («_» : List (instr)) → Option (free)) (g1 : (instr' : instr) → Option (free)) (g2 : («_» : List (labelidx)) → Option (List (labelidx))) («_» : List (instr)) : Option (free) :=
  let κ1 := fun (_ : Unit) => (none : Option (free))
  let κ0 := fun (_ : Unit) => (match «_» with | «instr*» => (((((List.mapM (fun instr' => g1 (instr')) («instr*»)) >>= fun v1393 => some (v1393)) >>= fun v1394 => some («$free_list» (v1394))) >>= fun v1395 => some (v1395)) >>= fun free' => (((g2 ((free').LABELS)) >>= fun v1396 => some (v1396)) >>= fun v1397 => some ({ (free') with LABELS := v1397 })) >>= fun v1398 => some (v1398)) | _ => κ1 () : Option (free))
  κ0 ()

theorem «sfree_block».mono0 (g1 : (instr' : instr) → Option (free)) (g2 : («_» : List (labelidx)) → Option (List (labelidx))) : monotone (fun (g0 : («_» : List (instr)) → Option (free)) => «sfree_block» g0 g1 g2) := by
  unfold «sfree_block»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «sfree_block».mono1 (g0 : («_» : List (instr)) → Option (free)) (g2 : («_» : List (labelidx)) → Option (List (labelidx))) : monotone (fun (g1 : (instr' : instr) → Option (free)) => «sfree_block» g0 g1 g2) := by
  unfold «sfree_block»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «sfree_block».mono2 (g0 : («_» : List (instr)) → Option (free)) (g1 : (instr' : instr) → Option (free)) : monotone (fun (g2 : («_» : List (labelidx)) → Option (List (labelidx))) => «sfree_block» g0 g1 g2) := by
  unfold «sfree_block»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «sfree_block».eq : «$free_block» = «sfree_block» «$free_block» «$free_instr» «$shift_labelidxs» := by
  funext «_»
  rw [«$free_block».eq_def]
  first
    | rfl
    | (simp only [«sfree_block»]; done)
    | (simp only [«sfree_block»]; grind)

def «sfree_instr» (g0 : («_» : List (instr)) → Option (free)) (g1 : (instr' : instr) → Option (free)) (g2 : («_» : List (labelidx)) → Option (List (labelidx))) (instr' : instr) : Option (free) :=
  let κ147 := fun (_ : Unit) => (none : Option (free))
  let κ146 := fun (_ : Unit) => (match instr' with | instr.«ATOMIC.FENCE» => (some (({ TYPES := [], FUNCS := [], GLOBALS := [], TABLES := [], MEMS := [], ELEMS := [], DATAS := [], LOCALS := [], LABELS := [], TAGS := [] } : free))) | _ => κ147 () : Option (free))
  let κ145 := fun (_ : Unit) => (match instr' with | instr.«MEMORY.ATOMIC.WAIT» (Inn') (memidx') (memarg') => (some (({ TYPES := (List.append ((«$free_numtype» (Inn.to_numtype (Inn'))).TYPES) ((«$free_memidx» (memidx')).TYPES)), FUNCS := (List.append ((«$free_numtype» (Inn.to_numtype (Inn'))).FUNCS) ((«$free_memidx» (memidx')).FUNCS)), GLOBALS := (List.append ((«$free_numtype» (Inn.to_numtype (Inn'))).GLOBALS) ((«$free_memidx» (memidx')).GLOBALS)), TABLES := (List.append ((«$free_numtype» (Inn.to_numtype (Inn'))).TABLES) ((«$free_memidx» (memidx')).TABLES)), MEMS := (List.append ((«$free_numtype» (Inn.to_numtype (Inn'))).MEMS) ((«$free_memidx» (memidx')).MEMS)), ELEMS := (List.append ((«$free_numtype» (Inn.to_numtype (Inn'))).ELEMS) ((«$free_memidx» (memidx')).ELEMS)), DATAS := (List.append ((«$free_numtype» (Inn.to_numtype (Inn'))).DATAS) ((«$free_memidx» (memidx')).DATAS)), LOCALS := (List.append ((«$free_numtype» (Inn.to_numtype (Inn'))).LOCALS) ((«$free_memidx» (memidx')).LOCALS)), LABELS := (List.append ((«$free_numtype» (Inn.to_numtype (Inn'))).LABELS) ((«$free_memidx» (memidx')).LABELS)), TAGS := (List.append ((«$free_numtype» (Inn.to_numtype (Inn'))).TAGS) ((«$free_memidx» (memidx')).TAGS)) } : free))) | _ => κ146 () : Option (free))
  let κ144 := fun (_ : Unit) => (match instr' with | instr.«MEMORY.ATOMIC.NOTIFY» (memidx') (memarg') => (some («$free_memidx» (memidx'))) | _ => κ145 () : Option (free))
  let κ143 := fun (_ : Unit) => (match instr' with | instr.«ATOMIC.CMPXCHG» (Inn') («sz?») (memidx') (memarg') => (some (({ TYPES := (List.append ((«$free_numtype» (Inn.to_numtype (Inn'))).TYPES) ((«$free_memidx» (memidx')).TYPES)), FUNCS := (List.append ((«$free_numtype» (Inn.to_numtype (Inn'))).FUNCS) ((«$free_memidx» (memidx')).FUNCS)), GLOBALS := (List.append ((«$free_numtype» (Inn.to_numtype (Inn'))).GLOBALS) ((«$free_memidx» (memidx')).GLOBALS)), TABLES := (List.append ((«$free_numtype» (Inn.to_numtype (Inn'))).TABLES) ((«$free_memidx» (memidx')).TABLES)), MEMS := (List.append ((«$free_numtype» (Inn.to_numtype (Inn'))).MEMS) ((«$free_memidx» (memidx')).MEMS)), ELEMS := (List.append ((«$free_numtype» (Inn.to_numtype (Inn'))).ELEMS) ((«$free_memidx» (memidx')).ELEMS)), DATAS := (List.append ((«$free_numtype» (Inn.to_numtype (Inn'))).DATAS) ((«$free_memidx» (memidx')).DATAS)), LOCALS := (List.append ((«$free_numtype» (Inn.to_numtype (Inn'))).LOCALS) ((«$free_memidx» (memidx')).LOCALS)), LABELS := (List.append ((«$free_numtype» (Inn.to_numtype (Inn'))).LABELS) ((«$free_memidx» (memidx')).LABELS)), TAGS := (List.append ((«$free_numtype» (Inn.to_numtype (Inn'))).TAGS) ((«$free_memidx» (memidx')).TAGS)) } : free))) | _ => κ144 () : Option (free))
  let κ142 := fun (_ : Unit) => (match instr' with | instr.«ATOMIC.RMW» (Inn') («sz?») (atomicop') (memidx') (memarg') => (some (({ TYPES := (List.append ((«$free_numtype» (Inn.to_numtype (Inn'))).TYPES) ((«$free_memidx» (memidx')).TYPES)), FUNCS := (List.append ((«$free_numtype» (Inn.to_numtype (Inn'))).FUNCS) ((«$free_memidx» (memidx')).FUNCS)), GLOBALS := (List.append ((«$free_numtype» (Inn.to_numtype (Inn'))).GLOBALS) ((«$free_memidx» (memidx')).GLOBALS)), TABLES := (List.append ((«$free_numtype» (Inn.to_numtype (Inn'))).TABLES) ((«$free_memidx» (memidx')).TABLES)), MEMS := (List.append ((«$free_numtype» (Inn.to_numtype (Inn'))).MEMS) ((«$free_memidx» (memidx')).MEMS)), ELEMS := (List.append ((«$free_numtype» (Inn.to_numtype (Inn'))).ELEMS) ((«$free_memidx» (memidx')).ELEMS)), DATAS := (List.append ((«$free_numtype» (Inn.to_numtype (Inn'))).DATAS) ((«$free_memidx» (memidx')).DATAS)), LOCALS := (List.append ((«$free_numtype» (Inn.to_numtype (Inn'))).LOCALS) ((«$free_memidx» (memidx')).LOCALS)), LABELS := (List.append ((«$free_numtype» (Inn.to_numtype (Inn'))).LABELS) ((«$free_memidx» (memidx')).LABELS)), TAGS := (List.append ((«$free_numtype» (Inn.to_numtype (Inn'))).TAGS) ((«$free_memidx» (memidx')).TAGS)) } : free))) | _ => κ143 () : Option (free))
  let κ141 := fun (_ : Unit) => (match instr' with | instr.«ATOMIC.STORE» (Inn') («sz?») (memidx') (memarg') => (some (({ TYPES := (List.append ((«$free_numtype» (Inn.to_numtype (Inn'))).TYPES) ((«$free_memidx» (memidx')).TYPES)), FUNCS := (List.append ((«$free_numtype» (Inn.to_numtype (Inn'))).FUNCS) ((«$free_memidx» (memidx')).FUNCS)), GLOBALS := (List.append ((«$free_numtype» (Inn.to_numtype (Inn'))).GLOBALS) ((«$free_memidx» (memidx')).GLOBALS)), TABLES := (List.append ((«$free_numtype» (Inn.to_numtype (Inn'))).TABLES) ((«$free_memidx» (memidx')).TABLES)), MEMS := (List.append ((«$free_numtype» (Inn.to_numtype (Inn'))).MEMS) ((«$free_memidx» (memidx')).MEMS)), ELEMS := (List.append ((«$free_numtype» (Inn.to_numtype (Inn'))).ELEMS) ((«$free_memidx» (memidx')).ELEMS)), DATAS := (List.append ((«$free_numtype» (Inn.to_numtype (Inn'))).DATAS) ((«$free_memidx» (memidx')).DATAS)), LOCALS := (List.append ((«$free_numtype» (Inn.to_numtype (Inn'))).LOCALS) ((«$free_memidx» (memidx')).LOCALS)), LABELS := (List.append ((«$free_numtype» (Inn.to_numtype (Inn'))).LABELS) ((«$free_memidx» (memidx')).LABELS)), TAGS := (List.append ((«$free_numtype» (Inn.to_numtype (Inn'))).TAGS) ((«$free_memidx» (memidx')).TAGS)) } : free))) | _ => κ142 () : Option (free))
  let κ140 := fun (_ : Unit) => (match instr' with | instr.«ATOMIC.LOAD» (Inn') («sz?») (memidx') (memarg') => (some (({ TYPES := (List.append ((«$free_numtype» (Inn.to_numtype (Inn'))).TYPES) ((«$free_memidx» (memidx')).TYPES)), FUNCS := (List.append ((«$free_numtype» (Inn.to_numtype (Inn'))).FUNCS) ((«$free_memidx» (memidx')).FUNCS)), GLOBALS := (List.append ((«$free_numtype» (Inn.to_numtype (Inn'))).GLOBALS) ((«$free_memidx» (memidx')).GLOBALS)), TABLES := (List.append ((«$free_numtype» (Inn.to_numtype (Inn'))).TABLES) ((«$free_memidx» (memidx')).TABLES)), MEMS := (List.append ((«$free_numtype» (Inn.to_numtype (Inn'))).MEMS) ((«$free_memidx» (memidx')).MEMS)), ELEMS := (List.append ((«$free_numtype» (Inn.to_numtype (Inn'))).ELEMS) ((«$free_memidx» (memidx')).ELEMS)), DATAS := (List.append ((«$free_numtype» (Inn.to_numtype (Inn'))).DATAS) ((«$free_memidx» (memidx')).DATAS)), LOCALS := (List.append ((«$free_numtype» (Inn.to_numtype (Inn'))).LOCALS) ((«$free_memidx» (memidx')).LOCALS)), LABELS := (List.append ((«$free_numtype» (Inn.to_numtype (Inn'))).LABELS) ((«$free_memidx» (memidx')).LABELS)), TAGS := (List.append ((«$free_numtype» (Inn.to_numtype (Inn'))).TAGS) ((«$free_memidx» (memidx')).TAGS)) } : free))) | _ => κ141 () : Option (free))
  let κ139 := fun (_ : Unit) => (match instr' with | instr.«DATA.DROP» (dataidx') => (some («$free_dataidx» (dataidx'))) | _ => κ140 () : Option (free))
  let κ138 := fun (_ : Unit) => (match instr' with | instr.«MEMORY.INIT» (memidx') (dataidx') => (some (({ TYPES := (List.append ((«$free_memidx» (memidx')).TYPES) ((«$free_dataidx» (dataidx')).TYPES)), FUNCS := (List.append ((«$free_memidx» (memidx')).FUNCS) ((«$free_dataidx» (dataidx')).FUNCS)), GLOBALS := (List.append ((«$free_memidx» (memidx')).GLOBALS) ((«$free_dataidx» (dataidx')).GLOBALS)), TABLES := (List.append ((«$free_memidx» (memidx')).TABLES) ((«$free_dataidx» (dataidx')).TABLES)), MEMS := (List.append ((«$free_memidx» (memidx')).MEMS) ((«$free_dataidx» (dataidx')).MEMS)), ELEMS := (List.append ((«$free_memidx» (memidx')).ELEMS) ((«$free_dataidx» (dataidx')).ELEMS)), DATAS := (List.append ((«$free_memidx» (memidx')).DATAS) ((«$free_dataidx» (dataidx')).DATAS)), LOCALS := (List.append ((«$free_memidx» (memidx')).LOCALS) ((«$free_dataidx» (dataidx')).LOCALS)), LABELS := (List.append ((«$free_memidx» (memidx')).LABELS) ((«$free_dataidx» (dataidx')).LABELS)), TAGS := (List.append ((«$free_memidx» (memidx')).TAGS) ((«$free_dataidx» (dataidx')).TAGS)) } : free))) | _ => κ139 () : Option (free))
  let κ137 := fun (_ : Unit) => (match instr' with | instr.«MEMORY.COPY» (memidx_1) (memidx_2) => (some (({ TYPES := (List.append ((«$free_memidx» (memidx_1)).TYPES) ((«$free_memidx» (memidx_2)).TYPES)), FUNCS := (List.append ((«$free_memidx» (memidx_1)).FUNCS) ((«$free_memidx» (memidx_2)).FUNCS)), GLOBALS := (List.append ((«$free_memidx» (memidx_1)).GLOBALS) ((«$free_memidx» (memidx_2)).GLOBALS)), TABLES := (List.append ((«$free_memidx» (memidx_1)).TABLES) ((«$free_memidx» (memidx_2)).TABLES)), MEMS := (List.append ((«$free_memidx» (memidx_1)).MEMS) ((«$free_memidx» (memidx_2)).MEMS)), ELEMS := (List.append ((«$free_memidx» (memidx_1)).ELEMS) ((«$free_memidx» (memidx_2)).ELEMS)), DATAS := (List.append ((«$free_memidx» (memidx_1)).DATAS) ((«$free_memidx» (memidx_2)).DATAS)), LOCALS := (List.append ((«$free_memidx» (memidx_1)).LOCALS) ((«$free_memidx» (memidx_2)).LOCALS)), LABELS := (List.append ((«$free_memidx» (memidx_1)).LABELS) ((«$free_memidx» (memidx_2)).LABELS)), TAGS := (List.append ((«$free_memidx» (memidx_1)).TAGS) ((«$free_memidx» (memidx_2)).TAGS)) } : free))) | _ => κ138 () : Option (free))
  let κ136 := fun (_ : Unit) => (match instr' with | instr.«MEMORY.FILL» (memidx') => (some («$free_memidx» (memidx'))) | _ => κ137 () : Option (free))
  let κ135 := fun (_ : Unit) => (match instr' with | instr.«MEMORY.GROW» (memidx') => (some («$free_memidx» (memidx'))) | _ => κ136 () : Option (free))
  let κ134 := fun (_ : Unit) => (match instr' with | instr.«MEMORY.SIZE» (memidx') => (some («$free_memidx» (memidx'))) | _ => κ135 () : Option (free))
  let κ133 := fun (_ : Unit) => (match instr' with | instr.VSTORE_LANE (vectype') (sz') (memidx') (memarg') (laneidx') => (some (({ TYPES := (List.append ((«$free_vectype» (vectype')).TYPES) ((«$free_memidx» (memidx')).TYPES)), FUNCS := (List.append ((«$free_vectype» (vectype')).FUNCS) ((«$free_memidx» (memidx')).FUNCS)), GLOBALS := (List.append ((«$free_vectype» (vectype')).GLOBALS) ((«$free_memidx» (memidx')).GLOBALS)), TABLES := (List.append ((«$free_vectype» (vectype')).TABLES) ((«$free_memidx» (memidx')).TABLES)), MEMS := (List.append ((«$free_vectype» (vectype')).MEMS) ((«$free_memidx» (memidx')).MEMS)), ELEMS := (List.append ((«$free_vectype» (vectype')).ELEMS) ((«$free_memidx» (memidx')).ELEMS)), DATAS := (List.append ((«$free_vectype» (vectype')).DATAS) ((«$free_memidx» (memidx')).DATAS)), LOCALS := (List.append ((«$free_vectype» (vectype')).LOCALS) ((«$free_memidx» (memidx')).LOCALS)), LABELS := (List.append ((«$free_vectype» (vectype')).LABELS) ((«$free_memidx» (memidx')).LABELS)), TAGS := (List.append ((«$free_vectype» (vectype')).TAGS) ((«$free_memidx» (memidx')).TAGS)) } : free))) | _ => κ134 () : Option (free))
  let κ132 := fun (_ : Unit) => (match instr' with | instr.VSTORE (vectype') (memidx') (memarg') => (some (({ TYPES := (List.append ((«$free_vectype» (vectype')).TYPES) ((«$free_memidx» (memidx')).TYPES)), FUNCS := (List.append ((«$free_vectype» (vectype')).FUNCS) ((«$free_memidx» (memidx')).FUNCS)), GLOBALS := (List.append ((«$free_vectype» (vectype')).GLOBALS) ((«$free_memidx» (memidx')).GLOBALS)), TABLES := (List.append ((«$free_vectype» (vectype')).TABLES) ((«$free_memidx» (memidx')).TABLES)), MEMS := (List.append ((«$free_vectype» (vectype')).MEMS) ((«$free_memidx» (memidx')).MEMS)), ELEMS := (List.append ((«$free_vectype» (vectype')).ELEMS) ((«$free_memidx» (memidx')).ELEMS)), DATAS := (List.append ((«$free_vectype» (vectype')).DATAS) ((«$free_memidx» (memidx')).DATAS)), LOCALS := (List.append ((«$free_vectype» (vectype')).LOCALS) ((«$free_memidx» (memidx')).LOCALS)), LABELS := (List.append ((«$free_vectype» (vectype')).LABELS) ((«$free_memidx» (memidx')).LABELS)), TAGS := (List.append ((«$free_vectype» (vectype')).TAGS) ((«$free_memidx» (memidx')).TAGS)) } : free))) | _ => κ133 () : Option (free))
  let κ131 := fun (_ : Unit) => (match instr' with | instr.VLOAD_LANE (vectype') (sz') (memidx') (memarg') (laneidx') => (some (({ TYPES := (List.append ((«$free_vectype» (vectype')).TYPES) ((«$free_memidx» (memidx')).TYPES)), FUNCS := (List.append ((«$free_vectype» (vectype')).FUNCS) ((«$free_memidx» (memidx')).FUNCS)), GLOBALS := (List.append ((«$free_vectype» (vectype')).GLOBALS) ((«$free_memidx» (memidx')).GLOBALS)), TABLES := (List.append ((«$free_vectype» (vectype')).TABLES) ((«$free_memidx» (memidx')).TABLES)), MEMS := (List.append ((«$free_vectype» (vectype')).MEMS) ((«$free_memidx» (memidx')).MEMS)), ELEMS := (List.append ((«$free_vectype» (vectype')).ELEMS) ((«$free_memidx» (memidx')).ELEMS)), DATAS := (List.append ((«$free_vectype» (vectype')).DATAS) ((«$free_memidx» (memidx')).DATAS)), LOCALS := (List.append ((«$free_vectype» (vectype')).LOCALS) ((«$free_memidx» (memidx')).LOCALS)), LABELS := (List.append ((«$free_vectype» (vectype')).LABELS) ((«$free_memidx» (memidx')).LABELS)), TAGS := (List.append ((«$free_vectype» (vectype')).TAGS) ((«$free_memidx» (memidx')).TAGS)) } : free))) | _ => κ132 () : Option (free))
  let κ130 := fun (_ : Unit) => (match instr' with | instr.VLOAD (vectype.V128) («vloadop?») (memidx') (memarg') => (some (({ TYPES := (List.append ((«$free_vectype» (@vectype.V128)).TYPES) ((«$free_memidx» (memidx')).TYPES)), FUNCS := (List.append ((«$free_vectype» (@vectype.V128)).FUNCS) ((«$free_memidx» (memidx')).FUNCS)), GLOBALS := (List.append ((«$free_vectype» (@vectype.V128)).GLOBALS) ((«$free_memidx» (memidx')).GLOBALS)), TABLES := (List.append ((«$free_vectype» (@vectype.V128)).TABLES) ((«$free_memidx» (memidx')).TABLES)), MEMS := (List.append ((«$free_vectype» (@vectype.V128)).MEMS) ((«$free_memidx» (memidx')).MEMS)), ELEMS := (List.append ((«$free_vectype» (@vectype.V128)).ELEMS) ((«$free_memidx» (memidx')).ELEMS)), DATAS := (List.append ((«$free_vectype» (@vectype.V128)).DATAS) ((«$free_memidx» (memidx')).DATAS)), LOCALS := (List.append ((«$free_vectype» (@vectype.V128)).LOCALS) ((«$free_memidx» (memidx')).LOCALS)), LABELS := (List.append ((«$free_vectype» (@vectype.V128)).LABELS) ((«$free_memidx» (memidx')).LABELS)), TAGS := (List.append ((«$free_vectype» (@vectype.V128)).TAGS) ((«$free_memidx» (memidx')).TAGS)) } : free))) | _ => κ131 () : Option (free))
  let κ129 := fun (_ : Unit) => (match instr' with | instr.STORE (numtype.F64) («storeop?») (memidx') (memarg') => (some (({ TYPES := (List.append ((«$free_numtype» (@numtype.F64)).TYPES) ((«$free_memidx» (memidx')).TYPES)), FUNCS := (List.append ((«$free_numtype» (@numtype.F64)).FUNCS) ((«$free_memidx» (memidx')).FUNCS)), GLOBALS := (List.append ((«$free_numtype» (@numtype.F64)).GLOBALS) ((«$free_memidx» (memidx')).GLOBALS)), TABLES := (List.append ((«$free_numtype» (@numtype.F64)).TABLES) ((«$free_memidx» (memidx')).TABLES)), MEMS := (List.append ((«$free_numtype» (@numtype.F64)).MEMS) ((«$free_memidx» (memidx')).MEMS)), ELEMS := (List.append ((«$free_numtype» (@numtype.F64)).ELEMS) ((«$free_memidx» (memidx')).ELEMS)), DATAS := (List.append ((«$free_numtype» (@numtype.F64)).DATAS) ((«$free_memidx» (memidx')).DATAS)), LOCALS := (List.append ((«$free_numtype» (@numtype.F64)).LOCALS) ((«$free_memidx» (memidx')).LOCALS)), LABELS := (List.append ((«$free_numtype» (@numtype.F64)).LABELS) ((«$free_memidx» (memidx')).LABELS)), TAGS := (List.append ((«$free_numtype» (@numtype.F64)).TAGS) ((«$free_memidx» (memidx')).TAGS)) } : free))) | _ => κ130 () : Option (free))
  let κ128 := fun (_ : Unit) => (match instr' with | instr.STORE (numtype.F32) («storeop?») (memidx') (memarg') => (some (({ TYPES := (List.append ((«$free_numtype» (@numtype.F32)).TYPES) ((«$free_memidx» (memidx')).TYPES)), FUNCS := (List.append ((«$free_numtype» (@numtype.F32)).FUNCS) ((«$free_memidx» (memidx')).FUNCS)), GLOBALS := (List.append ((«$free_numtype» (@numtype.F32)).GLOBALS) ((«$free_memidx» (memidx')).GLOBALS)), TABLES := (List.append ((«$free_numtype» (@numtype.F32)).TABLES) ((«$free_memidx» (memidx')).TABLES)), MEMS := (List.append ((«$free_numtype» (@numtype.F32)).MEMS) ((«$free_memidx» (memidx')).MEMS)), ELEMS := (List.append ((«$free_numtype» (@numtype.F32)).ELEMS) ((«$free_memidx» (memidx')).ELEMS)), DATAS := (List.append ((«$free_numtype» (@numtype.F32)).DATAS) ((«$free_memidx» (memidx')).DATAS)), LOCALS := (List.append ((«$free_numtype» (@numtype.F32)).LOCALS) ((«$free_memidx» (memidx')).LOCALS)), LABELS := (List.append ((«$free_numtype» (@numtype.F32)).LABELS) ((«$free_memidx» (memidx')).LABELS)), TAGS := (List.append ((«$free_numtype» (@numtype.F32)).TAGS) ((«$free_memidx» (memidx')).TAGS)) } : free))) | _ => κ129 () : Option (free))
  let κ127 := fun (_ : Unit) => (match instr' with | instr.STORE (numtype.I64) («storeop?») (memidx') (memarg') => (some (({ TYPES := (List.append ((«$free_numtype» (@numtype.I64)).TYPES) ((«$free_memidx» (memidx')).TYPES)), FUNCS := (List.append ((«$free_numtype» (@numtype.I64)).FUNCS) ((«$free_memidx» (memidx')).FUNCS)), GLOBALS := (List.append ((«$free_numtype» (@numtype.I64)).GLOBALS) ((«$free_memidx» (memidx')).GLOBALS)), TABLES := (List.append ((«$free_numtype» (@numtype.I64)).TABLES) ((«$free_memidx» (memidx')).TABLES)), MEMS := (List.append ((«$free_numtype» (@numtype.I64)).MEMS) ((«$free_memidx» (memidx')).MEMS)), ELEMS := (List.append ((«$free_numtype» (@numtype.I64)).ELEMS) ((«$free_memidx» (memidx')).ELEMS)), DATAS := (List.append ((«$free_numtype» (@numtype.I64)).DATAS) ((«$free_memidx» (memidx')).DATAS)), LOCALS := (List.append ((«$free_numtype» (@numtype.I64)).LOCALS) ((«$free_memidx» (memidx')).LOCALS)), LABELS := (List.append ((«$free_numtype» (@numtype.I64)).LABELS) ((«$free_memidx» (memidx')).LABELS)), TAGS := (List.append ((«$free_numtype» (@numtype.I64)).TAGS) ((«$free_memidx» (memidx')).TAGS)) } : free))) | _ => κ128 () : Option (free))
  let κ126 := fun (_ : Unit) => (match instr' with | instr.STORE (numtype.I32) («storeop?») (memidx') (memarg') => (some (({ TYPES := (List.append ((«$free_numtype» (@numtype.I32)).TYPES) ((«$free_memidx» (memidx')).TYPES)), FUNCS := (List.append ((«$free_numtype» (@numtype.I32)).FUNCS) ((«$free_memidx» (memidx')).FUNCS)), GLOBALS := (List.append ((«$free_numtype» (@numtype.I32)).GLOBALS) ((«$free_memidx» (memidx')).GLOBALS)), TABLES := (List.append ((«$free_numtype» (@numtype.I32)).TABLES) ((«$free_memidx» (memidx')).TABLES)), MEMS := (List.append ((«$free_numtype» (@numtype.I32)).MEMS) ((«$free_memidx» (memidx')).MEMS)), ELEMS := (List.append ((«$free_numtype» (@numtype.I32)).ELEMS) ((«$free_memidx» (memidx')).ELEMS)), DATAS := (List.append ((«$free_numtype» (@numtype.I32)).DATAS) ((«$free_memidx» (memidx')).DATAS)), LOCALS := (List.append ((«$free_numtype» (@numtype.I32)).LOCALS) ((«$free_memidx» (memidx')).LOCALS)), LABELS := (List.append ((«$free_numtype» (@numtype.I32)).LABELS) ((«$free_memidx» (memidx')).LABELS)), TAGS := (List.append ((«$free_numtype» (@numtype.I32)).TAGS) ((«$free_memidx» (memidx')).TAGS)) } : free))) | _ => κ127 () : Option (free))
  let κ125 := fun (_ : Unit) => (match instr' with | instr.LOAD (numtype.F64) («loadop?») (memidx') (memarg') => (some (({ TYPES := (List.append ((«$free_numtype» (@numtype.F64)).TYPES) ((«$free_memidx» (memidx')).TYPES)), FUNCS := (List.append ((«$free_numtype» (@numtype.F64)).FUNCS) ((«$free_memidx» (memidx')).FUNCS)), GLOBALS := (List.append ((«$free_numtype» (@numtype.F64)).GLOBALS) ((«$free_memidx» (memidx')).GLOBALS)), TABLES := (List.append ((«$free_numtype» (@numtype.F64)).TABLES) ((«$free_memidx» (memidx')).TABLES)), MEMS := (List.append ((«$free_numtype» (@numtype.F64)).MEMS) ((«$free_memidx» (memidx')).MEMS)), ELEMS := (List.append ((«$free_numtype» (@numtype.F64)).ELEMS) ((«$free_memidx» (memidx')).ELEMS)), DATAS := (List.append ((«$free_numtype» (@numtype.F64)).DATAS) ((«$free_memidx» (memidx')).DATAS)), LOCALS := (List.append ((«$free_numtype» (@numtype.F64)).LOCALS) ((«$free_memidx» (memidx')).LOCALS)), LABELS := (List.append ((«$free_numtype» (@numtype.F64)).LABELS) ((«$free_memidx» (memidx')).LABELS)), TAGS := (List.append ((«$free_numtype» (@numtype.F64)).TAGS) ((«$free_memidx» (memidx')).TAGS)) } : free))) | _ => κ126 () : Option (free))
  let κ124 := fun (_ : Unit) => (match instr' with | instr.LOAD (numtype.F32) («loadop?») (memidx') (memarg') => (some (({ TYPES := (List.append ((«$free_numtype» (@numtype.F32)).TYPES) ((«$free_memidx» (memidx')).TYPES)), FUNCS := (List.append ((«$free_numtype» (@numtype.F32)).FUNCS) ((«$free_memidx» (memidx')).FUNCS)), GLOBALS := (List.append ((«$free_numtype» (@numtype.F32)).GLOBALS) ((«$free_memidx» (memidx')).GLOBALS)), TABLES := (List.append ((«$free_numtype» (@numtype.F32)).TABLES) ((«$free_memidx» (memidx')).TABLES)), MEMS := (List.append ((«$free_numtype» (@numtype.F32)).MEMS) ((«$free_memidx» (memidx')).MEMS)), ELEMS := (List.append ((«$free_numtype» (@numtype.F32)).ELEMS) ((«$free_memidx» (memidx')).ELEMS)), DATAS := (List.append ((«$free_numtype» (@numtype.F32)).DATAS) ((«$free_memidx» (memidx')).DATAS)), LOCALS := (List.append ((«$free_numtype» (@numtype.F32)).LOCALS) ((«$free_memidx» (memidx')).LOCALS)), LABELS := (List.append ((«$free_numtype» (@numtype.F32)).LABELS) ((«$free_memidx» (memidx')).LABELS)), TAGS := (List.append ((«$free_numtype» (@numtype.F32)).TAGS) ((«$free_memidx» (memidx')).TAGS)) } : free))) | _ => κ125 () : Option (free))
  let κ123 := fun (_ : Unit) => (match instr' with | instr.LOAD (numtype.I64) («loadop?») (memidx') (memarg') => (some (({ TYPES := (List.append ((«$free_numtype» (@numtype.I64)).TYPES) ((«$free_memidx» (memidx')).TYPES)), FUNCS := (List.append ((«$free_numtype» (@numtype.I64)).FUNCS) ((«$free_memidx» (memidx')).FUNCS)), GLOBALS := (List.append ((«$free_numtype» (@numtype.I64)).GLOBALS) ((«$free_memidx» (memidx')).GLOBALS)), TABLES := (List.append ((«$free_numtype» (@numtype.I64)).TABLES) ((«$free_memidx» (memidx')).TABLES)), MEMS := (List.append ((«$free_numtype» (@numtype.I64)).MEMS) ((«$free_memidx» (memidx')).MEMS)), ELEMS := (List.append ((«$free_numtype» (@numtype.I64)).ELEMS) ((«$free_memidx» (memidx')).ELEMS)), DATAS := (List.append ((«$free_numtype» (@numtype.I64)).DATAS) ((«$free_memidx» (memidx')).DATAS)), LOCALS := (List.append ((«$free_numtype» (@numtype.I64)).LOCALS) ((«$free_memidx» (memidx')).LOCALS)), LABELS := (List.append ((«$free_numtype» (@numtype.I64)).LABELS) ((«$free_memidx» (memidx')).LABELS)), TAGS := (List.append ((«$free_numtype» (@numtype.I64)).TAGS) ((«$free_memidx» (memidx')).TAGS)) } : free))) | _ => κ124 () : Option (free))
  let κ122 := fun (_ : Unit) => (match instr' with | instr.LOAD (numtype.I32) («loadop?») (memidx') (memarg') => (some (({ TYPES := (List.append ((«$free_numtype» (@numtype.I32)).TYPES) ((«$free_memidx» (memidx')).TYPES)), FUNCS := (List.append ((«$free_numtype» (@numtype.I32)).FUNCS) ((«$free_memidx» (memidx')).FUNCS)), GLOBALS := (List.append ((«$free_numtype» (@numtype.I32)).GLOBALS) ((«$free_memidx» (memidx')).GLOBALS)), TABLES := (List.append ((«$free_numtype» (@numtype.I32)).TABLES) ((«$free_memidx» (memidx')).TABLES)), MEMS := (List.append ((«$free_numtype» (@numtype.I32)).MEMS) ((«$free_memidx» (memidx')).MEMS)), ELEMS := (List.append ((«$free_numtype» (@numtype.I32)).ELEMS) ((«$free_memidx» (memidx')).ELEMS)), DATAS := (List.append ((«$free_numtype» (@numtype.I32)).DATAS) ((«$free_memidx» (memidx')).DATAS)), LOCALS := (List.append ((«$free_numtype» (@numtype.I32)).LOCALS) ((«$free_memidx» (memidx')).LOCALS)), LABELS := (List.append ((«$free_numtype» (@numtype.I32)).LABELS) ((«$free_memidx» (memidx')).LABELS)), TAGS := (List.append ((«$free_numtype» (@numtype.I32)).TAGS) ((«$free_memidx» (memidx')).TAGS)) } : free))) | _ => κ123 () : Option (free))
  let κ121 := fun (_ : Unit) => (match instr' with | instr.«ELEM.DROP» (elemidx') => (some («$free_elemidx» (elemidx'))) | _ => κ122 () : Option (free))
  let κ120 := fun (_ : Unit) => (match instr' with | instr.«TABLE.INIT» (tableidx') (elemidx') => (some (({ TYPES := (List.append ((«$free_tableidx» (tableidx')).TYPES) ((«$free_elemidx» (elemidx')).TYPES)), FUNCS := (List.append ((«$free_tableidx» (tableidx')).FUNCS) ((«$free_elemidx» (elemidx')).FUNCS)), GLOBALS := (List.append ((«$free_tableidx» (tableidx')).GLOBALS) ((«$free_elemidx» (elemidx')).GLOBALS)), TABLES := (List.append ((«$free_tableidx» (tableidx')).TABLES) ((«$free_elemidx» (elemidx')).TABLES)), MEMS := (List.append ((«$free_tableidx» (tableidx')).MEMS) ((«$free_elemidx» (elemidx')).MEMS)), ELEMS := (List.append ((«$free_tableidx» (tableidx')).ELEMS) ((«$free_elemidx» (elemidx')).ELEMS)), DATAS := (List.append ((«$free_tableidx» (tableidx')).DATAS) ((«$free_elemidx» (elemidx')).DATAS)), LOCALS := (List.append ((«$free_tableidx» (tableidx')).LOCALS) ((«$free_elemidx» (elemidx')).LOCALS)), LABELS := (List.append ((«$free_tableidx» (tableidx')).LABELS) ((«$free_elemidx» (elemidx')).LABELS)), TAGS := (List.append ((«$free_tableidx» (tableidx')).TAGS) ((«$free_elemidx» (elemidx')).TAGS)) } : free))) | _ => κ121 () : Option (free))
  let κ119 := fun (_ : Unit) => (match instr' with | instr.«TABLE.COPY» (tableidx_1) (tableidx_2) => (some (({ TYPES := (List.append ((«$free_tableidx» (tableidx_1)).TYPES) ((«$free_tableidx» (tableidx_2)).TYPES)), FUNCS := (List.append ((«$free_tableidx» (tableidx_1)).FUNCS) ((«$free_tableidx» (tableidx_2)).FUNCS)), GLOBALS := (List.append ((«$free_tableidx» (tableidx_1)).GLOBALS) ((«$free_tableidx» (tableidx_2)).GLOBALS)), TABLES := (List.append ((«$free_tableidx» (tableidx_1)).TABLES) ((«$free_tableidx» (tableidx_2)).TABLES)), MEMS := (List.append ((«$free_tableidx» (tableidx_1)).MEMS) ((«$free_tableidx» (tableidx_2)).MEMS)), ELEMS := (List.append ((«$free_tableidx» (tableidx_1)).ELEMS) ((«$free_tableidx» (tableidx_2)).ELEMS)), DATAS := (List.append ((«$free_tableidx» (tableidx_1)).DATAS) ((«$free_tableidx» (tableidx_2)).DATAS)), LOCALS := (List.append ((«$free_tableidx» (tableidx_1)).LOCALS) ((«$free_tableidx» (tableidx_2)).LOCALS)), LABELS := (List.append ((«$free_tableidx» (tableidx_1)).LABELS) ((«$free_tableidx» (tableidx_2)).LABELS)), TAGS := (List.append ((«$free_tableidx» (tableidx_1)).TAGS) ((«$free_tableidx» (tableidx_2)).TAGS)) } : free))) | _ => κ120 () : Option (free))
  let κ118 := fun (_ : Unit) => (match instr' with | instr.«TABLE.FILL» (tableidx') => (some («$free_tableidx» (tableidx'))) | _ => κ119 () : Option (free))
  let κ117 := fun (_ : Unit) => (match instr' with | instr.«TABLE.GROW» (tableidx') => (some («$free_tableidx» (tableidx'))) | _ => κ118 () : Option (free))
  let κ116 := fun (_ : Unit) => (match instr' with | instr.«TABLE.SIZE» (tableidx') => (some («$free_tableidx» (tableidx'))) | _ => κ117 () : Option (free))
  let κ115 := fun (_ : Unit) => (match instr' with | instr.«TABLE.SET» (tableidx') => (some («$free_tableidx» (tableidx'))) | _ => κ116 () : Option (free))
  let κ114 := fun (_ : Unit) => (match instr' with | instr.«TABLE.GET» (tableidx') => (some («$free_tableidx» (tableidx'))) | _ => κ115 () : Option (free))
  let κ113 := fun (_ : Unit) => (match instr' with | instr.«GLOBAL.SET» (globalidx') => (some («$free_globalidx» (globalidx'))) | _ => κ114 () : Option (free))
  let κ112 := fun (_ : Unit) => (match instr' with | instr.«GLOBAL.GET» (globalidx') => (some («$free_globalidx» (globalidx'))) | _ => κ113 () : Option (free))
  let κ111 := fun (_ : Unit) => (match instr' with | instr.«LOCAL.TEE» (localidx') => (some («$free_localidx» (localidx'))) | _ => κ112 () : Option (free))
  let κ110 := fun (_ : Unit) => (match instr' with | instr.«LOCAL.SET» (localidx') => (some («$free_localidx» (localidx'))) | _ => κ111 () : Option (free))
  let κ109 := fun (_ : Unit) => (match instr' with | instr.«LOCAL.GET» (localidx') => (some («$free_localidx» (localidx'))) | _ => κ110 () : Option (free))
  let κ108 := fun (_ : Unit) => (match instr' with | instr.«ANY.CONVERT_EXTERN» => (some (({ TYPES := [], FUNCS := [], GLOBALS := [], TABLES := [], MEMS := [], ELEMS := [], DATAS := [], LOCALS := [], LABELS := [], TAGS := [] } : free))) | _ => κ109 () : Option (free))
  let κ107 := fun (_ : Unit) => (match instr' with | instr.«EXTERN.CONVERT_ANY» => (some (({ TYPES := [], FUNCS := [], GLOBALS := [], TABLES := [], MEMS := [], ELEMS := [], DATAS := [], LOCALS := [], LABELS := [], TAGS := [] } : free))) | _ => κ108 () : Option (free))
  let κ106 := fun (_ : Unit) => (match instr' with | instr.«ARRAY.INIT_ELEM» (typeidx') (elemidx') => (some (({ TYPES := (List.append ((«$free_typeidx» (typeidx')).TYPES) ((«$free_elemidx» (elemidx')).TYPES)), FUNCS := (List.append ((«$free_typeidx» (typeidx')).FUNCS) ((«$free_elemidx» (elemidx')).FUNCS)), GLOBALS := (List.append ((«$free_typeidx» (typeidx')).GLOBALS) ((«$free_elemidx» (elemidx')).GLOBALS)), TABLES := (List.append ((«$free_typeidx» (typeidx')).TABLES) ((«$free_elemidx» (elemidx')).TABLES)), MEMS := (List.append ((«$free_typeidx» (typeidx')).MEMS) ((«$free_elemidx» (elemidx')).MEMS)), ELEMS := (List.append ((«$free_typeidx» (typeidx')).ELEMS) ((«$free_elemidx» (elemidx')).ELEMS)), DATAS := (List.append ((«$free_typeidx» (typeidx')).DATAS) ((«$free_elemidx» (elemidx')).DATAS)), LOCALS := (List.append ((«$free_typeidx» (typeidx')).LOCALS) ((«$free_elemidx» (elemidx')).LOCALS)), LABELS := (List.append ((«$free_typeidx» (typeidx')).LABELS) ((«$free_elemidx» (elemidx')).LABELS)), TAGS := (List.append ((«$free_typeidx» (typeidx')).TAGS) ((«$free_elemidx» (elemidx')).TAGS)) } : free))) | _ => κ107 () : Option (free))
  let κ105 := fun (_ : Unit) => (match instr' with | instr.«ARRAY.INIT_DATA» (typeidx') (dataidx') => (some (({ TYPES := (List.append ((«$free_typeidx» (typeidx')).TYPES) ((«$free_dataidx» (dataidx')).TYPES)), FUNCS := (List.append ((«$free_typeidx» (typeidx')).FUNCS) ((«$free_dataidx» (dataidx')).FUNCS)), GLOBALS := (List.append ((«$free_typeidx» (typeidx')).GLOBALS) ((«$free_dataidx» (dataidx')).GLOBALS)), TABLES := (List.append ((«$free_typeidx» (typeidx')).TABLES) ((«$free_dataidx» (dataidx')).TABLES)), MEMS := (List.append ((«$free_typeidx» (typeidx')).MEMS) ((«$free_dataidx» (dataidx')).MEMS)), ELEMS := (List.append ((«$free_typeidx» (typeidx')).ELEMS) ((«$free_dataidx» (dataidx')).ELEMS)), DATAS := (List.append ((«$free_typeidx» (typeidx')).DATAS) ((«$free_dataidx» (dataidx')).DATAS)), LOCALS := (List.append ((«$free_typeidx» (typeidx')).LOCALS) ((«$free_dataidx» (dataidx')).LOCALS)), LABELS := (List.append ((«$free_typeidx» (typeidx')).LABELS) ((«$free_dataidx» (dataidx')).LABELS)), TAGS := (List.append ((«$free_typeidx» (typeidx')).TAGS) ((«$free_dataidx» (dataidx')).TAGS)) } : free))) | _ => κ106 () : Option (free))
  let κ104 := fun (_ : Unit) => (match instr' with | instr.«ARRAY.COPY» (typeidx_1) (typeidx_2) => (some (({ TYPES := (List.append ((«$free_typeidx» (typeidx_1)).TYPES) ((«$free_typeidx» (typeidx_2)).TYPES)), FUNCS := (List.append ((«$free_typeidx» (typeidx_1)).FUNCS) ((«$free_typeidx» (typeidx_2)).FUNCS)), GLOBALS := (List.append ((«$free_typeidx» (typeidx_1)).GLOBALS) ((«$free_typeidx» (typeidx_2)).GLOBALS)), TABLES := (List.append ((«$free_typeidx» (typeidx_1)).TABLES) ((«$free_typeidx» (typeidx_2)).TABLES)), MEMS := (List.append ((«$free_typeidx» (typeidx_1)).MEMS) ((«$free_typeidx» (typeidx_2)).MEMS)), ELEMS := (List.append ((«$free_typeidx» (typeidx_1)).ELEMS) ((«$free_typeidx» (typeidx_2)).ELEMS)), DATAS := (List.append ((«$free_typeidx» (typeidx_1)).DATAS) ((«$free_typeidx» (typeidx_2)).DATAS)), LOCALS := (List.append ((«$free_typeidx» (typeidx_1)).LOCALS) ((«$free_typeidx» (typeidx_2)).LOCALS)), LABELS := (List.append ((«$free_typeidx» (typeidx_1)).LABELS) ((«$free_typeidx» (typeidx_2)).LABELS)), TAGS := (List.append ((«$free_typeidx» (typeidx_1)).TAGS) ((«$free_typeidx» (typeidx_2)).TAGS)) } : free))) | _ => κ105 () : Option (free))
  let κ103 := fun (_ : Unit) => (match instr' with | instr.«ARRAY.FILL» (typeidx') => (some («$free_typeidx» (typeidx'))) | _ => κ104 () : Option (free))
  let κ102 := fun (_ : Unit) => (match instr' with | instr.«ARRAY.LEN» => (some (({ TYPES := [], FUNCS := [], GLOBALS := [], TABLES := [], MEMS := [], ELEMS := [], DATAS := [], LOCALS := [], LABELS := [], TAGS := [] } : free))) | _ => κ103 () : Option (free))
  let κ101 := fun (_ : Unit) => (match instr' with | instr.«ARRAY.SET» (typeidx') => (some («$free_typeidx» (typeidx'))) | _ => κ102 () : Option (free))
  let κ100 := fun (_ : Unit) => (match instr' with | instr.«ARRAY.GET» («sx?») (typeidx') => (some («$free_typeidx» (typeidx'))) | _ => κ101 () : Option (free))
  let κ99 := fun (_ : Unit) => (match instr' with | instr.«ARRAY.NEW_ELEM» (typeidx') (elemidx') => (some (({ TYPES := (List.append ((«$free_typeidx» (typeidx')).TYPES) ((«$free_elemidx» (elemidx')).TYPES)), FUNCS := (List.append ((«$free_typeidx» (typeidx')).FUNCS) ((«$free_elemidx» (elemidx')).FUNCS)), GLOBALS := (List.append ((«$free_typeidx» (typeidx')).GLOBALS) ((«$free_elemidx» (elemidx')).GLOBALS)), TABLES := (List.append ((«$free_typeidx» (typeidx')).TABLES) ((«$free_elemidx» (elemidx')).TABLES)), MEMS := (List.append ((«$free_typeidx» (typeidx')).MEMS) ((«$free_elemidx» (elemidx')).MEMS)), ELEMS := (List.append ((«$free_typeidx» (typeidx')).ELEMS) ((«$free_elemidx» (elemidx')).ELEMS)), DATAS := (List.append ((«$free_typeidx» (typeidx')).DATAS) ((«$free_elemidx» (elemidx')).DATAS)), LOCALS := (List.append ((«$free_typeidx» (typeidx')).LOCALS) ((«$free_elemidx» (elemidx')).LOCALS)), LABELS := (List.append ((«$free_typeidx» (typeidx')).LABELS) ((«$free_elemidx» (elemidx')).LABELS)), TAGS := (List.append ((«$free_typeidx» (typeidx')).TAGS) ((«$free_elemidx» (elemidx')).TAGS)) } : free))) | _ => κ100 () : Option (free))
  let κ98 := fun (_ : Unit) => (match instr' with | instr.«ARRAY.NEW_DATA» (typeidx') (dataidx') => (some (({ TYPES := (List.append ((«$free_typeidx» (typeidx')).TYPES) ((«$free_dataidx» (dataidx')).TYPES)), FUNCS := (List.append ((«$free_typeidx» (typeidx')).FUNCS) ((«$free_dataidx» (dataidx')).FUNCS)), GLOBALS := (List.append ((«$free_typeidx» (typeidx')).GLOBALS) ((«$free_dataidx» (dataidx')).GLOBALS)), TABLES := (List.append ((«$free_typeidx» (typeidx')).TABLES) ((«$free_dataidx» (dataidx')).TABLES)), MEMS := (List.append ((«$free_typeidx» (typeidx')).MEMS) ((«$free_dataidx» (dataidx')).MEMS)), ELEMS := (List.append ((«$free_typeidx» (typeidx')).ELEMS) ((«$free_dataidx» (dataidx')).ELEMS)), DATAS := (List.append ((«$free_typeidx» (typeidx')).DATAS) ((«$free_dataidx» (dataidx')).DATAS)), LOCALS := (List.append ((«$free_typeidx» (typeidx')).LOCALS) ((«$free_dataidx» (dataidx')).LOCALS)), LABELS := (List.append ((«$free_typeidx» (typeidx')).LABELS) ((«$free_dataidx» (dataidx')).LABELS)), TAGS := (List.append ((«$free_typeidx» (typeidx')).TAGS) ((«$free_dataidx» (dataidx')).TAGS)) } : free))) | _ => κ99 () : Option (free))
  let κ97 := fun (_ : Unit) => (match instr' with | instr.«ARRAY.NEW_FIXED» (typeidx') (u32') => (some («$free_typeidx» (typeidx'))) | _ => κ98 () : Option (free))
  let κ96 := fun (_ : Unit) => (match instr' with | instr.«ARRAY.NEW_DEFAULT» (typeidx') => (some («$free_typeidx» (typeidx'))) | _ => κ97 () : Option (free))
  let κ95 := fun (_ : Unit) => (match instr' with | instr.«ARRAY.NEW» (typeidx') => (some («$free_typeidx» (typeidx'))) | _ => κ96 () : Option (free))
  let κ94 := fun (_ : Unit) => (match instr' with | instr.«STRUCT.SET» (typeidx') (u32') => (some («$free_typeidx» (typeidx'))) | _ => κ95 () : Option (free))
  let κ93 := fun (_ : Unit) => (match instr' with | instr.«STRUCT.GET» («sx?») (typeidx') (u32') => (some («$free_typeidx» (typeidx'))) | _ => κ94 () : Option (free))
  let κ92 := fun (_ : Unit) => (match instr' with | instr.«STRUCT.NEW_DEFAULT» (typeidx') => (some («$free_typeidx» (typeidx'))) | _ => κ93 () : Option (free))
  let κ91 := fun (_ : Unit) => (match instr' with | instr.«STRUCT.NEW» (typeidx') => (some («$free_typeidx» (typeidx'))) | _ => κ92 () : Option (free))
  let κ90 := fun (_ : Unit) => (match instr' with | instr.«I31.GET» (sx') => (some (({ TYPES := [], FUNCS := [], GLOBALS := [], TABLES := [], MEMS := [], ELEMS := [], DATAS := [], LOCALS := [], LABELS := [], TAGS := [] } : free))) | _ => κ91 () : Option (free))
  let κ89 := fun (_ : Unit) => (match instr' with | instr.«REF.I31» => (some (({ TYPES := [], FUNCS := [], GLOBALS := [], TABLES := [], MEMS := [], ELEMS := [], DATAS := [], LOCALS := [], LABELS := [], TAGS := [] } : free))) | _ => κ90 () : Option (free))
  let κ88 := fun (_ : Unit) => (match instr' with | instr.«REF.FUNC» (funcidx') => (some («$free_funcidx» (funcidx'))) | _ => κ89 () : Option (free))
  let κ87 := fun (_ : Unit) => (match instr' with | instr.«REF.CAST» (reftype') => (some («cfree_reftype» (reftype'))) | _ => κ88 () : Option (free))
  let κ86 := fun (_ : Unit) => (match instr' with | instr.«REF.TEST» (reftype') => (some («cfree_reftype» (reftype'))) | _ => κ87 () : Option (free))
  let κ85 := fun (_ : Unit) => (match instr' with | instr.«REF.EQ» => (some (({ TYPES := [], FUNCS := [], GLOBALS := [], TABLES := [], MEMS := [], ELEMS := [], DATAS := [], LOCALS := [], LABELS := [], TAGS := [] } : free))) | _ => κ86 () : Option (free))
  let κ84 := fun (_ : Unit) => (match instr' with | instr.«REF.AS_NON_NULL» => (some (({ TYPES := [], FUNCS := [], GLOBALS := [], TABLES := [], MEMS := [], ELEMS := [], DATAS := [], LOCALS := [], LABELS := [], TAGS := [] } : free))) | _ => κ85 () : Option (free))
  let κ83 := fun (_ : Unit) => (match instr' with | instr.«REF.IS_NULL» => (some (({ TYPES := [], FUNCS := [], GLOBALS := [], TABLES := [], MEMS := [], ELEMS := [], DATAS := [], LOCALS := [], LABELS := [], TAGS := [] } : free))) | _ => κ84 () : Option (free))
  let κ82 := fun (_ : Unit) => (match instr' with | instr.«REF.NULL» (heaptype') => (some («cfree_heaptype» (heaptype'))) | _ => κ83 () : Option (free))
  let κ81 := fun (_ : Unit) => (match instr' with | instr.VREPLACE_LANE (shape') (laneidx') => (some («$free_shape» (shape'))) | _ => κ82 () : Option (free))
  let κ80 := fun (_ : Unit) => (match instr' with | instr.VEXTRACT_LANE (shape') («sx?») (laneidx') => (some («$free_shape» (shape'))) | _ => κ81 () : Option (free))
  let κ79 := fun (_ : Unit) => (match instr' with | instr.VSPLAT (shape') => (some («$free_shape» (shape'))) | _ => κ80 () : Option (free))
  let κ78 := fun (_ : Unit) => (match instr' with | instr.VCVTOP (shape_1) (shape_2) (vcvtop) => (some (({ TYPES := (List.append ((«$free_shape» (shape_1)).TYPES) ((«$free_shape» (shape_2)).TYPES)), FUNCS := (List.append ((«$free_shape» (shape_1)).FUNCS) ((«$free_shape» (shape_2)).FUNCS)), GLOBALS := (List.append ((«$free_shape» (shape_1)).GLOBALS) ((«$free_shape» (shape_2)).GLOBALS)), TABLES := (List.append ((«$free_shape» (shape_1)).TABLES) ((«$free_shape» (shape_2)).TABLES)), MEMS := (List.append ((«$free_shape» (shape_1)).MEMS) ((«$free_shape» (shape_2)).MEMS)), ELEMS := (List.append ((«$free_shape» (shape_1)).ELEMS) ((«$free_shape» (shape_2)).ELEMS)), DATAS := (List.append ((«$free_shape» (shape_1)).DATAS) ((«$free_shape» (shape_2)).DATAS)), LOCALS := (List.append ((«$free_shape» (shape_1)).LOCALS) ((«$free_shape» (shape_2)).LOCALS)), LABELS := (List.append ((«$free_shape» (shape_1)).LABELS) ((«$free_shape» (shape_2)).LABELS)), TAGS := (List.append ((«$free_shape» (shape_1)).TAGS) ((«$free_shape» (shape_2)).TAGS)) } : free))) | _ => κ79 () : Option (free))
  let κ77 := fun (_ : Unit) => (match instr' with | instr.VNARROW (ishape_1) (ishape_2) (sx') => (some (({ TYPES := (List.append ((«$free_shape» (((match ishape_1 with | ishape.«%» x0 => x0)))).TYPES) ((«$free_shape» (((match ishape_2 with | ishape.«%» x0 => x0)))).TYPES)), FUNCS := (List.append ((«$free_shape» (((match ishape_1 with | ishape.«%» x0 => x0)))).FUNCS) ((«$free_shape» (((match ishape_2 with | ishape.«%» x0 => x0)))).FUNCS)), GLOBALS := (List.append ((«$free_shape» (((match ishape_1 with | ishape.«%» x0 => x0)))).GLOBALS) ((«$free_shape» (((match ishape_2 with | ishape.«%» x0 => x0)))).GLOBALS)), TABLES := (List.append ((«$free_shape» (((match ishape_1 with | ishape.«%» x0 => x0)))).TABLES) ((«$free_shape» (((match ishape_2 with | ishape.«%» x0 => x0)))).TABLES)), MEMS := (List.append ((«$free_shape» (((match ishape_1 with | ishape.«%» x0 => x0)))).MEMS) ((«$free_shape» (((match ishape_2 with | ishape.«%» x0 => x0)))).MEMS)), ELEMS := (List.append ((«$free_shape» (((match ishape_1 with | ishape.«%» x0 => x0)))).ELEMS) ((«$free_shape» (((match ishape_2 with | ishape.«%» x0 => x0)))).ELEMS)), DATAS := (List.append ((«$free_shape» (((match ishape_1 with | ishape.«%» x0 => x0)))).DATAS) ((«$free_shape» (((match ishape_2 with | ishape.«%» x0 => x0)))).DATAS)), LOCALS := (List.append ((«$free_shape» (((match ishape_1 with | ishape.«%» x0 => x0)))).LOCALS) ((«$free_shape» (((match ishape_2 with | ishape.«%» x0 => x0)))).LOCALS)), LABELS := (List.append ((«$free_shape» (((match ishape_1 with | ishape.«%» x0 => x0)))).LABELS) ((«$free_shape» (((match ishape_2 with | ishape.«%» x0 => x0)))).LABELS)), TAGS := (List.append ((«$free_shape» (((match ishape_1 with | ishape.«%» x0 => x0)))).TAGS) ((«$free_shape» (((match ishape_2 with | ishape.«%» x0 => x0)))).TAGS)) } : free))) | _ => κ78 () : Option (free))
  let κ76 := fun (_ : Unit) => (match instr' with | instr.VEXTTERNOP (ishape_1) (ishape_2) (vextternop) => (some (({ TYPES := (List.append ((«$free_shape» (((match ishape_1 with | ishape.«%» x0 => x0)))).TYPES) ((«$free_shape» (((match ishape_2 with | ishape.«%» x0 => x0)))).TYPES)), FUNCS := (List.append ((«$free_shape» (((match ishape_1 with | ishape.«%» x0 => x0)))).FUNCS) ((«$free_shape» (((match ishape_2 with | ishape.«%» x0 => x0)))).FUNCS)), GLOBALS := (List.append ((«$free_shape» (((match ishape_1 with | ishape.«%» x0 => x0)))).GLOBALS) ((«$free_shape» (((match ishape_2 with | ishape.«%» x0 => x0)))).GLOBALS)), TABLES := (List.append ((«$free_shape» (((match ishape_1 with | ishape.«%» x0 => x0)))).TABLES) ((«$free_shape» (((match ishape_2 with | ishape.«%» x0 => x0)))).TABLES)), MEMS := (List.append ((«$free_shape» (((match ishape_1 with | ishape.«%» x0 => x0)))).MEMS) ((«$free_shape» (((match ishape_2 with | ishape.«%» x0 => x0)))).MEMS)), ELEMS := (List.append ((«$free_shape» (((match ishape_1 with | ishape.«%» x0 => x0)))).ELEMS) ((«$free_shape» (((match ishape_2 with | ishape.«%» x0 => x0)))).ELEMS)), DATAS := (List.append ((«$free_shape» (((match ishape_1 with | ishape.«%» x0 => x0)))).DATAS) ((«$free_shape» (((match ishape_2 with | ishape.«%» x0 => x0)))).DATAS)), LOCALS := (List.append ((«$free_shape» (((match ishape_1 with | ishape.«%» x0 => x0)))).LOCALS) ((«$free_shape» (((match ishape_2 with | ishape.«%» x0 => x0)))).LOCALS)), LABELS := (List.append ((«$free_shape» (((match ishape_1 with | ishape.«%» x0 => x0)))).LABELS) ((«$free_shape» (((match ishape_2 with | ishape.«%» x0 => x0)))).LABELS)), TAGS := (List.append ((«$free_shape» (((match ishape_1 with | ishape.«%» x0 => x0)))).TAGS) ((«$free_shape» (((match ishape_2 with | ishape.«%» x0 => x0)))).TAGS)) } : free))) | _ => κ77 () : Option (free))
  let κ75 := fun (_ : Unit) => (match instr' with | instr.VEXTBINOP (ishape_1) (ishape_2) (vextbinop) => (some (({ TYPES := (List.append ((«$free_shape» (((match ishape_1 with | ishape.«%» x0 => x0)))).TYPES) ((«$free_shape» (((match ishape_2 with | ishape.«%» x0 => x0)))).TYPES)), FUNCS := (List.append ((«$free_shape» (((match ishape_1 with | ishape.«%» x0 => x0)))).FUNCS) ((«$free_shape» (((match ishape_2 with | ishape.«%» x0 => x0)))).FUNCS)), GLOBALS := (List.append ((«$free_shape» (((match ishape_1 with | ishape.«%» x0 => x0)))).GLOBALS) ((«$free_shape» (((match ishape_2 with | ishape.«%» x0 => x0)))).GLOBALS)), TABLES := (List.append ((«$free_shape» (((match ishape_1 with | ishape.«%» x0 => x0)))).TABLES) ((«$free_shape» (((match ishape_2 with | ishape.«%» x0 => x0)))).TABLES)), MEMS := (List.append ((«$free_shape» (((match ishape_1 with | ishape.«%» x0 => x0)))).MEMS) ((«$free_shape» (((match ishape_2 with | ishape.«%» x0 => x0)))).MEMS)), ELEMS := (List.append ((«$free_shape» (((match ishape_1 with | ishape.«%» x0 => x0)))).ELEMS) ((«$free_shape» (((match ishape_2 with | ishape.«%» x0 => x0)))).ELEMS)), DATAS := (List.append ((«$free_shape» (((match ishape_1 with | ishape.«%» x0 => x0)))).DATAS) ((«$free_shape» (((match ishape_2 with | ishape.«%» x0 => x0)))).DATAS)), LOCALS := (List.append ((«$free_shape» (((match ishape_1 with | ishape.«%» x0 => x0)))).LOCALS) ((«$free_shape» (((match ishape_2 with | ishape.«%» x0 => x0)))).LOCALS)), LABELS := (List.append ((«$free_shape» (((match ishape_1 with | ishape.«%» x0 => x0)))).LABELS) ((«$free_shape» (((match ishape_2 with | ishape.«%» x0 => x0)))).LABELS)), TAGS := (List.append ((«$free_shape» (((match ishape_1 with | ishape.«%» x0 => x0)))).TAGS) ((«$free_shape» (((match ishape_2 with | ishape.«%» x0 => x0)))).TAGS)) } : free))) | _ => κ76 () : Option (free))
  let κ74 := fun (_ : Unit) => (match instr' with | instr.VEXTUNOP (ishape_1) (ishape_2) (vextunop) => (some (({ TYPES := (List.append ((«$free_shape» (((match ishape_1 with | ishape.«%» x0 => x0)))).TYPES) ((«$free_shape» (((match ishape_2 with | ishape.«%» x0 => x0)))).TYPES)), FUNCS := (List.append ((«$free_shape» (((match ishape_1 with | ishape.«%» x0 => x0)))).FUNCS) ((«$free_shape» (((match ishape_2 with | ishape.«%» x0 => x0)))).FUNCS)), GLOBALS := (List.append ((«$free_shape» (((match ishape_1 with | ishape.«%» x0 => x0)))).GLOBALS) ((«$free_shape» (((match ishape_2 with | ishape.«%» x0 => x0)))).GLOBALS)), TABLES := (List.append ((«$free_shape» (((match ishape_1 with | ishape.«%» x0 => x0)))).TABLES) ((«$free_shape» (((match ishape_2 with | ishape.«%» x0 => x0)))).TABLES)), MEMS := (List.append ((«$free_shape» (((match ishape_1 with | ishape.«%» x0 => x0)))).MEMS) ((«$free_shape» (((match ishape_2 with | ishape.«%» x0 => x0)))).MEMS)), ELEMS := (List.append ((«$free_shape» (((match ishape_1 with | ishape.«%» x0 => x0)))).ELEMS) ((«$free_shape» (((match ishape_2 with | ishape.«%» x0 => x0)))).ELEMS)), DATAS := (List.append ((«$free_shape» (((match ishape_1 with | ishape.«%» x0 => x0)))).DATAS) ((«$free_shape» (((match ishape_2 with | ishape.«%» x0 => x0)))).DATAS)), LOCALS := (List.append ((«$free_shape» (((match ishape_1 with | ishape.«%» x0 => x0)))).LOCALS) ((«$free_shape» (((match ishape_2 with | ishape.«%» x0 => x0)))).LOCALS)), LABELS := (List.append ((«$free_shape» (((match ishape_1 with | ishape.«%» x0 => x0)))).LABELS) ((«$free_shape» (((match ishape_2 with | ishape.«%» x0 => x0)))).LABELS)), TAGS := (List.append ((«$free_shape» (((match ishape_1 with | ishape.«%» x0 => x0)))).TAGS) ((«$free_shape» (((match ishape_2 with | ishape.«%» x0 => x0)))).TAGS)) } : free))) | _ => κ75 () : Option (free))
  let κ73 := fun (_ : Unit) => (match instr' with | instr.VSHUFFLE (bshape') («laneidx*») => (some («$free_shape» (((match bshape' with | bshape.«%» x0 => x0))))) | _ => κ74 () : Option (free))
  let κ72 := fun (_ : Unit) => (match instr' with | instr.VSWIZZLOP (bshape') (vswizzlop) => (some («$free_shape» (((match bshape' with | bshape.«%» x0 => x0))))) | _ => κ73 () : Option (free))
  let κ71 := fun (_ : Unit) => (match instr' with | instr.VBITMASK (ishape') => (some («$free_shape» (((match ishape' with | ishape.«%» x0 => x0))))) | _ => κ72 () : Option (free))
  let κ70 := fun (_ : Unit) => (match instr' with | instr.VSHIFTOP (ishape') (vshiftop) => (some («$free_shape» (((match ishape' with | ishape.«%» x0 => x0))))) | _ => κ71 () : Option (free))
  let κ69 := fun (_ : Unit) => (match instr' with | instr.VRELOP (shape') (vrelop) => (some («$free_shape» (shape'))) | _ => κ70 () : Option (free))
  let κ68 := fun (_ : Unit) => (match instr' with | instr.VTESTOP (shape') (vtestop) => (some («$free_shape» (shape'))) | _ => κ69 () : Option (free))
  let κ67 := fun (_ : Unit) => (match instr' with | instr.VTERNOP (shape') (vternop) => (some («$free_shape» (shape'))) | _ => κ68 () : Option (free))
  let κ66 := fun (_ : Unit) => (match instr' with | instr.VBINOP (shape') (vbinop) => (some («$free_shape» (shape'))) | _ => κ67 () : Option (free))
  let κ65 := fun (_ : Unit) => (match instr' with | instr.VUNOP (shape') (vunop) => (some («$free_shape» (shape'))) | _ => κ66 () : Option (free))
  let κ64 := fun (_ : Unit) => (match instr' with | instr.VVTESTOP (vectype') (vvtestop') => (some («$free_vectype» (vectype'))) | _ => κ65 () : Option (free))
  let κ63 := fun (_ : Unit) => (match instr' with | instr.VVTERNOP (vectype') (vvternop') => (some («$free_vectype» (vectype'))) | _ => κ64 () : Option (free))
  let κ62 := fun (_ : Unit) => (match instr' with | instr.VVBINOP (vectype') (vvbinop') => (some («$free_vectype» (vectype'))) | _ => κ63 () : Option (free))
  let κ61 := fun (_ : Unit) => (match instr' with | instr.VVUNOP (vectype') (vvunop') => (some («$free_vectype» (vectype'))) | _ => κ62 () : Option (free))
  let κ60 := fun (_ : Unit) => (match instr' with | instr.VCONST (vectype.V128) (veclit) => (some («$free_vectype» (@vectype.V128))) | _ => κ61 () : Option (free))
  let κ59 := fun (_ : Unit) => (match instr' with | instr.CVTOP (numtype.F64) (numtype.F64) (cvtop) => (some (({ TYPES := (List.append ((«$free_numtype» (@numtype.F64)).TYPES) ((«$free_numtype» (@numtype.F64)).TYPES)), FUNCS := (List.append ((«$free_numtype» (@numtype.F64)).FUNCS) ((«$free_numtype» (@numtype.F64)).FUNCS)), GLOBALS := (List.append ((«$free_numtype» (@numtype.F64)).GLOBALS) ((«$free_numtype» (@numtype.F64)).GLOBALS)), TABLES := (List.append ((«$free_numtype» (@numtype.F64)).TABLES) ((«$free_numtype» (@numtype.F64)).TABLES)), MEMS := (List.append ((«$free_numtype» (@numtype.F64)).MEMS) ((«$free_numtype» (@numtype.F64)).MEMS)), ELEMS := (List.append ((«$free_numtype» (@numtype.F64)).ELEMS) ((«$free_numtype» (@numtype.F64)).ELEMS)), DATAS := (List.append ((«$free_numtype» (@numtype.F64)).DATAS) ((«$free_numtype» (@numtype.F64)).DATAS)), LOCALS := (List.append ((«$free_numtype» (@numtype.F64)).LOCALS) ((«$free_numtype» (@numtype.F64)).LOCALS)), LABELS := (List.append ((«$free_numtype» (@numtype.F64)).LABELS) ((«$free_numtype» (@numtype.F64)).LABELS)), TAGS := (List.append ((«$free_numtype» (@numtype.F64)).TAGS) ((«$free_numtype» (@numtype.F64)).TAGS)) } : free))) | _ => κ60 () : Option (free))
  let κ58 := fun (_ : Unit) => (match instr' with | instr.CVTOP (numtype.F64) (numtype.F32) (cvtop) => (some (({ TYPES := (List.append ((«$free_numtype» (@numtype.F64)).TYPES) ((«$free_numtype» (@numtype.F32)).TYPES)), FUNCS := (List.append ((«$free_numtype» (@numtype.F64)).FUNCS) ((«$free_numtype» (@numtype.F32)).FUNCS)), GLOBALS := (List.append ((«$free_numtype» (@numtype.F64)).GLOBALS) ((«$free_numtype» (@numtype.F32)).GLOBALS)), TABLES := (List.append ((«$free_numtype» (@numtype.F64)).TABLES) ((«$free_numtype» (@numtype.F32)).TABLES)), MEMS := (List.append ((«$free_numtype» (@numtype.F64)).MEMS) ((«$free_numtype» (@numtype.F32)).MEMS)), ELEMS := (List.append ((«$free_numtype» (@numtype.F64)).ELEMS) ((«$free_numtype» (@numtype.F32)).ELEMS)), DATAS := (List.append ((«$free_numtype» (@numtype.F64)).DATAS) ((«$free_numtype» (@numtype.F32)).DATAS)), LOCALS := (List.append ((«$free_numtype» (@numtype.F64)).LOCALS) ((«$free_numtype» (@numtype.F32)).LOCALS)), LABELS := (List.append ((«$free_numtype» (@numtype.F64)).LABELS) ((«$free_numtype» (@numtype.F32)).LABELS)), TAGS := (List.append ((«$free_numtype» (@numtype.F64)).TAGS) ((«$free_numtype» (@numtype.F32)).TAGS)) } : free))) | _ => κ59 () : Option (free))
  let κ57 := fun (_ : Unit) => (match instr' with | instr.CVTOP (numtype.F64) (numtype.I64) (cvtop) => (some (({ TYPES := (List.append ((«$free_numtype» (@numtype.F64)).TYPES) ((«$free_numtype» (@numtype.I64)).TYPES)), FUNCS := (List.append ((«$free_numtype» (@numtype.F64)).FUNCS) ((«$free_numtype» (@numtype.I64)).FUNCS)), GLOBALS := (List.append ((«$free_numtype» (@numtype.F64)).GLOBALS) ((«$free_numtype» (@numtype.I64)).GLOBALS)), TABLES := (List.append ((«$free_numtype» (@numtype.F64)).TABLES) ((«$free_numtype» (@numtype.I64)).TABLES)), MEMS := (List.append ((«$free_numtype» (@numtype.F64)).MEMS) ((«$free_numtype» (@numtype.I64)).MEMS)), ELEMS := (List.append ((«$free_numtype» (@numtype.F64)).ELEMS) ((«$free_numtype» (@numtype.I64)).ELEMS)), DATAS := (List.append ((«$free_numtype» (@numtype.F64)).DATAS) ((«$free_numtype» (@numtype.I64)).DATAS)), LOCALS := (List.append ((«$free_numtype» (@numtype.F64)).LOCALS) ((«$free_numtype» (@numtype.I64)).LOCALS)), LABELS := (List.append ((«$free_numtype» (@numtype.F64)).LABELS) ((«$free_numtype» (@numtype.I64)).LABELS)), TAGS := (List.append ((«$free_numtype» (@numtype.F64)).TAGS) ((«$free_numtype» (@numtype.I64)).TAGS)) } : free))) | _ => κ58 () : Option (free))
  let κ56 := fun (_ : Unit) => (match instr' with | instr.CVTOP (numtype.F64) (numtype.I32) (cvtop) => (some (({ TYPES := (List.append ((«$free_numtype» (@numtype.F64)).TYPES) ((«$free_numtype» (@numtype.I32)).TYPES)), FUNCS := (List.append ((«$free_numtype» (@numtype.F64)).FUNCS) ((«$free_numtype» (@numtype.I32)).FUNCS)), GLOBALS := (List.append ((«$free_numtype» (@numtype.F64)).GLOBALS) ((«$free_numtype» (@numtype.I32)).GLOBALS)), TABLES := (List.append ((«$free_numtype» (@numtype.F64)).TABLES) ((«$free_numtype» (@numtype.I32)).TABLES)), MEMS := (List.append ((«$free_numtype» (@numtype.F64)).MEMS) ((«$free_numtype» (@numtype.I32)).MEMS)), ELEMS := (List.append ((«$free_numtype» (@numtype.F64)).ELEMS) ((«$free_numtype» (@numtype.I32)).ELEMS)), DATAS := (List.append ((«$free_numtype» (@numtype.F64)).DATAS) ((«$free_numtype» (@numtype.I32)).DATAS)), LOCALS := (List.append ((«$free_numtype» (@numtype.F64)).LOCALS) ((«$free_numtype» (@numtype.I32)).LOCALS)), LABELS := (List.append ((«$free_numtype» (@numtype.F64)).LABELS) ((«$free_numtype» (@numtype.I32)).LABELS)), TAGS := (List.append ((«$free_numtype» (@numtype.F64)).TAGS) ((«$free_numtype» (@numtype.I32)).TAGS)) } : free))) | _ => κ57 () : Option (free))
  let κ55 := fun (_ : Unit) => (match instr' with | instr.CVTOP (numtype.F32) (numtype.F64) (cvtop) => (some (({ TYPES := (List.append ((«$free_numtype» (@numtype.F32)).TYPES) ((«$free_numtype» (@numtype.F64)).TYPES)), FUNCS := (List.append ((«$free_numtype» (@numtype.F32)).FUNCS) ((«$free_numtype» (@numtype.F64)).FUNCS)), GLOBALS := (List.append ((«$free_numtype» (@numtype.F32)).GLOBALS) ((«$free_numtype» (@numtype.F64)).GLOBALS)), TABLES := (List.append ((«$free_numtype» (@numtype.F32)).TABLES) ((«$free_numtype» (@numtype.F64)).TABLES)), MEMS := (List.append ((«$free_numtype» (@numtype.F32)).MEMS) ((«$free_numtype» (@numtype.F64)).MEMS)), ELEMS := (List.append ((«$free_numtype» (@numtype.F32)).ELEMS) ((«$free_numtype» (@numtype.F64)).ELEMS)), DATAS := (List.append ((«$free_numtype» (@numtype.F32)).DATAS) ((«$free_numtype» (@numtype.F64)).DATAS)), LOCALS := (List.append ((«$free_numtype» (@numtype.F32)).LOCALS) ((«$free_numtype» (@numtype.F64)).LOCALS)), LABELS := (List.append ((«$free_numtype» (@numtype.F32)).LABELS) ((«$free_numtype» (@numtype.F64)).LABELS)), TAGS := (List.append ((«$free_numtype» (@numtype.F32)).TAGS) ((«$free_numtype» (@numtype.F64)).TAGS)) } : free))) | _ => κ56 () : Option (free))
  let κ54 := fun (_ : Unit) => (match instr' with | instr.CVTOP (numtype.F32) (numtype.F32) (cvtop) => (some (({ TYPES := (List.append ((«$free_numtype» (@numtype.F32)).TYPES) ((«$free_numtype» (@numtype.F32)).TYPES)), FUNCS := (List.append ((«$free_numtype» (@numtype.F32)).FUNCS) ((«$free_numtype» (@numtype.F32)).FUNCS)), GLOBALS := (List.append ((«$free_numtype» (@numtype.F32)).GLOBALS) ((«$free_numtype» (@numtype.F32)).GLOBALS)), TABLES := (List.append ((«$free_numtype» (@numtype.F32)).TABLES) ((«$free_numtype» (@numtype.F32)).TABLES)), MEMS := (List.append ((«$free_numtype» (@numtype.F32)).MEMS) ((«$free_numtype» (@numtype.F32)).MEMS)), ELEMS := (List.append ((«$free_numtype» (@numtype.F32)).ELEMS) ((«$free_numtype» (@numtype.F32)).ELEMS)), DATAS := (List.append ((«$free_numtype» (@numtype.F32)).DATAS) ((«$free_numtype» (@numtype.F32)).DATAS)), LOCALS := (List.append ((«$free_numtype» (@numtype.F32)).LOCALS) ((«$free_numtype» (@numtype.F32)).LOCALS)), LABELS := (List.append ((«$free_numtype» (@numtype.F32)).LABELS) ((«$free_numtype» (@numtype.F32)).LABELS)), TAGS := (List.append ((«$free_numtype» (@numtype.F32)).TAGS) ((«$free_numtype» (@numtype.F32)).TAGS)) } : free))) | _ => κ55 () : Option (free))
  let κ53 := fun (_ : Unit) => (match instr' with | instr.CVTOP (numtype.F32) (numtype.I64) (cvtop) => (some (({ TYPES := (List.append ((«$free_numtype» (@numtype.F32)).TYPES) ((«$free_numtype» (@numtype.I64)).TYPES)), FUNCS := (List.append ((«$free_numtype» (@numtype.F32)).FUNCS) ((«$free_numtype» (@numtype.I64)).FUNCS)), GLOBALS := (List.append ((«$free_numtype» (@numtype.F32)).GLOBALS) ((«$free_numtype» (@numtype.I64)).GLOBALS)), TABLES := (List.append ((«$free_numtype» (@numtype.F32)).TABLES) ((«$free_numtype» (@numtype.I64)).TABLES)), MEMS := (List.append ((«$free_numtype» (@numtype.F32)).MEMS) ((«$free_numtype» (@numtype.I64)).MEMS)), ELEMS := (List.append ((«$free_numtype» (@numtype.F32)).ELEMS) ((«$free_numtype» (@numtype.I64)).ELEMS)), DATAS := (List.append ((«$free_numtype» (@numtype.F32)).DATAS) ((«$free_numtype» (@numtype.I64)).DATAS)), LOCALS := (List.append ((«$free_numtype» (@numtype.F32)).LOCALS) ((«$free_numtype» (@numtype.I64)).LOCALS)), LABELS := (List.append ((«$free_numtype» (@numtype.F32)).LABELS) ((«$free_numtype» (@numtype.I64)).LABELS)), TAGS := (List.append ((«$free_numtype» (@numtype.F32)).TAGS) ((«$free_numtype» (@numtype.I64)).TAGS)) } : free))) | _ => κ54 () : Option (free))
  let κ52 := fun (_ : Unit) => (match instr' with | instr.CVTOP (numtype.F32) (numtype.I32) (cvtop) => (some (({ TYPES := (List.append ((«$free_numtype» (@numtype.F32)).TYPES) ((«$free_numtype» (@numtype.I32)).TYPES)), FUNCS := (List.append ((«$free_numtype» (@numtype.F32)).FUNCS) ((«$free_numtype» (@numtype.I32)).FUNCS)), GLOBALS := (List.append ((«$free_numtype» (@numtype.F32)).GLOBALS) ((«$free_numtype» (@numtype.I32)).GLOBALS)), TABLES := (List.append ((«$free_numtype» (@numtype.F32)).TABLES) ((«$free_numtype» (@numtype.I32)).TABLES)), MEMS := (List.append ((«$free_numtype» (@numtype.F32)).MEMS) ((«$free_numtype» (@numtype.I32)).MEMS)), ELEMS := (List.append ((«$free_numtype» (@numtype.F32)).ELEMS) ((«$free_numtype» (@numtype.I32)).ELEMS)), DATAS := (List.append ((«$free_numtype» (@numtype.F32)).DATAS) ((«$free_numtype» (@numtype.I32)).DATAS)), LOCALS := (List.append ((«$free_numtype» (@numtype.F32)).LOCALS) ((«$free_numtype» (@numtype.I32)).LOCALS)), LABELS := (List.append ((«$free_numtype» (@numtype.F32)).LABELS) ((«$free_numtype» (@numtype.I32)).LABELS)), TAGS := (List.append ((«$free_numtype» (@numtype.F32)).TAGS) ((«$free_numtype» (@numtype.I32)).TAGS)) } : free))) | _ => κ53 () : Option (free))
  let κ51 := fun (_ : Unit) => (match instr' with | instr.CVTOP (numtype.I64) (numtype.F64) (cvtop) => (some (({ TYPES := (List.append ((«$free_numtype» (@numtype.I64)).TYPES) ((«$free_numtype» (@numtype.F64)).TYPES)), FUNCS := (List.append ((«$free_numtype» (@numtype.I64)).FUNCS) ((«$free_numtype» (@numtype.F64)).FUNCS)), GLOBALS := (List.append ((«$free_numtype» (@numtype.I64)).GLOBALS) ((«$free_numtype» (@numtype.F64)).GLOBALS)), TABLES := (List.append ((«$free_numtype» (@numtype.I64)).TABLES) ((«$free_numtype» (@numtype.F64)).TABLES)), MEMS := (List.append ((«$free_numtype» (@numtype.I64)).MEMS) ((«$free_numtype» (@numtype.F64)).MEMS)), ELEMS := (List.append ((«$free_numtype» (@numtype.I64)).ELEMS) ((«$free_numtype» (@numtype.F64)).ELEMS)), DATAS := (List.append ((«$free_numtype» (@numtype.I64)).DATAS) ((«$free_numtype» (@numtype.F64)).DATAS)), LOCALS := (List.append ((«$free_numtype» (@numtype.I64)).LOCALS) ((«$free_numtype» (@numtype.F64)).LOCALS)), LABELS := (List.append ((«$free_numtype» (@numtype.I64)).LABELS) ((«$free_numtype» (@numtype.F64)).LABELS)), TAGS := (List.append ((«$free_numtype» (@numtype.I64)).TAGS) ((«$free_numtype» (@numtype.F64)).TAGS)) } : free))) | _ => κ52 () : Option (free))
  let κ50 := fun (_ : Unit) => (match instr' with | instr.CVTOP (numtype.I64) (numtype.F32) (cvtop) => (some (({ TYPES := (List.append ((«$free_numtype» (@numtype.I64)).TYPES) ((«$free_numtype» (@numtype.F32)).TYPES)), FUNCS := (List.append ((«$free_numtype» (@numtype.I64)).FUNCS) ((«$free_numtype» (@numtype.F32)).FUNCS)), GLOBALS := (List.append ((«$free_numtype» (@numtype.I64)).GLOBALS) ((«$free_numtype» (@numtype.F32)).GLOBALS)), TABLES := (List.append ((«$free_numtype» (@numtype.I64)).TABLES) ((«$free_numtype» (@numtype.F32)).TABLES)), MEMS := (List.append ((«$free_numtype» (@numtype.I64)).MEMS) ((«$free_numtype» (@numtype.F32)).MEMS)), ELEMS := (List.append ((«$free_numtype» (@numtype.I64)).ELEMS) ((«$free_numtype» (@numtype.F32)).ELEMS)), DATAS := (List.append ((«$free_numtype» (@numtype.I64)).DATAS) ((«$free_numtype» (@numtype.F32)).DATAS)), LOCALS := (List.append ((«$free_numtype» (@numtype.I64)).LOCALS) ((«$free_numtype» (@numtype.F32)).LOCALS)), LABELS := (List.append ((«$free_numtype» (@numtype.I64)).LABELS) ((«$free_numtype» (@numtype.F32)).LABELS)), TAGS := (List.append ((«$free_numtype» (@numtype.I64)).TAGS) ((«$free_numtype» (@numtype.F32)).TAGS)) } : free))) | _ => κ51 () : Option (free))
  let κ49 := fun (_ : Unit) => (match instr' with | instr.CVTOP (numtype.I64) (numtype.I64) (cvtop) => (some (({ TYPES := (List.append ((«$free_numtype» (@numtype.I64)).TYPES) ((«$free_numtype» (@numtype.I64)).TYPES)), FUNCS := (List.append ((«$free_numtype» (@numtype.I64)).FUNCS) ((«$free_numtype» (@numtype.I64)).FUNCS)), GLOBALS := (List.append ((«$free_numtype» (@numtype.I64)).GLOBALS) ((«$free_numtype» (@numtype.I64)).GLOBALS)), TABLES := (List.append ((«$free_numtype» (@numtype.I64)).TABLES) ((«$free_numtype» (@numtype.I64)).TABLES)), MEMS := (List.append ((«$free_numtype» (@numtype.I64)).MEMS) ((«$free_numtype» (@numtype.I64)).MEMS)), ELEMS := (List.append ((«$free_numtype» (@numtype.I64)).ELEMS) ((«$free_numtype» (@numtype.I64)).ELEMS)), DATAS := (List.append ((«$free_numtype» (@numtype.I64)).DATAS) ((«$free_numtype» (@numtype.I64)).DATAS)), LOCALS := (List.append ((«$free_numtype» (@numtype.I64)).LOCALS) ((«$free_numtype» (@numtype.I64)).LOCALS)), LABELS := (List.append ((«$free_numtype» (@numtype.I64)).LABELS) ((«$free_numtype» (@numtype.I64)).LABELS)), TAGS := (List.append ((«$free_numtype» (@numtype.I64)).TAGS) ((«$free_numtype» (@numtype.I64)).TAGS)) } : free))) | _ => κ50 () : Option (free))
  let κ48 := fun (_ : Unit) => (match instr' with | instr.CVTOP (numtype.I64) (numtype.I32) (cvtop) => (some (({ TYPES := (List.append ((«$free_numtype» (@numtype.I64)).TYPES) ((«$free_numtype» (@numtype.I32)).TYPES)), FUNCS := (List.append ((«$free_numtype» (@numtype.I64)).FUNCS) ((«$free_numtype» (@numtype.I32)).FUNCS)), GLOBALS := (List.append ((«$free_numtype» (@numtype.I64)).GLOBALS) ((«$free_numtype» (@numtype.I32)).GLOBALS)), TABLES := (List.append ((«$free_numtype» (@numtype.I64)).TABLES) ((«$free_numtype» (@numtype.I32)).TABLES)), MEMS := (List.append ((«$free_numtype» (@numtype.I64)).MEMS) ((«$free_numtype» (@numtype.I32)).MEMS)), ELEMS := (List.append ((«$free_numtype» (@numtype.I64)).ELEMS) ((«$free_numtype» (@numtype.I32)).ELEMS)), DATAS := (List.append ((«$free_numtype» (@numtype.I64)).DATAS) ((«$free_numtype» (@numtype.I32)).DATAS)), LOCALS := (List.append ((«$free_numtype» (@numtype.I64)).LOCALS) ((«$free_numtype» (@numtype.I32)).LOCALS)), LABELS := (List.append ((«$free_numtype» (@numtype.I64)).LABELS) ((«$free_numtype» (@numtype.I32)).LABELS)), TAGS := (List.append ((«$free_numtype» (@numtype.I64)).TAGS) ((«$free_numtype» (@numtype.I32)).TAGS)) } : free))) | _ => κ49 () : Option (free))
  let κ47 := fun (_ : Unit) => (match instr' with | instr.CVTOP (numtype.I32) (numtype.F64) (cvtop) => (some (({ TYPES := (List.append ((«$free_numtype» (@numtype.I32)).TYPES) ((«$free_numtype» (@numtype.F64)).TYPES)), FUNCS := (List.append ((«$free_numtype» (@numtype.I32)).FUNCS) ((«$free_numtype» (@numtype.F64)).FUNCS)), GLOBALS := (List.append ((«$free_numtype» (@numtype.I32)).GLOBALS) ((«$free_numtype» (@numtype.F64)).GLOBALS)), TABLES := (List.append ((«$free_numtype» (@numtype.I32)).TABLES) ((«$free_numtype» (@numtype.F64)).TABLES)), MEMS := (List.append ((«$free_numtype» (@numtype.I32)).MEMS) ((«$free_numtype» (@numtype.F64)).MEMS)), ELEMS := (List.append ((«$free_numtype» (@numtype.I32)).ELEMS) ((«$free_numtype» (@numtype.F64)).ELEMS)), DATAS := (List.append ((«$free_numtype» (@numtype.I32)).DATAS) ((«$free_numtype» (@numtype.F64)).DATAS)), LOCALS := (List.append ((«$free_numtype» (@numtype.I32)).LOCALS) ((«$free_numtype» (@numtype.F64)).LOCALS)), LABELS := (List.append ((«$free_numtype» (@numtype.I32)).LABELS) ((«$free_numtype» (@numtype.F64)).LABELS)), TAGS := (List.append ((«$free_numtype» (@numtype.I32)).TAGS) ((«$free_numtype» (@numtype.F64)).TAGS)) } : free))) | _ => κ48 () : Option (free))
  let κ46 := fun (_ : Unit) => (match instr' with | instr.CVTOP (numtype.I32) (numtype.F32) (cvtop) => (some (({ TYPES := (List.append ((«$free_numtype» (@numtype.I32)).TYPES) ((«$free_numtype» (@numtype.F32)).TYPES)), FUNCS := (List.append ((«$free_numtype» (@numtype.I32)).FUNCS) ((«$free_numtype» (@numtype.F32)).FUNCS)), GLOBALS := (List.append ((«$free_numtype» (@numtype.I32)).GLOBALS) ((«$free_numtype» (@numtype.F32)).GLOBALS)), TABLES := (List.append ((«$free_numtype» (@numtype.I32)).TABLES) ((«$free_numtype» (@numtype.F32)).TABLES)), MEMS := (List.append ((«$free_numtype» (@numtype.I32)).MEMS) ((«$free_numtype» (@numtype.F32)).MEMS)), ELEMS := (List.append ((«$free_numtype» (@numtype.I32)).ELEMS) ((«$free_numtype» (@numtype.F32)).ELEMS)), DATAS := (List.append ((«$free_numtype» (@numtype.I32)).DATAS) ((«$free_numtype» (@numtype.F32)).DATAS)), LOCALS := (List.append ((«$free_numtype» (@numtype.I32)).LOCALS) ((«$free_numtype» (@numtype.F32)).LOCALS)), LABELS := (List.append ((«$free_numtype» (@numtype.I32)).LABELS) ((«$free_numtype» (@numtype.F32)).LABELS)), TAGS := (List.append ((«$free_numtype» (@numtype.I32)).TAGS) ((«$free_numtype» (@numtype.F32)).TAGS)) } : free))) | _ => κ47 () : Option (free))
  let κ45 := fun (_ : Unit) => (match instr' with | instr.CVTOP (numtype.I32) (numtype.I64) (cvtop) => (some (({ TYPES := (List.append ((«$free_numtype» (@numtype.I32)).TYPES) ((«$free_numtype» (@numtype.I64)).TYPES)), FUNCS := (List.append ((«$free_numtype» (@numtype.I32)).FUNCS) ((«$free_numtype» (@numtype.I64)).FUNCS)), GLOBALS := (List.append ((«$free_numtype» (@numtype.I32)).GLOBALS) ((«$free_numtype» (@numtype.I64)).GLOBALS)), TABLES := (List.append ((«$free_numtype» (@numtype.I32)).TABLES) ((«$free_numtype» (@numtype.I64)).TABLES)), MEMS := (List.append ((«$free_numtype» (@numtype.I32)).MEMS) ((«$free_numtype» (@numtype.I64)).MEMS)), ELEMS := (List.append ((«$free_numtype» (@numtype.I32)).ELEMS) ((«$free_numtype» (@numtype.I64)).ELEMS)), DATAS := (List.append ((«$free_numtype» (@numtype.I32)).DATAS) ((«$free_numtype» (@numtype.I64)).DATAS)), LOCALS := (List.append ((«$free_numtype» (@numtype.I32)).LOCALS) ((«$free_numtype» (@numtype.I64)).LOCALS)), LABELS := (List.append ((«$free_numtype» (@numtype.I32)).LABELS) ((«$free_numtype» (@numtype.I64)).LABELS)), TAGS := (List.append ((«$free_numtype» (@numtype.I32)).TAGS) ((«$free_numtype» (@numtype.I64)).TAGS)) } : free))) | _ => κ46 () : Option (free))
  let κ44 := fun (_ : Unit) => (match instr' with | instr.CVTOP (numtype.I32) (numtype.I32) (cvtop) => (some (({ TYPES := (List.append ((«$free_numtype» (@numtype.I32)).TYPES) ((«$free_numtype» (@numtype.I32)).TYPES)), FUNCS := (List.append ((«$free_numtype» (@numtype.I32)).FUNCS) ((«$free_numtype» (@numtype.I32)).FUNCS)), GLOBALS := (List.append ((«$free_numtype» (@numtype.I32)).GLOBALS) ((«$free_numtype» (@numtype.I32)).GLOBALS)), TABLES := (List.append ((«$free_numtype» (@numtype.I32)).TABLES) ((«$free_numtype» (@numtype.I32)).TABLES)), MEMS := (List.append ((«$free_numtype» (@numtype.I32)).MEMS) ((«$free_numtype» (@numtype.I32)).MEMS)), ELEMS := (List.append ((«$free_numtype» (@numtype.I32)).ELEMS) ((«$free_numtype» (@numtype.I32)).ELEMS)), DATAS := (List.append ((«$free_numtype» (@numtype.I32)).DATAS) ((«$free_numtype» (@numtype.I32)).DATAS)), LOCALS := (List.append ((«$free_numtype» (@numtype.I32)).LOCALS) ((«$free_numtype» (@numtype.I32)).LOCALS)), LABELS := (List.append ((«$free_numtype» (@numtype.I32)).LABELS) ((«$free_numtype» (@numtype.I32)).LABELS)), TAGS := (List.append ((«$free_numtype» (@numtype.I32)).TAGS) ((«$free_numtype» (@numtype.I32)).TAGS)) } : free))) | _ => κ45 () : Option (free))
  let κ43 := fun (_ : Unit) => (match instr' with | instr.RELOP (numtype.F64) (relop) => (some («$free_numtype» (@numtype.F64))) | _ => κ44 () : Option (free))
  let κ42 := fun (_ : Unit) => (match instr' with | instr.RELOP (numtype.F32) (relop) => (some («$free_numtype» (@numtype.F32))) | _ => κ43 () : Option (free))
  let κ41 := fun (_ : Unit) => (match instr' with | instr.RELOP (numtype.I64) (relop) => (some («$free_numtype» (@numtype.I64))) | _ => κ42 () : Option (free))
  let κ40 := fun (_ : Unit) => (match instr' with | instr.RELOP (numtype.I32) (relop) => (some («$free_numtype» (@numtype.I32))) | _ => κ41 () : Option (free))
  let κ39 := fun (_ : Unit) => (match instr' with | instr.TESTOP (numtype.F64) (testop) => (some («$free_numtype» (@numtype.F64))) | _ => κ40 () : Option (free))
  let κ38 := fun (_ : Unit) => (match instr' with | instr.TESTOP (numtype.F32) (testop) => (some («$free_numtype» (@numtype.F32))) | _ => κ39 () : Option (free))
  let κ37 := fun (_ : Unit) => (match instr' with | instr.TESTOP (numtype.I64) (testop) => (some («$free_numtype» (@numtype.I64))) | _ => κ38 () : Option (free))
  let κ36 := fun (_ : Unit) => (match instr' with | instr.TESTOP (numtype.I32) (testop) => (some («$free_numtype» (@numtype.I32))) | _ => κ37 () : Option (free))
  let κ35 := fun (_ : Unit) => (match instr' with | instr.BINOP (numtype.F64) (binop) => (some («$free_numtype» (@numtype.F64))) | _ => κ36 () : Option (free))
  let κ34 := fun (_ : Unit) => (match instr' with | instr.BINOP (numtype.F32) (binop) => (some («$free_numtype» (@numtype.F32))) | _ => κ35 () : Option (free))
  let κ33 := fun (_ : Unit) => (match instr' with | instr.BINOP (numtype.I64) (binop) => (some («$free_numtype» (@numtype.I64))) | _ => κ34 () : Option (free))
  let κ32 := fun (_ : Unit) => (match instr' with | instr.BINOP (numtype.I32) (binop) => (some («$free_numtype» (@numtype.I32))) | _ => κ33 () : Option (free))
  let κ31 := fun (_ : Unit) => (match instr' with | instr.UNOP (numtype.F64) (unop) => (some («$free_numtype» (@numtype.F64))) | _ => κ32 () : Option (free))
  let κ30 := fun (_ : Unit) => (match instr' with | instr.UNOP (numtype.F32) (unop) => (some («$free_numtype» (@numtype.F32))) | _ => κ31 () : Option (free))
  let κ29 := fun (_ : Unit) => (match instr' with | instr.UNOP (numtype.I64) (unop) => (some («$free_numtype» (@numtype.I64))) | _ => κ30 () : Option (free))
  let κ28 := fun (_ : Unit) => (match instr' with | instr.UNOP (numtype.I32) (unop) => (some («$free_numtype» (@numtype.I32))) | _ => κ29 () : Option (free))
  let κ27 := fun (_ : Unit) => (match instr' with | instr.CONST (numtype.F64) (numlit) => (some («$free_numtype» (@numtype.F64))) | _ => κ28 () : Option (free))
  let κ26 := fun (_ : Unit) => (match instr' with | instr.CONST (numtype.F32) (numlit) => (some («$free_numtype» (@numtype.F32))) | _ => κ27 () : Option (free))
  let κ25 := fun (_ : Unit) => (match instr' with | instr.CONST (numtype.I64) (numlit) => (some («$free_numtype» (@numtype.I64))) | _ => κ26 () : Option (free))
  let κ24 := fun (_ : Unit) => (match instr' with | instr.CONST (numtype.I32) (numlit) => (some («$free_numtype» (@numtype.I32))) | _ => κ25 () : Option (free))
  let κ23 := fun (_ : Unit) => (match instr' with | instr.TRY_TABLE (blocktype') (list.«%» («catch*»)) («instr*») => ((((g0 («instr*»)) >>= fun v1389 => some (v1389)) >>= fun v1390 => some (({ TYPES := (List.append ((({ TYPES := (List.append ((«cfree_blocktype» (blocktype')).TYPES) ((«$free_list» (List.map (fun catch' => «$free_catch» (catch')) («catch*»))).TYPES)), FUNCS := (List.append ((«cfree_blocktype» (blocktype')).FUNCS) ((«$free_list» (List.map (fun catch' => «$free_catch» (catch')) («catch*»))).FUNCS)), GLOBALS := (List.append ((«cfree_blocktype» (blocktype')).GLOBALS) ((«$free_list» (List.map (fun catch' => «$free_catch» (catch')) («catch*»))).GLOBALS)), TABLES := (List.append ((«cfree_blocktype» (blocktype')).TABLES) ((«$free_list» (List.map (fun catch' => «$free_catch» (catch')) («catch*»))).TABLES)), MEMS := (List.append ((«cfree_blocktype» (blocktype')).MEMS) ((«$free_list» (List.map (fun catch' => «$free_catch» (catch')) («catch*»))).MEMS)), ELEMS := (List.append ((«cfree_blocktype» (blocktype')).ELEMS) ((«$free_list» (List.map (fun catch' => «$free_catch» (catch')) («catch*»))).ELEMS)), DATAS := (List.append ((«cfree_blocktype» (blocktype')).DATAS) ((«$free_list» (List.map (fun catch' => «$free_catch» (catch')) («catch*»))).DATAS)), LOCALS := (List.append ((«cfree_blocktype» (blocktype')).LOCALS) ((«$free_list» (List.map (fun catch' => «$free_catch» (catch')) («catch*»))).LOCALS)), LABELS := (List.append ((«cfree_blocktype» (blocktype')).LABELS) ((«$free_list» (List.map (fun catch' => «$free_catch» (catch')) («catch*»))).LABELS)), TAGS := (List.append ((«cfree_blocktype» (blocktype')).TAGS) ((«$free_list» (List.map (fun catch' => «$free_catch» (catch')) («catch*»))).TAGS)) } : free)).TYPES) ((v1390).TYPES)), FUNCS := (List.append ((({ TYPES := (List.append ((«cfree_blocktype» (blocktype')).TYPES) ((«$free_list» (List.map (fun catch' => «$free_catch» (catch')) («catch*»))).TYPES)), FUNCS := (List.append ((«cfree_blocktype» (blocktype')).FUNCS) ((«$free_list» (List.map (fun catch' => «$free_catch» (catch')) («catch*»))).FUNCS)), GLOBALS := (List.append ((«cfree_blocktype» (blocktype')).GLOBALS) ((«$free_list» (List.map (fun catch' => «$free_catch» (catch')) («catch*»))).GLOBALS)), TABLES := (List.append ((«cfree_blocktype» (blocktype')).TABLES) ((«$free_list» (List.map (fun catch' => «$free_catch» (catch')) («catch*»))).TABLES)), MEMS := (List.append ((«cfree_blocktype» (blocktype')).MEMS) ((«$free_list» (List.map (fun catch' => «$free_catch» (catch')) («catch*»))).MEMS)), ELEMS := (List.append ((«cfree_blocktype» (blocktype')).ELEMS) ((«$free_list» (List.map (fun catch' => «$free_catch» (catch')) («catch*»))).ELEMS)), DATAS := (List.append ((«cfree_blocktype» (blocktype')).DATAS) ((«$free_list» (List.map (fun catch' => «$free_catch» (catch')) («catch*»))).DATAS)), LOCALS := (List.append ((«cfree_blocktype» (blocktype')).LOCALS) ((«$free_list» (List.map (fun catch' => «$free_catch» (catch')) («catch*»))).LOCALS)), LABELS := (List.append ((«cfree_blocktype» (blocktype')).LABELS) ((«$free_list» (List.map (fun catch' => «$free_catch» (catch')) («catch*»))).LABELS)), TAGS := (List.append ((«cfree_blocktype» (blocktype')).TAGS) ((«$free_list» (List.map (fun catch' => «$free_catch» (catch')) («catch*»))).TAGS)) } : free)).FUNCS) ((v1390).FUNCS)), GLOBALS := (List.append ((({ TYPES := (List.append ((«cfree_blocktype» (blocktype')).TYPES) ((«$free_list» (List.map (fun catch' => «$free_catch» (catch')) («catch*»))).TYPES)), FUNCS := (List.append ((«cfree_blocktype» (blocktype')).FUNCS) ((«$free_list» (List.map (fun catch' => «$free_catch» (catch')) («catch*»))).FUNCS)), GLOBALS := (List.append ((«cfree_blocktype» (blocktype')).GLOBALS) ((«$free_list» (List.map (fun catch' => «$free_catch» (catch')) («catch*»))).GLOBALS)), TABLES := (List.append ((«cfree_blocktype» (blocktype')).TABLES) ((«$free_list» (List.map (fun catch' => «$free_catch» (catch')) («catch*»))).TABLES)), MEMS := (List.append ((«cfree_blocktype» (blocktype')).MEMS) ((«$free_list» (List.map (fun catch' => «$free_catch» (catch')) («catch*»))).MEMS)), ELEMS := (List.append ((«cfree_blocktype» (blocktype')).ELEMS) ((«$free_list» (List.map (fun catch' => «$free_catch» (catch')) («catch*»))).ELEMS)), DATAS := (List.append ((«cfree_blocktype» (blocktype')).DATAS) ((«$free_list» (List.map (fun catch' => «$free_catch» (catch')) («catch*»))).DATAS)), LOCALS := (List.append ((«cfree_blocktype» (blocktype')).LOCALS) ((«$free_list» (List.map (fun catch' => «$free_catch» (catch')) («catch*»))).LOCALS)), LABELS := (List.append ((«cfree_blocktype» (blocktype')).LABELS) ((«$free_list» (List.map (fun catch' => «$free_catch» (catch')) («catch*»))).LABELS)), TAGS := (List.append ((«cfree_blocktype» (blocktype')).TAGS) ((«$free_list» (List.map (fun catch' => «$free_catch» (catch')) («catch*»))).TAGS)) } : free)).GLOBALS) ((v1390).GLOBALS)), TABLES := (List.append ((({ TYPES := (List.append ((«cfree_blocktype» (blocktype')).TYPES) ((«$free_list» (List.map (fun catch' => «$free_catch» (catch')) («catch*»))).TYPES)), FUNCS := (List.append ((«cfree_blocktype» (blocktype')).FUNCS) ((«$free_list» (List.map (fun catch' => «$free_catch» (catch')) («catch*»))).FUNCS)), GLOBALS := (List.append ((«cfree_blocktype» (blocktype')).GLOBALS) ((«$free_list» (List.map (fun catch' => «$free_catch» (catch')) («catch*»))).GLOBALS)), TABLES := (List.append ((«cfree_blocktype» (blocktype')).TABLES) ((«$free_list» (List.map (fun catch' => «$free_catch» (catch')) («catch*»))).TABLES)), MEMS := (List.append ((«cfree_blocktype» (blocktype')).MEMS) ((«$free_list» (List.map (fun catch' => «$free_catch» (catch')) («catch*»))).MEMS)), ELEMS := (List.append ((«cfree_blocktype» (blocktype')).ELEMS) ((«$free_list» (List.map (fun catch' => «$free_catch» (catch')) («catch*»))).ELEMS)), DATAS := (List.append ((«cfree_blocktype» (blocktype')).DATAS) ((«$free_list» (List.map (fun catch' => «$free_catch» (catch')) («catch*»))).DATAS)), LOCALS := (List.append ((«cfree_blocktype» (blocktype')).LOCALS) ((«$free_list» (List.map (fun catch' => «$free_catch» (catch')) («catch*»))).LOCALS)), LABELS := (List.append ((«cfree_blocktype» (blocktype')).LABELS) ((«$free_list» (List.map (fun catch' => «$free_catch» (catch')) («catch*»))).LABELS)), TAGS := (List.append ((«cfree_blocktype» (blocktype')).TAGS) ((«$free_list» (List.map (fun catch' => «$free_catch» (catch')) («catch*»))).TAGS)) } : free)).TABLES) ((v1390).TABLES)), MEMS := (List.append ((({ TYPES := (List.append ((«cfree_blocktype» (blocktype')).TYPES) ((«$free_list» (List.map (fun catch' => «$free_catch» (catch')) («catch*»))).TYPES)), FUNCS := (List.append ((«cfree_blocktype» (blocktype')).FUNCS) ((«$free_list» (List.map (fun catch' => «$free_catch» (catch')) («catch*»))).FUNCS)), GLOBALS := (List.append ((«cfree_blocktype» (blocktype')).GLOBALS) ((«$free_list» (List.map (fun catch' => «$free_catch» (catch')) («catch*»))).GLOBALS)), TABLES := (List.append ((«cfree_blocktype» (blocktype')).TABLES) ((«$free_list» (List.map (fun catch' => «$free_catch» (catch')) («catch*»))).TABLES)), MEMS := (List.append ((«cfree_blocktype» (blocktype')).MEMS) ((«$free_list» (List.map (fun catch' => «$free_catch» (catch')) («catch*»))).MEMS)), ELEMS := (List.append ((«cfree_blocktype» (blocktype')).ELEMS) ((«$free_list» (List.map (fun catch' => «$free_catch» (catch')) («catch*»))).ELEMS)), DATAS := (List.append ((«cfree_blocktype» (blocktype')).DATAS) ((«$free_list» (List.map (fun catch' => «$free_catch» (catch')) («catch*»))).DATAS)), LOCALS := (List.append ((«cfree_blocktype» (blocktype')).LOCALS) ((«$free_list» (List.map (fun catch' => «$free_catch» (catch')) («catch*»))).LOCALS)), LABELS := (List.append ((«cfree_blocktype» (blocktype')).LABELS) ((«$free_list» (List.map (fun catch' => «$free_catch» (catch')) («catch*»))).LABELS)), TAGS := (List.append ((«cfree_blocktype» (blocktype')).TAGS) ((«$free_list» (List.map (fun catch' => «$free_catch» (catch')) («catch*»))).TAGS)) } : free)).MEMS) ((v1390).MEMS)), ELEMS := (List.append ((({ TYPES := (List.append ((«cfree_blocktype» (blocktype')).TYPES) ((«$free_list» (List.map (fun catch' => «$free_catch» (catch')) («catch*»))).TYPES)), FUNCS := (List.append ((«cfree_blocktype» (blocktype')).FUNCS) ((«$free_list» (List.map (fun catch' => «$free_catch» (catch')) («catch*»))).FUNCS)), GLOBALS := (List.append ((«cfree_blocktype» (blocktype')).GLOBALS) ((«$free_list» (List.map (fun catch' => «$free_catch» (catch')) («catch*»))).GLOBALS)), TABLES := (List.append ((«cfree_blocktype» (blocktype')).TABLES) ((«$free_list» (List.map (fun catch' => «$free_catch» (catch')) («catch*»))).TABLES)), MEMS := (List.append ((«cfree_blocktype» (blocktype')).MEMS) ((«$free_list» (List.map (fun catch' => «$free_catch» (catch')) («catch*»))).MEMS)), ELEMS := (List.append ((«cfree_blocktype» (blocktype')).ELEMS) ((«$free_list» (List.map (fun catch' => «$free_catch» (catch')) («catch*»))).ELEMS)), DATAS := (List.append ((«cfree_blocktype» (blocktype')).DATAS) ((«$free_list» (List.map (fun catch' => «$free_catch» (catch')) («catch*»))).DATAS)), LOCALS := (List.append ((«cfree_blocktype» (blocktype')).LOCALS) ((«$free_list» (List.map (fun catch' => «$free_catch» (catch')) («catch*»))).LOCALS)), LABELS := (List.append ((«cfree_blocktype» (blocktype')).LABELS) ((«$free_list» (List.map (fun catch' => «$free_catch» (catch')) («catch*»))).LABELS)), TAGS := (List.append ((«cfree_blocktype» (blocktype')).TAGS) ((«$free_list» (List.map (fun catch' => «$free_catch» (catch')) («catch*»))).TAGS)) } : free)).ELEMS) ((v1390).ELEMS)), DATAS := (List.append ((({ TYPES := (List.append ((«cfree_blocktype» (blocktype')).TYPES) ((«$free_list» (List.map (fun catch' => «$free_catch» (catch')) («catch*»))).TYPES)), FUNCS := (List.append ((«cfree_blocktype» (blocktype')).FUNCS) ((«$free_list» (List.map (fun catch' => «$free_catch» (catch')) («catch*»))).FUNCS)), GLOBALS := (List.append ((«cfree_blocktype» (blocktype')).GLOBALS) ((«$free_list» (List.map (fun catch' => «$free_catch» (catch')) («catch*»))).GLOBALS)), TABLES := (List.append ((«cfree_blocktype» (blocktype')).TABLES) ((«$free_list» (List.map (fun catch' => «$free_catch» (catch')) («catch*»))).TABLES)), MEMS := (List.append ((«cfree_blocktype» (blocktype')).MEMS) ((«$free_list» (List.map (fun catch' => «$free_catch» (catch')) («catch*»))).MEMS)), ELEMS := (List.append ((«cfree_blocktype» (blocktype')).ELEMS) ((«$free_list» (List.map (fun catch' => «$free_catch» (catch')) («catch*»))).ELEMS)), DATAS := (List.append ((«cfree_blocktype» (blocktype')).DATAS) ((«$free_list» (List.map (fun catch' => «$free_catch» (catch')) («catch*»))).DATAS)), LOCALS := (List.append ((«cfree_blocktype» (blocktype')).LOCALS) ((«$free_list» (List.map (fun catch' => «$free_catch» (catch')) («catch*»))).LOCALS)), LABELS := (List.append ((«cfree_blocktype» (blocktype')).LABELS) ((«$free_list» (List.map (fun catch' => «$free_catch» (catch')) («catch*»))).LABELS)), TAGS := (List.append ((«cfree_blocktype» (blocktype')).TAGS) ((«$free_list» (List.map (fun catch' => «$free_catch» (catch')) («catch*»))).TAGS)) } : free)).DATAS) ((v1390).DATAS)), LOCALS := (List.append ((({ TYPES := (List.append ((«cfree_blocktype» (blocktype')).TYPES) ((«$free_list» (List.map (fun catch' => «$free_catch» (catch')) («catch*»))).TYPES)), FUNCS := (List.append ((«cfree_blocktype» (blocktype')).FUNCS) ((«$free_list» (List.map (fun catch' => «$free_catch» (catch')) («catch*»))).FUNCS)), GLOBALS := (List.append ((«cfree_blocktype» (blocktype')).GLOBALS) ((«$free_list» (List.map (fun catch' => «$free_catch» (catch')) («catch*»))).GLOBALS)), TABLES := (List.append ((«cfree_blocktype» (blocktype')).TABLES) ((«$free_list» (List.map (fun catch' => «$free_catch» (catch')) («catch*»))).TABLES)), MEMS := (List.append ((«cfree_blocktype» (blocktype')).MEMS) ((«$free_list» (List.map (fun catch' => «$free_catch» (catch')) («catch*»))).MEMS)), ELEMS := (List.append ((«cfree_blocktype» (blocktype')).ELEMS) ((«$free_list» (List.map (fun catch' => «$free_catch» (catch')) («catch*»))).ELEMS)), DATAS := (List.append ((«cfree_blocktype» (blocktype')).DATAS) ((«$free_list» (List.map (fun catch' => «$free_catch» (catch')) («catch*»))).DATAS)), LOCALS := (List.append ((«cfree_blocktype» (blocktype')).LOCALS) ((«$free_list» (List.map (fun catch' => «$free_catch» (catch')) («catch*»))).LOCALS)), LABELS := (List.append ((«cfree_blocktype» (blocktype')).LABELS) ((«$free_list» (List.map (fun catch' => «$free_catch» (catch')) («catch*»))).LABELS)), TAGS := (List.append ((«cfree_blocktype» (blocktype')).TAGS) ((«$free_list» (List.map (fun catch' => «$free_catch» (catch')) («catch*»))).TAGS)) } : free)).LOCALS) ((v1390).LOCALS)), LABELS := (List.append ((({ TYPES := (List.append ((«cfree_blocktype» (blocktype')).TYPES) ((«$free_list» (List.map (fun catch' => «$free_catch» (catch')) («catch*»))).TYPES)), FUNCS := (List.append ((«cfree_blocktype» (blocktype')).FUNCS) ((«$free_list» (List.map (fun catch' => «$free_catch» (catch')) («catch*»))).FUNCS)), GLOBALS := (List.append ((«cfree_blocktype» (blocktype')).GLOBALS) ((«$free_list» (List.map (fun catch' => «$free_catch» (catch')) («catch*»))).GLOBALS)), TABLES := (List.append ((«cfree_blocktype» (blocktype')).TABLES) ((«$free_list» (List.map (fun catch' => «$free_catch» (catch')) («catch*»))).TABLES)), MEMS := (List.append ((«cfree_blocktype» (blocktype')).MEMS) ((«$free_list» (List.map (fun catch' => «$free_catch» (catch')) («catch*»))).MEMS)), ELEMS := (List.append ((«cfree_blocktype» (blocktype')).ELEMS) ((«$free_list» (List.map (fun catch' => «$free_catch» (catch')) («catch*»))).ELEMS)), DATAS := (List.append ((«cfree_blocktype» (blocktype')).DATAS) ((«$free_list» (List.map (fun catch' => «$free_catch» (catch')) («catch*»))).DATAS)), LOCALS := (List.append ((«cfree_blocktype» (blocktype')).LOCALS) ((«$free_list» (List.map (fun catch' => «$free_catch» (catch')) («catch*»))).LOCALS)), LABELS := (List.append ((«cfree_blocktype» (blocktype')).LABELS) ((«$free_list» (List.map (fun catch' => «$free_catch» (catch')) («catch*»))).LABELS)), TAGS := (List.append ((«cfree_blocktype» (blocktype')).TAGS) ((«$free_list» (List.map (fun catch' => «$free_catch» (catch')) («catch*»))).TAGS)) } : free)).LABELS) ((v1390).LABELS)), TAGS := (List.append ((({ TYPES := (List.append ((«cfree_blocktype» (blocktype')).TYPES) ((«$free_list» (List.map (fun catch' => «$free_catch» (catch')) («catch*»))).TYPES)), FUNCS := (List.append ((«cfree_blocktype» (blocktype')).FUNCS) ((«$free_list» (List.map (fun catch' => «$free_catch» (catch')) («catch*»))).FUNCS)), GLOBALS := (List.append ((«cfree_blocktype» (blocktype')).GLOBALS) ((«$free_list» (List.map (fun catch' => «$free_catch» (catch')) («catch*»))).GLOBALS)), TABLES := (List.append ((«cfree_blocktype» (blocktype')).TABLES) ((«$free_list» (List.map (fun catch' => «$free_catch» (catch')) («catch*»))).TABLES)), MEMS := (List.append ((«cfree_blocktype» (blocktype')).MEMS) ((«$free_list» (List.map (fun catch' => «$free_catch» (catch')) («catch*»))).MEMS)), ELEMS := (List.append ((«cfree_blocktype» (blocktype')).ELEMS) ((«$free_list» (List.map (fun catch' => «$free_catch» (catch')) («catch*»))).ELEMS)), DATAS := (List.append ((«cfree_blocktype» (blocktype')).DATAS) ((«$free_list» (List.map (fun catch' => «$free_catch» (catch')) («catch*»))).DATAS)), LOCALS := (List.append ((«cfree_blocktype» (blocktype')).LOCALS) ((«$free_list» (List.map (fun catch' => «$free_catch» (catch')) («catch*»))).LOCALS)), LABELS := (List.append ((«cfree_blocktype» (blocktype')).LABELS) ((«$free_list» (List.map (fun catch' => «$free_catch» (catch')) («catch*»))).LABELS)), TAGS := (List.append ((«cfree_blocktype» (blocktype')).TAGS) ((«$free_list» (List.map (fun catch' => «$free_catch» (catch')) («catch*»))).TAGS)) } : free)).TAGS) ((v1390).TAGS)) } : free))) >>= fun v1391 => some (v1391)) | _ => κ24 () : Option (free))
  let κ22 := fun (_ : Unit) => (match instr' with | instr.THROW_REF => (some (({ TYPES := [], FUNCS := [], GLOBALS := [], TABLES := [], MEMS := [], ELEMS := [], DATAS := [], LOCALS := [], LABELS := [], TAGS := [] } : free))) | _ => κ23 () : Option (free))
  let κ21 := fun (_ : Unit) => (match instr' with | instr.THROW (tagidx') => (some («$free_tagidx» (tagidx'))) | _ => κ22 () : Option (free))
  let κ20 := fun (_ : Unit) => (match instr' with | instr.RETURN_CALL_INDIRECT (tableidx') (typeuse') => (some (({ TYPES := (List.append ((«$free_tableidx» (tableidx')).TYPES) ((«cfree_typeuse» (typeuse')).TYPES)), FUNCS := (List.append ((«$free_tableidx» (tableidx')).FUNCS) ((«cfree_typeuse» (typeuse')).FUNCS)), GLOBALS := (List.append ((«$free_tableidx» (tableidx')).GLOBALS) ((«cfree_typeuse» (typeuse')).GLOBALS)), TABLES := (List.append ((«$free_tableidx» (tableidx')).TABLES) ((«cfree_typeuse» (typeuse')).TABLES)), MEMS := (List.append ((«$free_tableidx» (tableidx')).MEMS) ((«cfree_typeuse» (typeuse')).MEMS)), ELEMS := (List.append ((«$free_tableidx» (tableidx')).ELEMS) ((«cfree_typeuse» (typeuse')).ELEMS)), DATAS := (List.append ((«$free_tableidx» (tableidx')).DATAS) ((«cfree_typeuse» (typeuse')).DATAS)), LOCALS := (List.append ((«$free_tableidx» (tableidx')).LOCALS) ((«cfree_typeuse» (typeuse')).LOCALS)), LABELS := (List.append ((«$free_tableidx» (tableidx')).LABELS) ((«cfree_typeuse» (typeuse')).LABELS)), TAGS := (List.append ((«$free_tableidx» (tableidx')).TAGS) ((«cfree_typeuse» (typeuse')).TAGS)) } : free))) | _ => κ21 () : Option (free))
  let κ19 := fun (_ : Unit) => (match instr' with | instr.RETURN_CALL_REF (typeuse') => (some («cfree_typeuse» (typeuse'))) | _ => κ20 () : Option (free))
  let κ18 := fun (_ : Unit) => (match instr' with | instr.RETURN_CALL (funcidx') => (some («$free_funcidx» (funcidx'))) | _ => κ19 () : Option (free))
  let κ17 := fun (_ : Unit) => (match instr' with | instr.RETURN => (some (({ TYPES := [], FUNCS := [], GLOBALS := [], TABLES := [], MEMS := [], ELEMS := [], DATAS := [], LOCALS := [], LABELS := [], TAGS := [] } : free))) | _ => κ18 () : Option (free))
  let κ16 := fun (_ : Unit) => (match instr' with | instr.CALL_INDIRECT (tableidx') (typeuse') => (some (({ TYPES := (List.append ((«$free_tableidx» (tableidx')).TYPES) ((«cfree_typeuse» (typeuse')).TYPES)), FUNCS := (List.append ((«$free_tableidx» (tableidx')).FUNCS) ((«cfree_typeuse» (typeuse')).FUNCS)), GLOBALS := (List.append ((«$free_tableidx» (tableidx')).GLOBALS) ((«cfree_typeuse» (typeuse')).GLOBALS)), TABLES := (List.append ((«$free_tableidx» (tableidx')).TABLES) ((«cfree_typeuse» (typeuse')).TABLES)), MEMS := (List.append ((«$free_tableidx» (tableidx')).MEMS) ((«cfree_typeuse» (typeuse')).MEMS)), ELEMS := (List.append ((«$free_tableidx» (tableidx')).ELEMS) ((«cfree_typeuse» (typeuse')).ELEMS)), DATAS := (List.append ((«$free_tableidx» (tableidx')).DATAS) ((«cfree_typeuse» (typeuse')).DATAS)), LOCALS := (List.append ((«$free_tableidx» (tableidx')).LOCALS) ((«cfree_typeuse» (typeuse')).LOCALS)), LABELS := (List.append ((«$free_tableidx» (tableidx')).LABELS) ((«cfree_typeuse» (typeuse')).LABELS)), TAGS := (List.append ((«$free_tableidx» (tableidx')).TAGS) ((«cfree_typeuse» (typeuse')).TAGS)) } : free))) | _ => κ17 () : Option (free))
  let κ15 := fun (_ : Unit) => (match instr' with | instr.CALL_REF (typeuse') => (some («cfree_typeuse» (typeuse'))) | _ => κ16 () : Option (free))
  let κ14 := fun (_ : Unit) => (match instr' with | instr.CALL (funcidx') => (some («$free_funcidx» (funcidx'))) | _ => κ15 () : Option (free))
  let κ13 := fun (_ : Unit) => (match instr' with | instr.BR_ON_CAST_FAIL (labelidx') (reftype_1) (reftype_2) => (some (({ TYPES := (List.append ((({ TYPES := (List.append ((«$free_labelidx» (labelidx')).TYPES) ((«cfree_reftype» (reftype_1)).TYPES)), FUNCS := (List.append ((«$free_labelidx» (labelidx')).FUNCS) ((«cfree_reftype» (reftype_1)).FUNCS)), GLOBALS := (List.append ((«$free_labelidx» (labelidx')).GLOBALS) ((«cfree_reftype» (reftype_1)).GLOBALS)), TABLES := (List.append ((«$free_labelidx» (labelidx')).TABLES) ((«cfree_reftype» (reftype_1)).TABLES)), MEMS := (List.append ((«$free_labelidx» (labelidx')).MEMS) ((«cfree_reftype» (reftype_1)).MEMS)), ELEMS := (List.append ((«$free_labelidx» (labelidx')).ELEMS) ((«cfree_reftype» (reftype_1)).ELEMS)), DATAS := (List.append ((«$free_labelidx» (labelidx')).DATAS) ((«cfree_reftype» (reftype_1)).DATAS)), LOCALS := (List.append ((«$free_labelidx» (labelidx')).LOCALS) ((«cfree_reftype» (reftype_1)).LOCALS)), LABELS := (List.append ((«$free_labelidx» (labelidx')).LABELS) ((«cfree_reftype» (reftype_1)).LABELS)), TAGS := (List.append ((«$free_labelidx» (labelidx')).TAGS) ((«cfree_reftype» (reftype_1)).TAGS)) } : free)).TYPES) ((«cfree_reftype» (reftype_2)).TYPES)), FUNCS := (List.append ((({ TYPES := (List.append ((«$free_labelidx» (labelidx')).TYPES) ((«cfree_reftype» (reftype_1)).TYPES)), FUNCS := (List.append ((«$free_labelidx» (labelidx')).FUNCS) ((«cfree_reftype» (reftype_1)).FUNCS)), GLOBALS := (List.append ((«$free_labelidx» (labelidx')).GLOBALS) ((«cfree_reftype» (reftype_1)).GLOBALS)), TABLES := (List.append ((«$free_labelidx» (labelidx')).TABLES) ((«cfree_reftype» (reftype_1)).TABLES)), MEMS := (List.append ((«$free_labelidx» (labelidx')).MEMS) ((«cfree_reftype» (reftype_1)).MEMS)), ELEMS := (List.append ((«$free_labelidx» (labelidx')).ELEMS) ((«cfree_reftype» (reftype_1)).ELEMS)), DATAS := (List.append ((«$free_labelidx» (labelidx')).DATAS) ((«cfree_reftype» (reftype_1)).DATAS)), LOCALS := (List.append ((«$free_labelidx» (labelidx')).LOCALS) ((«cfree_reftype» (reftype_1)).LOCALS)), LABELS := (List.append ((«$free_labelidx» (labelidx')).LABELS) ((«cfree_reftype» (reftype_1)).LABELS)), TAGS := (List.append ((«$free_labelidx» (labelidx')).TAGS) ((«cfree_reftype» (reftype_1)).TAGS)) } : free)).FUNCS) ((«cfree_reftype» (reftype_2)).FUNCS)), GLOBALS := (List.append ((({ TYPES := (List.append ((«$free_labelidx» (labelidx')).TYPES) ((«cfree_reftype» (reftype_1)).TYPES)), FUNCS := (List.append ((«$free_labelidx» (labelidx')).FUNCS) ((«cfree_reftype» (reftype_1)).FUNCS)), GLOBALS := (List.append ((«$free_labelidx» (labelidx')).GLOBALS) ((«cfree_reftype» (reftype_1)).GLOBALS)), TABLES := (List.append ((«$free_labelidx» (labelidx')).TABLES) ((«cfree_reftype» (reftype_1)).TABLES)), MEMS := (List.append ((«$free_labelidx» (labelidx')).MEMS) ((«cfree_reftype» (reftype_1)).MEMS)), ELEMS := (List.append ((«$free_labelidx» (labelidx')).ELEMS) ((«cfree_reftype» (reftype_1)).ELEMS)), DATAS := (List.append ((«$free_labelidx» (labelidx')).DATAS) ((«cfree_reftype» (reftype_1)).DATAS)), LOCALS := (List.append ((«$free_labelidx» (labelidx')).LOCALS) ((«cfree_reftype» (reftype_1)).LOCALS)), LABELS := (List.append ((«$free_labelidx» (labelidx')).LABELS) ((«cfree_reftype» (reftype_1)).LABELS)), TAGS := (List.append ((«$free_labelidx» (labelidx')).TAGS) ((«cfree_reftype» (reftype_1)).TAGS)) } : free)).GLOBALS) ((«cfree_reftype» (reftype_2)).GLOBALS)), TABLES := (List.append ((({ TYPES := (List.append ((«$free_labelidx» (labelidx')).TYPES) ((«cfree_reftype» (reftype_1)).TYPES)), FUNCS := (List.append ((«$free_labelidx» (labelidx')).FUNCS) ((«cfree_reftype» (reftype_1)).FUNCS)), GLOBALS := (List.append ((«$free_labelidx» (labelidx')).GLOBALS) ((«cfree_reftype» (reftype_1)).GLOBALS)), TABLES := (List.append ((«$free_labelidx» (labelidx')).TABLES) ((«cfree_reftype» (reftype_1)).TABLES)), MEMS := (List.append ((«$free_labelidx» (labelidx')).MEMS) ((«cfree_reftype» (reftype_1)).MEMS)), ELEMS := (List.append ((«$free_labelidx» (labelidx')).ELEMS) ((«cfree_reftype» (reftype_1)).ELEMS)), DATAS := (List.append ((«$free_labelidx» (labelidx')).DATAS) ((«cfree_reftype» (reftype_1)).DATAS)), LOCALS := (List.append ((«$free_labelidx» (labelidx')).LOCALS) ((«cfree_reftype» (reftype_1)).LOCALS)), LABELS := (List.append ((«$free_labelidx» (labelidx')).LABELS) ((«cfree_reftype» (reftype_1)).LABELS)), TAGS := (List.append ((«$free_labelidx» (labelidx')).TAGS) ((«cfree_reftype» (reftype_1)).TAGS)) } : free)).TABLES) ((«cfree_reftype» (reftype_2)).TABLES)), MEMS := (List.append ((({ TYPES := (List.append ((«$free_labelidx» (labelidx')).TYPES) ((«cfree_reftype» (reftype_1)).TYPES)), FUNCS := (List.append ((«$free_labelidx» (labelidx')).FUNCS) ((«cfree_reftype» (reftype_1)).FUNCS)), GLOBALS := (List.append ((«$free_labelidx» (labelidx')).GLOBALS) ((«cfree_reftype» (reftype_1)).GLOBALS)), TABLES := (List.append ((«$free_labelidx» (labelidx')).TABLES) ((«cfree_reftype» (reftype_1)).TABLES)), MEMS := (List.append ((«$free_labelidx» (labelidx')).MEMS) ((«cfree_reftype» (reftype_1)).MEMS)), ELEMS := (List.append ((«$free_labelidx» (labelidx')).ELEMS) ((«cfree_reftype» (reftype_1)).ELEMS)), DATAS := (List.append ((«$free_labelidx» (labelidx')).DATAS) ((«cfree_reftype» (reftype_1)).DATAS)), LOCALS := (List.append ((«$free_labelidx» (labelidx')).LOCALS) ((«cfree_reftype» (reftype_1)).LOCALS)), LABELS := (List.append ((«$free_labelidx» (labelidx')).LABELS) ((«cfree_reftype» (reftype_1)).LABELS)), TAGS := (List.append ((«$free_labelidx» (labelidx')).TAGS) ((«cfree_reftype» (reftype_1)).TAGS)) } : free)).MEMS) ((«cfree_reftype» (reftype_2)).MEMS)), ELEMS := (List.append ((({ TYPES := (List.append ((«$free_labelidx» (labelidx')).TYPES) ((«cfree_reftype» (reftype_1)).TYPES)), FUNCS := (List.append ((«$free_labelidx» (labelidx')).FUNCS) ((«cfree_reftype» (reftype_1)).FUNCS)), GLOBALS := (List.append ((«$free_labelidx» (labelidx')).GLOBALS) ((«cfree_reftype» (reftype_1)).GLOBALS)), TABLES := (List.append ((«$free_labelidx» (labelidx')).TABLES) ((«cfree_reftype» (reftype_1)).TABLES)), MEMS := (List.append ((«$free_labelidx» (labelidx')).MEMS) ((«cfree_reftype» (reftype_1)).MEMS)), ELEMS := (List.append ((«$free_labelidx» (labelidx')).ELEMS) ((«cfree_reftype» (reftype_1)).ELEMS)), DATAS := (List.append ((«$free_labelidx» (labelidx')).DATAS) ((«cfree_reftype» (reftype_1)).DATAS)), LOCALS := (List.append ((«$free_labelidx» (labelidx')).LOCALS) ((«cfree_reftype» (reftype_1)).LOCALS)), LABELS := (List.append ((«$free_labelidx» (labelidx')).LABELS) ((«cfree_reftype» (reftype_1)).LABELS)), TAGS := (List.append ((«$free_labelidx» (labelidx')).TAGS) ((«cfree_reftype» (reftype_1)).TAGS)) } : free)).ELEMS) ((«cfree_reftype» (reftype_2)).ELEMS)), DATAS := (List.append ((({ TYPES := (List.append ((«$free_labelidx» (labelidx')).TYPES) ((«cfree_reftype» (reftype_1)).TYPES)), FUNCS := (List.append ((«$free_labelidx» (labelidx')).FUNCS) ((«cfree_reftype» (reftype_1)).FUNCS)), GLOBALS := (List.append ((«$free_labelidx» (labelidx')).GLOBALS) ((«cfree_reftype» (reftype_1)).GLOBALS)), TABLES := (List.append ((«$free_labelidx» (labelidx')).TABLES) ((«cfree_reftype» (reftype_1)).TABLES)), MEMS := (List.append ((«$free_labelidx» (labelidx')).MEMS) ((«cfree_reftype» (reftype_1)).MEMS)), ELEMS := (List.append ((«$free_labelidx» (labelidx')).ELEMS) ((«cfree_reftype» (reftype_1)).ELEMS)), DATAS := (List.append ((«$free_labelidx» (labelidx')).DATAS) ((«cfree_reftype» (reftype_1)).DATAS)), LOCALS := (List.append ((«$free_labelidx» (labelidx')).LOCALS) ((«cfree_reftype» (reftype_1)).LOCALS)), LABELS := (List.append ((«$free_labelidx» (labelidx')).LABELS) ((«cfree_reftype» (reftype_1)).LABELS)), TAGS := (List.append ((«$free_labelidx» (labelidx')).TAGS) ((«cfree_reftype» (reftype_1)).TAGS)) } : free)).DATAS) ((«cfree_reftype» (reftype_2)).DATAS)), LOCALS := (List.append ((({ TYPES := (List.append ((«$free_labelidx» (labelidx')).TYPES) ((«cfree_reftype» (reftype_1)).TYPES)), FUNCS := (List.append ((«$free_labelidx» (labelidx')).FUNCS) ((«cfree_reftype» (reftype_1)).FUNCS)), GLOBALS := (List.append ((«$free_labelidx» (labelidx')).GLOBALS) ((«cfree_reftype» (reftype_1)).GLOBALS)), TABLES := (List.append ((«$free_labelidx» (labelidx')).TABLES) ((«cfree_reftype» (reftype_1)).TABLES)), MEMS := (List.append ((«$free_labelidx» (labelidx')).MEMS) ((«cfree_reftype» (reftype_1)).MEMS)), ELEMS := (List.append ((«$free_labelidx» (labelidx')).ELEMS) ((«cfree_reftype» (reftype_1)).ELEMS)), DATAS := (List.append ((«$free_labelidx» (labelidx')).DATAS) ((«cfree_reftype» (reftype_1)).DATAS)), LOCALS := (List.append ((«$free_labelidx» (labelidx')).LOCALS) ((«cfree_reftype» (reftype_1)).LOCALS)), LABELS := (List.append ((«$free_labelidx» (labelidx')).LABELS) ((«cfree_reftype» (reftype_1)).LABELS)), TAGS := (List.append ((«$free_labelidx» (labelidx')).TAGS) ((«cfree_reftype» (reftype_1)).TAGS)) } : free)).LOCALS) ((«cfree_reftype» (reftype_2)).LOCALS)), LABELS := (List.append ((({ TYPES := (List.append ((«$free_labelidx» (labelidx')).TYPES) ((«cfree_reftype» (reftype_1)).TYPES)), FUNCS := (List.append ((«$free_labelidx» (labelidx')).FUNCS) ((«cfree_reftype» (reftype_1)).FUNCS)), GLOBALS := (List.append ((«$free_labelidx» (labelidx')).GLOBALS) ((«cfree_reftype» (reftype_1)).GLOBALS)), TABLES := (List.append ((«$free_labelidx» (labelidx')).TABLES) ((«cfree_reftype» (reftype_1)).TABLES)), MEMS := (List.append ((«$free_labelidx» (labelidx')).MEMS) ((«cfree_reftype» (reftype_1)).MEMS)), ELEMS := (List.append ((«$free_labelidx» (labelidx')).ELEMS) ((«cfree_reftype» (reftype_1)).ELEMS)), DATAS := (List.append ((«$free_labelidx» (labelidx')).DATAS) ((«cfree_reftype» (reftype_1)).DATAS)), LOCALS := (List.append ((«$free_labelidx» (labelidx')).LOCALS) ((«cfree_reftype» (reftype_1)).LOCALS)), LABELS := (List.append ((«$free_labelidx» (labelidx')).LABELS) ((«cfree_reftype» (reftype_1)).LABELS)), TAGS := (List.append ((«$free_labelidx» (labelidx')).TAGS) ((«cfree_reftype» (reftype_1)).TAGS)) } : free)).LABELS) ((«cfree_reftype» (reftype_2)).LABELS)), TAGS := (List.append ((({ TYPES := (List.append ((«$free_labelidx» (labelidx')).TYPES) ((«cfree_reftype» (reftype_1)).TYPES)), FUNCS := (List.append ((«$free_labelidx» (labelidx')).FUNCS) ((«cfree_reftype» (reftype_1)).FUNCS)), GLOBALS := (List.append ((«$free_labelidx» (labelidx')).GLOBALS) ((«cfree_reftype» (reftype_1)).GLOBALS)), TABLES := (List.append ((«$free_labelidx» (labelidx')).TABLES) ((«cfree_reftype» (reftype_1)).TABLES)), MEMS := (List.append ((«$free_labelidx» (labelidx')).MEMS) ((«cfree_reftype» (reftype_1)).MEMS)), ELEMS := (List.append ((«$free_labelidx» (labelidx')).ELEMS) ((«cfree_reftype» (reftype_1)).ELEMS)), DATAS := (List.append ((«$free_labelidx» (labelidx')).DATAS) ((«cfree_reftype» (reftype_1)).DATAS)), LOCALS := (List.append ((«$free_labelidx» (labelidx')).LOCALS) ((«cfree_reftype» (reftype_1)).LOCALS)), LABELS := (List.append ((«$free_labelidx» (labelidx')).LABELS) ((«cfree_reftype» (reftype_1)).LABELS)), TAGS := (List.append ((«$free_labelidx» (labelidx')).TAGS) ((«cfree_reftype» (reftype_1)).TAGS)) } : free)).TAGS) ((«cfree_reftype» (reftype_2)).TAGS)) } : free))) | _ => κ14 () : Option (free))
  let κ12 := fun (_ : Unit) => (match instr' with | instr.BR_ON_CAST (labelidx') (reftype_1) (reftype_2) => (some (({ TYPES := (List.append ((({ TYPES := (List.append ((«$free_labelidx» (labelidx')).TYPES) ((«cfree_reftype» (reftype_1)).TYPES)), FUNCS := (List.append ((«$free_labelidx» (labelidx')).FUNCS) ((«cfree_reftype» (reftype_1)).FUNCS)), GLOBALS := (List.append ((«$free_labelidx» (labelidx')).GLOBALS) ((«cfree_reftype» (reftype_1)).GLOBALS)), TABLES := (List.append ((«$free_labelidx» (labelidx')).TABLES) ((«cfree_reftype» (reftype_1)).TABLES)), MEMS := (List.append ((«$free_labelidx» (labelidx')).MEMS) ((«cfree_reftype» (reftype_1)).MEMS)), ELEMS := (List.append ((«$free_labelidx» (labelidx')).ELEMS) ((«cfree_reftype» (reftype_1)).ELEMS)), DATAS := (List.append ((«$free_labelidx» (labelidx')).DATAS) ((«cfree_reftype» (reftype_1)).DATAS)), LOCALS := (List.append ((«$free_labelidx» (labelidx')).LOCALS) ((«cfree_reftype» (reftype_1)).LOCALS)), LABELS := (List.append ((«$free_labelidx» (labelidx')).LABELS) ((«cfree_reftype» (reftype_1)).LABELS)), TAGS := (List.append ((«$free_labelidx» (labelidx')).TAGS) ((«cfree_reftype» (reftype_1)).TAGS)) } : free)).TYPES) ((«cfree_reftype» (reftype_2)).TYPES)), FUNCS := (List.append ((({ TYPES := (List.append ((«$free_labelidx» (labelidx')).TYPES) ((«cfree_reftype» (reftype_1)).TYPES)), FUNCS := (List.append ((«$free_labelidx» (labelidx')).FUNCS) ((«cfree_reftype» (reftype_1)).FUNCS)), GLOBALS := (List.append ((«$free_labelidx» (labelidx')).GLOBALS) ((«cfree_reftype» (reftype_1)).GLOBALS)), TABLES := (List.append ((«$free_labelidx» (labelidx')).TABLES) ((«cfree_reftype» (reftype_1)).TABLES)), MEMS := (List.append ((«$free_labelidx» (labelidx')).MEMS) ((«cfree_reftype» (reftype_1)).MEMS)), ELEMS := (List.append ((«$free_labelidx» (labelidx')).ELEMS) ((«cfree_reftype» (reftype_1)).ELEMS)), DATAS := (List.append ((«$free_labelidx» (labelidx')).DATAS) ((«cfree_reftype» (reftype_1)).DATAS)), LOCALS := (List.append ((«$free_labelidx» (labelidx')).LOCALS) ((«cfree_reftype» (reftype_1)).LOCALS)), LABELS := (List.append ((«$free_labelidx» (labelidx')).LABELS) ((«cfree_reftype» (reftype_1)).LABELS)), TAGS := (List.append ((«$free_labelidx» (labelidx')).TAGS) ((«cfree_reftype» (reftype_1)).TAGS)) } : free)).FUNCS) ((«cfree_reftype» (reftype_2)).FUNCS)), GLOBALS := (List.append ((({ TYPES := (List.append ((«$free_labelidx» (labelidx')).TYPES) ((«cfree_reftype» (reftype_1)).TYPES)), FUNCS := (List.append ((«$free_labelidx» (labelidx')).FUNCS) ((«cfree_reftype» (reftype_1)).FUNCS)), GLOBALS := (List.append ((«$free_labelidx» (labelidx')).GLOBALS) ((«cfree_reftype» (reftype_1)).GLOBALS)), TABLES := (List.append ((«$free_labelidx» (labelidx')).TABLES) ((«cfree_reftype» (reftype_1)).TABLES)), MEMS := (List.append ((«$free_labelidx» (labelidx')).MEMS) ((«cfree_reftype» (reftype_1)).MEMS)), ELEMS := (List.append ((«$free_labelidx» (labelidx')).ELEMS) ((«cfree_reftype» (reftype_1)).ELEMS)), DATAS := (List.append ((«$free_labelidx» (labelidx')).DATAS) ((«cfree_reftype» (reftype_1)).DATAS)), LOCALS := (List.append ((«$free_labelidx» (labelidx')).LOCALS) ((«cfree_reftype» (reftype_1)).LOCALS)), LABELS := (List.append ((«$free_labelidx» (labelidx')).LABELS) ((«cfree_reftype» (reftype_1)).LABELS)), TAGS := (List.append ((«$free_labelidx» (labelidx')).TAGS) ((«cfree_reftype» (reftype_1)).TAGS)) } : free)).GLOBALS) ((«cfree_reftype» (reftype_2)).GLOBALS)), TABLES := (List.append ((({ TYPES := (List.append ((«$free_labelidx» (labelidx')).TYPES) ((«cfree_reftype» (reftype_1)).TYPES)), FUNCS := (List.append ((«$free_labelidx» (labelidx')).FUNCS) ((«cfree_reftype» (reftype_1)).FUNCS)), GLOBALS := (List.append ((«$free_labelidx» (labelidx')).GLOBALS) ((«cfree_reftype» (reftype_1)).GLOBALS)), TABLES := (List.append ((«$free_labelidx» (labelidx')).TABLES) ((«cfree_reftype» (reftype_1)).TABLES)), MEMS := (List.append ((«$free_labelidx» (labelidx')).MEMS) ((«cfree_reftype» (reftype_1)).MEMS)), ELEMS := (List.append ((«$free_labelidx» (labelidx')).ELEMS) ((«cfree_reftype» (reftype_1)).ELEMS)), DATAS := (List.append ((«$free_labelidx» (labelidx')).DATAS) ((«cfree_reftype» (reftype_1)).DATAS)), LOCALS := (List.append ((«$free_labelidx» (labelidx')).LOCALS) ((«cfree_reftype» (reftype_1)).LOCALS)), LABELS := (List.append ((«$free_labelidx» (labelidx')).LABELS) ((«cfree_reftype» (reftype_1)).LABELS)), TAGS := (List.append ((«$free_labelidx» (labelidx')).TAGS) ((«cfree_reftype» (reftype_1)).TAGS)) } : free)).TABLES) ((«cfree_reftype» (reftype_2)).TABLES)), MEMS := (List.append ((({ TYPES := (List.append ((«$free_labelidx» (labelidx')).TYPES) ((«cfree_reftype» (reftype_1)).TYPES)), FUNCS := (List.append ((«$free_labelidx» (labelidx')).FUNCS) ((«cfree_reftype» (reftype_1)).FUNCS)), GLOBALS := (List.append ((«$free_labelidx» (labelidx')).GLOBALS) ((«cfree_reftype» (reftype_1)).GLOBALS)), TABLES := (List.append ((«$free_labelidx» (labelidx')).TABLES) ((«cfree_reftype» (reftype_1)).TABLES)), MEMS := (List.append ((«$free_labelidx» (labelidx')).MEMS) ((«cfree_reftype» (reftype_1)).MEMS)), ELEMS := (List.append ((«$free_labelidx» (labelidx')).ELEMS) ((«cfree_reftype» (reftype_1)).ELEMS)), DATAS := (List.append ((«$free_labelidx» (labelidx')).DATAS) ((«cfree_reftype» (reftype_1)).DATAS)), LOCALS := (List.append ((«$free_labelidx» (labelidx')).LOCALS) ((«cfree_reftype» (reftype_1)).LOCALS)), LABELS := (List.append ((«$free_labelidx» (labelidx')).LABELS) ((«cfree_reftype» (reftype_1)).LABELS)), TAGS := (List.append ((«$free_labelidx» (labelidx')).TAGS) ((«cfree_reftype» (reftype_1)).TAGS)) } : free)).MEMS) ((«cfree_reftype» (reftype_2)).MEMS)), ELEMS := (List.append ((({ TYPES := (List.append ((«$free_labelidx» (labelidx')).TYPES) ((«cfree_reftype» (reftype_1)).TYPES)), FUNCS := (List.append ((«$free_labelidx» (labelidx')).FUNCS) ((«cfree_reftype» (reftype_1)).FUNCS)), GLOBALS := (List.append ((«$free_labelidx» (labelidx')).GLOBALS) ((«cfree_reftype» (reftype_1)).GLOBALS)), TABLES := (List.append ((«$free_labelidx» (labelidx')).TABLES) ((«cfree_reftype» (reftype_1)).TABLES)), MEMS := (List.append ((«$free_labelidx» (labelidx')).MEMS) ((«cfree_reftype» (reftype_1)).MEMS)), ELEMS := (List.append ((«$free_labelidx» (labelidx')).ELEMS) ((«cfree_reftype» (reftype_1)).ELEMS)), DATAS := (List.append ((«$free_labelidx» (labelidx')).DATAS) ((«cfree_reftype» (reftype_1)).DATAS)), LOCALS := (List.append ((«$free_labelidx» (labelidx')).LOCALS) ((«cfree_reftype» (reftype_1)).LOCALS)), LABELS := (List.append ((«$free_labelidx» (labelidx')).LABELS) ((«cfree_reftype» (reftype_1)).LABELS)), TAGS := (List.append ((«$free_labelidx» (labelidx')).TAGS) ((«cfree_reftype» (reftype_1)).TAGS)) } : free)).ELEMS) ((«cfree_reftype» (reftype_2)).ELEMS)), DATAS := (List.append ((({ TYPES := (List.append ((«$free_labelidx» (labelidx')).TYPES) ((«cfree_reftype» (reftype_1)).TYPES)), FUNCS := (List.append ((«$free_labelidx» (labelidx')).FUNCS) ((«cfree_reftype» (reftype_1)).FUNCS)), GLOBALS := (List.append ((«$free_labelidx» (labelidx')).GLOBALS) ((«cfree_reftype» (reftype_1)).GLOBALS)), TABLES := (List.append ((«$free_labelidx» (labelidx')).TABLES) ((«cfree_reftype» (reftype_1)).TABLES)), MEMS := (List.append ((«$free_labelidx» (labelidx')).MEMS) ((«cfree_reftype» (reftype_1)).MEMS)), ELEMS := (List.append ((«$free_labelidx» (labelidx')).ELEMS) ((«cfree_reftype» (reftype_1)).ELEMS)), DATAS := (List.append ((«$free_labelidx» (labelidx')).DATAS) ((«cfree_reftype» (reftype_1)).DATAS)), LOCALS := (List.append ((«$free_labelidx» (labelidx')).LOCALS) ((«cfree_reftype» (reftype_1)).LOCALS)), LABELS := (List.append ((«$free_labelidx» (labelidx')).LABELS) ((«cfree_reftype» (reftype_1)).LABELS)), TAGS := (List.append ((«$free_labelidx» (labelidx')).TAGS) ((«cfree_reftype» (reftype_1)).TAGS)) } : free)).DATAS) ((«cfree_reftype» (reftype_2)).DATAS)), LOCALS := (List.append ((({ TYPES := (List.append ((«$free_labelidx» (labelidx')).TYPES) ((«cfree_reftype» (reftype_1)).TYPES)), FUNCS := (List.append ((«$free_labelidx» (labelidx')).FUNCS) ((«cfree_reftype» (reftype_1)).FUNCS)), GLOBALS := (List.append ((«$free_labelidx» (labelidx')).GLOBALS) ((«cfree_reftype» (reftype_1)).GLOBALS)), TABLES := (List.append ((«$free_labelidx» (labelidx')).TABLES) ((«cfree_reftype» (reftype_1)).TABLES)), MEMS := (List.append ((«$free_labelidx» (labelidx')).MEMS) ((«cfree_reftype» (reftype_1)).MEMS)), ELEMS := (List.append ((«$free_labelidx» (labelidx')).ELEMS) ((«cfree_reftype» (reftype_1)).ELEMS)), DATAS := (List.append ((«$free_labelidx» (labelidx')).DATAS) ((«cfree_reftype» (reftype_1)).DATAS)), LOCALS := (List.append ((«$free_labelidx» (labelidx')).LOCALS) ((«cfree_reftype» (reftype_1)).LOCALS)), LABELS := (List.append ((«$free_labelidx» (labelidx')).LABELS) ((«cfree_reftype» (reftype_1)).LABELS)), TAGS := (List.append ((«$free_labelidx» (labelidx')).TAGS) ((«cfree_reftype» (reftype_1)).TAGS)) } : free)).LOCALS) ((«cfree_reftype» (reftype_2)).LOCALS)), LABELS := (List.append ((({ TYPES := (List.append ((«$free_labelidx» (labelidx')).TYPES) ((«cfree_reftype» (reftype_1)).TYPES)), FUNCS := (List.append ((«$free_labelidx» (labelidx')).FUNCS) ((«cfree_reftype» (reftype_1)).FUNCS)), GLOBALS := (List.append ((«$free_labelidx» (labelidx')).GLOBALS) ((«cfree_reftype» (reftype_1)).GLOBALS)), TABLES := (List.append ((«$free_labelidx» (labelidx')).TABLES) ((«cfree_reftype» (reftype_1)).TABLES)), MEMS := (List.append ((«$free_labelidx» (labelidx')).MEMS) ((«cfree_reftype» (reftype_1)).MEMS)), ELEMS := (List.append ((«$free_labelidx» (labelidx')).ELEMS) ((«cfree_reftype» (reftype_1)).ELEMS)), DATAS := (List.append ((«$free_labelidx» (labelidx')).DATAS) ((«cfree_reftype» (reftype_1)).DATAS)), LOCALS := (List.append ((«$free_labelidx» (labelidx')).LOCALS) ((«cfree_reftype» (reftype_1)).LOCALS)), LABELS := (List.append ((«$free_labelidx» (labelidx')).LABELS) ((«cfree_reftype» (reftype_1)).LABELS)), TAGS := (List.append ((«$free_labelidx» (labelidx')).TAGS) ((«cfree_reftype» (reftype_1)).TAGS)) } : free)).LABELS) ((«cfree_reftype» (reftype_2)).LABELS)), TAGS := (List.append ((({ TYPES := (List.append ((«$free_labelidx» (labelidx')).TYPES) ((«cfree_reftype» (reftype_1)).TYPES)), FUNCS := (List.append ((«$free_labelidx» (labelidx')).FUNCS) ((«cfree_reftype» (reftype_1)).FUNCS)), GLOBALS := (List.append ((«$free_labelidx» (labelidx')).GLOBALS) ((«cfree_reftype» (reftype_1)).GLOBALS)), TABLES := (List.append ((«$free_labelidx» (labelidx')).TABLES) ((«cfree_reftype» (reftype_1)).TABLES)), MEMS := (List.append ((«$free_labelidx» (labelidx')).MEMS) ((«cfree_reftype» (reftype_1)).MEMS)), ELEMS := (List.append ((«$free_labelidx» (labelidx')).ELEMS) ((«cfree_reftype» (reftype_1)).ELEMS)), DATAS := (List.append ((«$free_labelidx» (labelidx')).DATAS) ((«cfree_reftype» (reftype_1)).DATAS)), LOCALS := (List.append ((«$free_labelidx» (labelidx')).LOCALS) ((«cfree_reftype» (reftype_1)).LOCALS)), LABELS := (List.append ((«$free_labelidx» (labelidx')).LABELS) ((«cfree_reftype» (reftype_1)).LABELS)), TAGS := (List.append ((«$free_labelidx» (labelidx')).TAGS) ((«cfree_reftype» (reftype_1)).TAGS)) } : free)).TAGS) ((«cfree_reftype» (reftype_2)).TAGS)) } : free))) | _ => κ13 () : Option (free))
  let κ11 := fun (_ : Unit) => (match instr' with | instr.BR_ON_NON_NULL (labelidx') => (some («$free_labelidx» (labelidx'))) | _ => κ12 () : Option (free))
  let κ10 := fun (_ : Unit) => (match instr' with | instr.BR_ON_NULL (labelidx') => (some («$free_labelidx» (labelidx'))) | _ => κ11 () : Option (free))
  let κ9 := fun (_ : Unit) => (match instr' with | instr.BR_TABLE («labelidx*») (labelidx') => (some (({ TYPES := (List.append ((«$free_list» (List.map (fun labelidx'' => «$free_labelidx» (labelidx'')) («labelidx*»))).TYPES) ((«$free_labelidx» (labelidx')).TYPES)), FUNCS := (List.append ((«$free_list» (List.map (fun labelidx'' => «$free_labelidx» (labelidx'')) («labelidx*»))).FUNCS) ((«$free_labelidx» (labelidx')).FUNCS)), GLOBALS := (List.append ((«$free_list» (List.map (fun labelidx'' => «$free_labelidx» (labelidx'')) («labelidx*»))).GLOBALS) ((«$free_labelidx» (labelidx')).GLOBALS)), TABLES := (List.append ((«$free_list» (List.map (fun labelidx'' => «$free_labelidx» (labelidx'')) («labelidx*»))).TABLES) ((«$free_labelidx» (labelidx')).TABLES)), MEMS := (List.append ((«$free_list» (List.map (fun labelidx'' => «$free_labelidx» (labelidx'')) («labelidx*»))).MEMS) ((«$free_labelidx» (labelidx')).MEMS)), ELEMS := (List.append ((«$free_list» (List.map (fun labelidx'' => «$free_labelidx» (labelidx'')) («labelidx*»))).ELEMS) ((«$free_labelidx» (labelidx')).ELEMS)), DATAS := (List.append ((«$free_list» (List.map (fun labelidx'' => «$free_labelidx» (labelidx'')) («labelidx*»))).DATAS) ((«$free_labelidx» (labelidx')).DATAS)), LOCALS := (List.append ((«$free_list» (List.map (fun labelidx'' => «$free_labelidx» (labelidx'')) («labelidx*»))).LOCALS) ((«$free_labelidx» (labelidx')).LOCALS)), LABELS := (List.append ((«$free_list» (List.map (fun labelidx'' => «$free_labelidx» (labelidx'')) («labelidx*»))).LABELS) ((«$free_labelidx» (labelidx')).LABELS)), TAGS := (List.append ((«$free_list» (List.map (fun labelidx'' => «$free_labelidx» (labelidx'')) («labelidx*»))).TAGS) ((«$free_labelidx» (labelidx')).TAGS)) } : free))) | _ => κ10 () : Option (free))
  let κ8 := fun (_ : Unit) => (match instr' with | instr.BR_IF (labelidx') => (some («$free_labelidx» (labelidx'))) | _ => κ9 () : Option (free))
  let κ7 := fun (_ : Unit) => (match instr' with | instr.BR (labelidx') => (some («$free_labelidx» (labelidx'))) | _ => κ8 () : Option (free))
  let κ6 := fun (_ : Unit) => (match instr' with | instr.«IF%%ELSE%» (blocktype') («instr_1*») («instr_2*») => ((((((g0 («instr_1*»)) >>= fun v1383 => some (v1383)) >>= fun v1384 => some (({ TYPES := (List.append ((«cfree_blocktype» (blocktype')).TYPES) ((v1384).TYPES)), FUNCS := (List.append ((«cfree_blocktype» (blocktype')).FUNCS) ((v1384).FUNCS)), GLOBALS := (List.append ((«cfree_blocktype» (blocktype')).GLOBALS) ((v1384).GLOBALS)), TABLES := (List.append ((«cfree_blocktype» (blocktype')).TABLES) ((v1384).TABLES)), MEMS := (List.append ((«cfree_blocktype» (blocktype')).MEMS) ((v1384).MEMS)), ELEMS := (List.append ((«cfree_blocktype» (blocktype')).ELEMS) ((v1384).ELEMS)), DATAS := (List.append ((«cfree_blocktype» (blocktype')).DATAS) ((v1384).DATAS)), LOCALS := (List.append ((«cfree_blocktype» (blocktype')).LOCALS) ((v1384).LOCALS)), LABELS := (List.append ((«cfree_blocktype» (blocktype')).LABELS) ((v1384).LABELS)), TAGS := (List.append ((«cfree_blocktype» (blocktype')).TAGS) ((v1384).TAGS)) } : free))) >>= fun v1385 => some (v1385)) >>= fun v1386 => ((g0 («instr_2*»)) >>= fun v1382 => some (v1382)) >>= fun v1387 => some (({ TYPES := (List.append ((v1386).TYPES) ((v1387).TYPES)), FUNCS := (List.append ((v1386).FUNCS) ((v1387).FUNCS)), GLOBALS := (List.append ((v1386).GLOBALS) ((v1387).GLOBALS)), TABLES := (List.append ((v1386).TABLES) ((v1387).TABLES)), MEMS := (List.append ((v1386).MEMS) ((v1387).MEMS)), ELEMS := (List.append ((v1386).ELEMS) ((v1387).ELEMS)), DATAS := (List.append ((v1386).DATAS) ((v1387).DATAS)), LOCALS := (List.append ((v1386).LOCALS) ((v1387).LOCALS)), LABELS := (List.append ((v1386).LABELS) ((v1387).LABELS)), TAGS := (List.append ((v1386).TAGS) ((v1387).TAGS)) } : free))) >>= fun v1388 => some (v1388)) | _ => κ7 () : Option (free))
  let κ5 := fun (_ : Unit) => (match instr' with | instr.LOOP (blocktype') («instr*») => ((((g0 («instr*»)) >>= fun v1379 => some (v1379)) >>= fun v1380 => some (({ TYPES := (List.append ((«cfree_blocktype» (blocktype')).TYPES) ((v1380).TYPES)), FUNCS := (List.append ((«cfree_blocktype» (blocktype')).FUNCS) ((v1380).FUNCS)), GLOBALS := (List.append ((«cfree_blocktype» (blocktype')).GLOBALS) ((v1380).GLOBALS)), TABLES := (List.append ((«cfree_blocktype» (blocktype')).TABLES) ((v1380).TABLES)), MEMS := (List.append ((«cfree_blocktype» (blocktype')).MEMS) ((v1380).MEMS)), ELEMS := (List.append ((«cfree_blocktype» (blocktype')).ELEMS) ((v1380).ELEMS)), DATAS := (List.append ((«cfree_blocktype» (blocktype')).DATAS) ((v1380).DATAS)), LOCALS := (List.append ((«cfree_blocktype» (blocktype')).LOCALS) ((v1380).LOCALS)), LABELS := (List.append ((«cfree_blocktype» (blocktype')).LABELS) ((v1380).LABELS)), TAGS := (List.append ((«cfree_blocktype» (blocktype')).TAGS) ((v1380).TAGS)) } : free))) >>= fun v1381 => some (v1381)) | _ => κ6 () : Option (free))
  let κ4 := fun (_ : Unit) => (match instr' with | instr.BLOCK (blocktype') («instr*») => ((((g0 («instr*»)) >>= fun v1376 => some (v1376)) >>= fun v1377 => some (({ TYPES := (List.append ((«cfree_blocktype» (blocktype')).TYPES) ((v1377).TYPES)), FUNCS := (List.append ((«cfree_blocktype» (blocktype')).FUNCS) ((v1377).FUNCS)), GLOBALS := (List.append ((«cfree_blocktype» (blocktype')).GLOBALS) ((v1377).GLOBALS)), TABLES := (List.append ((«cfree_blocktype» (blocktype')).TABLES) ((v1377).TABLES)), MEMS := (List.append ((«cfree_blocktype» (blocktype')).MEMS) ((v1377).MEMS)), ELEMS := (List.append ((«cfree_blocktype» (blocktype')).ELEMS) ((v1377).ELEMS)), DATAS := (List.append ((«cfree_blocktype» (blocktype')).DATAS) ((v1377).DATAS)), LOCALS := (List.append ((«cfree_blocktype» (blocktype')).LOCALS) ((v1377).LOCALS)), LABELS := (List.append ((«cfree_blocktype» (blocktype')).LABELS) ((v1377).LABELS)), TAGS := (List.append ((«cfree_blocktype» (blocktype')).TAGS) ((v1377).TAGS)) } : free))) >>= fun v1378 => some (v1378)) | _ => κ5 () : Option (free))
  let κ3 := fun (_ : Unit) => (match instr' with | instr.SELECT («valtype*?») => (some («$free_opt» (Option.map (fun «valtype*» => «$free_list» (List.map (fun valtype' => «cfree_valtype» (valtype')) («valtype*»))) («valtype*?»)))) | _ => κ4 () : Option (free))
  let κ2 := fun (_ : Unit) => (match instr' with | instr.DROP => (some (({ TYPES := [], FUNCS := [], GLOBALS := [], TABLES := [], MEMS := [], ELEMS := [], DATAS := [], LOCALS := [], LABELS := [], TAGS := [] } : free))) | _ => κ3 () : Option (free))
  let κ1 := fun (_ : Unit) => (match instr' with | instr.UNREACHABLE => (some (({ TYPES := [], FUNCS := [], GLOBALS := [], TABLES := [], MEMS := [], ELEMS := [], DATAS := [], LOCALS := [], LABELS := [], TAGS := [] } : free))) | _ => κ2 () : Option (free))
  let κ0 := fun (_ : Unit) => (match instr' with | instr.NOP => (some (({ TYPES := [], FUNCS := [], GLOBALS := [], TABLES := [], MEMS := [], ELEMS := [], DATAS := [], LOCALS := [], LABELS := [], TAGS := [] } : free))) | _ => κ1 () : Option (free))
  κ0 ()

theorem «sfree_instr».mono0 (g1 : (instr' : instr) → Option (free)) (g2 : («_» : List (labelidx)) → Option (List (labelidx))) : monotone (fun (g0 : («_» : List (instr)) → Option (free)) => «sfree_instr» g0 g1 g2) := by
  unfold «sfree_instr»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «sfree_instr».mono1 (g0 : («_» : List (instr)) → Option (free)) (g2 : («_» : List (labelidx)) → Option (List (labelidx))) : monotone (fun (g1 : (instr' : instr) → Option (free)) => «sfree_instr» g0 g1 g2) := by
  unfold «sfree_instr»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «sfree_instr».mono2 (g0 : («_» : List (instr)) → Option (free)) (g1 : (instr' : instr) → Option (free)) : monotone (fun (g2 : («_» : List (labelidx)) → Option (List (labelidx))) => «sfree_instr» g0 g1 g2) := by
  unfold «sfree_instr»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «sfree_instr».eq : «$free_instr» = «sfree_instr» «$free_block» «$free_instr» «$shift_labelidxs» := by
  funext instr'
  rw [«$free_instr».eq_def]
  unfold «sfree_instr»
  simp only [«cfree_heaptype».eq, «cfree_reftype».eq, «cfree_valtype».eq, «cfree_blocktype».eq, «cfree_typeuse».eq]
  all_goals first
    | rfl
    | grind

mutual
def «ffree_block» : Nat → («_» : List (instr)) → Option (free)
  | 0 => fun _ => none
  | k + 1 => «sfree_block» («ffree_block» k) («ffree_instr» k) «cshift_labelidxs»

def «ffree_instr» : Nat → (instr' : instr) → Option (free)
  | 0 => fun _ => none
  | k + 1 => «sfree_instr» («ffree_block» k) («ffree_instr» k) «cshift_labelidxs»

end

def «cfree_block» : («_» : List (instr)) → Option (free) := «ffree_block» fuelF

def «cfree_instr» : (instr' : instr) → Option (free) := «ffree_instr» fuelF

theorem «ffree_block».le : ∀ k, («ffree_block» k ⊑ «$free_block») ∧ («ffree_instr» k ⊑ «$free_instr») := by
  intro k
  induction k with
  | zero => exact ⟨(by intro _; exact FlatOrder.rel.bot), (by intro _; exact FlatOrder.rel.bot)⟩
  | succ k ih =>
    obtain ⟨ih0, ih1⟩ := ih
    refine ⟨?_, ?_⟩
    · show «sfree_block» («ffree_block» k) («ffree_instr» k) «cshift_labelidxs» ⊑ «$free_block»
      rw [«sfree_block».eq]
      refine PartialOrder.rel_trans («sfree_block».mono0 («ffree_instr» k) «cshift_labelidxs» _ _ ih0) ?_
      refine PartialOrder.rel_trans («sfree_block».mono1 «$free_block» «cshift_labelidxs» _ _ ih1) ?_
      refine PartialOrder.rel_trans («sfree_block».mono2 «$free_block» «$free_instr» _ _ «cshift_labelidxs».le) ?_
      exact PartialOrder.rel_refl
    · show «sfree_instr» («ffree_block» k) («ffree_instr» k) «cshift_labelidxs» ⊑ «$free_instr»
      rw [«sfree_instr».eq]
      refine PartialOrder.rel_trans («sfree_instr».mono0 («ffree_instr» k) «cshift_labelidxs» _ _ ih0) ?_
      refine PartialOrder.rel_trans («sfree_instr».mono1 «$free_block» «cshift_labelidxs» _ _ ih1) ?_
      refine PartialOrder.rel_trans («sfree_instr».mono2 «$free_block» «$free_instr» _ _ «cshift_labelidxs».le) ?_
      exact PartialOrder.rel_refl

theorem «cfree_block».le : «cfree_block» ⊑ «$free_block» := («ffree_block».le fuelF).1

theorem «cfree_instr».le : «cfree_instr» ⊑ «$free_instr» := («ffree_block».le fuelF).2

def «sfree_expr» (g0 : (instr' : instr) → Option (free)) (expr' : expr) : Option (free) :=
  let κ1 := fun (_ : Unit) => (none : Option (free))
  let κ0 := fun (_ : Unit) => (match expr' with | «instr*» => ((((List.mapM (fun instr' => g0 (instr')) («instr*»)) >>= fun v1403 => some (v1403)) >>= fun v1404 => some («$free_list» (v1404))) >>= fun v1405 => some (v1405)) | _ => κ1 () : Option (free))
  κ0 ()

theorem «sfree_expr».mono0  : monotone (fun (g0 : (instr' : instr) → Option (free)) => «sfree_expr» g0) := by
  unfold «sfree_expr»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «sfree_expr».eq : «$free_expr» = «sfree_expr» «$free_instr» := by
  funext expr'
  rw [«$free_expr».eq_def]
  first
    | rfl
    | (simp only [«sfree_expr»]; done)
    | (simp only [«sfree_expr»]; grind)

def «cfree_expr» : (expr' : expr) → Option (free) := «sfree_expr» «cfree_instr»

theorem «cfree_expr».le : «cfree_expr» ⊑ «$free_expr» := by
  show «sfree_expr» «cfree_instr» ⊑ «$free_expr»
  rw [«sfree_expr».eq]
  refine PartialOrder.rel_trans («sfree_expr».mono0  _ _ «cfree_instr».le) ?_
  exact PartialOrder.rel_refl

def «sfree_datamode» (g0 : (expr' : expr) → Option (free)) (datamode' : datamode) : Option (free) :=
  let κ2 := fun (_ : Unit) => (none : Option (free))
  let κ1 := fun (_ : Unit) => (match datamode' with | datamode.PASSIVE => (some (({ TYPES := [], FUNCS := [], GLOBALS := [], TABLES := [], MEMS := [], ELEMS := [], DATAS := [], LOCALS := [], LABELS := [], TAGS := [] } : free))) | _ => κ2 () : Option (free))
  let κ0 := fun (_ : Unit) => (match datamode' with | datamode.ACTIVE (memidx') (expr') => ((((g0 (expr')) >>= fun v1434 => some (v1434)) >>= fun v1435 => some (({ TYPES := (List.append ((«$free_memidx» (memidx')).TYPES) ((v1435).TYPES)), FUNCS := (List.append ((«$free_memidx» (memidx')).FUNCS) ((v1435).FUNCS)), GLOBALS := (List.append ((«$free_memidx» (memidx')).GLOBALS) ((v1435).GLOBALS)), TABLES := (List.append ((«$free_memidx» (memidx')).TABLES) ((v1435).TABLES)), MEMS := (List.append ((«$free_memidx» (memidx')).MEMS) ((v1435).MEMS)), ELEMS := (List.append ((«$free_memidx» (memidx')).ELEMS) ((v1435).ELEMS)), DATAS := (List.append ((«$free_memidx» (memidx')).DATAS) ((v1435).DATAS)), LOCALS := (List.append ((«$free_memidx» (memidx')).LOCALS) ((v1435).LOCALS)), LABELS := (List.append ((«$free_memidx» (memidx')).LABELS) ((v1435).LABELS)), TAGS := (List.append ((«$free_memidx» (memidx')).TAGS) ((v1435).TAGS)) } : free))) >>= fun v1436 => some (v1436)) | _ => κ1 () : Option (free))
  κ0 ()

theorem «sfree_datamode».mono0  : monotone (fun (g0 : (expr' : expr) → Option (free)) => «sfree_datamode» g0) := by
  unfold «sfree_datamode»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «sfree_datamode».eq : «$free_datamode» = «sfree_datamode» «$free_expr» := by
  funext datamode'
  rw [«$free_datamode».eq_def]
  first
    | rfl
    | (simp only [«sfree_datamode»]; done)
    | (simp only [«sfree_datamode»]; grind)

def «cfree_datamode» : (datamode' : datamode) → Option (free) := «sfree_datamode» «cfree_expr»

theorem «cfree_datamode».le : «cfree_datamode» ⊑ «$free_datamode» := by
  show «sfree_datamode» «cfree_expr» ⊑ «$free_datamode»
  rw [«sfree_datamode».eq]
  refine PartialOrder.rel_trans («sfree_datamode».mono0  _ _ «cfree_expr».le) ?_
  exact PartialOrder.rel_refl

def «sfree_data» (g0 : (datamode' : datamode) → Option (free)) (data' : data) : Option (free) :=
  let κ1 := fun (_ : Unit) => (none : Option (free))
  let κ0 := fun (_ : Unit) => (match data' with | data.DATA («byte*») (datamode') => ((g0 (datamode')) >>= fun v1439 => some (v1439)) | _ => κ1 () : Option (free))
  κ0 ()

theorem «sfree_data».mono0  : monotone (fun (g0 : (datamode' : datamode) → Option (free)) => «sfree_data» g0) := by
  unfold «sfree_data»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «sfree_data».eq : «$free_data» = «sfree_data» «$free_datamode» := by
  funext data'
  rw [«$free_data».eq_def]
  first
    | rfl
    | (simp only [«sfree_data»]; done)
    | (simp only [«sfree_data»]; grind)

def «cfree_data» : (data' : data) → Option (free) := «sfree_data» «cfree_datamode»

theorem «cfree_data».le : «cfree_data» ⊑ «$free_data» := by
  show «sfree_data» «cfree_datamode» ⊑ «$free_data»
  rw [«sfree_data».eq]
  refine PartialOrder.rel_trans («sfree_data».mono0  _ _ «cfree_datamode».le) ?_
  exact PartialOrder.rel_refl

def «sfree_elemmode» (g0 : (expr' : expr) → Option (free)) (elemmode' : elemmode) : Option (free) :=
  let κ3 := fun (_ : Unit) => (none : Option (free))
  let κ2 := fun (_ : Unit) => (match elemmode' with | elemmode.DECLARE => (some (({ TYPES := [], FUNCS := [], GLOBALS := [], TABLES := [], MEMS := [], ELEMS := [], DATAS := [], LOCALS := [], LABELS := [], TAGS := [] } : free))) | _ => κ3 () : Option (free))
  let κ1 := fun (_ : Unit) => (match elemmode' with | elemmode.PASSIVE => (some (({ TYPES := [], FUNCS := [], GLOBALS := [], TABLES := [], MEMS := [], ELEMS := [], DATAS := [], LOCALS := [], LABELS := [], TAGS := [] } : free))) | _ => κ2 () : Option (free))
  let κ0 := fun (_ : Unit) => (match elemmode' with | elemmode.ACTIVE (tableidx') (expr') => ((((g0 (expr')) >>= fun v1443 => some (v1443)) >>= fun v1444 => some (({ TYPES := (List.append ((«$free_tableidx» (tableidx')).TYPES) ((v1444).TYPES)), FUNCS := (List.append ((«$free_tableidx» (tableidx')).FUNCS) ((v1444).FUNCS)), GLOBALS := (List.append ((«$free_tableidx» (tableidx')).GLOBALS) ((v1444).GLOBALS)), TABLES := (List.append ((«$free_tableidx» (tableidx')).TABLES) ((v1444).TABLES)), MEMS := (List.append ((«$free_tableidx» (tableidx')).MEMS) ((v1444).MEMS)), ELEMS := (List.append ((«$free_tableidx» (tableidx')).ELEMS) ((v1444).ELEMS)), DATAS := (List.append ((«$free_tableidx» (tableidx')).DATAS) ((v1444).DATAS)), LOCALS := (List.append ((«$free_tableidx» (tableidx')).LOCALS) ((v1444).LOCALS)), LABELS := (List.append ((«$free_tableidx» (tableidx')).LABELS) ((v1444).LABELS)), TAGS := (List.append ((«$free_tableidx» (tableidx')).TAGS) ((v1444).TAGS)) } : free))) >>= fun v1445 => some (v1445)) | _ => κ1 () : Option (free))
  κ0 ()

theorem «sfree_elemmode».mono0  : monotone (fun (g0 : (expr' : expr) → Option (free)) => «sfree_elemmode» g0) := by
  unfold «sfree_elemmode»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «sfree_elemmode».eq : «$free_elemmode» = «sfree_elemmode» «$free_expr» := by
  funext elemmode'
  rw [«$free_elemmode».eq_def]
  first
    | rfl
    | (simp only [«sfree_elemmode»]; done)
    | (simp only [«sfree_elemmode»]; grind)

def «cfree_elemmode» : (elemmode' : elemmode) → Option (free) := «sfree_elemmode» «cfree_expr»

theorem «cfree_elemmode».le : «cfree_elemmode» ⊑ «$free_elemmode» := by
  show «sfree_elemmode» «cfree_expr» ⊑ «$free_elemmode»
  rw [«sfree_elemmode».eq]
  refine PartialOrder.rel_trans («sfree_elemmode».mono0  _ _ «cfree_expr».le) ?_
  exact PartialOrder.rel_refl

def «sfree_elem» (g0 : (elemmode' : elemmode) → Option (free)) (g1 : (expr' : expr) → Option (free)) (elem' : elem) : Option (free) :=
  let κ1 := fun (_ : Unit) => (none : Option (free))
  let κ0 := fun (_ : Unit) => (match elem' with | elem.ELEM (reftype') («expr*») (elemmode') => ((((((((List.mapM (fun expr' => g1 (expr')) («expr*»)) >>= fun v1457 => some (v1457)) >>= fun v1458 => some («$free_list» (v1458))) >>= fun v1459 => some (v1459)) >>= fun v1460 => some (({ TYPES := (List.append ((«cfree_reftype» (reftype')).TYPES) ((v1460).TYPES)), FUNCS := (List.append ((«cfree_reftype» (reftype')).FUNCS) ((v1460).FUNCS)), GLOBALS := (List.append ((«cfree_reftype» (reftype')).GLOBALS) ((v1460).GLOBALS)), TABLES := (List.append ((«cfree_reftype» (reftype')).TABLES) ((v1460).TABLES)), MEMS := (List.append ((«cfree_reftype» (reftype')).MEMS) ((v1460).MEMS)), ELEMS := (List.append ((«cfree_reftype» (reftype')).ELEMS) ((v1460).ELEMS)), DATAS := (List.append ((«cfree_reftype» (reftype')).DATAS) ((v1460).DATAS)), LOCALS := (List.append ((«cfree_reftype» (reftype')).LOCALS) ((v1460).LOCALS)), LABELS := (List.append ((«cfree_reftype» (reftype')).LABELS) ((v1460).LABELS)), TAGS := (List.append ((«cfree_reftype» (reftype')).TAGS) ((v1460).TAGS)) } : free))) >>= fun v1461 => some (v1461)) >>= fun v1462 => ((g0 (elemmode')) >>= fun v1456 => some (v1456)) >>= fun v1463 => some (({ TYPES := (List.append ((v1462).TYPES) ((v1463).TYPES)), FUNCS := (List.append ((v1462).FUNCS) ((v1463).FUNCS)), GLOBALS := (List.append ((v1462).GLOBALS) ((v1463).GLOBALS)), TABLES := (List.append ((v1462).TABLES) ((v1463).TABLES)), MEMS := (List.append ((v1462).MEMS) ((v1463).MEMS)), ELEMS := (List.append ((v1462).ELEMS) ((v1463).ELEMS)), DATAS := (List.append ((v1462).DATAS) ((v1463).DATAS)), LOCALS := (List.append ((v1462).LOCALS) ((v1463).LOCALS)), LABELS := (List.append ((v1462).LABELS) ((v1463).LABELS)), TAGS := (List.append ((v1462).TAGS) ((v1463).TAGS)) } : free))) >>= fun v1464 => some (v1464)) | _ => κ1 () : Option (free))
  κ0 ()

theorem «sfree_elem».mono0 (g1 : (expr' : expr) → Option (free)) : monotone (fun (g0 : (elemmode' : elemmode) → Option (free)) => «sfree_elem» g0 g1) := by
  unfold «sfree_elem»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «sfree_elem».mono1 (g0 : (elemmode' : elemmode) → Option (free)) : monotone (fun (g1 : (expr' : expr) → Option (free)) => «sfree_elem» g0 g1) := by
  unfold «sfree_elem»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «sfree_elem».eq : «$free_elem» = «sfree_elem» «$free_elemmode» «$free_expr» := by
  funext elem'
  rw [«$free_elem».eq_def]
  unfold «sfree_elem»
  simp only [«cfree_reftype».eq]
  all_goals first
    | rfl
    | grind

def «cfree_elem» : (elem' : elem) → Option (free) := «sfree_elem» «cfree_elemmode» «cfree_expr»

theorem «cfree_elem».le : «cfree_elem» ⊑ «$free_elem» := by
  show «sfree_elem» «cfree_elemmode» «cfree_expr» ⊑ «$free_elem»
  rw [«sfree_elem».eq]
  refine PartialOrder.rel_trans («sfree_elem».mono0 «cfree_expr» _ _ «cfree_elemmode».le) ?_
  refine PartialOrder.rel_trans («sfree_elem».mono1 «$free_elemmode» _ _ «cfree_expr».le) ?_
  exact PartialOrder.rel_refl

def «cfree_globaltype» (globaltype' : globaltype) : free :=
  match globaltype' with
  | globaltype.«%%» («mut?») (valtype') => «cfree_valtype» (valtype')

theorem «cfree_globaltype».eq : «cfree_globaltype» = «$free_globaltype» := by
  funext globaltype'
  rw [«$free_globaltype».eq_def]
  first
    | rfl
    | (simp only [«cfree_globaltype», «cfree_valtype».eq]; done)
    | (unfold «cfree_globaltype»; rw [«cfree_valtype».eq]; rfl)
    | (simp only [«cfree_globaltype», «cfree_valtype».eq]; grind)

def «cfree_tabletype» (tabletype' : tabletype) : free :=
  match tabletype' with
  | tabletype.«%%%» (addrtype') (limits') (reftype') => ({ TYPES := (List.append ((«$free_addrtype» (addrtype')).TYPES) ((«cfree_reftype» (reftype')).TYPES)), FUNCS := (List.append ((«$free_addrtype» (addrtype')).FUNCS) ((«cfree_reftype» (reftype')).FUNCS)), GLOBALS := (List.append ((«$free_addrtype» (addrtype')).GLOBALS) ((«cfree_reftype» (reftype')).GLOBALS)), TABLES := (List.append ((«$free_addrtype» (addrtype')).TABLES) ((«cfree_reftype» (reftype')).TABLES)), MEMS := (List.append ((«$free_addrtype» (addrtype')).MEMS) ((«cfree_reftype» (reftype')).MEMS)), ELEMS := (List.append ((«$free_addrtype» (addrtype')).ELEMS) ((«cfree_reftype» (reftype')).ELEMS)), DATAS := (List.append ((«$free_addrtype» (addrtype')).DATAS) ((«cfree_reftype» (reftype')).DATAS)), LOCALS := (List.append ((«$free_addrtype» (addrtype')).LOCALS) ((«cfree_reftype» (reftype')).LOCALS)), LABELS := (List.append ((«$free_addrtype» (addrtype')).LABELS) ((«cfree_reftype» (reftype')).LABELS)), TAGS := (List.append ((«$free_addrtype» (addrtype')).TAGS) ((«cfree_reftype» (reftype')).TAGS)) } : free)

theorem «cfree_tabletype».eq : «cfree_tabletype» = «$free_tabletype» := by
  funext tabletype'
  rw [«$free_tabletype».eq_def]
  first
    | rfl
    | (simp only [«cfree_tabletype», «cfree_reftype».eq]; done)
    | (unfold «cfree_tabletype»; rw [«cfree_reftype».eq]; rfl)
    | (simp only [«cfree_tabletype», «cfree_reftype».eq]; grind)

def «cfree_tagtype» (tagtype' : tagtype) : free :=
  match tagtype' with
  | typeuse' => «cfree_typeuse» (typeuse')

theorem «cfree_tagtype».eq : «cfree_tagtype» = «$free_tagtype» := by
  funext tagtype'
  rw [«$free_tagtype».eq_def]
  first
    | rfl
    | (simp only [«cfree_tagtype», «cfree_typeuse».eq]; done)
    | (unfold «cfree_tagtype»; rw [«cfree_typeuse».eq]; rfl)
    | (simp only [«cfree_tagtype», «cfree_typeuse».eq]; grind)

def «cfree_externtype» (externtype' : externtype) : free :=
  match externtype' with
  | externtype.TAG (tagtype') => «cfree_tagtype» (tagtype')
  | externtype.GLOBAL (globaltype') => «cfree_globaltype» (globaltype')
  | externtype.MEM (memtype') => «$free_memtype» (memtype')
  | externtype.TABLE (tabletype') => «cfree_tabletype» (tabletype')
  | externtype.FUNC (typeuse') => «cfree_typeuse» (typeuse')

theorem «cfree_externtype».eq : «cfree_externtype» = «$free_externtype» := by
  funext externtype'
  rw [«$free_externtype».eq_def]
  first
    | rfl
    | (simp only [«cfree_externtype», «cfree_tabletype».eq, «cfree_tagtype».eq, «cfree_typeuse».eq, «cfree_globaltype».eq]; done)
    | (unfold «cfree_externtype»; rw [«cfree_tabletype».eq, «cfree_tagtype».eq, «cfree_typeuse».eq, «cfree_globaltype».eq]; rfl)
    | (simp only [«cfree_externtype», «cfree_tabletype».eq, «cfree_tagtype».eq, «cfree_typeuse».eq, «cfree_globaltype».eq]; grind)

def «cfree_local» (local' : «local») : free :=
  match local' with
  | «local».LOCAL (t) => «cfree_valtype» (t)

theorem «cfree_local».eq : «cfree_local» = «$free_local» := by
  funext local'
  rw [«$free_local».eq_def]
  first
    | rfl
    | (simp only [«cfree_local», «cfree_valtype».eq]; done)
    | (unfold «cfree_local»; rw [«cfree_valtype».eq]; rfl)
    | (simp only [«cfree_local», «cfree_valtype».eq]; grind)

def «sfree_func» (g0 : («_» : List (instr)) → Option (free)) (func' : func) : Option (free) :=
  let κ1 := fun (_ : Unit) => (none : Option (free))
  let κ0 := fun (_ : Unit) => (match func' with | func.FUNC (typeidx') («local*») (expr') => (((((g0 (expr')) >>= fun v1427 => some ({ (v1427) with LOCALS := [] })) >>= fun v1428 => some (v1428)) >>= fun v1429 => some (({ TYPES := (List.append ((({ TYPES := (List.append ((«$free_typeidx» (typeidx')).TYPES) ((«$free_list» (List.map (fun local' => «cfree_local» (local')) («local*»))).TYPES)), FUNCS := (List.append ((«$free_typeidx» (typeidx')).FUNCS) ((«$free_list» (List.map (fun local' => «cfree_local» (local')) («local*»))).FUNCS)), GLOBALS := (List.append ((«$free_typeidx» (typeidx')).GLOBALS) ((«$free_list» (List.map (fun local' => «cfree_local» (local')) («local*»))).GLOBALS)), TABLES := (List.append ((«$free_typeidx» (typeidx')).TABLES) ((«$free_list» (List.map (fun local' => «cfree_local» (local')) («local*»))).TABLES)), MEMS := (List.append ((«$free_typeidx» (typeidx')).MEMS) ((«$free_list» (List.map (fun local' => «cfree_local» (local')) («local*»))).MEMS)), ELEMS := (List.append ((«$free_typeidx» (typeidx')).ELEMS) ((«$free_list» (List.map (fun local' => «cfree_local» (local')) («local*»))).ELEMS)), DATAS := (List.append ((«$free_typeidx» (typeidx')).DATAS) ((«$free_list» (List.map (fun local' => «cfree_local» (local')) («local*»))).DATAS)), LOCALS := (List.append ((«$free_typeidx» (typeidx')).LOCALS) ((«$free_list» (List.map (fun local' => «cfree_local» (local')) («local*»))).LOCALS)), LABELS := (List.append ((«$free_typeidx» (typeidx')).LABELS) ((«$free_list» (List.map (fun local' => «cfree_local» (local')) («local*»))).LABELS)), TAGS := (List.append ((«$free_typeidx» (typeidx')).TAGS) ((«$free_list» (List.map (fun local' => «cfree_local» (local')) («local*»))).TAGS)) } : free)).TYPES) ((v1429).TYPES)), FUNCS := (List.append ((({ TYPES := (List.append ((«$free_typeidx» (typeidx')).TYPES) ((«$free_list» (List.map (fun local' => «cfree_local» (local')) («local*»))).TYPES)), FUNCS := (List.append ((«$free_typeidx» (typeidx')).FUNCS) ((«$free_list» (List.map (fun local' => «cfree_local» (local')) («local*»))).FUNCS)), GLOBALS := (List.append ((«$free_typeidx» (typeidx')).GLOBALS) ((«$free_list» (List.map (fun local' => «cfree_local» (local')) («local*»))).GLOBALS)), TABLES := (List.append ((«$free_typeidx» (typeidx')).TABLES) ((«$free_list» (List.map (fun local' => «cfree_local» (local')) («local*»))).TABLES)), MEMS := (List.append ((«$free_typeidx» (typeidx')).MEMS) ((«$free_list» (List.map (fun local' => «cfree_local» (local')) («local*»))).MEMS)), ELEMS := (List.append ((«$free_typeidx» (typeidx')).ELEMS) ((«$free_list» (List.map (fun local' => «cfree_local» (local')) («local*»))).ELEMS)), DATAS := (List.append ((«$free_typeidx» (typeidx')).DATAS) ((«$free_list» (List.map (fun local' => «cfree_local» (local')) («local*»))).DATAS)), LOCALS := (List.append ((«$free_typeidx» (typeidx')).LOCALS) ((«$free_list» (List.map (fun local' => «cfree_local» (local')) («local*»))).LOCALS)), LABELS := (List.append ((«$free_typeidx» (typeidx')).LABELS) ((«$free_list» (List.map (fun local' => «cfree_local» (local')) («local*»))).LABELS)), TAGS := (List.append ((«$free_typeidx» (typeidx')).TAGS) ((«$free_list» (List.map (fun local' => «cfree_local» (local')) («local*»))).TAGS)) } : free)).FUNCS) ((v1429).FUNCS)), GLOBALS := (List.append ((({ TYPES := (List.append ((«$free_typeidx» (typeidx')).TYPES) ((«$free_list» (List.map (fun local' => «cfree_local» (local')) («local*»))).TYPES)), FUNCS := (List.append ((«$free_typeidx» (typeidx')).FUNCS) ((«$free_list» (List.map (fun local' => «cfree_local» (local')) («local*»))).FUNCS)), GLOBALS := (List.append ((«$free_typeidx» (typeidx')).GLOBALS) ((«$free_list» (List.map (fun local' => «cfree_local» (local')) («local*»))).GLOBALS)), TABLES := (List.append ((«$free_typeidx» (typeidx')).TABLES) ((«$free_list» (List.map (fun local' => «cfree_local» (local')) («local*»))).TABLES)), MEMS := (List.append ((«$free_typeidx» (typeidx')).MEMS) ((«$free_list» (List.map (fun local' => «cfree_local» (local')) («local*»))).MEMS)), ELEMS := (List.append ((«$free_typeidx» (typeidx')).ELEMS) ((«$free_list» (List.map (fun local' => «cfree_local» (local')) («local*»))).ELEMS)), DATAS := (List.append ((«$free_typeidx» (typeidx')).DATAS) ((«$free_list» (List.map (fun local' => «cfree_local» (local')) («local*»))).DATAS)), LOCALS := (List.append ((«$free_typeidx» (typeidx')).LOCALS) ((«$free_list» (List.map (fun local' => «cfree_local» (local')) («local*»))).LOCALS)), LABELS := (List.append ((«$free_typeidx» (typeidx')).LABELS) ((«$free_list» (List.map (fun local' => «cfree_local» (local')) («local*»))).LABELS)), TAGS := (List.append ((«$free_typeidx» (typeidx')).TAGS) ((«$free_list» (List.map (fun local' => «cfree_local» (local')) («local*»))).TAGS)) } : free)).GLOBALS) ((v1429).GLOBALS)), TABLES := (List.append ((({ TYPES := (List.append ((«$free_typeidx» (typeidx')).TYPES) ((«$free_list» (List.map (fun local' => «cfree_local» (local')) («local*»))).TYPES)), FUNCS := (List.append ((«$free_typeidx» (typeidx')).FUNCS) ((«$free_list» (List.map (fun local' => «cfree_local» (local')) («local*»))).FUNCS)), GLOBALS := (List.append ((«$free_typeidx» (typeidx')).GLOBALS) ((«$free_list» (List.map (fun local' => «cfree_local» (local')) («local*»))).GLOBALS)), TABLES := (List.append ((«$free_typeidx» (typeidx')).TABLES) ((«$free_list» (List.map (fun local' => «cfree_local» (local')) («local*»))).TABLES)), MEMS := (List.append ((«$free_typeidx» (typeidx')).MEMS) ((«$free_list» (List.map (fun local' => «cfree_local» (local')) («local*»))).MEMS)), ELEMS := (List.append ((«$free_typeidx» (typeidx')).ELEMS) ((«$free_list» (List.map (fun local' => «cfree_local» (local')) («local*»))).ELEMS)), DATAS := (List.append ((«$free_typeidx» (typeidx')).DATAS) ((«$free_list» (List.map (fun local' => «cfree_local» (local')) («local*»))).DATAS)), LOCALS := (List.append ((«$free_typeidx» (typeidx')).LOCALS) ((«$free_list» (List.map (fun local' => «cfree_local» (local')) («local*»))).LOCALS)), LABELS := (List.append ((«$free_typeidx» (typeidx')).LABELS) ((«$free_list» (List.map (fun local' => «cfree_local» (local')) («local*»))).LABELS)), TAGS := (List.append ((«$free_typeidx» (typeidx')).TAGS) ((«$free_list» (List.map (fun local' => «cfree_local» (local')) («local*»))).TAGS)) } : free)).TABLES) ((v1429).TABLES)), MEMS := (List.append ((({ TYPES := (List.append ((«$free_typeidx» (typeidx')).TYPES) ((«$free_list» (List.map (fun local' => «cfree_local» (local')) («local*»))).TYPES)), FUNCS := (List.append ((«$free_typeidx» (typeidx')).FUNCS) ((«$free_list» (List.map (fun local' => «cfree_local» (local')) («local*»))).FUNCS)), GLOBALS := (List.append ((«$free_typeidx» (typeidx')).GLOBALS) ((«$free_list» (List.map (fun local' => «cfree_local» (local')) («local*»))).GLOBALS)), TABLES := (List.append ((«$free_typeidx» (typeidx')).TABLES) ((«$free_list» (List.map (fun local' => «cfree_local» (local')) («local*»))).TABLES)), MEMS := (List.append ((«$free_typeidx» (typeidx')).MEMS) ((«$free_list» (List.map (fun local' => «cfree_local» (local')) («local*»))).MEMS)), ELEMS := (List.append ((«$free_typeidx» (typeidx')).ELEMS) ((«$free_list» (List.map (fun local' => «cfree_local» (local')) («local*»))).ELEMS)), DATAS := (List.append ((«$free_typeidx» (typeidx')).DATAS) ((«$free_list» (List.map (fun local' => «cfree_local» (local')) («local*»))).DATAS)), LOCALS := (List.append ((«$free_typeidx» (typeidx')).LOCALS) ((«$free_list» (List.map (fun local' => «cfree_local» (local')) («local*»))).LOCALS)), LABELS := (List.append ((«$free_typeidx» (typeidx')).LABELS) ((«$free_list» (List.map (fun local' => «cfree_local» (local')) («local*»))).LABELS)), TAGS := (List.append ((«$free_typeidx» (typeidx')).TAGS) ((«$free_list» (List.map (fun local' => «cfree_local» (local')) («local*»))).TAGS)) } : free)).MEMS) ((v1429).MEMS)), ELEMS := (List.append ((({ TYPES := (List.append ((«$free_typeidx» (typeidx')).TYPES) ((«$free_list» (List.map (fun local' => «cfree_local» (local')) («local*»))).TYPES)), FUNCS := (List.append ((«$free_typeidx» (typeidx')).FUNCS) ((«$free_list» (List.map (fun local' => «cfree_local» (local')) («local*»))).FUNCS)), GLOBALS := (List.append ((«$free_typeidx» (typeidx')).GLOBALS) ((«$free_list» (List.map (fun local' => «cfree_local» (local')) («local*»))).GLOBALS)), TABLES := (List.append ((«$free_typeidx» (typeidx')).TABLES) ((«$free_list» (List.map (fun local' => «cfree_local» (local')) («local*»))).TABLES)), MEMS := (List.append ((«$free_typeidx» (typeidx')).MEMS) ((«$free_list» (List.map (fun local' => «cfree_local» (local')) («local*»))).MEMS)), ELEMS := (List.append ((«$free_typeidx» (typeidx')).ELEMS) ((«$free_list» (List.map (fun local' => «cfree_local» (local')) («local*»))).ELEMS)), DATAS := (List.append ((«$free_typeidx» (typeidx')).DATAS) ((«$free_list» (List.map (fun local' => «cfree_local» (local')) («local*»))).DATAS)), LOCALS := (List.append ((«$free_typeidx» (typeidx')).LOCALS) ((«$free_list» (List.map (fun local' => «cfree_local» (local')) («local*»))).LOCALS)), LABELS := (List.append ((«$free_typeidx» (typeidx')).LABELS) ((«$free_list» (List.map (fun local' => «cfree_local» (local')) («local*»))).LABELS)), TAGS := (List.append ((«$free_typeidx» (typeidx')).TAGS) ((«$free_list» (List.map (fun local' => «cfree_local» (local')) («local*»))).TAGS)) } : free)).ELEMS) ((v1429).ELEMS)), DATAS := (List.append ((({ TYPES := (List.append ((«$free_typeidx» (typeidx')).TYPES) ((«$free_list» (List.map (fun local' => «cfree_local» (local')) («local*»))).TYPES)), FUNCS := (List.append ((«$free_typeidx» (typeidx')).FUNCS) ((«$free_list» (List.map (fun local' => «cfree_local» (local')) («local*»))).FUNCS)), GLOBALS := (List.append ((«$free_typeidx» (typeidx')).GLOBALS) ((«$free_list» (List.map (fun local' => «cfree_local» (local')) («local*»))).GLOBALS)), TABLES := (List.append ((«$free_typeidx» (typeidx')).TABLES) ((«$free_list» (List.map (fun local' => «cfree_local» (local')) («local*»))).TABLES)), MEMS := (List.append ((«$free_typeidx» (typeidx')).MEMS) ((«$free_list» (List.map (fun local' => «cfree_local» (local')) («local*»))).MEMS)), ELEMS := (List.append ((«$free_typeidx» (typeidx')).ELEMS) ((«$free_list» (List.map (fun local' => «cfree_local» (local')) («local*»))).ELEMS)), DATAS := (List.append ((«$free_typeidx» (typeidx')).DATAS) ((«$free_list» (List.map (fun local' => «cfree_local» (local')) («local*»))).DATAS)), LOCALS := (List.append ((«$free_typeidx» (typeidx')).LOCALS) ((«$free_list» (List.map (fun local' => «cfree_local» (local')) («local*»))).LOCALS)), LABELS := (List.append ((«$free_typeidx» (typeidx')).LABELS) ((«$free_list» (List.map (fun local' => «cfree_local» (local')) («local*»))).LABELS)), TAGS := (List.append ((«$free_typeidx» (typeidx')).TAGS) ((«$free_list» (List.map (fun local' => «cfree_local» (local')) («local*»))).TAGS)) } : free)).DATAS) ((v1429).DATAS)), LOCALS := (List.append ((({ TYPES := (List.append ((«$free_typeidx» (typeidx')).TYPES) ((«$free_list» (List.map (fun local' => «cfree_local» (local')) («local*»))).TYPES)), FUNCS := (List.append ((«$free_typeidx» (typeidx')).FUNCS) ((«$free_list» (List.map (fun local' => «cfree_local» (local')) («local*»))).FUNCS)), GLOBALS := (List.append ((«$free_typeidx» (typeidx')).GLOBALS) ((«$free_list» (List.map (fun local' => «cfree_local» (local')) («local*»))).GLOBALS)), TABLES := (List.append ((«$free_typeidx» (typeidx')).TABLES) ((«$free_list» (List.map (fun local' => «cfree_local» (local')) («local*»))).TABLES)), MEMS := (List.append ((«$free_typeidx» (typeidx')).MEMS) ((«$free_list» (List.map (fun local' => «cfree_local» (local')) («local*»))).MEMS)), ELEMS := (List.append ((«$free_typeidx» (typeidx')).ELEMS) ((«$free_list» (List.map (fun local' => «cfree_local» (local')) («local*»))).ELEMS)), DATAS := (List.append ((«$free_typeidx» (typeidx')).DATAS) ((«$free_list» (List.map (fun local' => «cfree_local» (local')) («local*»))).DATAS)), LOCALS := (List.append ((«$free_typeidx» (typeidx')).LOCALS) ((«$free_list» (List.map (fun local' => «cfree_local» (local')) («local*»))).LOCALS)), LABELS := (List.append ((«$free_typeidx» (typeidx')).LABELS) ((«$free_list» (List.map (fun local' => «cfree_local» (local')) («local*»))).LABELS)), TAGS := (List.append ((«$free_typeidx» (typeidx')).TAGS) ((«$free_list» (List.map (fun local' => «cfree_local» (local')) («local*»))).TAGS)) } : free)).LOCALS) ((v1429).LOCALS)), LABELS := (List.append ((({ TYPES := (List.append ((«$free_typeidx» (typeidx')).TYPES) ((«$free_list» (List.map (fun local' => «cfree_local» (local')) («local*»))).TYPES)), FUNCS := (List.append ((«$free_typeidx» (typeidx')).FUNCS) ((«$free_list» (List.map (fun local' => «cfree_local» (local')) («local*»))).FUNCS)), GLOBALS := (List.append ((«$free_typeidx» (typeidx')).GLOBALS) ((«$free_list» (List.map (fun local' => «cfree_local» (local')) («local*»))).GLOBALS)), TABLES := (List.append ((«$free_typeidx» (typeidx')).TABLES) ((«$free_list» (List.map (fun local' => «cfree_local» (local')) («local*»))).TABLES)), MEMS := (List.append ((«$free_typeidx» (typeidx')).MEMS) ((«$free_list» (List.map (fun local' => «cfree_local» (local')) («local*»))).MEMS)), ELEMS := (List.append ((«$free_typeidx» (typeidx')).ELEMS) ((«$free_list» (List.map (fun local' => «cfree_local» (local')) («local*»))).ELEMS)), DATAS := (List.append ((«$free_typeidx» (typeidx')).DATAS) ((«$free_list» (List.map (fun local' => «cfree_local» (local')) («local*»))).DATAS)), LOCALS := (List.append ((«$free_typeidx» (typeidx')).LOCALS) ((«$free_list» (List.map (fun local' => «cfree_local» (local')) («local*»))).LOCALS)), LABELS := (List.append ((«$free_typeidx» (typeidx')).LABELS) ((«$free_list» (List.map (fun local' => «cfree_local» (local')) («local*»))).LABELS)), TAGS := (List.append ((«$free_typeidx» (typeidx')).TAGS) ((«$free_list» (List.map (fun local' => «cfree_local» (local')) («local*»))).TAGS)) } : free)).LABELS) ((v1429).LABELS)), TAGS := (List.append ((({ TYPES := (List.append ((«$free_typeidx» (typeidx')).TYPES) ((«$free_list» (List.map (fun local' => «cfree_local» (local')) («local*»))).TYPES)), FUNCS := (List.append ((«$free_typeidx» (typeidx')).FUNCS) ((«$free_list» (List.map (fun local' => «cfree_local» (local')) («local*»))).FUNCS)), GLOBALS := (List.append ((«$free_typeidx» (typeidx')).GLOBALS) ((«$free_list» (List.map (fun local' => «cfree_local» (local')) («local*»))).GLOBALS)), TABLES := (List.append ((«$free_typeidx» (typeidx')).TABLES) ((«$free_list» (List.map (fun local' => «cfree_local» (local')) («local*»))).TABLES)), MEMS := (List.append ((«$free_typeidx» (typeidx')).MEMS) ((«$free_list» (List.map (fun local' => «cfree_local» (local')) («local*»))).MEMS)), ELEMS := (List.append ((«$free_typeidx» (typeidx')).ELEMS) ((«$free_list» (List.map (fun local' => «cfree_local» (local')) («local*»))).ELEMS)), DATAS := (List.append ((«$free_typeidx» (typeidx')).DATAS) ((«$free_list» (List.map (fun local' => «cfree_local» (local')) («local*»))).DATAS)), LOCALS := (List.append ((«$free_typeidx» (typeidx')).LOCALS) ((«$free_list» (List.map (fun local' => «cfree_local» (local')) («local*»))).LOCALS)), LABELS := (List.append ((«$free_typeidx» (typeidx')).LABELS) ((«$free_list» (List.map (fun local' => «cfree_local» (local')) («local*»))).LABELS)), TAGS := (List.append ((«$free_typeidx» (typeidx')).TAGS) ((«$free_list» (List.map (fun local' => «cfree_local» (local')) («local*»))).TAGS)) } : free)).TAGS) ((v1429).TAGS)) } : free))) >>= fun v1430 => some (v1430)) | _ => κ1 () : Option (free))
  κ0 ()

theorem «sfree_func».mono0  : monotone (fun (g0 : («_» : List (instr)) → Option (free)) => «sfree_func» g0) := by
  unfold «sfree_func»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «sfree_func».eq : «$free_func» = «sfree_func» «$free_block» := by
  funext func'
  rw [«$free_func».eq_def]
  unfold «sfree_func»
  simp only [«cfree_local».eq]
  all_goals first
    | rfl
    | grind

def «cfree_func» : (func' : func) → Option (free) := «sfree_func» «cfree_block»

theorem «cfree_func».le : «cfree_func» ⊑ «$free_func» := by
  show «sfree_func» «cfree_block» ⊑ «$free_func»
  rw [«sfree_func».eq]
  refine PartialOrder.rel_trans («sfree_func».mono0  _ _ «cfree_block».le) ?_
  exact PartialOrder.rel_refl

def «sfree_global» (g0 : (expr' : expr) → Option (free)) (global' : global) : Option (free) :=
  let κ1 := fun (_ : Unit) => (none : Option (free))
  let κ0 := fun (_ : Unit) => (match global' with | global.GLOBAL (globaltype') (expr') => ((((g0 (expr')) >>= fun v1413 => some (v1413)) >>= fun v1414 => some (({ TYPES := (List.append ((«cfree_globaltype» (globaltype')).TYPES) ((v1414).TYPES)), FUNCS := (List.append ((«cfree_globaltype» (globaltype')).FUNCS) ((v1414).FUNCS)), GLOBALS := (List.append ((«cfree_globaltype» (globaltype')).GLOBALS) ((v1414).GLOBALS)), TABLES := (List.append ((«cfree_globaltype» (globaltype')).TABLES) ((v1414).TABLES)), MEMS := (List.append ((«cfree_globaltype» (globaltype')).MEMS) ((v1414).MEMS)), ELEMS := (List.append ((«cfree_globaltype» (globaltype')).ELEMS) ((v1414).ELEMS)), DATAS := (List.append ((«cfree_globaltype» (globaltype')).DATAS) ((v1414).DATAS)), LOCALS := (List.append ((«cfree_globaltype» (globaltype')).LOCALS) ((v1414).LOCALS)), LABELS := (List.append ((«cfree_globaltype» (globaltype')).LABELS) ((v1414).LABELS)), TAGS := (List.append ((«cfree_globaltype» (globaltype')).TAGS) ((v1414).TAGS)) } : free))) >>= fun v1415 => some (v1415)) | _ => κ1 () : Option (free))
  κ0 ()

theorem «sfree_global».mono0  : monotone (fun (g0 : (expr' : expr) → Option (free)) => «sfree_global» g0) := by
  unfold «sfree_global»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «sfree_global».eq : «$free_global» = «sfree_global» «$free_expr» := by
  funext global'
  rw [«$free_global».eq_def]
  unfold «sfree_global»
  simp only [«cfree_globaltype».eq]
  all_goals first
    | rfl
    | grind

def «cfree_global» : (global' : global) → Option (free) := «sfree_global» «cfree_expr»

theorem «cfree_global».le : «cfree_global» ⊑ «$free_global» := by
  show «sfree_global» «cfree_expr» ⊑ «$free_global»
  rw [«sfree_global».eq]
  refine PartialOrder.rel_trans («sfree_global».mono0  _ _ «cfree_expr».le) ?_
  exact PartialOrder.rel_refl

def «cfree_import» (import' : «import») : free :=
  match import' with
  | «import».IMPORT (name_1) (name_2) (externtype') => «cfree_externtype» (externtype')

theorem «cfree_import».eq : «cfree_import» = «$free_import» := by
  funext import'
  rw [«$free_import».eq_def]
  first
    | rfl
    | (simp only [«cfree_import», «cfree_externtype».eq]; done)
    | (unfold «cfree_import»; rw [«cfree_externtype».eq]; rfl)
    | (simp only [«cfree_import», «cfree_externtype».eq]; grind)

def «sfree_table» (g0 : (expr' : expr) → Option (free)) (table' : table) : Option (free) :=
  let κ1 := fun (_ : Unit) => (none : Option (free))
  let κ0 := fun (_ : Unit) => (match table' with | table.TABLE (tabletype') (expr') => ((((g0 (expr')) >>= fun v1419 => some (v1419)) >>= fun v1420 => some (({ TYPES := (List.append ((«cfree_tabletype» (tabletype')).TYPES) ((v1420).TYPES)), FUNCS := (List.append ((«cfree_tabletype» (tabletype')).FUNCS) ((v1420).FUNCS)), GLOBALS := (List.append ((«cfree_tabletype» (tabletype')).GLOBALS) ((v1420).GLOBALS)), TABLES := (List.append ((«cfree_tabletype» (tabletype')).TABLES) ((v1420).TABLES)), MEMS := (List.append ((«cfree_tabletype» (tabletype')).MEMS) ((v1420).MEMS)), ELEMS := (List.append ((«cfree_tabletype» (tabletype')).ELEMS) ((v1420).ELEMS)), DATAS := (List.append ((«cfree_tabletype» (tabletype')).DATAS) ((v1420).DATAS)), LOCALS := (List.append ((«cfree_tabletype» (tabletype')).LOCALS) ((v1420).LOCALS)), LABELS := (List.append ((«cfree_tabletype» (tabletype')).LABELS) ((v1420).LABELS)), TAGS := (List.append ((«cfree_tabletype» (tabletype')).TAGS) ((v1420).TAGS)) } : free))) >>= fun v1421 => some (v1421)) | _ => κ1 () : Option (free))
  κ0 ()

theorem «sfree_table».mono0  : monotone (fun (g0 : (expr' : expr) → Option (free)) => «sfree_table» g0) := by
  unfold «sfree_table»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «sfree_table».eq : «$free_table» = «sfree_table» «$free_expr» := by
  funext table'
  rw [«$free_table».eq_def]
  unfold «sfree_table»
  simp only [«cfree_tabletype».eq]
  all_goals first
    | rfl
    | grind

def «cfree_table» : (table' : table) → Option (free) := «sfree_table» «cfree_expr»

theorem «cfree_table».le : «cfree_table» ⊑ «$free_table» := by
  show «sfree_table» «cfree_expr» ⊑ «$free_table»
  rw [«sfree_table».eq]
  refine PartialOrder.rel_trans («sfree_table».mono0  _ _ «cfree_expr».le) ?_
  exact PartialOrder.rel_refl

def «cfree_tag» (tag' : tag) : free :=
  match tag' with
  | tag.TAG (tagtype') => «cfree_tagtype» (tagtype')

theorem «cfree_tag».eq : «cfree_tag» = «$free_tag» := by
  funext tag'
  rw [«$free_tag».eq_def]
  first
    | rfl
    | (simp only [«cfree_tag», «cfree_tagtype».eq]; done)
    | (unfold «cfree_tag»; rw [«cfree_tagtype».eq]; rfl)
    | (simp only [«cfree_tag», «cfree_tagtype».eq]; grind)

def «cfree_type» (type' : type) : free :=
  match type' with
  | type.TYPE (rectype') => «cfree_rectype» (rectype')

theorem «cfree_type».eq : «cfree_type» = «$free_type» := by
  funext type'
  rw [«$free_type».eq_def]
  first
    | rfl
    | (simp only [«cfree_type», «cfree_rectype».eq]; done)
    | (unfold «cfree_type»; rw [«cfree_rectype».eq]; rfl)
    | (simp only [«cfree_type», «cfree_rectype».eq]; grind)

def «sfree_module» (g0 : (data' : data) → Option (free)) (g1 : (elem' : elem) → Option (free)) (g2 : (func' : func) → Option (free)) (g3 : (global' : global) → Option (free)) (g4 : (table' : table) → Option (free)) (module' : module) : Option (free) :=
  let κ1 := fun (_ : Unit) => (none : Option (free))
  let κ0 := fun (_ : Unit) => (match module' with | module.MODULE (list.«%» («type*»)) (list.«%» («import*»)) (list.«%» («tag*»)) (list.«%» («global*»)) (list.«%» («mem*»)) (list.«%» («table*»)) (list.«%» («func*»)) (list.«%» («data*»)) (list.«%» («elem*»)) («start?») (list.«%» («export*»)) => ((((((((((((((((((((((List.mapM (fun global' => g3 (global')) («global*»)) >>= fun v1525 => some (v1525)) >>= fun v1526 => some («$free_list» (v1526))) >>= fun v1527 => some (v1527)) >>= fun v1528 => some (({ TYPES := (List.append ((({ TYPES := (List.append ((«$free_list» (List.map (fun type' => «cfree_type» (type')) («type*»))).TYPES) ((«$free_list» (List.map (fun tag' => «cfree_tag» (tag')) («tag*»))).TYPES)), FUNCS := (List.append ((«$free_list» (List.map (fun type' => «cfree_type» (type')) («type*»))).FUNCS) ((«$free_list» (List.map (fun tag' => «cfree_tag» (tag')) («tag*»))).FUNCS)), GLOBALS := (List.append ((«$free_list» (List.map (fun type' => «cfree_type» (type')) («type*»))).GLOBALS) ((«$free_list» (List.map (fun tag' => «cfree_tag» (tag')) («tag*»))).GLOBALS)), TABLES := (List.append ((«$free_list» (List.map (fun type' => «cfree_type» (type')) («type*»))).TABLES) ((«$free_list» (List.map (fun tag' => «cfree_tag» (tag')) («tag*»))).TABLES)), MEMS := (List.append ((«$free_list» (List.map (fun type' => «cfree_type» (type')) («type*»))).MEMS) ((«$free_list» (List.map (fun tag' => «cfree_tag» (tag')) («tag*»))).MEMS)), ELEMS := (List.append ((«$free_list» (List.map (fun type' => «cfree_type» (type')) («type*»))).ELEMS) ((«$free_list» (List.map (fun tag' => «cfree_tag» (tag')) («tag*»))).ELEMS)), DATAS := (List.append ((«$free_list» (List.map (fun type' => «cfree_type» (type')) («type*»))).DATAS) ((«$free_list» (List.map (fun tag' => «cfree_tag» (tag')) («tag*»))).DATAS)), LOCALS := (List.append ((«$free_list» (List.map (fun type' => «cfree_type» (type')) («type*»))).LOCALS) ((«$free_list» (List.map (fun tag' => «cfree_tag» (tag')) («tag*»))).LOCALS)), LABELS := (List.append ((«$free_list» (List.map (fun type' => «cfree_type» (type')) («type*»))).LABELS) ((«$free_list» (List.map (fun tag' => «cfree_tag» (tag')) («tag*»))).LABELS)), TAGS := (List.append ((«$free_list» (List.map (fun type' => «cfree_type» (type')) («type*»))).TAGS) ((«$free_list» (List.map (fun tag' => «cfree_tag» (tag')) («tag*»))).TAGS)) } : free)).TYPES) ((v1528).TYPES)), FUNCS := (List.append ((({ TYPES := (List.append ((«$free_list» (List.map (fun type' => «cfree_type» (type')) («type*»))).TYPES) ((«$free_list» (List.map (fun tag' => «cfree_tag» (tag')) («tag*»))).TYPES)), FUNCS := (List.append ((«$free_list» (List.map (fun type' => «cfree_type» (type')) («type*»))).FUNCS) ((«$free_list» (List.map (fun tag' => «cfree_tag» (tag')) («tag*»))).FUNCS)), GLOBALS := (List.append ((«$free_list» (List.map (fun type' => «cfree_type» (type')) («type*»))).GLOBALS) ((«$free_list» (List.map (fun tag' => «cfree_tag» (tag')) («tag*»))).GLOBALS)), TABLES := (List.append ((«$free_list» (List.map (fun type' => «cfree_type» (type')) («type*»))).TABLES) ((«$free_list» (List.map (fun tag' => «cfree_tag» (tag')) («tag*»))).TABLES)), MEMS := (List.append ((«$free_list» (List.map (fun type' => «cfree_type» (type')) («type*»))).MEMS) ((«$free_list» (List.map (fun tag' => «cfree_tag» (tag')) («tag*»))).MEMS)), ELEMS := (List.append ((«$free_list» (List.map (fun type' => «cfree_type» (type')) («type*»))).ELEMS) ((«$free_list» (List.map (fun tag' => «cfree_tag» (tag')) («tag*»))).ELEMS)), DATAS := (List.append ((«$free_list» (List.map (fun type' => «cfree_type» (type')) («type*»))).DATAS) ((«$free_list» (List.map (fun tag' => «cfree_tag» (tag')) («tag*»))).DATAS)), LOCALS := (List.append ((«$free_list» (List.map (fun type' => «cfree_type» (type')) («type*»))).LOCALS) ((«$free_list» (List.map (fun tag' => «cfree_tag» (tag')) («tag*»))).LOCALS)), LABELS := (List.append ((«$free_list» (List.map (fun type' => «cfree_type» (type')) («type*»))).LABELS) ((«$free_list» (List.map (fun tag' => «cfree_tag» (tag')) («tag*»))).LABELS)), TAGS := (List.append ((«$free_list» (List.map (fun type' => «cfree_type» (type')) («type*»))).TAGS) ((«$free_list» (List.map (fun tag' => «cfree_tag» (tag')) («tag*»))).TAGS)) } : free)).FUNCS) ((v1528).FUNCS)), GLOBALS := (List.append ((({ TYPES := (List.append ((«$free_list» (List.map (fun type' => «cfree_type» (type')) («type*»))).TYPES) ((«$free_list» (List.map (fun tag' => «cfree_tag» (tag')) («tag*»))).TYPES)), FUNCS := (List.append ((«$free_list» (List.map (fun type' => «cfree_type» (type')) («type*»))).FUNCS) ((«$free_list» (List.map (fun tag' => «cfree_tag» (tag')) («tag*»))).FUNCS)), GLOBALS := (List.append ((«$free_list» (List.map (fun type' => «cfree_type» (type')) («type*»))).GLOBALS) ((«$free_list» (List.map (fun tag' => «cfree_tag» (tag')) («tag*»))).GLOBALS)), TABLES := (List.append ((«$free_list» (List.map (fun type' => «cfree_type» (type')) («type*»))).TABLES) ((«$free_list» (List.map (fun tag' => «cfree_tag» (tag')) («tag*»))).TABLES)), MEMS := (List.append ((«$free_list» (List.map (fun type' => «cfree_type» (type')) («type*»))).MEMS) ((«$free_list» (List.map (fun tag' => «cfree_tag» (tag')) («tag*»))).MEMS)), ELEMS := (List.append ((«$free_list» (List.map (fun type' => «cfree_type» (type')) («type*»))).ELEMS) ((«$free_list» (List.map (fun tag' => «cfree_tag» (tag')) («tag*»))).ELEMS)), DATAS := (List.append ((«$free_list» (List.map (fun type' => «cfree_type» (type')) («type*»))).DATAS) ((«$free_list» (List.map (fun tag' => «cfree_tag» (tag')) («tag*»))).DATAS)), LOCALS := (List.append ((«$free_list» (List.map (fun type' => «cfree_type» (type')) («type*»))).LOCALS) ((«$free_list» (List.map (fun tag' => «cfree_tag» (tag')) («tag*»))).LOCALS)), LABELS := (List.append ((«$free_list» (List.map (fun type' => «cfree_type» (type')) («type*»))).LABELS) ((«$free_list» (List.map (fun tag' => «cfree_tag» (tag')) («tag*»))).LABELS)), TAGS := (List.append ((«$free_list» (List.map (fun type' => «cfree_type» (type')) («type*»))).TAGS) ((«$free_list» (List.map (fun tag' => «cfree_tag» (tag')) («tag*»))).TAGS)) } : free)).GLOBALS) ((v1528).GLOBALS)), TABLES := (List.append ((({ TYPES := (List.append ((«$free_list» (List.map (fun type' => «cfree_type» (type')) («type*»))).TYPES) ((«$free_list» (List.map (fun tag' => «cfree_tag» (tag')) («tag*»))).TYPES)), FUNCS := (List.append ((«$free_list» (List.map (fun type' => «cfree_type» (type')) («type*»))).FUNCS) ((«$free_list» (List.map (fun tag' => «cfree_tag» (tag')) («tag*»))).FUNCS)), GLOBALS := (List.append ((«$free_list» (List.map (fun type' => «cfree_type» (type')) («type*»))).GLOBALS) ((«$free_list» (List.map (fun tag' => «cfree_tag» (tag')) («tag*»))).GLOBALS)), TABLES := (List.append ((«$free_list» (List.map (fun type' => «cfree_type» (type')) («type*»))).TABLES) ((«$free_list» (List.map (fun tag' => «cfree_tag» (tag')) («tag*»))).TABLES)), MEMS := (List.append ((«$free_list» (List.map (fun type' => «cfree_type» (type')) («type*»))).MEMS) ((«$free_list» (List.map (fun tag' => «cfree_tag» (tag')) («tag*»))).MEMS)), ELEMS := (List.append ((«$free_list» (List.map (fun type' => «cfree_type» (type')) («type*»))).ELEMS) ((«$free_list» (List.map (fun tag' => «cfree_tag» (tag')) («tag*»))).ELEMS)), DATAS := (List.append ((«$free_list» (List.map (fun type' => «cfree_type» (type')) («type*»))).DATAS) ((«$free_list» (List.map (fun tag' => «cfree_tag» (tag')) («tag*»))).DATAS)), LOCALS := (List.append ((«$free_list» (List.map (fun type' => «cfree_type» (type')) («type*»))).LOCALS) ((«$free_list» (List.map (fun tag' => «cfree_tag» (tag')) («tag*»))).LOCALS)), LABELS := (List.append ((«$free_list» (List.map (fun type' => «cfree_type» (type')) («type*»))).LABELS) ((«$free_list» (List.map (fun tag' => «cfree_tag» (tag')) («tag*»))).LABELS)), TAGS := (List.append ((«$free_list» (List.map (fun type' => «cfree_type» (type')) («type*»))).TAGS) ((«$free_list» (List.map (fun tag' => «cfree_tag» (tag')) («tag*»))).TAGS)) } : free)).TABLES) ((v1528).TABLES)), MEMS := (List.append ((({ TYPES := (List.append ((«$free_list» (List.map (fun type' => «cfree_type» (type')) («type*»))).TYPES) ((«$free_list» (List.map (fun tag' => «cfree_tag» (tag')) («tag*»))).TYPES)), FUNCS := (List.append ((«$free_list» (List.map (fun type' => «cfree_type» (type')) («type*»))).FUNCS) ((«$free_list» (List.map (fun tag' => «cfree_tag» (tag')) («tag*»))).FUNCS)), GLOBALS := (List.append ((«$free_list» (List.map (fun type' => «cfree_type» (type')) («type*»))).GLOBALS) ((«$free_list» (List.map (fun tag' => «cfree_tag» (tag')) («tag*»))).GLOBALS)), TABLES := (List.append ((«$free_list» (List.map (fun type' => «cfree_type» (type')) («type*»))).TABLES) ((«$free_list» (List.map (fun tag' => «cfree_tag» (tag')) («tag*»))).TABLES)), MEMS := (List.append ((«$free_list» (List.map (fun type' => «cfree_type» (type')) («type*»))).MEMS) ((«$free_list» (List.map (fun tag' => «cfree_tag» (tag')) («tag*»))).MEMS)), ELEMS := (List.append ((«$free_list» (List.map (fun type' => «cfree_type» (type')) («type*»))).ELEMS) ((«$free_list» (List.map (fun tag' => «cfree_tag» (tag')) («tag*»))).ELEMS)), DATAS := (List.append ((«$free_list» (List.map (fun type' => «cfree_type» (type')) («type*»))).DATAS) ((«$free_list» (List.map (fun tag' => «cfree_tag» (tag')) («tag*»))).DATAS)), LOCALS := (List.append ((«$free_list» (List.map (fun type' => «cfree_type» (type')) («type*»))).LOCALS) ((«$free_list» (List.map (fun tag' => «cfree_tag» (tag')) («tag*»))).LOCALS)), LABELS := (List.append ((«$free_list» (List.map (fun type' => «cfree_type» (type')) («type*»))).LABELS) ((«$free_list» (List.map (fun tag' => «cfree_tag» (tag')) («tag*»))).LABELS)), TAGS := (List.append ((«$free_list» (List.map (fun type' => «cfree_type» (type')) («type*»))).TAGS) ((«$free_list» (List.map (fun tag' => «cfree_tag» (tag')) («tag*»))).TAGS)) } : free)).MEMS) ((v1528).MEMS)), ELEMS := (List.append ((({ TYPES := (List.append ((«$free_list» (List.map (fun type' => «cfree_type» (type')) («type*»))).TYPES) ((«$free_list» (List.map (fun tag' => «cfree_tag» (tag')) («tag*»))).TYPES)), FUNCS := (List.append ((«$free_list» (List.map (fun type' => «cfree_type» (type')) («type*»))).FUNCS) ((«$free_list» (List.map (fun tag' => «cfree_tag» (tag')) («tag*»))).FUNCS)), GLOBALS := (List.append ((«$free_list» (List.map (fun type' => «cfree_type» (type')) («type*»))).GLOBALS) ((«$free_list» (List.map (fun tag' => «cfree_tag» (tag')) («tag*»))).GLOBALS)), TABLES := (List.append ((«$free_list» (List.map (fun type' => «cfree_type» (type')) («type*»))).TABLES) ((«$free_list» (List.map (fun tag' => «cfree_tag» (tag')) («tag*»))).TABLES)), MEMS := (List.append ((«$free_list» (List.map (fun type' => «cfree_type» (type')) («type*»))).MEMS) ((«$free_list» (List.map (fun tag' => «cfree_tag» (tag')) («tag*»))).MEMS)), ELEMS := (List.append ((«$free_list» (List.map (fun type' => «cfree_type» (type')) («type*»))).ELEMS) ((«$free_list» (List.map (fun tag' => «cfree_tag» (tag')) («tag*»))).ELEMS)), DATAS := (List.append ((«$free_list» (List.map (fun type' => «cfree_type» (type')) («type*»))).DATAS) ((«$free_list» (List.map (fun tag' => «cfree_tag» (tag')) («tag*»))).DATAS)), LOCALS := (List.append ((«$free_list» (List.map (fun type' => «cfree_type» (type')) («type*»))).LOCALS) ((«$free_list» (List.map (fun tag' => «cfree_tag» (tag')) («tag*»))).LOCALS)), LABELS := (List.append ((«$free_list» (List.map (fun type' => «cfree_type» (type')) («type*»))).LABELS) ((«$free_list» (List.map (fun tag' => «cfree_tag» (tag')) («tag*»))).LABELS)), TAGS := (List.append ((«$free_list» (List.map (fun type' => «cfree_type» (type')) («type*»))).TAGS) ((«$free_list» (List.map (fun tag' => «cfree_tag» (tag')) («tag*»))).TAGS)) } : free)).ELEMS) ((v1528).ELEMS)), DATAS := (List.append ((({ TYPES := (List.append ((«$free_list» (List.map (fun type' => «cfree_type» (type')) («type*»))).TYPES) ((«$free_list» (List.map (fun tag' => «cfree_tag» (tag')) («tag*»))).TYPES)), FUNCS := (List.append ((«$free_list» (List.map (fun type' => «cfree_type» (type')) («type*»))).FUNCS) ((«$free_list» (List.map (fun tag' => «cfree_tag» (tag')) («tag*»))).FUNCS)), GLOBALS := (List.append ((«$free_list» (List.map (fun type' => «cfree_type» (type')) («type*»))).GLOBALS) ((«$free_list» (List.map (fun tag' => «cfree_tag» (tag')) («tag*»))).GLOBALS)), TABLES := (List.append ((«$free_list» (List.map (fun type' => «cfree_type» (type')) («type*»))).TABLES) ((«$free_list» (List.map (fun tag' => «cfree_tag» (tag')) («tag*»))).TABLES)), MEMS := (List.append ((«$free_list» (List.map (fun type' => «cfree_type» (type')) («type*»))).MEMS) ((«$free_list» (List.map (fun tag' => «cfree_tag» (tag')) («tag*»))).MEMS)), ELEMS := (List.append ((«$free_list» (List.map (fun type' => «cfree_type» (type')) («type*»))).ELEMS) ((«$free_list» (List.map (fun tag' => «cfree_tag» (tag')) («tag*»))).ELEMS)), DATAS := (List.append ((«$free_list» (List.map (fun type' => «cfree_type» (type')) («type*»))).DATAS) ((«$free_list» (List.map (fun tag' => «cfree_tag» (tag')) («tag*»))).DATAS)), LOCALS := (List.append ((«$free_list» (List.map (fun type' => «cfree_type» (type')) («type*»))).LOCALS) ((«$free_list» (List.map (fun tag' => «cfree_tag» (tag')) («tag*»))).LOCALS)), LABELS := (List.append ((«$free_list» (List.map (fun type' => «cfree_type» (type')) («type*»))).LABELS) ((«$free_list» (List.map (fun tag' => «cfree_tag» (tag')) («tag*»))).LABELS)), TAGS := (List.append ((«$free_list» (List.map (fun type' => «cfree_type» (type')) («type*»))).TAGS) ((«$free_list» (List.map (fun tag' => «cfree_tag» (tag')) («tag*»))).TAGS)) } : free)).DATAS) ((v1528).DATAS)), LOCALS := (List.append ((({ TYPES := (List.append ((«$free_list» (List.map (fun type' => «cfree_type» (type')) («type*»))).TYPES) ((«$free_list» (List.map (fun tag' => «cfree_tag» (tag')) («tag*»))).TYPES)), FUNCS := (List.append ((«$free_list» (List.map (fun type' => «cfree_type» (type')) («type*»))).FUNCS) ((«$free_list» (List.map (fun tag' => «cfree_tag» (tag')) («tag*»))).FUNCS)), GLOBALS := (List.append ((«$free_list» (List.map (fun type' => «cfree_type» (type')) («type*»))).GLOBALS) ((«$free_list» (List.map (fun tag' => «cfree_tag» (tag')) («tag*»))).GLOBALS)), TABLES := (List.append ((«$free_list» (List.map (fun type' => «cfree_type» (type')) («type*»))).TABLES) ((«$free_list» (List.map (fun tag' => «cfree_tag» (tag')) («tag*»))).TABLES)), MEMS := (List.append ((«$free_list» (List.map (fun type' => «cfree_type» (type')) («type*»))).MEMS) ((«$free_list» (List.map (fun tag' => «cfree_tag» (tag')) («tag*»))).MEMS)), ELEMS := (List.append ((«$free_list» (List.map (fun type' => «cfree_type» (type')) («type*»))).ELEMS) ((«$free_list» (List.map (fun tag' => «cfree_tag» (tag')) («tag*»))).ELEMS)), DATAS := (List.append ((«$free_list» (List.map (fun type' => «cfree_type» (type')) («type*»))).DATAS) ((«$free_list» (List.map (fun tag' => «cfree_tag» (tag')) («tag*»))).DATAS)), LOCALS := (List.append ((«$free_list» (List.map (fun type' => «cfree_type» (type')) («type*»))).LOCALS) ((«$free_list» (List.map (fun tag' => «cfree_tag» (tag')) («tag*»))).LOCALS)), LABELS := (List.append ((«$free_list» (List.map (fun type' => «cfree_type» (type')) («type*»))).LABELS) ((«$free_list» (List.map (fun tag' => «cfree_tag» (tag')) («tag*»))).LABELS)), TAGS := (List.append ((«$free_list» (List.map (fun type' => «cfree_type» (type')) («type*»))).TAGS) ((«$free_list» (List.map (fun tag' => «cfree_tag» (tag')) («tag*»))).TAGS)) } : free)).LOCALS) ((v1528).LOCALS)), LABELS := (List.append ((({ TYPES := (List.append ((«$free_list» (List.map (fun type' => «cfree_type» (type')) («type*»))).TYPES) ((«$free_list» (List.map (fun tag' => «cfree_tag» (tag')) («tag*»))).TYPES)), FUNCS := (List.append ((«$free_list» (List.map (fun type' => «cfree_type» (type')) («type*»))).FUNCS) ((«$free_list» (List.map (fun tag' => «cfree_tag» (tag')) («tag*»))).FUNCS)), GLOBALS := (List.append ((«$free_list» (List.map (fun type' => «cfree_type» (type')) («type*»))).GLOBALS) ((«$free_list» (List.map (fun tag' => «cfree_tag» (tag')) («tag*»))).GLOBALS)), TABLES := (List.append ((«$free_list» (List.map (fun type' => «cfree_type» (type')) («type*»))).TABLES) ((«$free_list» (List.map (fun tag' => «cfree_tag» (tag')) («tag*»))).TABLES)), MEMS := (List.append ((«$free_list» (List.map (fun type' => «cfree_type» (type')) («type*»))).MEMS) ((«$free_list» (List.map (fun tag' => «cfree_tag» (tag')) («tag*»))).MEMS)), ELEMS := (List.append ((«$free_list» (List.map (fun type' => «cfree_type» (type')) («type*»))).ELEMS) ((«$free_list» (List.map (fun tag' => «cfree_tag» (tag')) («tag*»))).ELEMS)), DATAS := (List.append ((«$free_list» (List.map (fun type' => «cfree_type» (type')) («type*»))).DATAS) ((«$free_list» (List.map (fun tag' => «cfree_tag» (tag')) («tag*»))).DATAS)), LOCALS := (List.append ((«$free_list» (List.map (fun type' => «cfree_type» (type')) («type*»))).LOCALS) ((«$free_list» (List.map (fun tag' => «cfree_tag» (tag')) («tag*»))).LOCALS)), LABELS := (List.append ((«$free_list» (List.map (fun type' => «cfree_type» (type')) («type*»))).LABELS) ((«$free_list» (List.map (fun tag' => «cfree_tag» (tag')) («tag*»))).LABELS)), TAGS := (List.append ((«$free_list» (List.map (fun type' => «cfree_type» (type')) («type*»))).TAGS) ((«$free_list» (List.map (fun tag' => «cfree_tag» (tag')) («tag*»))).TAGS)) } : free)).LABELS) ((v1528).LABELS)), TAGS := (List.append ((({ TYPES := (List.append ((«$free_list» (List.map (fun type' => «cfree_type» (type')) («type*»))).TYPES) ((«$free_list» (List.map (fun tag' => «cfree_tag» (tag')) («tag*»))).TYPES)), FUNCS := (List.append ((«$free_list» (List.map (fun type' => «cfree_type» (type')) («type*»))).FUNCS) ((«$free_list» (List.map (fun tag' => «cfree_tag» (tag')) («tag*»))).FUNCS)), GLOBALS := (List.append ((«$free_list» (List.map (fun type' => «cfree_type» (type')) («type*»))).GLOBALS) ((«$free_list» (List.map (fun tag' => «cfree_tag» (tag')) («tag*»))).GLOBALS)), TABLES := (List.append ((«$free_list» (List.map (fun type' => «cfree_type» (type')) («type*»))).TABLES) ((«$free_list» (List.map (fun tag' => «cfree_tag» (tag')) («tag*»))).TABLES)), MEMS := (List.append ((«$free_list» (List.map (fun type' => «cfree_type» (type')) («type*»))).MEMS) ((«$free_list» (List.map (fun tag' => «cfree_tag» (tag')) («tag*»))).MEMS)), ELEMS := (List.append ((«$free_list» (List.map (fun type' => «cfree_type» (type')) («type*»))).ELEMS) ((«$free_list» (List.map (fun tag' => «cfree_tag» (tag')) («tag*»))).ELEMS)), DATAS := (List.append ((«$free_list» (List.map (fun type' => «cfree_type» (type')) («type*»))).DATAS) ((«$free_list» (List.map (fun tag' => «cfree_tag» (tag')) («tag*»))).DATAS)), LOCALS := (List.append ((«$free_list» (List.map (fun type' => «cfree_type» (type')) («type*»))).LOCALS) ((«$free_list» (List.map (fun tag' => «cfree_tag» (tag')) («tag*»))).LOCALS)), LABELS := (List.append ((«$free_list» (List.map (fun type' => «cfree_type» (type')) («type*»))).LABELS) ((«$free_list» (List.map (fun tag' => «cfree_tag» (tag')) («tag*»))).LABELS)), TAGS := (List.append ((«$free_list» (List.map (fun type' => «cfree_type» (type')) («type*»))).TAGS) ((«$free_list» (List.map (fun tag' => «cfree_tag» (tag')) («tag*»))).TAGS)) } : free)).TAGS) ((v1528).TAGS)) } : free))) >>= fun v1529 => some (v1529)) >>= fun v1530 => some (({ TYPES := (List.append ((v1530).TYPES) ((«$free_list» (List.map (fun mem' => «$free_mem» (mem')) («mem*»))).TYPES)), FUNCS := (List.append ((v1530).FUNCS) ((«$free_list» (List.map (fun mem' => «$free_mem» (mem')) («mem*»))).FUNCS)), GLOBALS := (List.append ((v1530).GLOBALS) ((«$free_list» (List.map (fun mem' => «$free_mem» (mem')) («mem*»))).GLOBALS)), TABLES := (List.append ((v1530).TABLES) ((«$free_list» (List.map (fun mem' => «$free_mem» (mem')) («mem*»))).TABLES)), MEMS := (List.append ((v1530).MEMS) ((«$free_list» (List.map (fun mem' => «$free_mem» (mem')) («mem*»))).MEMS)), ELEMS := (List.append ((v1530).ELEMS) ((«$free_list» (List.map (fun mem' => «$free_mem» (mem')) («mem*»))).ELEMS)), DATAS := (List.append ((v1530).DATAS) ((«$free_list» (List.map (fun mem' => «$free_mem» (mem')) («mem*»))).DATAS)), LOCALS := (List.append ((v1530).LOCALS) ((«$free_list» (List.map (fun mem' => «$free_mem» (mem')) («mem*»))).LOCALS)), LABELS := (List.append ((v1530).LABELS) ((«$free_list» (List.map (fun mem' => «$free_mem» (mem')) («mem*»))).LABELS)), TAGS := (List.append ((v1530).TAGS) ((«$free_list» (List.map (fun mem' => «$free_mem» (mem')) («mem*»))).TAGS)) } : free))) >>= fun v1531 => some (v1531)) >>= fun v1532 => ((((List.mapM (fun table' => g4 (table')) («table*»)) >>= fun v1522 => some (v1522)) >>= fun v1523 => some («$free_list» (v1523))) >>= fun v1524 => some (v1524)) >>= fun v1533 => some (({ TYPES := (List.append ((v1532).TYPES) ((v1533).TYPES)), FUNCS := (List.append ((v1532).FUNCS) ((v1533).FUNCS)), GLOBALS := (List.append ((v1532).GLOBALS) ((v1533).GLOBALS)), TABLES := (List.append ((v1532).TABLES) ((v1533).TABLES)), MEMS := (List.append ((v1532).MEMS) ((v1533).MEMS)), ELEMS := (List.append ((v1532).ELEMS) ((v1533).ELEMS)), DATAS := (List.append ((v1532).DATAS) ((v1533).DATAS)), LOCALS := (List.append ((v1532).LOCALS) ((v1533).LOCALS)), LABELS := (List.append ((v1532).LABELS) ((v1533).LABELS)), TAGS := (List.append ((v1532).TAGS) ((v1533).TAGS)) } : free))) >>= fun v1534 => some (v1534)) >>= fun v1535 => ((((List.mapM (fun func' => g2 (func')) («func*»)) >>= fun v1519 => some (v1519)) >>= fun v1520 => some («$free_list» (v1520))) >>= fun v1521 => some (v1521)) >>= fun v1536 => some (({ TYPES := (List.append ((v1535).TYPES) ((v1536).TYPES)), FUNCS := (List.append ((v1535).FUNCS) ((v1536).FUNCS)), GLOBALS := (List.append ((v1535).GLOBALS) ((v1536).GLOBALS)), TABLES := (List.append ((v1535).TABLES) ((v1536).TABLES)), MEMS := (List.append ((v1535).MEMS) ((v1536).MEMS)), ELEMS := (List.append ((v1535).ELEMS) ((v1536).ELEMS)), DATAS := (List.append ((v1535).DATAS) ((v1536).DATAS)), LOCALS := (List.append ((v1535).LOCALS) ((v1536).LOCALS)), LABELS := (List.append ((v1535).LABELS) ((v1536).LABELS)), TAGS := (List.append ((v1535).TAGS) ((v1536).TAGS)) } : free))) >>= fun v1537 => some (v1537)) >>= fun v1538 => ((((List.mapM (fun data' => g0 (data')) («data*»)) >>= fun v1516 => some (v1516)) >>= fun v1517 => some («$free_list» (v1517))) >>= fun v1518 => some (v1518)) >>= fun v1539 => some (({ TYPES := (List.append ((v1538).TYPES) ((v1539).TYPES)), FUNCS := (List.append ((v1538).FUNCS) ((v1539).FUNCS)), GLOBALS := (List.append ((v1538).GLOBALS) ((v1539).GLOBALS)), TABLES := (List.append ((v1538).TABLES) ((v1539).TABLES)), MEMS := (List.append ((v1538).MEMS) ((v1539).MEMS)), ELEMS := (List.append ((v1538).ELEMS) ((v1539).ELEMS)), DATAS := (List.append ((v1538).DATAS) ((v1539).DATAS)), LOCALS := (List.append ((v1538).LOCALS) ((v1539).LOCALS)), LABELS := (List.append ((v1538).LABELS) ((v1539).LABELS)), TAGS := (List.append ((v1538).TAGS) ((v1539).TAGS)) } : free))) >>= fun v1540 => some (v1540)) >>= fun v1541 => ((((List.mapM (fun elem' => g1 (elem')) («elem*»)) >>= fun v1513 => some (v1513)) >>= fun v1514 => some («$free_list» (v1514))) >>= fun v1515 => some (v1515)) >>= fun v1542 => some (({ TYPES := (List.append ((v1541).TYPES) ((v1542).TYPES)), FUNCS := (List.append ((v1541).FUNCS) ((v1542).FUNCS)), GLOBALS := (List.append ((v1541).GLOBALS) ((v1542).GLOBALS)), TABLES := (List.append ((v1541).TABLES) ((v1542).TABLES)), MEMS := (List.append ((v1541).MEMS) ((v1542).MEMS)), ELEMS := (List.append ((v1541).ELEMS) ((v1542).ELEMS)), DATAS := (List.append ((v1541).DATAS) ((v1542).DATAS)), LOCALS := (List.append ((v1541).LOCALS) ((v1542).LOCALS)), LABELS := (List.append ((v1541).LABELS) ((v1542).LABELS)), TAGS := (List.append ((v1541).TAGS) ((v1542).TAGS)) } : free))) >>= fun v1543 => some (v1543)) >>= fun v1544 => some (({ TYPES := (List.append ((v1544).TYPES) ((«$free_opt» (Option.map (fun start' => «$free_start» (start')) («start?»))).TYPES)), FUNCS := (List.append ((v1544).FUNCS) ((«$free_opt» (Option.map (fun start' => «$free_start» (start')) («start?»))).FUNCS)), GLOBALS := (List.append ((v1544).GLOBALS) ((«$free_opt» (Option.map (fun start' => «$free_start» (start')) («start?»))).GLOBALS)), TABLES := (List.append ((v1544).TABLES) ((«$free_opt» (Option.map (fun start' => «$free_start» (start')) («start?»))).TABLES)), MEMS := (List.append ((v1544).MEMS) ((«$free_opt» (Option.map (fun start' => «$free_start» (start')) («start?»))).MEMS)), ELEMS := (List.append ((v1544).ELEMS) ((«$free_opt» (Option.map (fun start' => «$free_start» (start')) («start?»))).ELEMS)), DATAS := (List.append ((v1544).DATAS) ((«$free_opt» (Option.map (fun start' => «$free_start» (start')) («start?»))).DATAS)), LOCALS := (List.append ((v1544).LOCALS) ((«$free_opt» (Option.map (fun start' => «$free_start» (start')) («start?»))).LOCALS)), LABELS := (List.append ((v1544).LABELS) ((«$free_opt» (Option.map (fun start' => «$free_start» (start')) («start?»))).LABELS)), TAGS := (List.append ((v1544).TAGS) ((«$free_opt» (Option.map (fun start' => «$free_start» (start')) («start?»))).TAGS)) } : free))) >>= fun v1545 => some (v1545)) >>= fun v1546 => some (({ TYPES := (List.append ((v1546).TYPES) ((«$free_list» (List.map (fun import' => «cfree_import» (import')) («import*»))).TYPES)), FUNCS := (List.append ((v1546).FUNCS) ((«$free_list» (List.map (fun import' => «cfree_import» (import')) («import*»))).FUNCS)), GLOBALS := (List.append ((v1546).GLOBALS) ((«$free_list» (List.map (fun import' => «cfree_import» (import')) («import*»))).GLOBALS)), TABLES := (List.append ((v1546).TABLES) ((«$free_list» (List.map (fun import' => «cfree_import» (import')) («import*»))).TABLES)), MEMS := (List.append ((v1546).MEMS) ((«$free_list» (List.map (fun import' => «cfree_import» (import')) («import*»))).MEMS)), ELEMS := (List.append ((v1546).ELEMS) ((«$free_list» (List.map (fun import' => «cfree_import» (import')) («import*»))).ELEMS)), DATAS := (List.append ((v1546).DATAS) ((«$free_list» (List.map (fun import' => «cfree_import» (import')) («import*»))).DATAS)), LOCALS := (List.append ((v1546).LOCALS) ((«$free_list» (List.map (fun import' => «cfree_import» (import')) («import*»))).LOCALS)), LABELS := (List.append ((v1546).LABELS) ((«$free_list» (List.map (fun import' => «cfree_import» (import')) («import*»))).LABELS)), TAGS := (List.append ((v1546).TAGS) ((«$free_list» (List.map (fun import' => «cfree_import» (import')) («import*»))).TAGS)) } : free))) >>= fun v1547 => some (v1547)) >>= fun v1548 => some (({ TYPES := (List.append ((v1548).TYPES) ((«$free_list» (List.map (fun export' => «$free_export» (export')) («export*»))).TYPES)), FUNCS := (List.append ((v1548).FUNCS) ((«$free_list» (List.map (fun export' => «$free_export» (export')) («export*»))).FUNCS)), GLOBALS := (List.append ((v1548).GLOBALS) ((«$free_list» (List.map (fun export' => «$free_export» (export')) («export*»))).GLOBALS)), TABLES := (List.append ((v1548).TABLES) ((«$free_list» (List.map (fun export' => «$free_export» (export')) («export*»))).TABLES)), MEMS := (List.append ((v1548).MEMS) ((«$free_list» (List.map (fun export' => «$free_export» (export')) («export*»))).MEMS)), ELEMS := (List.append ((v1548).ELEMS) ((«$free_list» (List.map (fun export' => «$free_export» (export')) («export*»))).ELEMS)), DATAS := (List.append ((v1548).DATAS) ((«$free_list» (List.map (fun export' => «$free_export» (export')) («export*»))).DATAS)), LOCALS := (List.append ((v1548).LOCALS) ((«$free_list» (List.map (fun export' => «$free_export» (export')) («export*»))).LOCALS)), LABELS := (List.append ((v1548).LABELS) ((«$free_list» (List.map (fun export' => «$free_export» (export')) («export*»))).LABELS)), TAGS := (List.append ((v1548).TAGS) ((«$free_list» (List.map (fun export' => «$free_export» (export')) («export*»))).TAGS)) } : free))) >>= fun v1549 => some (v1549)) | _ => κ1 () : Option (free))
  κ0 ()

theorem «sfree_module».mono0 (g1 : (elem' : elem) → Option (free)) (g2 : (func' : func) → Option (free)) (g3 : (global' : global) → Option (free)) (g4 : (table' : table) → Option (free)) : monotone (fun (g0 : (data' : data) → Option (free)) => «sfree_module» g0 g1 g2 g3 g4) := by
  unfold «sfree_module»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «sfree_module».mono1 (g0 : (data' : data) → Option (free)) (g2 : (func' : func) → Option (free)) (g3 : (global' : global) → Option (free)) (g4 : (table' : table) → Option (free)) : monotone (fun (g1 : (elem' : elem) → Option (free)) => «sfree_module» g0 g1 g2 g3 g4) := by
  unfold «sfree_module»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «sfree_module».mono2 (g0 : (data' : data) → Option (free)) (g1 : (elem' : elem) → Option (free)) (g3 : (global' : global) → Option (free)) (g4 : (table' : table) → Option (free)) : monotone (fun (g2 : (func' : func) → Option (free)) => «sfree_module» g0 g1 g2 g3 g4) := by
  unfold «sfree_module»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «sfree_module».mono3 (g0 : (data' : data) → Option (free)) (g1 : (elem' : elem) → Option (free)) (g2 : (func' : func) → Option (free)) (g4 : (table' : table) → Option (free)) : monotone (fun (g3 : (global' : global) → Option (free)) => «sfree_module» g0 g1 g2 g3 g4) := by
  unfold «sfree_module»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «sfree_module».mono4 (g0 : (data' : data) → Option (free)) (g1 : (elem' : elem) → Option (free)) (g2 : (func' : func) → Option (free)) (g3 : (global' : global) → Option (free)) : monotone (fun (g4 : (table' : table) → Option (free)) => «sfree_module» g0 g1 g2 g3 g4) := by
  unfold «sfree_module»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «sfree_module».eq : «$free_module» = «sfree_module» «$free_data» «$free_elem» «$free_func» «$free_global» «$free_table» := by
  funext module'
  rw [«$free_module».eq_def]
  unfold «sfree_module»
  simp only [«cfree_import».eq, «cfree_tag».eq, «cfree_type».eq]
  all_goals first
    | rfl
    | grind

def «cfree_module» : (module' : module) → Option (free) := «sfree_module» «cfree_data» «cfree_elem» «cfree_func» «cfree_global» «cfree_table»

theorem «cfree_module».le : «cfree_module» ⊑ «$free_module» := by
  show «sfree_module» «cfree_data» «cfree_elem» «cfree_func» «cfree_global» «cfree_table» ⊑ «$free_module»
  rw [«sfree_module».eq]
  refine PartialOrder.rel_trans («sfree_module».mono0 «cfree_elem» «cfree_func» «cfree_global» «cfree_table» _ _ «cfree_data».le) ?_
  refine PartialOrder.rel_trans («sfree_module».mono1 «$free_data» «cfree_func» «cfree_global» «cfree_table» _ _ «cfree_elem».le) ?_
  refine PartialOrder.rel_trans («sfree_module».mono2 «$free_data» «$free_elem» «cfree_global» «cfree_table» _ _ «cfree_func».le) ?_
  refine PartialOrder.rel_trans («sfree_module».mono3 «$free_data» «$free_elem» «$free_func» «cfree_table» _ _ «cfree_global».le) ?_
  refine PartialOrder.rel_trans («sfree_module».mono4 «$free_data» «$free_elem» «$free_func» «$free_global» _ _ «cfree_table».le) ?_
  exact PartialOrder.rel_refl

def «sfuncidx_module» (g0 : (module' : module) → Option (free)) (module' : module) : Option (List (funcidx)) :=
  let κ1 := fun (_ : Unit) => (none : Option (List (funcidx)))
  let κ0 := fun (_ : Unit) => (match module' with | module'' => (((g0 (module'')) >>= fun v1552 => some ((v1552).FUNCS)) >>= fun v1553 => some (v1553)) | _ => κ1 () : Option (List (funcidx)))
  κ0 ()

theorem «sfuncidx_module».mono0  : monotone (fun (g0 : (module' : module) → Option (free)) => «sfuncidx_module» g0) := by
  unfold «sfuncidx_module»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «sfuncidx_module».eq : «$funcidx_module» = «sfuncidx_module» «$free_module» := by
  funext module'
  rw [«$funcidx_module».eq_def]
  first
    | rfl
    | (simp only [«sfuncidx_module»]; done)
    | (simp only [«sfuncidx_module»]; grind)

def «cfuncidx_module» : (module' : module) → Option (List (funcidx)) := «sfuncidx_module» «cfree_module»

theorem «cfuncidx_module».le : «cfuncidx_module» ⊑ «$funcidx_module» := by
  show «sfuncidx_module» «cfree_module» ⊑ «$funcidx_module»
  rw [«sfuncidx_module».eq]
  refine PartialOrder.rel_trans («sfuncidx_module».mono0  _ _ «cfree_module».le) ?_
  exact PartialOrder.rel_refl

def «sfuncidx_nonfuncs» (g0 : (module' : module) → Option (List (funcidx))) (nonfuncs' : nonfuncs) : Option (List (funcidx)) :=
  let κ1 := fun (_ : Unit) => (none : Option (List (funcidx)))
  let κ0 := fun (_ : Unit) => (match nonfuncs' with | nonfuncs.«%%%%%» («global*») («mem*») («table*») («elem*») («export*») => ((((@list.«%».ok? (type) ([])) >>= fun _ => (@list.«%».ok? («import») ([])) >>= fun _ => (@list.«%».ok? (tag) ([])) >>= fun _ => (@list.«%».ok? (global) («global*»)) >>= fun _ => (@list.«%».ok? (mem) («mem*»)) >>= fun _ => (@list.«%».ok? (table) («table*»)) >>= fun _ => (@list.«%».ok? (func) ([])) >>= fun _ => (@list.«%».ok? (data) ([])) >>= fun _ => (@list.«%».ok? (elem) («elem*»)) >>= fun _ => (@list.«%».ok? («export») («export*»))) >>= fun _ => g0 (@module.MODULE (@list.«%» (type) ([])) (@list.«%» («import») ([])) (@list.«%» (tag) ([])) (@list.«%» (global) («global*»)) (@list.«%» (mem) («mem*»)) (@list.«%» (table) («table*»)) (@list.«%» (func) ([])) (@list.«%» (data) ([])) (@list.«%» (elem) («elem*»)) (none) (@list.«%» («export») («export*»)))) >>= fun v18 => some (v18)) | _ => κ1 () : Option (List (funcidx)))
  κ0 ()

theorem «sfuncidx_nonfuncs».mono0  : monotone (fun (g0 : (module' : module) → Option (List (funcidx))) => «sfuncidx_nonfuncs» g0) := by
  unfold «sfuncidx_nonfuncs»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «sfuncidx_nonfuncs».eq : «$funcidx_nonfuncs» = «sfuncidx_nonfuncs» «$funcidx_module» := by
  funext nonfuncs'
  rw [«$funcidx_nonfuncs».eq_def]
  first
    | rfl
    | (simp only [«sfuncidx_nonfuncs»]; done)
    | (simp only [«sfuncidx_nonfuncs»]; grind)

def «cfuncidx_nonfuncs» : (nonfuncs' : nonfuncs) → Option (List (funcidx)) := «sfuncidx_nonfuncs» «cfuncidx_module»

theorem «cfuncidx_nonfuncs».le : «cfuncidx_nonfuncs» ⊑ «$funcidx_nonfuncs» := by
  show «sfuncidx_nonfuncs» «cfuncidx_module» ⊑ «$funcidx_nonfuncs»
  rw [«sfuncidx_nonfuncs».eq]
  refine PartialOrder.rel_trans («sfuncidx_nonfuncs».mono0  _ _ «cfuncidx_module».le) ?_
  exact PartialOrder.rel_refl

def «sfuncsxt» (g0 : («_» : List (externtype)) → Option (List (deftype))) («_» : List (externtype)) : Option (List (deftype)) :=
  let κ3 := fun (_ : Unit) => (none : Option (List (deftype)))
  let κ2 := fun (_ : Unit) => (match «_» with | (externtype') :: («xt*») => ((g0 («xt*»)) >>= fun v435 => some (v435)) | _ => κ3 () : Option (List (deftype)))
  let κ1 := fun (_ : Unit) => (match «_» with | (externtype.FUNC (typeuse._DEF (v425) (v426))) :: («xt*») => let dt := deftype._DEF (v425) (v426); ((((g0 («xt*»)) >>= fun v432 => some (v432)) >>= fun v433 => some ((List.append ([dt]) (v433)))) >>= fun v434 => some (v434)) | _ => κ2 () : Option (List (deftype)))
  let κ0 := fun (_ : Unit) => (match «_» with | [] => (some ([])) | _ => κ1 () : Option (List (deftype)))
  κ0 ()

theorem «sfuncsxt».mono0  : monotone (fun (g0 : («_» : List (externtype)) → Option (List (deftype))) => «sfuncsxt» g0) := by
  unfold «sfuncsxt»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «sfuncsxt».eq : «$funcsxt» = «sfuncsxt» «$funcsxt» := by
  funext «_»
  rw [«$funcsxt».eq_def]
  first
    | rfl
    | (simp only [«sfuncsxt»]; done)
    | (simp only [«sfuncsxt»]; grind)

mutual
def «ffuncsxt» : Nat → («_» : List (externtype)) → Option (List (deftype))
  | 0 => fun _ => none
  | k + 1 => «sfuncsxt» («ffuncsxt» k) 

end

def «cfuncsxt» : («_» : List (externtype)) → Option (List (deftype)) := «ffuncsxt» fuelF

theorem «ffuncsxt».le : ∀ k, («ffuncsxt» k ⊑ «$funcsxt») := by
  intro k
  induction k with
  | zero => exact (by intro _; exact FlatOrder.rel.bot)
  | succ k ih =>
    have ih0 := ih
    refine ?_
    · show «sfuncsxt» («ffuncsxt» k) ⊑ «$funcsxt»
      rw [«sfuncsxt».eq]
      refine PartialOrder.rel_trans («sfuncsxt».mono0  _ _ ih0) ?_
      exact PartialOrder.rel_refl

theorem «cfuncsxt».le : «cfuncsxt» ⊑ «$funcsxt» := («ffuncsxt».le fuelF)

def «sglobalsxt» (g0 : («_» : List (externtype)) → Option (List (globaltype))) («_» : List (externtype)) : Option (List (globaltype)) :=
  let κ3 := fun (_ : Unit) => (none : Option (List (globaltype)))
  let κ2 := fun (_ : Unit) => (match «_» with | (externtype') :: («xt*») => ((g0 («xt*»)) >>= fun v386 => some (v386)) | _ => κ3 () : Option (List (globaltype)))
  let κ1 := fun (_ : Unit) => (match «_» with | (externtype.GLOBAL (gt)) :: («xt*») => ((((g0 («xt*»)) >>= fun v383 => some (v383)) >>= fun v384 => some ((List.append ([gt]) (v384)))) >>= fun v385 => some (v385)) | _ => κ2 () : Option (List (globaltype)))
  let κ0 := fun (_ : Unit) => (match «_» with | [] => (some ([])) | _ => κ1 () : Option (List (globaltype)))
  κ0 ()

theorem «sglobalsxt».mono0  : monotone (fun (g0 : («_» : List (externtype)) → Option (List (globaltype))) => «sglobalsxt» g0) := by
  unfold «sglobalsxt»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «sglobalsxt».eq : «$globalsxt» = «sglobalsxt» «$globalsxt» := by
  funext «_»
  rw [«$globalsxt».eq_def]
  first
    | rfl
    | (simp only [«sglobalsxt»]; done)
    | (simp only [«sglobalsxt»]; grind)

mutual
def «fglobalsxt» : Nat → («_» : List (externtype)) → Option (List (globaltype))
  | 0 => fun _ => none
  | k + 1 => «sglobalsxt» («fglobalsxt» k) 

end

def «cglobalsxt» : («_» : List (externtype)) → Option (List (globaltype)) := «fglobalsxt» fuelF

theorem «fglobalsxt».le : ∀ k, («fglobalsxt» k ⊑ «$globalsxt») := by
  intro k
  induction k with
  | zero => exact (by intro _; exact FlatOrder.rel.bot)
  | succ k ih =>
    have ih0 := ih
    refine ?_
    · show «sglobalsxt» («fglobalsxt» k) ⊑ «$globalsxt»
      rw [«sglobalsxt».eq]
      refine PartialOrder.rel_trans («sglobalsxt».mono0  _ _ ih0) ?_
      exact PartialOrder.rel_refl

theorem «cglobalsxt».le : «cglobalsxt» ⊑ «$globalsxt» := («fglobalsxt».le fuelF)

def «cis_packtype» (storagetype' : storagetype) : Bool :=
  match storagetype' with
  | zt => decide (zt ≠ valtype.to_storagetype («$unpack» (zt)))

theorem «cis_packtype».eq : «cis_packtype» = «$is_packtype» := by
  funext storagetype'
  rw [«$is_packtype».eq_def]
  first
    | rfl
    | (simp only [«cis_packtype»]; done)
    | (unfold «cis_packtype»; rw [id]; rfl)
    | (simp only [«cis_packtype»]; grind)

def «smemsxt» (g0 : («_» : List (externtype)) → Option (List (memtype))) («_» : List (externtype)) : Option (List (memtype)) :=
  let κ3 := fun (_ : Unit) => (none : Option (List (memtype)))
  let κ2 := fun (_ : Unit) => (match «_» with | (externtype') :: («xt*») => ((g0 («xt*»)) >>= fun v401 => some (v401)) | _ => κ3 () : Option (List (memtype)))
  let κ1 := fun (_ : Unit) => (match «_» with | (externtype.MEM (mt)) :: («xt*») => ((((g0 («xt*»)) >>= fun v398 => some (v398)) >>= fun v399 => some ((List.append ([mt]) (v399)))) >>= fun v400 => some (v400)) | _ => κ2 () : Option (List (memtype)))
  let κ0 := fun (_ : Unit) => (match «_» with | [] => (some ([])) | _ => κ1 () : Option (List (memtype)))
  κ0 ()

theorem «smemsxt».mono0  : monotone (fun (g0 : («_» : List (externtype)) → Option (List (memtype))) => «smemsxt» g0) := by
  unfold «smemsxt»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «smemsxt».eq : «$memsxt» = «smemsxt» «$memsxt» := by
  funext «_»
  rw [«$memsxt».eq_def]
  first
    | rfl
    | (simp only [«smemsxt»]; done)
    | (simp only [«smemsxt»]; grind)

mutual
def «fmemsxt» : Nat → («_» : List (externtype)) → Option (List (memtype))
  | 0 => fun _ => none
  | k + 1 => «smemsxt» («fmemsxt» k) 

end

def «cmemsxt» : («_» : List (externtype)) → Option (List (memtype)) := «fmemsxt» fuelF

theorem «fmemsxt».le : ∀ k, («fmemsxt» k ⊑ «$memsxt») := by
  intro k
  induction k with
  | zero => exact (by intro _; exact FlatOrder.rel.bot)
  | succ k ih =>
    have ih0 := ih
    refine ?_
    · show «smemsxt» («fmemsxt» k) ⊑ «$memsxt»
      rw [«smemsxt».eq]
      refine PartialOrder.rel_trans («smemsxt».mono0  _ _ ih0) ?_
      exact PartialOrder.rel_refl

theorem «cmemsxt».le : «cmemsxt» ⊑ «$memsxt» := («fmemsxt».le fuelF)

def «cminat» (addrtype' : addrtype) (addrtype'' : addrtype) : Option (addrtype) :=
  let κ2 := fun (_ : Unit) => (none : Option (addrtype))
  let κ1 := fun (_ : Unit) => (match addrtype', addrtype'' with | at_1, at_2 => (some (at_2)) | _, _ => κ2 () : Option (addrtype))
  let κ0 := fun (_ : Unit) => (match addrtype', addrtype'' with | at_1, at_2 => (if (decide («$size» (addrtype.to_numtype (at_1)) ≤ «$size» (addrtype.to_numtype (at_2)))) = true then (some (at_1)) else κ1 ()) | _, _ => κ1 () : Option (addrtype))
  κ0 ()

theorem «cminat».eq : «cminat» = «$minat» := by
  funext addrtype' addrtype''
  rw [«$minat».eq_def]
  first
    | rfl
    | (simp only [«cminat»]; done)
    | (unfold «cminat»; rw [id]; rfl)
    | (simp only [«cminat»]; grind)

def «srollrt» (g0 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (typeidx' : typeidx) (rectype' : rectype) : Option (rectype) :=
  let κ1 := fun (_ : Unit) => (none : Option (rectype))
  let κ0 := fun (_ : Unit) => (match typeidx', rectype' with | x, rectype'' => ((match rectype'' with | rectype.REC (list.«%» («subtype*»)) => let n' := List.length («subtype*»); (((((((List.mapM (fun subtype' => ((List.mapM (fun i => ((@uN.«%».ok? ((32 : Nat)) ((((match x with | uN.«%» x0 => x0)) + i)))) >>= fun _ => some (@typevar._IDX (@uN.«%» ((32 : Nat)) ((((match x with | uN.«%» x0 => x0)) + i))))) (List.range (n'))) >>= fun v1135 => some (v1135)) >>= fun v1136 => g0 (subtype') (v1136) (List.map (fun i => @typeuse.REC (i)) (List.range (n')))) («subtype*»)) >>= fun v1137 => ((if List.length (v1137) = n' then some () else none)) >>= fun _ => some (v1137)) >>= fun v1138 => some (v1138)) >>= fun v1139 => (@list.«%».ok? (subtype) (v1139)) >>= fun _ => some (@list.«%» (subtype) (v1139))) >>= fun v1140 => some (v1140)) >>= fun v1141 => some (@rectype.REC (v1141))) >>= fun v1142 => some (v1142)) | _ => κ1 ())) | _, _ => κ1 () : Option (rectype))
  κ0 ()

theorem «srollrt».mono0  : monotone (fun (g0 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) => «srollrt» g0) := by
  unfold «srollrt»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «srollrt».eq : «$rollrt» = «srollrt» «$subst_subtype» := by
  funext typeidx' rectype'
  rw [«$rollrt».eq_def]
  first
    | rfl
    | (simp only [«srollrt»]; done)
    | (simp only [«srollrt»]; grind)

def «crollrt» : (typeidx' : typeidx) → (rectype' : rectype) → Option (rectype) := «srollrt» «csubst_subtype»

theorem «crollrt».le : «crollrt» ⊑ «$rollrt» := by
  show «srollrt» «csubst_subtype» ⊑ «$rollrt»
  rw [«srollrt».eq]
  refine PartialOrder.rel_trans («srollrt».mono0  _ _ «csubst_subtype».le) ?_
  exact PartialOrder.rel_refl

def «srolldt» (g0 : (typeidx' : typeidx) → (rectype' : rectype) → Option (rectype)) (typeidx' : typeidx) (rectype' : rectype) : Option (List (deftype)) :=
  let κ1 := fun (_ : Unit) => (none : Option (List (deftype)))
  let κ0 := fun (_ : Unit) => (match typeidx', rectype' with | x, rectype'' => (((g0 (x) (rectype'')) >>= fun v1152 => some (v1152)) >>= fun v1153 => (match v1153 with | rectype.REC (list.«%» («subtype*»)) => let n' := List.length («subtype*»); ((List.mapM (fun i => (((((if List.length («subtype*») = n' then some () else none)) >>= fun _ => (@list.«%».ok? (subtype) («subtype*»))))) >>= fun _ => some (@deftype._DEF (@rectype.REC (@list.«%» (subtype) («subtype*»))) (i))) (List.range (n'))) >>= fun v1151 => some (v1151)) | _ => κ1 ())) | _, _ => κ1 () : Option (List (deftype)))
  κ0 ()

theorem «srolldt».mono0  : monotone (fun (g0 : (typeidx' : typeidx) → (rectype' : rectype) → Option (rectype)) => «srolldt» g0) := by
  unfold «srolldt»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «srolldt».eq : «$rolldt» = «srolldt» «$rollrt» := by
  funext typeidx' rectype'
  rw [«$rolldt».eq_def]
  first
    | rfl
    | (simp only [«srolldt»]; done)
    | (simp only [«srolldt»]; grind)

def «crolldt» : (typeidx' : typeidx) → (rectype' : rectype) → Option (List (deftype)) := «srolldt» «crollrt»

theorem «crolldt».le : «crolldt» ⊑ «$rolldt» := by
  show «srolldt» «crollrt» ⊑ «$rolldt»
  rw [«srolldt».eq]
  refine PartialOrder.rel_trans («srolldt».mono0  _ _ «crollrt».le) ?_
  exact PartialOrder.rel_refl

def «stablesxt» (g0 : («_» : List (externtype)) → Option (List (tabletype))) («_» : List (externtype)) : Option (List (tabletype)) :=
  let κ3 := fun (_ : Unit) => (none : Option (List (tabletype)))
  let κ2 := fun (_ : Unit) => (match «_» with | (externtype') :: («xt*») => ((g0 («xt*»)) >>= fun v416 => some (v416)) | _ => κ3 () : Option (List (tabletype)))
  let κ1 := fun (_ : Unit) => (match «_» with | (externtype.TABLE (tt)) :: («xt*») => ((((g0 («xt*»)) >>= fun v413 => some (v413)) >>= fun v414 => some ((List.append ([tt]) (v414)))) >>= fun v415 => some (v415)) | _ => κ2 () : Option (List (tabletype)))
  let κ0 := fun (_ : Unit) => (match «_» with | [] => (some ([])) | _ => κ1 () : Option (List (tabletype)))
  κ0 ()

theorem «stablesxt».mono0  : monotone (fun (g0 : («_» : List (externtype)) → Option (List (tabletype))) => «stablesxt» g0) := by
  unfold «stablesxt»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «stablesxt».eq : «$tablesxt» = «stablesxt» «$tablesxt» := by
  funext «_»
  rw [«$tablesxt».eq_def]
  first
    | rfl
    | (simp only [«stablesxt»]; done)
    | (simp only [«stablesxt»]; grind)

mutual
def «ftablesxt» : Nat → («_» : List (externtype)) → Option (List (tabletype))
  | 0 => fun _ => none
  | k + 1 => «stablesxt» («ftablesxt» k) 

end

def «ctablesxt» : («_» : List (externtype)) → Option (List (tabletype)) := «ftablesxt» fuelF

theorem «ftablesxt».le : ∀ k, («ftablesxt» k ⊑ «$tablesxt») := by
  intro k
  induction k with
  | zero => exact (by intro _; exact FlatOrder.rel.bot)
  | succ k ih =>
    have ih0 := ih
    refine ?_
    · show «stablesxt» («ftablesxt» k) ⊑ «$tablesxt»
      rw [«stablesxt».eq]
      refine PartialOrder.rel_trans («stablesxt».mono0  _ _ ih0) ?_
      exact PartialOrder.rel_refl

theorem «ctablesxt».le : «ctablesxt» ⊑ «$tablesxt» := («ftablesxt».le fuelF)

def «stagsxt» (g0 : («_» : List (externtype)) → Option (List (tagtype))) («_» : List (externtype)) : Option (List (tagtype)) :=
  let κ3 := fun (_ : Unit) => (none : Option (List (tagtype)))
  let κ2 := fun (_ : Unit) => (match «_» with | (externtype') :: («xt*») => ((g0 («xt*»)) >>= fun v371 => some (v371)) | _ => κ3 () : Option (List (tagtype)))
  let κ1 := fun (_ : Unit) => (match «_» with | (externtype.TAG (jt)) :: («xt*») => ((((g0 («xt*»)) >>= fun v368 => some (v368)) >>= fun v369 => some ((List.append ([jt]) (v369)))) >>= fun v370 => some (v370)) | _ => κ2 () : Option (List (tagtype)))
  let κ0 := fun (_ : Unit) => (match «_» with | [] => (some ([])) | _ => κ1 () : Option (List (tagtype)))
  κ0 ()

theorem «stagsxt».mono0  : monotone (fun (g0 : («_» : List (externtype)) → Option (List (tagtype))) => «stagsxt» g0) := by
  unfold «stagsxt»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «stagsxt».eq : «$tagsxt» = «stagsxt» «$tagsxt» := by
  funext «_»
  rw [«$tagsxt».eq_def]
  first
    | rfl
    | (simp only [«stagsxt»]; done)
    | (simp only [«stagsxt»]; grind)

mutual
def «ftagsxt» : Nat → («_» : List (externtype)) → Option (List (tagtype))
  | 0 => fun _ => none
  | k + 1 => «stagsxt» («ftagsxt» k) 

end

def «ctagsxt» : («_» : List (externtype)) → Option (List (tagtype)) := «ftagsxt» fuelF

theorem «ftagsxt».le : ∀ k, («ftagsxt» k ⊑ «$tagsxt») := by
  intro k
  induction k with
  | zero => exact (by intro _; exact FlatOrder.rel.bot)
  | succ k ih =>
    have ih0 := ih
    refine ?_
    · show «stagsxt» («ftagsxt» k) ⊑ «$tagsxt»
      rw [«stagsxt».eq]
      refine PartialOrder.rel_trans («stagsxt».mono0  _ _ ih0) ?_
      exact PartialOrder.rel_refl

theorem «ctagsxt».le : «ctagsxt» ⊑ «$tagsxt» := («ftagsxt».le fuelF)

def «sunrollrt» (g0 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) (rectype' : rectype) : Option (rectype) :=
  let κ1 := fun (_ : Unit) => (none : Option (rectype))
  let κ0 := fun (_ : Unit) => (match rectype' with | rectype'' => ((match rectype'' with | rectype.REC (list.«%» («subtype*»)) => let n' := List.length («subtype*»); (((((((List.mapM (fun subtype' => g0 (subtype') (List.map (fun i => @typevar.REC (i)) (List.range (n'))) (List.map (fun i => @typeuse._DEF (rectype'') (i)) (List.range (n')))) («subtype*»)) >>= fun v1144 => ((if List.length (v1144) = n' then some () else none)) >>= fun _ => some (v1144)) >>= fun v1145 => some (v1145)) >>= fun v1146 => (@list.«%».ok? (subtype) (v1146)) >>= fun _ => some (@list.«%» (subtype) (v1146))) >>= fun v1147 => some (v1147)) >>= fun v1148 => some (@rectype.REC (v1148))) >>= fun v1149 => some (v1149)) | _ => κ1 ())) | _ => κ1 () : Option (rectype))
  κ0 ()

theorem «sunrollrt».mono0  : monotone (fun (g0 : (subtype' : subtype) → («_» : List (typevar)) → (_' : List (typeuse)) → Option (subtype)) => «sunrollrt» g0) := by
  unfold «sunrollrt»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «sunrollrt».eq : «$unrollrt» = «sunrollrt» «$subst_subtype» := by
  funext rectype'
  rw [«$unrollrt».eq_def]
  first
    | rfl
    | (simp only [«sunrollrt»]; done)
    | (simp only [«sunrollrt»]; grind)

def «cunrollrt» : (rectype' : rectype) → Option (rectype) := «sunrollrt» «csubst_subtype»

theorem «cunrollrt».le : «cunrollrt» ⊑ «$unrollrt» := by
  show «sunrollrt» «csubst_subtype» ⊑ «$unrollrt»
  rw [«sunrollrt».eq]
  refine PartialOrder.rel_trans («sunrollrt».mono0  _ _ «csubst_subtype».le) ?_
  exact PartialOrder.rel_refl

def «sunrolldt» (g0 : (rectype' : rectype) → Option (rectype)) (deftype' : deftype) : Option (subtype) :=
  let κ1 := fun (_ : Unit) => (none : Option (subtype))
  let κ0 := fun (_ : Unit) => (match deftype' with | deftype._DEF (rectype') (i) => (((g0 (rectype')) >>= fun v1156 => some (v1156)) >>= fun v1157 => (match v1157 with | rectype.REC (list.«%» («subtype*»)) => (((«subtype*»)[i]?) >>= fun v1155 => some (v1155)) | _ => κ1 ())) | _ => κ1 () : Option (subtype))
  κ0 ()

theorem «sunrolldt».mono0  : monotone (fun (g0 : (rectype' : rectype) → Option (rectype)) => «sunrolldt» g0) := by
  unfold «sunrolldt»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «sunrolldt».eq : «$unrolldt» = «sunrolldt» «$unrollrt» := by
  funext deftype'
  rw [«$unrolldt».eq_def]
  first
    | rfl
    | (simp only [«sunrolldt»]; done)
    | (simp only [«sunrolldt»]; grind)

def «cunrolldt» : (deftype' : deftype) → Option (subtype) := «sunrolldt» «cunrollrt»

theorem «cunrolldt».le : «cunrolldt» ⊑ «$unrolldt» := by
  show «sunrolldt» «cunrollrt» ⊑ «$unrolldt»
  rw [«sunrolldt».eq]
  refine PartialOrder.rel_trans («sunrolldt».mono0  _ _ «cunrollrt».le) ?_
  exact PartialOrder.rel_refl

def «sunrollht_» (g0 : (deftype' : deftype) → Option (subtype)) (context' : context) (heaptype' : heaptype) : Option (subtype) :=
  let κ3 := fun (_ : Unit) => (none : Option (subtype))
  let κ2 := fun (_ : Unit) => (match context', heaptype' with | C, heaptype.REC (i) => ((((C).RECS)[i]?) >>= fun v8 => some (v8)) | _, _ => κ3 () : Option (subtype))
  let κ1 := fun (_ : Unit) => (match context', heaptype' with | C, heaptype._IDX (typeidx') => ((((((C).TYPES)[((match typeidx' with | uN.«%» x0 => x0))]?) >>= fun v5 => some (v5)) >>= fun v6 => g0 (v6)) >>= fun v7 => some (v7)) | _, _ => κ2 () : Option (subtype))
  let κ0 := fun (_ : Unit) => (match context', heaptype' with | C, heaptype._DEF (v1) (v2) => let deftype' := deftype._DEF (v1) (v2); ((g0 (deftype')) >>= fun v4 => some (v4)) | _, _ => κ1 () : Option (subtype))
  κ0 ()

theorem «sunrollht_».mono0  : monotone (fun (g0 : (deftype' : deftype) → Option (subtype)) => «sunrollht_» g0) := by
  unfold «sunrollht_»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «sunrollht_».eq : «$unrollht_» = «sunrollht_» «$unrolldt» := by
  funext context' heaptype'
  rw [«$unrollht_».eq_def]
  first
    | rfl
    | (simp only [«sunrollht_»]; done)
    | (simp only [«sunrollht_»]; grind)

def «cunrollht_» : (context' : context) → (heaptype' : heaptype) → Option (subtype) := «sunrollht_» «cunrolldt»

theorem «cunrollht_».le : «cunrollht_» ⊑ «$unrollht_» := by
  show «sunrollht_» «cunrolldt» ⊑ «$unrollht_»
  rw [«sunrollht_».eq]
  refine PartialOrder.rel_trans («sunrollht_».mono0  _ _ «cunrolldt».le) ?_
  exact PartialOrder.rel_refl

def «swith_locals» (g0 : (context' : context) → («_» : List (localidx)) → (_' : List (localtype)) → Option (context)) (context' : context) («_» : List (localidx)) (_' : List (localtype)) : Option (context) :=
  let κ2 := fun (_ : Unit) => (none : Option (context))
  let κ1 := fun (_ : Unit) => (match context', «_», _' with | C, (x_1) :: («x*»), (lct_1) :: («lct*») => (((((listModify ((C).LOCALS) (((match x_1 with | uN.«%» x0 => x0))) (fun v1595 => some (lct_1))) >>= fun v1596 => some ({ (C) with LOCALS := v1596 })) >>= fun v1597 => some (v1597)) >>= fun v1598 => g0 (v1598) («x*») («lct*»)) >>= fun v1599 => some (v1599)) | _, _, _ => κ2 () : Option (context))
  let κ0 := fun (_ : Unit) => (match context', «_», _' with | C, [], [] => (some (C)) | _, _, _ => κ1 () : Option (context))
  κ0 ()

theorem «swith_locals».mono0  : monotone (fun (g0 : (context' : context) → («_» : List (localidx)) → (_' : List (localtype)) → Option (context)) => «swith_locals» g0) := by
  unfold «swith_locals»; dsimp only
  repeat (apply monotone_of_monotone_apply; intro)
  repeat' monotonicity

theorem «swith_locals».eq : «$with_locals» = «swith_locals» «$with_locals» := by
  funext context' «_» _'
  rw [«$with_locals».eq_def]
  first
    | rfl
    | (simp only [«swith_locals»]; done)
    | (simp only [«swith_locals»]; grind)

mutual
def «fwith_locals» : Nat → (context' : context) → («_» : List (localidx)) → (_' : List (localtype)) → Option (context)
  | 0 => fun _ _ _ => none
  | k + 1 => «swith_locals» («fwith_locals» k) 

end

def «cwith_locals» : (context' : context) → («_» : List (localidx)) → (_' : List (localtype)) → Option (context) := «fwith_locals» fuelF

theorem «fwith_locals».le : ∀ k, («fwith_locals» k ⊑ «$with_locals») := by
  intro k
  induction k with
  | zero => exact (by intro _ _ _; exact FlatOrder.rel.bot)
  | succ k ih =>
    have ih0 := ih
    refine ?_
    · show «swith_locals» («fwith_locals» k) ⊑ «$with_locals»
      rw [«swith_locals».eq]
      refine PartialOrder.rel_trans («swith_locals».mono0  _ _ ih0) ?_
      exact PartialOrder.rel_refl

theorem «cwith_locals».le : «cwith_locals» ⊑ «$with_locals» := («fwith_locals».le fuelF)

end

end Jeongbon.Valid
