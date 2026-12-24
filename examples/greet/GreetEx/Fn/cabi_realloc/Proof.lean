import GreetEx.Fn.cabi_realloc.Body
import Jeongbon.Lib.Vec

/-! # `cabi_realloc`: 새 자리 얻기 -/

namespace GreetEx.Fn.cabi_realloc
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib

@[wpe_unfold] def pre (H : HL) (fs : List funcinst) (m : moduleinst) (n : Nat) (L : List (Nat × Nat)) (g : Option val) (S : store) (args : List val) : Prop :=
  args = [i32c 0, i32c 0, i32c 1, i32c n] ∧ World H fs m S L g ∧ n < 2 ^ 32
@[wpe_unfold] def post (H : HL) (fs : List funcinst) (m : moduleinst) (n : Nat) (L : List (Nat × Nat)) (g : Option val) (S : store) (_ : List val) (S' : store) (vs : List val) : Prop :=
  ∃ p, vs = [i32c p] ∧ p < 2 ^ 32 ∧ Eff m S S' (Kept H L) ∧
    ((n = 0 ∧ World H fs m S' L g) ∨ (n ≠ 0 ∧ World H fs m S' ((p, cls n) :: L) g ∧ n ≤ 268435456 ∧ p + 2 ^ cls n ≤ mlen S' m ∧ n ≤ 2 ^ cls n))

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]
variable {H : HL}

set_option maxHeartbeats 0 in
theorem contract {T : Prop} {d : Nat} (hT : T) {a aa : addr} {fi fia : funcinst} {xx : idx} {t1 t2 : List valtype}
    {fs : List funcinst} {m : moduleinst} (ι : Ix) (hm0 : ι.mem 0 = x0) {ka : Nat} (hf0 : ι.f 0 = .«%» ka)
    (hfa : fs[a]? = some fi) (hmod : fi.MODULE = m)
    (hF : FnFacts fi xx [] (body ι) t1 t2 []) (h1 : t1.length = 4) (h2 : t2.length = 1)
    (ha : m.FUNCS[ka]? = some aa) (hfaa : fs[aa]? = some fia) (hka : ka < 2 ^ 32)
    (hA : ∀ n L g, Contract (Ft T (d - 1)) aa 1 1 (allocPre H fs m n L g) (allocPost H fs m n L g))
    (n : Nat) (L : List (Nat × Nat)) (g : Option val) : Contract (Ft T d) a 4 1 (pre H fs m n L g) (post H fs m n L g) := by
  subst hmod
  refine contract_of_body' hF h1 h2 (.inr hT) (fun S args h => get_funcs h.2.1 hfa) ?_
  rintro S args ⟨rfl, hw, hn⟩ hz
  have := H.h1; have := H.h2; have := hw.lo; have := hw.cap
  have hm := hw.mem
  unfold callFrame body i32c at *
  try simp only [wpe_unfold] at *
  simp only [hm0, hf0] at *
  wpe_run
  · exact .inl ⟨by omega, hw⟩
  · exact .inr ⟨by omega, by assumption, by assumption, by assumption, by assumption⟩

end
end GreetEx.Fn.cabi_realloc
