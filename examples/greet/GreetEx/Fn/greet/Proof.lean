import GreetEx.Fn.greet.Body
import Jeongbon.Lib.Vec
import Jeongbon.Lib.Txt

/-! # `greet`: 새 자리에 `Hello, `, 이름, `!`를 잇는다 -/

namespace GreetEx.Fn.greet
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib

/-- 이름의 자리 (비었으면 없다) -/
def Own (L L' : List (Nat × Nat)) (p n : Nat) : Prop := (n = 0 ∧ L = L') ∨ (n ≠ 0 ∧ L = (p, cls n) :: L')

def hello : List Nat := [72, 101, 108, 108, 111, 44, 32]

@[wpe_unfold] def pre (H : HL) (fs : List funcinst) (m : moduleinst) (p n : Nat) (L L' : List (Nat × Nat)) (g : Option val) (S : store) (args : List val) : Prop :=
  args = [i32c p, i32c n] ∧ World H fs m S L g ∧ p < 2 ^ 32 ∧ n < 2 ^ 32 ∧ Own L L' p n ∧
    txt S m 1048576 7 = hello
@[wpe_unfold] def post (H : HL) (fs : List funcinst) (m : moduleinst) (p n : Nat) (L' : List (Nat × Nat)) (g : Option val) (S : store) (_ : List val) (S' : store) (vs : List val) : Prop :=
  vs = [i32c 1048584] ∧ sld32 S' m x0 1048588 = n + 8 ∧ World H fs m S' ((sld32 S' m x0 1048584, cls (n + 8)) :: L') g ∧
    sld32 S' m x0 1048584 + (n + 8) ≤ mlen S' m ∧ Eff m S S' (fun a => Kept H L' a ∧ (a < 1048584 ∨ 1048592 ≤ a)) ∧
    txt S' m (sld32 S' m x0 1048584) (n + 8) = hello ++ txt S m p n ++ [33]

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]
variable {H : HL}

set_option maxHeartbeats 0 in
theorem contract {T : Prop} {d : Nat} (hT : T) {a aa ad ac ab : addr} {fi fia fid fic fib : funcinst} {xx : idx} {t1 t2 : List valtype}
    {fs : List funcinst} {m : moduleinst} (ι : Ix) (hm0 : ι.mem 0 = x0) {ka kd kc kb : Nat} (hf0 : ι.f 0 = .«%» ka) (hf1 : ι.f 1 = .«%» kd)
    (hf2 : ι.f 2 = .«%» kc) (hf3 : ι.f 3 = .«%» kb)
    (hfa : fs[a]? = some fi) (hmod : fi.MODULE = m) (hta : H.ta = 1048592)
    (hF : FnFacts fi xx [.I32, .I32, .I32] (body ι) t1 t2 [some (i32c 0), some (i32c 0), some (i32c 0)]) (h1 : t1.length = 2) (h2 : t2.length = 1)
    (ha : m.FUNCS[ka]? = some aa) (hfaa : fs[aa]? = some fia) (hka : ka < 2 ^ 32)
    (hd : m.FUNCS[kd]? = some ad) (hfad : fs[ad]? = some fid) (hkd : kd < 2 ^ 32)
    (hc : m.FUNCS[kc]? = some ac) (hfac : fs[ac]? = some fic) (hkc : kc < 2 ^ 32)
    (hb : m.FUNCS[kb]? = some ab) (hfab : fs[ab]? = some fib) (hkb : kb < 2 ^ 32)
    (hA : ∀ n L g, Contract (Ft T (d - 1)) aa 1 1 (allocPre H fs m n L g) (allocPost H fs m n L g))
    (hD : ∀ p n L0 L g, Contract (Ft T (d - 1)) ad 2 0 (deallocPre H fs m p n L0 L g) (deallocPost H fs m L g))
    (hC : Contract (Ft T (d - 1)) ac 0 0 (panicPre fs 0) panicPost) (hB : Contract (Ft T (d - 1)) ab 0 0 (panicPre fs 0) panicPost)
    (p n : Nat) (L L' : List (Nat × Nat)) (g : Option val) : Contract (Ft T d) a 2 1 (pre H fs m p n L L' g) (post H fs m p n L' g) := by
  subst hmod
  refine contract_of_body' hF h1 h2 (.inr hT) (fun S args h => get_funcs h.2.1 hfa) ?_
  rintro S args ⟨rfl, hw, hp, hn, ho, htx⟩ hz
  have := H.h1; have := H.h2; have := hw.lo; have := hw.cap
  have hm := hw.mem; have hfs := hw.funcs
  unfold callFrame body i32c at *
  try simp only [wpe_unfold] at *
  simp only [hm0, hf0, hf1, hf2, hf3] at *
  rcases ho with ⟨rfl, rfl⟩ | ⟨hn0, rfl⟩
  · wpe_run
  · have hbn := hw.ai.nonzero (List.mem_cons_self ..)
    have hcl := le_cls n
    wpe_run

end
end GreetEx.Fn.greet
