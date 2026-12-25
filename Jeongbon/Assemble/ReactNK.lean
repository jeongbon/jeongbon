import Jeongbon.Assemble.ReactNE

/-!
# 스트림과 퓨처의 종류를 틀에 꽂는다 (무신뢰, design.md 8.12.1의 2)

- `good_*`: 채널의 종류마다, 쥐고 있어도 되는 조건.
- `str_write`, `str_read`, `fut_write`, `fut_read`: 기다리는 읽기와 쓰기. 끝에 `A`가 붙은 것은 `BLOCKED`를 받을 수 있다.
- `str_cancelW`, …: 기다리는 취소. `str_dropW`, …: 끝을 버린다.
-/

set_option linter.unusedSectionVars false

namespace Jeongbon.Assemble.React.Multi
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Logic.Conc Jeongbon.Wasm.ScDrf Jeongbon.Rules Jeongbon.Abi Jeongbon.Decode Jeongbon.Assemble Jeongbon.Valid Jeongbon.Lib

/-- 메모리의 사실이 끝 `e`의 읽기와 상관없다 -/
def Ind (m : Mp) (e : Nat) : Prop := ∀ g ys s, m (upd g e ys) s ↔ m g s

/-- 읽는 중이 아닌 채널은 메모리의 사실이 무엇이든 지킨다 -/
theorem ok_any {E : Env0} {K : Contracts} {G : Type} [Sy G] {Λ : Type} {sts : (Nat → Option Λ) → E.C.W} {pr : Nat → List Nat} {M : Mp} {c : Chan Λ} (h1 : ∀ l g x y, c.S l g x y → g = []) (h2 : ∀ N : store → Prop, c.Ok E K G sts pr fun _ => N) : c.Ok E K G sts pr M := by
  intro hne φ W s f got x y e1 e2 e3 e4 e5 e6 e7 e8
  refine h2 (M got) hne φ W s f got x y e1 e2 e3 e4 e5 e6 e7 fun l' g' x' y' s' e9 e10 => e8 l' g' x' y' s' e9 ?_
  have a : got c.b = [] := h1 _ _ _ _ e6
  rw [h1 _ _ _ _ e9, upd_self a]; exact e10

section
variable {E : Env0} {K : Contracts} {Λ X D U P : Type} {cf : Cf E Λ X D U} {d : D} {m m1 : Mp} {rs : Rs Λ X} {t : ValType} {ft : Option ValType} {R : Rd} {o e g h : Nat}

theorem good_sIn {mk : Led → Λ} {bf : Option Buf} {rcv : List Val} (hS : ∀ calls, SiL E.C (cf.sts d calls) mk o e) (ht : ∀ n, PlainTs (List.replicate n t) = true) (hpm : (R.own = true ∧ R.pm = false) ∨ o ∈ rs.pr)
    (hD : ∀ f, bf = some f → ∀ got, Dst K t f fun xs s => m (upd got e xs) s) : Good K cf d m rs (sIn mk t R bf rcv o e) := by
  refine ⟨?_, fun calls pr hp => sIn_ok (hS calls) ht (fun h => hpm.elim (fun h' => by rw [h'.2] at h; cases h) (hp o)) hD⟩
  rintro l got x y ⟨l0, -, h2, h3⟩
  refine ⟨fun hx => hpm.elim (fun h' => ?_) id, fun _ hy => ?_⟩
  · have : x.owned = R.own := by cases h3 <;> rfl
    simp [End.outside, this, h'.1] at hx
  · generalize rcv ++ got = q at h2
    cases h2 <;> cases hy

theorem good_sInD {mk : Led → Λ} (hS : ∀ calls, SiL E.C (cf.sts d calls) mk o e) (hG : ∀ calls, SiG E.C (cf.sts d calls) mk e) : Good K cf d m rs (sInD mk t o e) := by
  refine ⟨?_, fun calls pr hp => ok_any (fun _ _ _ _ h => h.1) (sInD_ok (hS calls) (hG calls))⟩
  rintro l got x y ⟨-, h1, l0, -, h2⟩
  refine ⟨fun hx => (by rw [h1] at hx; cases hx), fun _ hy => ?_⟩
  cases h2 <;> cases hy

theorem good_sOut {mk : Hst P → Λ} {al fi : P → List Val → Prop} {p : P} {mi : Option Nat} {cur : Option (Buf × List Val)} {sent : List Val} (hS : ∀ calls, SoL E.C al fi (cf.sts d calls) mk) (hO : ∀ l0, cf.Own (some (mk l0))) (hp : Till al p sent cur)
    (hL : ∀ b xs, cur = some (b, xs) → ∀ got, Lds K t b xs (m got)) : Good K cf d m rs (sOut mk al t R p mi cur sent g h) := by
  refine ⟨?_, fun calls pr _ => sOut_ok (hS calls) hp hL⟩
  rintro l got x y ⟨-, gone, arr, l0, h1, h2, h3, -⟩
  refine ⟨fun hx => ?_, fun hy _ => ?_⟩
  · cases h2 <;> cases hx
  · cases h3 <;> first | (cases hy; done) | (rw [h1 rfl]; exact hO _)

theorem good_sOutD {mk : Hst P → Λ} {al fi : P → List Val → Prop} (hS : ∀ calls, SoL E.C al fi (cf.sts d calls) mk) (hO : ∀ l0, cf.Own (some (mk l0))) : Good K cf d m rs (sOutD mk al fi g h) := by
  refine ⟨?_, fun calls pr _ => ok_any (fun _ _ _ _ h => h.1) (sOutD_ok (hS calls))⟩
  rintro l got x y ⟨-, h1, h2⟩
  refine ⟨fun hx => (by rw [h1] at hx; cases hx), fun hy _ => ?_⟩
  rcases h2 with h2 | ⟨l0, rfl, -⟩
  · rw [h2] at hy; cases hy
  · exact hO _

theorem good_fIn {mk : FLed → Λ} {pa : Ph} {rcv : Option Val} (hS : ∀ calls, FiL E.C (cf.sts d calls) mk o e) (ht : ∀ t', ft = some t' → PlainTs [t'] = true) (hpm : (R.own = true ∧ R.pm = false) ∨ o ∈ rs.pr)
    (hD : ∀ bb c, pa = .busy bb c → ∀ got v, FitO ft v → Xf K (.host [v] 0 1) bb v (fun s => m (upd got e []) s) (fun s => m (upd got e [v]) s)) : Good K cf d m rs (fIn mk ft R pa rcv o e) := by
  refine ⟨?_, fun calls pr hp => fIn_ok (hS calls) ht (fun h => hpm.elim (fun h' => by rw [h'.2] at h; cases h) (hp o)) hD⟩
  rintro l got x y ⟨l0, z, -, -, -, h2, h3⟩
  refine ⟨fun hx => hpm.elim (fun h' => ?_) id, fun hy hr => ?_⟩
  · obtain ⟨_, _, _, _, _, rfl⟩ := h2.fe
    simp [End.outside, fE, h'.1] at hx
  · rcases h3 with ⟨-, h3, -⟩ | ⟨-, pb, h3, -⟩
    · rw [h3] at hy; cases hy
    · obtain ⟨_, _, _, _, _, rfl⟩ := h3.fe; cases hr

theorem good_fInD {mk : FLed → Λ} (hS : ∀ calls, FiL E.C (cf.sts d calls) mk o e) (hG : ∀ calls, FiG E.C (cf.sts d calls) mk e) : Good K cf d m rs (fInD mk ft o e) := by
  refine ⟨?_, fun calls pr hp => ok_any (fun _ _ _ _ h => h.1) (fInD_ok (hS calls) (hG calls))⟩
  rintro l got x y ⟨-, h1, l0, z, -, h3⟩
  refine ⟨fun hx => (by rw [h1] at hx; cases hx), fun hy hr => ?_⟩
  rcases h3 with ⟨-, h3⟩ | ⟨-, pb, h3, -⟩
  · rw [h3] at hy; cases hy
  · obtain ⟨_, _, _, _, _, rfl⟩ := h3.fe; cases hr

theorem good_fOut {mk : HF P → Λ} {al : P → Val → Prop} {p : P} {mi : Option Nat} {pa : Ph} {snt : Option Val} (hS : ∀ calls, FoL E.C al (cf.sts d calls) mk) (hO : ∀ l0, cf.Own (some (mk l0))) (ho : R.own = true) (hal : ∀ v, snt = some v → al p v)
    (hL : ∀ bb c, pa = .busy bb c → ∃ v, snt = some v ∧ ∀ got, Xf K bb (.host [] 0 1) v (m got) (m got)) : Good K cf d m rs (fOut mk ft R p mi pa snt g h) := by
  refine ⟨?_, fun calls pr _ => fOut_ok (hS calls) ho hal hL⟩
  rintro l got x y ⟨-, l0, z, gone, h1, h2, -, h3⟩
  refine ⟨fun hx => ?_, fun hy _ => ?_⟩
  · obtain ⟨_, _, _, _, _, rfl⟩ := h2.fe
    simp [End.outside, fE, ho] at hx
  · cases h3 with
    | mine h3 => obtain ⟨_, _, _, _, _, rfl⟩ := h3.fe; cases hy
    | own _ _ => rw [h1 rfl]; exact hO _
    | gone h3 => rw [h3] at hy; cases hy

theorem good_fOutD {mk : HF P → Λ} {al : P → Val → Prop} (hS : ∀ calls, FoL E.C al (cf.sts d calls) mk) (hO : ∀ l0, cf.Own (some (mk l0))) : Good K cf d m rs (fOutD mk al ft g h) := by
  refine ⟨?_, fun calls pr _ => ok_any (fun _ _ _ _ h => h.1) (fOutD_ok (hS calls))⟩
  rintro l got x y ⟨-, h1, h2⟩
  refine ⟨fun hx => (by rw [h1] at hx; cases hx), fun hy _ => ?_⟩
  rcases h2 with h2 | ⟨l0, v, pb, rfl, -⟩
  · rw [h2] at hy; cases hy
  · exact hO _
end

section
variable {E : Env0} {K : Contracts} {Λ X D U P : Type} {cf : Cf E Λ X D U} {d : D} {m m1 : Mp} {W : CW E.C (WT (Gh Λ X D U))} {s : store} {t : Nat} {rs : Rs Λ X} {rest : List (Chan Λ)}
  {r : CS} {Q0 : AnsP E.C (Gh Λ X D U)} {cn cc : Canon} {ty : ValType} {j g h ptr n : Nat} {a1 a2 a3 : CoreValType}

/-- **`stream.write`를 부르고 기다린다** -/
theorem str_write [Inhabited U] (ho : CfOk K cf) {mk : Hst P → Λ} {al fi : P → List Val → Prop} {p : P} {sent xs : List Val} (hW : Run K cf d m t { rs with cs := sOut mk al ty { ix := some j } p none none sent g h :: rest } W s) (ht : r.task = t) (hr : r.me = none) (hso : r.solo = true) (has : r.ex.ft.async_ = true)
    (hS : ∀ calls, SoL E.C al fi (cf.sts d calls) mk) (hO : ∀ l0, cf.Own (some (mk l0))) (h0 : E.mi.MEMS[0]? = some 0) (hbq : ValType.beqOpt (some ty) (some ty) = true) (hcc : cc.cx.async_ = false ∧ cc.cx.mem = 0) (hh : (j, g) ∈ rs.hs)
    (h1 : n ≤ TABLE_MAX_LENGTH) (h2 : ptr = alignTo ptr (alignment { cc.cx with direction := .lift } ty)) (h3 : ptr + n * elemSize { cc.cx with direction := .lift } ty ≤ mlen s E.mi)
    (hM : ∀ got, m got s → m1 got s) (hI : Ind m1 h) (hL : ∀ got, Lds K ty ⟨cc, { cc.cx with direction := .lift }, ptr, n⟩ xs (m1 got)) (hp : ∀ k ≤ xs.length, al p (sent ++ xs.take k)) (hg : Gds K cf d m1 rs.pr rest)
    (hk : ∀ (gone : Bool) k W s, k ≤ xs.length → Run K cf d m1 t { rs with cs := sOut mk al ty { ix := some j, fin := gone } p none none (sent ++ xs.take k) g h :: rest } W s → Q0 [(.i32, (if gone then 1 else 0) ||| k <<< 4)] r W s) :
    CopyOk E K (Inv K cf) cn true false (some ty) cc [(a1, j), (a2, ptr), (a3, n)] r W s Q0 := by
  have hp' : Till al p sent (some ((⟨cc, { cc.cx with direction := .lift }, ptr, n⟩ : Buf), xs)) := by rintro _ _ ⟨⟩; exact hp
  have hL' : ∀ b ys, some ((⟨cc, { cc.cx with direction := .lift }, ptr, n⟩ : Buf), xs) = some (b, ys) → ∀ got, Lds K ty b ys (m1 got) := by rintro _ _ ⟨⟩; exact hL
  refine run_copy (cw := sOut mk al ty { ix := some j, sw := true } p none (some ((⟨cc, { cc.cx with direction := .lift }, ptr, n⟩ : Buf), xs)) sent g h) (m2 := fun _ => m1) ho hW ht hr hso has hcc.1 (fun hd hhd => sOut_write h0 hbq rfl rfl (.inl rfl) (hhd _ hh) hcc.2 h1 h2 h3 hM hL hp) sOut_tk (sOut_slp rfl)
    ?_ ⟨fun c hc => ?_, hg.2⟩ (good_sOut hS hO hp' hL') ?_ ?_
  · rintro l got ev c' ⟨rfl, -⟩ g s h; exact (hI _ _ _).mp h
  · rcases List.mem_cons.mp hc with rfl | hc
    · exact good_sOut hS hO hp' hL'
    · exact hg.1 c hc
  · rintro l got ev c' ⟨-, gone, k, k1, -, rfl⟩
    refine ⟨fun c hc => ?_, hg.2⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact good_sOut hS hO (by rintro _ _ ⟨⟩) (by rintro _ _ ⟨⟩)
    · exact hg.1 c hc
  · rintro l got ev c' W s ⟨-, gone, k, k1, rfl, rfl⟩ h
    exact hk gone k W s k1 h

/-- **`stream.drop-writable`**: 다 보냈거나 바깥이 버렸다. 채널은 손을 떠난다 -/
theorem str_dropW (ho : CfOk K cf) {mk : Hst P → Λ} {al fi : P → List Val → Prop} {p : P} {sent : List Val} {hs : List (Nat × Nat)} {R : Rd} (hW : Run K cf d m t { rs with hs := (j, g) :: hs, cs := sOut mk al ty R p none none sent g h :: rest } W s)
    (hO : cf.Os (sOutD mk al fi g h)) (hg : Good K cf d m rs (sOutD mk al fi g h)) (hbq : ValType.beqOpt (some ty) (some ty) = true) (hR : R.ws = none) (hf : R.fin = false → fi p sent)
    (hk : ∀ W s, Run K cf d m t { rs with hs := hs, cs := rest } W s → Q0 [] r W s) : DropEndOk E K cn true false (some ty) [(a1, j)] r W s Q0 :=
  run_drop ho hW (fun hd hh => sOut_drop hbq hR hh hf) hg fun W s h => hk W s (Run.leave (rs := { rs with hs := hs }) ho h hO rfl rfl fun _ _ _ _ h => h)
end
end Jeongbon.Assemble.React.Multi
