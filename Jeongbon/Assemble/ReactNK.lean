import Jeongbon.Assemble.ReactNE

/-!
# 스트림과 퓨처의 종류를 틀에 꽂는다 (무신뢰, design.md 8.12.1의 2)

- `good_*`: 채널의 종류마다, 쥐고 있어도 되는 조건.
- `str_write`, `str_read`, `fut_write`, `fut_read`: 기다리는 읽기와 쓰기. 기다리지 않는 것, 취소, 묶음은 `ReactNA`에 있다.
- `str_dropW`, `str_closeR`, `str_dropR`, `str_endR`, `fut_dropW`, `fut_closeR`: 끝을 버린다.
-/

set_option linter.unusedSectionVars false

namespace Jeongbon.Assemble.React.Multi
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Logic.Conc Jeongbon.Wasm.ScDrf Jeongbon.Rules Jeongbon.Abi Jeongbon.Decode Jeongbon.Assemble Jeongbon.Valid Jeongbon.Lib

/-- 메모리의 사실이 끝 `e`의 읽기와 상관없다 -/
def Ind (m : Mp) (e : Nat) : Prop := ∀ g ys s, m (upd g e ys) s ↔ m g s

/-- 읽는 중이 아닌 채널은 메모리의 사실이 무엇이든 지킨다 -/
theorem ok_any {E : Env0} {K : Contracts} {G : Type} [Sy G] {Λ : Type} {sts : (Nat → Option Λ) → E.C.W} {pr : Nat → List Nat} {M : Mp} {c : Chan Λ} (h1 : ∀ l g, c.Sg l g → g = []) (h2 : ∀ N : store → Prop, c.Ok E K G sts pr fun _ => N) : c.Ok E K G sts pr M := by
  constructor
  · intro hne φ W s f got x y e1 e2 e3 e0 e9 e4 e5 e6 e7 e8
    refine (h2 (M got)).1 hne φ W s f got x y e1 e2 e3 e0 e9 e4 e5 e6 e7 fun l' g' x' y' s' e9 e10 => e8 l' g' x' y' s' e9 ?_
    have a : got c.b = [] := h1 _ _ (Chan.sgE e6)
    rw [h1 _ _ (Chan.sgE e9), upd_self a]; exact e10
  · intro J hJ φ W s f got x e1 e2 e3 e4 e5 e6 e7 e8
    refine (h2 (M got)).2 J hJ φ W s f got x e1 e2 e3 e4 e5 e6 e7 fun l' g' x' s' e9 e10 => e8 l' g' x' s' e9 ?_
    have a : got c.b = [] := h1 _ _ (Chan.sgJ hJ e6)
    rw [h1 _ _ (Chan.sgJ hJ e9), upd_self a]; exact e10

theorem Gds.cons {E : Env0} {K : Contracts} {Λ X D U : Type} {cf : Cf E Λ X D U} {d : D} {m : Mp} {pr : List Nat} {c : Chan Λ} {cs : List (Chan Λ)} (h : ∀ rs : Rs Λ X, rs.pr = pr → Good K cf d m rs c) (hs : Gds K cf d m pr cs) : Gds K cf d m pr (c :: cs) :=
  ⟨fun c' hc => by
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h _ rfl
    · exact hs.1 c' hc, hs.2⟩

/-- `stream.new`의 답: 아래 32비트가 읽는 끝, 위 32비트가 쓰는 끝 -/
theorem ends_eq {i j : Nat} (hi : i < 2 ^ 28) (hj : j < 2 ^ 28) : ∃ e, i ||| j <<< 32 = e ∧ e < 2 ^ 64 ∧ e % 2 ^ 32 = i ∧ e / 2 ^ 32 = j := by
  refine ⟨_, rfl, ?_⟩
  rw [Nat.or_comm, Nat.shiftLeft_eq, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt (i := 32) (by omega)]
  omega

theorem carr64 {x : Nat} {vs : List val} (h : CarriesAll [(.i64, x)] vs) : vs = [.CONST .I64 (.«%» x)] := by
  obtain ⟨h1, h2⟩ := h
  match vs, h1 with
  | [v], _ => exact congrArg (fun v => [v]) (carries_i64 (h2 ((.i64, x), v) (by simp)))

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
    [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»] [«$R_swizzle.Impl»] [«$R_laneselect.Impl»]
    [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]
/-- 버퍼에 놓인 값들의 뒷부분 -/
theorem Words.drop {m : moduleinst} {p : Nat} {xs : List Val} {s : store} (h : Words m p xs s) {i : Nat} (hi : i ≤ xs.length) : Words m (p + 4 * i) (xs.drop i) s := by
  unfold Words at h ⊢
  conv => lhs; rw [h]
  rw [← List.map_drop, List.length_drop]
  refine congrArg _ (List.ext_getElem? fun j => ?_)
  rw [List.getElem?_drop]
  rcases Nat.lt_or_ge j (xs.length - i) with hj | hj
  · rw [wds_get (by omega), wds_get hj, show p + 4 * i + 4 * j = p + 4 * (i + j) by omega]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
end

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

theorem good_sInD {mk : Led → Λ} {rcv : List Val} (hS : ∀ calls, SiL E.C (cf.sts d calls) mk o e) (hG : ∀ calls, SiG E.C (cf.sts d calls) mk e) : Good K cf d m rs (sInD mk t o e rcv) := by
  refine ⟨?_, fun calls pr hp => ok_any (Chan.sgS fun _ _ _ _ h => h.1) (sInD_ok (hS calls) (hG calls))⟩
  rintro l got x y ⟨-, h1, l0, -, h2⟩
  refine ⟨fun hx => (by rw [h1] at hx; cases hx), fun _ hy => ?_⟩
  cases h2 <;> cases hy

theorem good_gone {φ : Option Λ → Prop} : Good K cf d m rs (cGone o e φ) := by
  refine ⟨?_, fun calls pr _ => cGone_ok⟩
  rintro l got x y ⟨-, h1, h2, -⟩
  exact ⟨fun h => (by rw [h1] at h; cases h), fun h => (by rw [h2] at h; cases h)⟩

theorem good_sOut {mk : Hst P → Λ} {nd : List (Nat × (Option Λ → Prop))} {J : (Nat → Option Λ) → Prop} (hJ : ∀ f, (∀ p ∈ nd, p.2 (f p.1)) → J f) {al fi : P → List Val → Prop} {p : P} {mi : Option Nat} {cur : Option (Buf × List Val)} {sent : List Val} (hS : ∀ calls, SoL E.C al fi (cf.sts d calls) mk J) (hO : ∀ l0, cf.Own (some (mk l0))) (hp : Till al p sent cur)
    (hL : ∀ b xs, cur = some (b, xs) → ∀ got, Lds K t b xs (m got)) : Good K cf d m rs (sOut mk al t R p mi cur sent g h nd) := by
  refine ⟨?_, fun calls pr _ => sOut_ok hJ (hS calls) hp hL⟩
  rintro l got x y ⟨-, gone, arr, l0, h1, h2, h3, -⟩
  refine ⟨fun hx => ?_, fun hy _ => ?_⟩
  · cases h2 <;> cases hx
  · cases h3 <;> first | (cases hy; done) | (rw [h1]; exact hO _)

theorem good_sOutD {mk : Hst P → Λ} {nd : List (Nat × (Option Λ → Prop))} {J : (Nat → Option Λ) → Prop} (hJ : ∀ f, (∀ p ∈ nd, p.2 (f p.1)) → J f) {al fi : P → List Val → Prop} (hS : ∀ calls, SoL E.C al fi (cf.sts d calls) mk J) (hO : ∀ l0, cf.Own (some (mk l0))) : Good K cf d m rs (sOutD mk al fi g h nd) := by
  refine ⟨?_, fun calls pr _ => ok_any (Chan.sgS fun _ _ _ _ h => h.1) (sOutD_ok hJ (hS calls))⟩
  rintro l got x y ⟨-, h1, h2⟩
  refine ⟨fun hx => (by rw [h1] at hx; cases hx), fun hy _ => ?_⟩
  rcases h2 with h2 | ⟨l0, rfl, -⟩
  · rw [h2] at hy; cases hy
  · exact hO _

theorem good_fIn {mk : FLed → Λ} {pa : Ph} {rcv : Option Val} (hS : ∀ calls, FiL E.C (cf.sts d calls) mk o e) (ht : ∀ t', ft = some t' → PlainTs [t'] = true) (hpm : (R.own = true ∧ R.pm = false) ∨ o ∈ rs.pr)
    (hD : ∀ bb c, pa = .busy bb c → ∀ got v, FitO ft v → Xf K (.host [v] 0 1) bb v (fun s => m (upd got e []) s) (fun s => m (upd got e [v]) s)) : Good K cf d m rs (fIn mk ft R pa rcv o e) := by
  refine ⟨?_, fun calls pr hp => fIn_ok (hS calls) ht (fun h => hpm.elim (fun h' => by rw [h'.2] at h; cases h) (hp o)) hD⟩
  rintro l got x y ⟨l0, z, -, -, -, -, h2, h3⟩
  refine ⟨fun hx => hpm.elim (fun h' => ?_) id, fun hy hr => ?_⟩
  · obtain ⟨_, _, _, _, _, rfl⟩ := h2.fe
    simp [End.outside, fE, h'.1] at hx
  · rcases h3 with ⟨-, h3, -⟩ | ⟨-, pb, h3, -⟩
    · rw [h3] at hy; cases hy
    · obtain ⟨_, _, _, _, _, rfl⟩ := h3.fe; cases hr

theorem good_fInD {mk : FLed → Λ} {v0 : Option Val} {cl : Prop} (hS : ∀ calls, FiL E.C (cf.sts d calls) mk o e) (hG : ∀ calls, FiG E.C (cf.sts d calls) mk e) : Good K cf d m rs (fInD mk ft o e v0 cl) := by
  refine ⟨?_, fun calls pr hp => ok_any (Chan.sgS fun _ _ _ _ h => h.1) (fInD_ok (hS calls) (hG calls))⟩
  rintro l got x y ⟨-, h1, l0, z, -, -, h3⟩
  refine ⟨fun hx => (by rw [h1] at hx; cases hx), fun hy hr => ?_⟩
  rcases h3 with ⟨-, h3, -⟩ | ⟨-, pb, h3, -⟩
  · rw [h3] at hy; cases hy
  · obtain ⟨_, _, _, _, _, rfl⟩ := h3.fe; cases hr

theorem good_fOut {mk : HF P → Λ} {nd : List (Nat × (Option Λ → Prop))} {J : (Nat → Option Λ) → Prop} (hJ : ∀ f, (∀ p ∈ nd, p.2 (f p.1)) → J f) {al : P → Val → Prop} {p : P} {mi : Option Nat} {pa : Ph} {snt : Option Val} (hS : ∀ calls, FoL E.C al (cf.sts d calls) mk J) (hO : ∀ l0, cf.Own (some (mk l0))) (ho : R.own = true) (hal : ∀ v, snt = some v → al p v)
    (hL : ∀ bb c, pa = .busy bb c → ∃ v, snt = some v ∧ ∀ got, Xf K bb (.host [] 0 1) v (m got) (m got)) : Good K cf d m rs (fOut mk ft R p mi pa snt g h nd) := by
  refine ⟨?_, fun calls pr _ => fOut_ok hJ (hS calls) ho hal hL⟩
  rintro l got x y ⟨-, l0, z, gone, h1, h2, -, h3⟩
  refine ⟨fun hx => ?_, fun hy _ => ?_⟩
  · obtain ⟨_, _, _, _, _, rfl⟩ := h2.fe
    simp [End.outside, fE, ho] at hx
  · cases h3 with
    | mine h3 => obtain ⟨_, _, _, _, _, rfl⟩ := h3.fe; cases hy
    | own _ _ => rw [h1]; exact hO _
    | gone h3 => rw [h3] at hy; cases hy

theorem good_fOutD {mk : HF P → Λ} {nd : List (Nat × (Option Λ → Prop))} {J : (Nat → Option Λ) → Prop} (hJ : ∀ f, (∀ p ∈ nd, p.2 (f p.1)) → J f) {al : P → Val → Prop} (hS : ∀ calls, FoL E.C al (cf.sts d calls) mk J) (hO : ∀ l0, cf.Own (some (mk l0))) : Good K cf d m rs (fOutD mk al ft g h nd) := by
  refine ⟨?_, fun calls pr _ => ok_any (Chan.sgS fun _ _ _ _ h => h.1) (fOutD_ok hJ (hS calls))⟩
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
theorem str_write [Inhabited U] (ho : CfOk K cf) {mk : Hst P → Λ} {nd : List (Nat × (Option Λ → Prop))} {J : (Nat → Option Λ) → Prop} (hJ : ∀ f, (∀ p ∈ nd, p.2 (f p.1)) → J f) {al fi : P → List Val → Prop} {p : P} {sent xs : List Val} (hW : Run K cf d m t { rs with cs := sOut mk al ty { ix := some j } p none none sent g h nd :: rest } W s) (ht : r.task = t) (hr : r.me = none) (hso : r.solo = true) (has : r.ex.ft.async_ = true)
    (hS : ∀ calls, SoL E.C al fi (cf.sts d calls) mk J) (hO : ∀ l0, cf.Own (some (mk l0))) (h0 : E.mi.MEMS[0]? = some 0) (hbq : ValType.beqOpt (some ty) (some ty) = true) (hcc : cc.cx.async_ = false ∧ cc.cx.mem = 0) (hh : (j, g) ∈ rs.hs)
    (h1 : n ≤ TABLE_MAX_LENGTH) (h2 : ptr = alignTo ptr (alignment { cc.cx with direction := .lift } ty)) (h3 : ptr + n * elemSize { cc.cx with direction := .lift } ty ≤ mlen s E.mi)
    (hM : ∀ got, m got s → m1 got s) (hI : Ind m1 h) (hL : ∀ got, Lds K ty ⟨cc, { cc.cx with direction := .lift }, ptr, n⟩ xs (m1 got)) (hp : ∀ k ≤ xs.length, al p (sent ++ xs.take k)) (hg : Gds K cf d m1 rs.pr rest)
    (hk : ∀ (gone : Bool) k W s, k ≤ xs.length → Run K cf d m1 t { rs with cs := sOut mk al ty { ix := some j, fin := gone } p none none (sent ++ xs.take k) g h nd :: rest } W s → Q0 [(.i32, (if gone then 1 else 0) ||| k <<< 4)] r W s) :
    CopyOk E K (Inv K cf) cn true false (some ty) cc [(a1, j), (a2, ptr), (a3, n)] r W s Q0 := by
  have hp' : Till al p sent (some ((⟨cc, { cc.cx with direction := .lift }, ptr, n⟩ : Buf), xs)) := by rintro _ _ ⟨⟩; exact hp
  have hL' : ∀ b ys, some ((⟨cc, { cc.cx with direction := .lift }, ptr, n⟩ : Buf), xs) = some (b, ys) → ∀ got, Lds K ty b ys (m1 got) := by rintro _ _ ⟨⟩; exact hL
  refine run_copy (cw := sOut mk al ty { ix := some j, sw := true } p none (some ((⟨cc, { cc.cx with direction := .lift }, ptr, n⟩ : Buf), xs)) sent g h nd) (m2 := fun _ => m1) ho hW ht hr hso has hcc.1 (fun hd hhd => sOut_write h0 hbq rfl rfl (.inl rfl) (hhd _ hh) hcc.2 h1 h2 h3 hM hL hp) sOut_tk (sOut_slp rfl)
    ?_ ⟨fun c hc => ?_, hg.2⟩ (good_sOut hJ hS hO hp' hL') ?_ ?_
  · rintro l got ev c' ⟨rfl, -⟩ g s h; exact (hI _ _ _).mp h
  · rcases List.mem_cons.mp hc with rfl | hc
    · exact good_sOut hJ hS hO hp' hL'
    · exact hg.1 c hc
  · rintro l got ev c' ⟨-, gone, k, k1, -, rfl⟩
    refine ⟨fun c hc => ?_, hg.2⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact good_sOut hJ hS hO (by rintro _ _ ⟨⟩) (by rintro _ _ ⟨⟩)
    · exact hg.1 c hc
  · rintro l got ev c' W s ⟨-, gone, k, k1, rfl, rfl⟩ h
    exact hk gone k W s k1 h

/-- **`stream.drop-writable`**: 다 보냈거나 바깥이 버렸다. 채널은 손을 떠난다 -/
theorem str_dropW (ho : CfOk K cf) {nd : List (Nat × (Option Λ → Prop))} {mk : Hst P → Λ} {al fi : P → List Val → Prop} {p : P} {sent : List Val} {hs : List (Nat × Nat)} {R : Rd} (hW : Run K cf d m t { rs with hs := (j, g) :: hs, cs := sOut mk al ty R p none none sent g h nd :: rest } W s)
    (hO : cf.Os (sOutD mk al fi g h nd)) (hg : Good K cf d m rs (sOutD mk al fi g h nd)) (hbq : ValType.beqOpt (some ty) (some ty) = true) (hR : R.ws = none) (hf : R.fin = false → fi p sent)
    (hk : ∀ W s, Run K cf d m t { rs with hs := hs, cs := rest } W s → Q0 [] r W s) : DropEndOk E K cn true false (some ty) [(a1, j)] r W s Q0 :=
  run_drop ho hW (fun hd hh => sOut_drop hbq hR hh hf) hg fun W s h => hk W s (Run.leave (rs := { rs with hs := hs }) ho h hO rfl .id fun _ _ _ _ h => h)

/-- **`stream.read`를 부르고 기다린다**. `m2 got`: `got`이 버퍼에 놓인 뒤의 사실 -/
theorem str_read [Inhabited U] (ho : CfOk K cf) {mk : Led → Λ} {rcv : List Val} {o e : Nat} {m2 : List Val → Mp} (hW : Run K cf d m t { rs with cs := sIn mk ty { ix := some j } none rcv o e :: rest } W s) (ht : r.task = t) (hr : r.me = none) (hso : r.solo = true) (has : r.ex.ft.async_ = true)
    (hS : ∀ calls, SiL E.C (cf.sts d calls) mk o e) (hpl : ∀ n, PlainTs (List.replicate n ty) = true) (h0 : E.mi.MEMS[0]? = some 0) (hbq : ValType.beqOpt (some ty) (some ty) = true) (hcc : cc.cx.async_ = false ∧ cc.cx.mem = 0) (hh : (j, o) ∈ rs.hs)
    (h1 : n ≤ TABLE_MAX_LENGTH) (h2 : ptr = alignTo ptr (alignment { cc.cx with direction := .lower } ty)) (h3 : ptr + n * elemSize { cc.cx with direction := .lower } ty ≤ mlen s E.mi)
    (hM : ∀ got, m got s → m2 [] got s) (hI : ∀ xs, Ind (m2 xs) e) (hD : ∀ got, Dst K ty ⟨cc, { cc.cx with direction := .lower }, ptr, n⟩ fun xs s => m2 xs got s) (hg : Gds K cf d (fun g => m2 (g e) g) rs.pr rest) (hg2 : ∀ xs, Gds K cf d (m2 xs) rs.pr rest)
    (hk : ∀ (cl : Bool) got W s, got.length ≤ n → Run K cf d (m2 got) t { rs with cs := sIn mk ty { ix := some j, fin := cl } none (rcv ++ got) o e :: rest } W s → Q0 [(.i32, (if cl then 1 else 0) ||| got.length <<< 4)] r W s) :
    CopyOk E K (Inv K cf) cn true true (some ty) cc [(a1, j), (a2, ptr), (a3, n)] r W s Q0 := by
  have e1 : ∀ (got : Nat → List Val) xs s, m2 (upd got e xs e) (upd got e xs) s ↔ m2 xs got s := fun got xs s => by
    rw [show upd got e xs e = xs by simp [upd]]; exact hI _ _ _ _
  have hD' : ∀ f, some (⟨cc, { cc.cx with direction := .lower }, ptr, n⟩ : Buf) = some f → ∀ got, Dst K ty f fun xs s => (fun g : Nat → List Val => m2 (g e) g) (upd got e xs) s := by
    rintro _ ⟨⟩ got
    rw [show (fun xs s => (fun g : Nat → List Val => m2 (g e) g) (upd got e xs) s) = fun xs s => m2 xs got s from funext fun xs => funext fun s => propext (e1 got xs s)]
    exact hD got
  refine run_copy (cw := sIn mk ty { ix := some j, sw := true } (some ⟨cc, { cc.cx with direction := .lower }, ptr, n⟩) rcv o e) (m1 := fun g => m2 (g e) g) (m2 := m2) ho hW ht hr hso has hcc.1
    (fun hd hhd => sIn_read h0 hbq rfl rfl rfl (.inl rfl) (hhd _ hh) hcc.2 h1 h2 h3 (fun got h => (e1 _ _ _).mpr (hM _ h)) (hD' _ rfl)) (sIn_tk rfl) (sIn_slp rfl)
    (fun l got ev c' _ g s h => (e1 _ _ _).mp h) ⟨fun c hc => ?_, hg.2⟩ (good_sIn hS hpl (.inl ⟨rfl, rfl⟩) hD') ?_ ?_
  · rcases List.mem_cons.mp hc with rfl | hc
    · exact good_sIn hS hpl (.inl ⟨rfl, rfl⟩) hD'
    · exact hg.1 c hc
  · rintro l got ev c' ⟨-, cl, -, rfl⟩
    refine ⟨fun c hc => ?_, (hg2 _).2⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact good_sIn hS hpl (.inl ⟨rfl, rfl⟩) (by rintro _ ⟨⟩)
    · exact (hg2 _).1 c hc
  · rintro l got ev c' W s ⟨hn, cl, rfl, rfl⟩ h
    have := hk cl got W s hn h
    cases cl <;> exact this

/-- **`stream.drop-readable`**, 닫힌 것을 본 뒤: 받은 값이 건너온 전부임을 안다 -/
theorem str_closeR (ho : CfOk K cf) {mk : Led → Λ} {rcv : List Val} {o e : Nat} {hs : List (Nat × Nat)} (hW : Run K cf d m t { rs with hs := (j, o) :: hs, cs := sIn mk ty { ix := some j, fin := true } none rcv o e :: rest } W s)
    (hbq : ValType.beqOpt (some ty) (some ty) = true) (hI : ∀ got s, m got s → m (upd got e []) s)
    (hk : ∀ W s, Run K cf d m t { rs with hs := hs, cs := cGone o e (fun l => ∃ b, l = some (mk ⟨rcv, none, true, b⟩)) :: rest } W s → Q0 [] r W s) : DropEndOk E K cn true true (some ty) [(a1, j)] r W s Q0 :=
  run_drop ho hW (fun hd hh => sIn_close hbq rfl rfl rfl hh fun got h => hI got _ h) good_gone hk

/-- **`stream.drop-readable`**, 다 받기 전이라도: 채널은 손을 떠난다 -/
theorem str_dropR (ho : CfOk K cf) {mk : Led → Λ} {rcv : List Val} {R : Rd} {o e : Nat} {hs : List (Nat × Nat)} (hW : Run K cf d m t { rs with hs := (j, o) :: hs, cs := sIn mk ty R none rcv o e :: rest } W s)
    (hO : cf.Os (sInD mk ty o e rcv)) (hg : Good K cf d m rs (sInD mk ty o e rcv)) (hbq : ValType.beqOpt (some ty) (some ty) = true) (hR : R.own = true ∧ R.fin = false ∧ R.ws = none) (hI : ∀ got s, m got s → m (upd got e []) s)
    (hk : ∀ W s, Run K cf d m t { rs with hs := hs, cs := rest } W s → Q0 [] r W s) : DropEndOk E K cn true true (some ty) [(a1, j)] r W s Q0 :=
  run_drop ho hW (fun hd hh => sIn_drop hbq hR.1 hR.2.1 hR.2.2 hh fun got h => hI got _ h) hg fun W s h => hk W s (Run.leave (rs := { rs with hs := hs }) ho h hO rfl .id fun _ _ _ _ h => h)

/-- **`stream.drop-readable`**, 닫힌 것을 보았든 아니든 채널을 놓는다 -/
theorem str_endR (ho : CfOk K cf) {mk : Led → Λ} {rcv : List Val} {o e : Nat} {fin : Bool} {hs : List (Nat × Nat)} (hW : Run K cf d m t { rs with hs := (j, o) :: hs, cs := sIn mk ty { ix := some j, fin := fin } none rcv o e :: rest } W s)
    (hO : cf.Os (sInD mk ty o e rcv)) (hO' : ∀ φ, cf.Os (cGone o e φ)) (hg : Good K cf d m rs (sInD mk ty o e rcv)) (hbq : ValType.beqOpt (some ty) (some ty) = true) (hI : ∀ got s, m got s → m (upd got e []) s)
    (hk : ∀ W s, Run K cf d m t { rs with hs := hs, cs := rest } W s → Q0 [] r W s) : DropEndOk E K cn true true (some ty) [(a1, j)] r W s Q0 := by
  cases fin with
  | false => exact str_dropR ho hW hO hg hbq ⟨rfl, rfl, rfl⟩ hI hk
  | true => exact str_closeR ho hW hbq hI fun W s h => hk W s (Run.leave (rs := { rs with hs := hs }) ho h (hO' _) rfl .id fun _ _ _ _ h => h)

/-- **`future.read`를 부르고 기다린다**. 값이 오거나, 바깥이 값 없이 닫았다 -/
theorem fut_read [Inhabited U] (ho : CfOk K cf) {ft : Option ValType} {mk : FLed → Λ} {o e : Nat} {m2 : List Val → Mp} (hW : Run K cf d m t { rs with cs := fIn mk ft { ix := some j } .idle none o e :: rest } W s) (ht : r.task = t) (hr : r.me = none) (hso : r.solo = true) (has : r.ex.ft.async_ = true)
    (hS : ∀ calls, FiL E.C (cf.sts d calls) mk o e) (hpl : ∀ t', ft = some t' → PlainTs [t'] = true) (h0 : E.mi.MEMS[0]? = some 0) (hbq : ValType.beqOpt ft ft = true) (hcc : cc.cx.async_ = false) (hh : (j, o) ∈ rs.hs)
    (hb : GbOk E.mi ft { cc.cx with direction := .lower } ptr s)
    (hM : ∀ got, m got s → m2 [] got s) (hI : ∀ xs, Ind (m2 xs) e) (hD : ∀ got v, FitO ft v → Xf K (.host [v] 0 1) (.guest ft cc { cc.cx with direction := .lower } ptr 0 1) v (m2 [] got) (m2 [v] got)) (hg : Gds K cf d (fun g => m2 (g e) g) rs.pr rest) (hg2 : ∀ xs, Gds K cf d (m2 xs) rs.pr rest)
    (hk : ∀ v W s, FitO ft v → Run K cf d (m2 [v]) t { rs with cs := fIn mk ft { ix := some j } .fin (some v) o e :: rest } W s → Q0 [(.i32, 0)] r W s)
    (hk' : ∀ W s, Run K cf d (m2 []) t { rs with cs := fIn mk ft { ix := some j } .fin none o e :: rest } W s → Q0 [(.i32, 1)] r W s) :
    CopyOk E K (Inv K cf) cn false true ft cc [(a1, j), (a2, ptr)] r W s Q0 := by
  have e1 : ∀ (got : Nat → List Val) xs, (fun s => m2 (upd got e xs e) (upd got e xs) s) = fun s => m2 xs got s := fun got xs => funext fun s => propext (by
    rw [show upd got e xs e = xs by simp [upd]]; exact hI _ _ _ _)
  have hD1 : ∀ got v, FitO ft v → Xf K (.host [v] 0 1) (.guest ft cc { cc.cx with direction := .lower } ptr 0 1) v (fun s => (fun g : Nat → List Val => m2 (g e) g) (upd got e []) s) (fun s => (fun g : Nat → List Val => m2 (g e) g) (upd got e [v]) s) := by
    intro got v hf
    dsimp only
    rw [e1, e1]; exact hD got v hf
  have hD' : ∀ bb c, Ph.busy (.guest ft cc { cc.cx with direction := .lower } ptr 0 1) false = .busy bb c → ∀ got v, FitO ft v → Xf K (.host [v] 0 1) bb v (fun s => (fun g : Nat → List Val => m2 (g e) g) (upd got e []) s) (fun s => (fun g : Nat → List Val => m2 (g e) g) (upd got e [v]) s) := by
    rintro _ _ ⟨⟩; exact hD1
  refine run_copy (cw := fIn mk ft { ix := some j, sw := true } (.busy (.guest ft cc { cc.cx with direction := .lower } ptr 0 1) false) none o e) (m1 := fun g => m2 (g e) g) (m2 := m2) ho hW ht hr hso has hcc
    (fun hd hhd => fIn_read h0 hbq rfl (.inl rfl) (hhd _ hh) hb (fun got h => (congrFun (e1 got []) _).mpr (hM _ h)) hD1) (fIn_tk rfl) (fIn_slp rfl)
    (fun l got ev c' _ g s h => (congrFun (e1 g got) s).mp h) ⟨fun c hc => ?_, hg.2⟩ (good_fIn hS hpl (.inl ⟨rfl, rfl⟩) hD') ?_ ?_
  · rcases List.mem_cons.mp hc with rfl | hc
    · exact good_fIn hS hpl (.inl ⟨rfl, rfl⟩) hD'
    · exact hg.1 c hc
  · intro l got ev c' hN
    refine ⟨fun c hc => ?_, (hg2 _).2⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · rcases hN with ⟨v, -, -, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨h, -⟩
      · exact good_fIn hS hpl (.inl ⟨rfl, rfl⟩) (by rintro _ _ ⟨⟩)
      · exact good_fIn hS hpl (.inl ⟨rfl, rfl⟩) (by rintro _ _ ⟨⟩)
      · cases h
    · exact (hg2 _).1 c hc
  · rintro l got ev c' W s (⟨v, hf, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨h0, -⟩) h
    · exact hk v W s hf h
    · exact hk' W s h
    · cases h0

/-- **`future.drop-readable`**. 받은 값 `rcv`가 바깥이 쓴 값임을, 또는 바깥이 값 없이 닫았음을 버린 뒤에도 안다 -/
theorem fut_closeR (ho : CfOk K cf) {ft : Option ValType} {mk : FLed → Λ} {R : Rd} {pa : Ph} {rcv : Option Val} {o e : Nat} {hs : List (Nat × Nat)} (hW : Run K cf d m t { rs with hs := (j, o) :: hs, cs := fIn mk ft R pa rcv o e :: rest } W s)
    (hg : Good K cf d m rs (fInD mk ft o e rcv (pa = .fin ∧ rcv = none))) (hbq : ValType.beqOpt ft ft = true) (hR : R.own = true ∧ R.ws = none) (hpa : pa = .idle ∨ pa = .fin) (hI : ∀ got s, m got s → m (upd got e []) s)
    (hk : ∀ W s, Run K cf d m t { rs with hs := hs, cs := fInD mk ft o e rcv (pa = .fin ∧ rcv = none) :: rest } W s → Q0 [] r W s) : DropEndOk E K cn false true ft [(a1, j)] r W s Q0 :=
  run_drop ho hW (fun hd hh => fIn_drop hbq hR.1 hR.2 hpa hh fun got h => hI got _ h) hg hk

/-- 버린 퓨처를 손에서 놓는다 -/
theorem fut_leaveR (ho : CfOk K cf) {ft : Option ValType} {mk : FLed → Λ} {rcv : Option Val} {cl : Prop} {o e : Nat} (hW : Run K cf d m t { rs with cs := fInD mk ft o e rcv cl :: rest } W s) (hO : cf.Os (fInD mk ft o e rcv cl)) : Run K cf d m t { rs with cs := rest } W s :=
  Run.leave ho hW hO rfl .id fun _ _ _ _ h => h

/-- **`future.write`를 부르고 기다린다** -/
theorem fut_write [Inhabited U] (ho : CfOk K cf) {nd : List (Nat × (Option Λ → Prop))} {J : (Nat → Option Λ) → Prop} (hJ : ∀ f, (∀ p ∈ nd, p.2 (f p.1)) → J f) {ft : Option ValType} {mk : HF P → Λ} {al : P → Val → Prop} {p : P} {v : Val} (hW : Run K cf d m t { rs with cs := fOut mk ft { ix := some j } p none .idle none g h nd :: rest } W s) (ht : r.task = t) (hr : r.me = none) (hso : r.solo = true) (has : r.ex.ft.async_ = true)
    (hS : ∀ calls, FoL E.C al (cf.sts d calls) mk J) (hO : ∀ l0, cf.Own (some (mk l0))) (h0 : E.mi.MEMS[0]? = some 0) (hbq : ValType.beqOpt ft ft = true) (hcc : cc.cx.async_ = false) (hh : (j, g) ∈ rs.hs)
    (hb : GbOk E.mi ft { cc.cx with direction := .lift } ptr s) (hM : ∀ got, m got s → m1 got s) (hI : Ind m1 h) (hL : ∀ got, Xf K (.guest ft cc { cc.cx with direction := .lift } ptr 0 1) (.host [] 0 1) v (m1 got) (m1 got)) (hal : al p v) (hg : Gds K cf d m1 rs.pr rest)
    (hk : ∀ (gone : Bool) W s, Run K cf d m1 t { rs with cs := fOut mk ft { ix := some j } p none .fin (if gone then none else some v) g h nd :: rest } W s → Q0 [(.i32, if gone then 1 else 0)] r W s) :
    CopyOk E K (Inv K cf) cn false false ft cc [(a1, j), (a2, ptr)] r W s Q0 := by
  have hal' : ∀ v', some v = some v' → al p v' := by rintro _ ⟨⟩; exact hal
  have hL' : ∀ bb c, Ph.busy (.guest ft cc { cc.cx with direction := .lift } ptr 0 1) false = .busy bb c → ∃ v', some v = some v' ∧ ∀ got, Xf K bb (.host [] 0 1) v' (m1 got) (m1 got) := by rintro _ _ ⟨⟩; exact ⟨v, rfl, hL⟩
  refine run_copy (cw := fOut mk ft { ix := some j, sw := true } p none (.busy (.guest ft cc { cc.cx with direction := .lift } ptr 0 1) false) (some v) g h nd) (m2 := fun _ => m1) ho hW ht hr hso has hcc (fun hd hhd => fOut_write h0 hbq (.inl rfl) (hhd _ hh) hb hM hL) fOut_tk (fOut_slp rfl)
    ?_ ⟨fun c hc => ?_, hg.2⟩ (good_fOut hJ hS hO rfl hal' hL') ?_ ?_
  · rintro l got ev c' ⟨rfl, -⟩ g s h; exact (hI _ _ _).mp h
  · rcases List.mem_cons.mp hc with rfl | hc
    · exact good_fOut hJ hS hO rfl hal' hL'
    · exact hg.1 c hc
  · rintro l got ev c' ⟨-, hN⟩
    refine ⟨fun c hc => ?_, hg.2⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · rcases hN with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨h, -⟩
      · exact good_fOut hJ hS hO rfl hal' (by rintro _ _ ⟨⟩)
      · exact good_fOut hJ hS hO rfl (by rintro _ ⟨⟩) (by rintro _ _ ⟨⟩)
      · cases h
    · exact hg.1 c hc
  · rintro l got ev c' W s ⟨-, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h, -⟩)⟩ h'
    · exact hk false W s h'
    · exact hk true W s h'
    · cases h

/-- **`future.drop-writable`**: 값을 건넸거나 바깥이 버렸다 -/
theorem fut_dropW (ho : CfOk K cf) {nd : List (Nat × (Option Λ → Prop))} {ft : Option ValType} {mk : HF P → Λ} {al : P → Val → Prop} {p : P} {snt : Option Val} {R : Rd} {hs : List (Nat × Nat)} (hW : Run K cf d m t { rs with hs := (j, g) :: hs, cs := fOut mk ft R p none .fin snt g h nd :: rest } W s)
    (hO : cf.Os (fOutD mk al ft g h nd)) (hg : Good K cf d m rs (fOutD mk al ft g h nd)) (hbq : ValType.beqOpt ft ft = true) (hR : R.own = true ∧ R.ws = none) (hal : ∀ v, snt = some v → al p v)
    (hk : ∀ W s, Run K cf d m t { rs with hs := hs, cs := rest } W s → Q0 [] r W s) : DropEndOk E K cn false false ft [(a1, j)] r W s Q0 :=
  run_drop ho hW (fun hd hh => fOut_drop hbq hR.1 hR.2 hh hal) hg fun W s h => hk W s (Run.leave (rs := { rs with hs := hs }) ho h hO rfl .id fun _ _ _ _ h => h)
end
end Jeongbon.Assemble.React.Multi
