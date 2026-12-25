import Jeongbon.Assemble.ReactNK

/-!
# 기다리지 않는 읽기와 쓰기, 묶음, 취소 (무신뢰, design.md 8.12.1의 2)

이벤트 루프로 도는 성분이 쓴다.
- `str_readA`, `str_writeA`, `fut_readA`, `fut_writeA`: `BLOCKED`를 받으면 채널은 일하는 중인 모습으로 남는다.
- `str_takeR`, `str_takeW`, `fut_takeR`, `fut_takeW`: 콜백으로 온 사건을 받는다.
- `str_cancelR`, `str_cancelW`, `fut_cancelR`, `fut_cancelW`: 취소. 기다리는 것과 기다리지 않는 것(`…A`).
- `join_*`, `unjoin_*`: 묶음에 넣고 뺀다.

일하는 동안의 메모리의 사실은 `m1`이다. `m1 (upd got e xs)`: 읽는 끝 `e`에 `xs`가 놓인 뒤의 사실. `m2 xs`: 답을 받은 뒤의 사실.
-/

set_option linter.unusedSectionVars false

namespace Jeongbon.Assemble.React.Multi
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Logic.Conc Jeongbon.Wasm.ScDrf Jeongbon.Rules Jeongbon.Abi Jeongbon.Decode Jeongbon.Assemble Jeongbon.Valid Jeongbon.Lib

section
variable {E : Env0} {K : Contracts} {Λ X D U P : Type} {cf : Cf E Λ X D U} {d : D} {m m1 : Mp} {m2 : List Val → Mp} {W : CW E.C (WT (Gh Λ X D U))} {s : store} {t : Nat} {rs : Rs Λ X} {rest : List (Chan Λ)}
  {r : CS} {Q0 : AnsP E.C (Gh Λ X D U)} {cn cc : Canon} {ty : ValType} {ft : Option ValType} {R : Rd} {j o e g h ptr n : Nat} {a1 a2 a3 : CoreValType} {f : Buf} {bb : Buffer}

theorem gds_of {pr : List Nat} {c : Chan Λ} (h : ∀ rs : Rs Λ X, rs.pr = pr → Good K cf d m rs c) (hs : Gds K cf d m pr rest) : Gds K cf d m pr (c :: rest) := .cons h hs

/-! ## 답마다의 채널 -/

section
variable {mk : Led → Λ} {rcv : List Val}
theorem sInX_good (hS : ∀ calls, SiL E.C (cf.sts d calls) mk o e) (hpl : ∀ n, PlainTs (List.replicate n ty) = true) (ho : R.own = true ∧ R.pm = false) (hg2 : ∀ xs, Gds K cf d (m2 xs) rs.pr rest) :
    ∀ l got ev c', sInX mk ty R n rcv o e l got ev c' → Gds K cf d (m2 got) rs.pr (c' :: rest) := by
  rintro l got ev c' ⟨-, cl, -, rfl⟩
  exact .cons (fun _ _ => good_sIn hS hpl (.inl ho) (by rintro _ ⟨⟩)) (hg2 _)
end

section
variable {mk : Hst P → Λ} {nd : List (Nat × (Option Λ → Prop))} {J : (Nat → Option Λ) → Prop} {al fi : P → List Val → Prop} {p : P} {mi : Option Nat} {sent xs : List Val}
theorem sOutX_good (hJ : ∀ f, (∀ p ∈ nd, p.2 (f p.1)) → J f) (hS : ∀ calls, SoL E.C al fi (cf.sts d calls) mk J) (hO : ∀ l0, cf.Own (some (mk l0))) (hg : Gds K cf d m1 rs.pr rest) :
    ∀ l got ev c', sOutX mk al ty R p mi sent xs g h nd l got ev c' → Gds K cf d m1 rs.pr (c' :: rest) := by
  rintro l got ev c' ⟨-, gone, k, k1, -, rfl⟩
  exact .cons (fun _ _ => good_sOut hJ hS hO (by rintro _ _ ⟨⟩) (by rintro _ _ ⟨⟩)) hg
end

section
variable {mk : FLed → Λ}
theorem fInX_good {cl : Bool} (hS : ∀ calls, FiL E.C (cf.sts d calls) mk o e) (hpl : ∀ t', ft = some t' → PlainTs [t'] = true) (ho : R.own = true ∧ R.pm = false) (hg2 : ∀ xs, Gds K cf d (m2 xs) rs.pr rest) :
    ∀ l got ev c', fInX mk ft R cl o e l got ev c' → Gds K cf d (m2 got) rs.pr (c' :: rest) := by
  intro l got ev c' hN
  refine .cons (fun _ _ => ?_) (hg2 _)
  rcases hN with ⟨v, -, -, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, -, rfl⟩ <;> exact good_fIn hS hpl (.inl ho) (by rintro _ _ ⟨⟩)
end

section
variable {mk : HF P → Λ} {nd : List (Nat × (Option Λ → Prop))} {J : (Nat → Option Λ) → Prop} {al : P → Val → Prop} {p : P} {mi : Option Nat} {v : Val}
theorem fOutX_good {cl : Bool} (hJ : ∀ f, (∀ p ∈ nd, p.2 (f p.1)) → J f) (hS : ∀ calls, FoL E.C al (cf.sts d calls) mk J) (hO : ∀ l0, cf.Own (some (mk l0))) (ho : R.own = true) (hal : al p v) (hg : Gds K cf d m1 rs.pr rest) :
    ∀ l got ev c', fOutX mk ft R p mi v cl g h nd l got ev c' → Gds K cf d m1 rs.pr (c' :: rest) := by
  rintro l got ev c' ⟨-, hN⟩
  refine .cons (fun _ _ => ?_) hg
  rcases hN with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, -, rfl⟩
  · exact good_fOut hJ hS hO ho (by rintro _ ⟨⟩; exact hal) (by rintro _ _ ⟨⟩)
  · exact good_fOut hJ hS hO ho (by rintro _ ⟨⟩) (by rintro _ _ ⟨⟩)
  · exact good_fOut hJ hS hO ho (by rintro _ ⟨⟩) (by rintro _ _ ⟨⟩)
end

/-! ## 받는 스트림 -/

section
variable {mk : Led → Λ} {rcv : List Val}

/-- **기다리지 않는 `stream.read`** -/
theorem str_readA (ho : CfOk K cf) (hW : Run K cf d m t { rs with cs := sIn mk ty R none rcv o e :: rest } W s) (ht : r.task = t) (hR : R.own = true ∧ R.pm = false ∧ R.fin = false ∧ R.cc = false)
    (hS : ∀ calls, SiL E.C (cf.sts d calls) mk o e) (hpl : ∀ n, PlainTs (List.replicate n ty) = true) (h0 : E.mi.MEMS[0]? = some 0) (hbq : ValType.beqOpt (some ty) (some ty) = true) (hcc : cc.cx.async_ = true ∧ cc.cx.mem = 0) (hh : (j, o) ∈ rs.hs)
    (h1 : n ≤ TABLE_MAX_LENGTH) (h2 : ptr = alignTo ptr (alignment { cc.cx with direction := .lower } ty)) (h3 : ptr + n * elemSize { cc.cx with direction := .lower } ty ≤ mlen s E.mi)
    (hM : ∀ got, m got s → m1 (upd got e []) s) (hD : ∀ got, Dst K ty ⟨cc, { cc.cx with direction := .lower }, ptr, n⟩ fun xs s => m1 (upd got e xs) s) (hm : ∀ xs g s, m1 (upd g e xs) s → m2 xs g s) (hg : Gds K cf d m1 rs.pr rest) (hg2 : ∀ xs, Gds K cf d (m2 xs) rs.pr rest)
    (hb : ∀ W s, Run K cf d m1 t { rs with cs := sIn mk ty R (some ⟨cc, { cc.cx with direction := .lower }, ptr, n⟩) rcv o e :: rest } W s → Q0 [(.i32, BLOCKED)] r W s)
    (hk : ∀ (cl : Bool) got W s, got.length ≤ n → Run K cf d (m2 got) t { rs with cs := sIn mk ty { R with fin := cl } none (rcv ++ got) o e :: rest } W s → Q0 [(.i32, (if cl then 1 else 0) ||| got.length <<< 4)] r W s) :
    CopyOk E K (Inv K cf) cn true true (some ty) cc [(a1, j), (a2, ptr), (a3, n)] r W s Q0 := by
  obtain ⟨r1, r2, r3, r4⟩ := hR
  refine run_copyA (m1 := m1) (m2 := m2) ho hW ht hcc.1 (fun hd hhd => sIn_read h0 hbq r1 r3 r4 (.inr hcc.1) (hhd _ hh) hcc.2 h1 h2 h3 hM hD) (sIn_tk r1) (fun l got ev c' _ g s h => hm _ g s h)
    (.cons (fun _ _ => good_sIn hS hpl (.inl ⟨r1, r2⟩) (by rintro _ ⟨⟩; exact hD)) hg) (sInX_good hS hpl ⟨r1, r2⟩ hg2) hb ?_
  rintro l got ev c' W s ⟨hn, cl, rfl, rfl⟩ h
  have := hk cl got W s hn (by rw [show ({ R with fin := cl } : Rd) = { R with fin := cl, cc := false } by rw [← r4]]; exact h)
  rw [r4]
  exact this

/-- **읽기의 사건을 받는다**. 답 `q`의 아래 네 비트는 0(계속), 1(닫혔다), 2(취소했다)이다. -/
theorem str_takeR (hW : Run K cf d m1 t { rs with cs := sIn mk ty R (some f) rcv o e :: rest } W s) (hR : R.own = true ∧ R.pm = false) (hS : ∀ calls, SiL E.C (cf.sts d calls) mk o e) (hpl : ∀ n, PlainTs (List.replicate n ty) = true)
    (hm : ∀ xs g s, m1 (upd g e xs) s → m2 xs g s) (hg2 : ∀ xs, Gds K cf d (m2 xs) rs.pr rest) {T : Prop} {tk : Nat → Prop} {Q1 : Nat × Nat × Nat → HV → Prop}
    (hk : ∀ (cl : Bool) got V, got.length ≤ f.n → Run K cf d (m2 got) t { rs with cs := sIn mk ty { R with fin := cl, cc := false } none (rcv ++ got) o e :: rest } { W with V := V } s →
      Q1 (EventCode.STREAM_READ, R.ix.getD 0, (if cl then 1 else if R.cc then 2 else 0) ||| got.length <<< 4) V) : TakeEv W.V T tk o Q1 := by
  refine run_take (c1 := sIn mk ty R (some f) rcv o e) (m2 := m2) hW (sIn_tk hR.1) (fun l got ev c' _ g s h => hm _ g s h) (sInX_good hS hpl hR hg2) ?_
  rintro l got ev c' V ⟨hn, cl, rfl, rfl⟩ h
  exact hk cl got V hn h

/-- **`stream.cancel-read`를 부르고 기다린다** -/
theorem str_cancelR [Inhabited U] (ho : CfOk K cf) (hW : Run K cf d m1 t { rs with cs := sIn mk ty R (some f) rcv o e :: rest } W s) (ht : r.task = t) (hr : r.me = none) (hso : r.solo = true) (has : r.ex.ft.async_ = true) (hR : R.own = true ∧ R.pm = false ∧ R.cc = false ∧ R.sw = false ∧ R.ws = none)
    (hS : ∀ calls, SiL E.C (cf.sts d calls) mk o e) (hpl : ∀ n, PlainTs (List.replicate n ty) = true) (hbq : ValType.beqOpt (some ty) (some ty) = true) (hh : (j, o) ∈ rs.hs) (hD : ∀ got, Dst K ty f fun xs s => m1 (upd got e xs) s)
    (hm : ∀ xs g s, m1 (upd g e xs) s → m2 xs g s) (hg : Gds K cf d m1 rs.pr rest) (hg2 : ∀ xs, Gds K cf d (m2 xs) rs.pr rest)
    (hk : ∀ (cl : Bool) got W s, got.length ≤ f.n → Run K cf d (m2 got) t { rs with cs := sIn mk ty { R with fin := cl } none (rcv ++ got) o e :: rest } W s → Q0 [(.i32, (if cl then 1 else 2) ||| got.length <<< 4)] r W s) :
    CancelOk E K (Inv K cf) cn true true (some ty) false [(a1, j)] r W s Q0 := by
  obtain ⟨r1, r2, r3, r4, r5⟩ := hR
  have gd : ∀ R' : Rd, R'.own = true ∧ R'.pm = false → ∀ rs : Rs Λ X, Good K cf d m1 rs (sIn mk ty R' (some f) rcv o e) := fun R' h rs => good_sIn hS hpl (.inl h) (by rintro _ ⟨⟩; exact hD)
  refine run_cancel (c1 := sIn mk ty { R with cc := true } (some f) rcv o e) (cw := sIn mk ty { R with cc := true, sw := true } (some f) rcv o e) (m1 := m1) (m2 := m2) ho hW ht hr hso has
    (fun hd hhd => sIn_cancel hbq r3 r4 (.inl r5) (hhd _ hh)) (sIn_tk r1) (sIn_slp r4) (fun l got ev c' _ g s h => hm _ g s h)
    (.cons (fun rs _ => gd { R with cc := true } ⟨r1, r2⟩ rs) hg) (gd { R with cc := true, sw := true } ⟨r1, r2⟩ _) (sInX_good hS hpl ⟨r1, r2⟩ hg2) ?_
  rintro l got ev c' W s ⟨hn, cl, rfl, rfl⟩ h
  exact hk cl got W s hn (by rw [show ({ R with fin := cl } : Rd) = { R with fin := cl, cc := false } by rw [← r3]]; exact h)

/-- **기다리지 않는 `stream.cancel-read`** -/
theorem str_cancelRA (ho : CfOk K cf) (hW : Run K cf d m1 t { rs with cs := sIn mk ty R (some f) rcv o e :: rest } W s) (ht : r.task = t) (hR : R.own = true ∧ R.pm = false ∧ R.cc = false ∧ R.sw = false)
    (hS : ∀ calls, SiL E.C (cf.sts d calls) mk o e) (hpl : ∀ n, PlainTs (List.replicate n ty) = true) (hbq : ValType.beqOpt (some ty) (some ty) = true) (hh : (j, o) ∈ rs.hs) (hD : ∀ got, Dst K ty f fun xs s => m1 (upd got e xs) s)
    (hm : ∀ xs g s, m1 (upd g e xs) s → m2 xs g s) (hg : Gds K cf d m1 rs.pr rest) (hg2 : ∀ xs, Gds K cf d (m2 xs) rs.pr rest)
    (hb : ∀ W s, Run K cf d m1 t { rs with cs := sIn mk ty { R with cc := true } (some f) rcv o e :: rest } W s → Q0 [(.i32, BLOCKED)] r W s)
    (hk : ∀ (cl : Bool) got W s, got.length ≤ f.n → Run K cf d (m2 got) t { rs with cs := sIn mk ty { R with fin := cl } none (rcv ++ got) o e :: rest } W s → Q0 [(.i32, (if cl then 1 else 2) ||| got.length <<< 4)] r W s) :
    CancelOk E K (Inv K cf) cn true true (some ty) true [(a1, j)] r W s Q0 := by
  obtain ⟨r1, r2, r3, r4⟩ := hR
  refine run_cancelA (c1 := sIn mk ty { R with cc := true } (some f) rcv o e) (m1 := m1) (m2 := m2) ho hW ht
    (fun hd hhd => sIn_cancel hbq r3 r4 (.inr rfl) (hhd _ hh)) (sIn_tk r1) (fun l got ev c' _ g s h => hm _ g s h)
    (.cons (fun rs _ => good_sIn hS hpl (.inl ⟨r1, r2⟩) (by rintro _ ⟨⟩; exact hD)) hg) (sInX_good hS hpl ⟨r1, r2⟩ hg2) hb ?_
  rintro l got ev c' W s ⟨hn, cl, rfl, rfl⟩ h
  exact hk cl got W s hn (by rw [show ({ R with fin := cl } : Rd) = { R with fin := cl, cc := false } by rw [← r3]]; exact h)
end

/-! ## 내보내는 스트림 -/

section
variable {mk : Hst P → Λ} {nd : List (Nat × (Option Λ → Prop))} {J : (Nat → Option Λ) → Prop} {al fi : P → List Val → Prop} {p : P} {mi : Option Nat} {sent xs : List Val}

/-- **기다리지 않는 `stream.write`** -/
theorem str_writeA (ho : CfOk K cf) (hJ : ∀ f, (∀ p ∈ nd, p.2 (f p.1)) → J f) (hW : Run K cf d m t { rs with cs := sOut mk al ty R p mi none sent g h nd :: rest } W s) (ht : r.task = t) (hR : R.fin = false ∧ R.cc = false)
    (hS : ∀ calls, SoL E.C al fi (cf.sts d calls) mk J) (hO : ∀ l0, cf.Own (some (mk l0))) (h0 : E.mi.MEMS[0]? = some 0) (hbq : ValType.beqOpt (some ty) (some ty) = true) (hcc : cc.cx.async_ = true ∧ cc.cx.mem = 0) (hh : (j, g) ∈ rs.hs)
    (h1 : n ≤ TABLE_MAX_LENGTH) (h2 : ptr = alignTo ptr (alignment { cc.cx with direction := .lift } ty)) (h3 : ptr + n * elemSize { cc.cx with direction := .lift } ty ≤ mlen s E.mi)
    (hM : ∀ got, m got s → m1 got s) (hI : Ind m1 h) (hL : ∀ got, Lds K ty ⟨cc, { cc.cx with direction := .lift }, ptr, n⟩ xs (m1 got)) (hp : ∀ k ≤ xs.length, al p (sent ++ xs.take k)) (hg : Gds K cf d m1 rs.pr rest)
    (hb : ∀ W s, Run K cf d m1 t { rs with cs := sOut mk al ty R p mi (some (⟨cc, { cc.cx with direction := .lift }, ptr, n⟩, xs)) sent g h nd :: rest } W s → Q0 [(.i32, BLOCKED)] r W s)
    (hk : ∀ (gone : Bool) k W s, k ≤ xs.length → Run K cf d m1 t { rs with cs := sOut mk al ty (R.nx gone) p mi none (sent ++ xs.take k) g h nd :: rest } W s → Q0 [(.i32, (if gone then 1 else 0) ||| k <<< 4)] r W s) :
    CopyOk E K (Inv K cf) cn true false (some ty) cc [(a1, j), (a2, ptr), (a3, n)] r W s Q0 := by
  refine run_copyA (m1 := m1) (m2 := fun _ => m1) ho hW ht hcc.1 (fun hd hhd => sOut_write h0 hbq hR.1 hR.2 (.inr hcc.1) (hhd _ hh) hcc.2 h1 h2 h3 hM hL hp) sOut_tk ?_
    (.cons (fun _ _ => good_sOut hJ hS hO (by rintro _ _ ⟨⟩; exact hp) (by rintro _ _ ⟨⟩; exact hL)) hg) (sOutX_good hJ hS hO hg) hb ?_
  · rintro l got ev c' ⟨rfl, -⟩ g s h; exact (hI _ _ _).mp h
  · rintro l got ev c' W s ⟨-, gone, k, k1, rfl, rfl⟩ h
    have := hk gone k W s k1 h
    unfold Rd.cd; rw [hR.2]; exact this

/-- **쓰기의 사건을 받는다** -/
theorem str_takeW (hJ : ∀ f, (∀ p ∈ nd, p.2 (f p.1)) → J f) (hW : Run K cf d m1 t { rs with cs := sOut mk al ty R p mi (some (f, xs)) sent g h nd :: rest } W s) (hS : ∀ calls, SoL E.C al fi (cf.sts d calls) mk J) (hO : ∀ l0, cf.Own (some (mk l0)))
    (hI : Ind m1 h) (hg : Gds K cf d m1 rs.pr rest) {T : Prop} {tk : Nat → Prop} {Q1 : Nat × Nat × Nat → HV → Prop}
    (hk : ∀ (gone : Bool) k V, k ≤ xs.length → Run K cf d m1 t { rs with cs := sOut mk al ty (R.nx gone) p mi none (sent ++ xs.take k) g h nd :: rest } { W with V := V } s →
      Q1 (EventCode.STREAM_WRITE, R.ix.getD 0, R.cd gone ||| k <<< 4) V) : TakeEv W.V T tk g Q1 := by
  refine run_take (c1 := sOut mk al ty R p mi (some (f, xs)) sent g h nd) (m2 := fun _ => m1) hW sOut_tk ?_ (sOutX_good hJ hS hO hg) ?_
  · rintro l got ev c' ⟨rfl, -⟩ g s h; exact (hI _ _ _).mp h
  · rintro l got ev c' V ⟨-, gone, k, k1, rfl, rfl⟩ h
    exact hk gone k V k1 h

/-- **`stream.cancel-write`를 부르고 기다린다** -/
theorem str_cancelW [Inhabited U] (ho : CfOk K cf) (hJ : ∀ f, (∀ p ∈ nd, p.2 (f p.1)) → J f) (hW : Run K cf d m1 t { rs with cs := sOut mk al ty R p mi (some (f, xs)) sent g h nd :: rest } W s) (ht : r.task = t) (hr : r.me = none) (hso : r.solo = true) (has : r.ex.ft.async_ = true) (hR : R.cc = false ∧ R.sw = false ∧ R.ws = none)
    (hS : ∀ calls, SoL E.C al fi (cf.sts d calls) mk J) (hO : ∀ l0, cf.Own (some (mk l0))) (hbq : ValType.beqOpt (some ty) (some ty) = true) (hh : (j, g) ∈ rs.hs)
    (hI : Ind m1 h) (hL : ∀ got, Lds K ty f xs (m1 got)) (hp : ∀ k ≤ xs.length, al p (sent ++ xs.take k)) (hg : Gds K cf d m1 rs.pr rest)
    (hk : ∀ (gone : Bool) k W s, k ≤ xs.length → Run K cf d m1 t { rs with cs := sOut mk al ty (Rd.nx { R with cc := true } gone) p mi none (sent ++ xs.take k) g h nd :: rest } W s → Q0 [(.i32, Rd.cd { R with cc := true } gone ||| k <<< 4)] r W s) :
    CancelOk E K (Inv K cf) cn true false (some ty) false [(a1, j)] r W s Q0 := by
  obtain ⟨r3, r4, r5⟩ := hR
  have gd : ∀ (R' : Rd) (rs : Rs Λ X), Good K cf d m1 rs (sOut mk al ty R' p mi (some (f, xs)) sent g h nd) := fun R' rs => good_sOut hJ hS hO (by rintro _ _ ⟨⟩; exact hp) (by rintro _ _ ⟨⟩; exact hL)
  refine run_cancel (c1 := sOut mk al ty { R with cc := true } p mi (some (f, xs)) sent g h nd) (cw := sOut mk al ty { R with cc := true, sw := true } p mi (some (f, xs)) sent g h nd) (m1 := m1) (m2 := fun _ => m1) ho hW ht hr hso has
    (fun hd hhd => sOut_cancel hbq r3 r4 (.inl r5) (hhd _ hh)) sOut_tk (sOut_slp r4) ?_ (.cons (fun rs _ => gd { R with cc := true } rs) hg) (gd { R with cc := true, sw := true } _) (sOutX_good hJ hS hO hg) ?_
  · rintro l got ev c' ⟨rfl, -⟩ g s h; exact (hI _ _ _).mp h
  · rintro l got ev c' W s ⟨-, gone, k, k1, rfl, rfl⟩ h
    exact hk gone k W s k1 h

/-- **기다리지 않는 `stream.cancel-write`** -/
theorem str_cancelWA (ho : CfOk K cf) (hJ : ∀ f, (∀ p ∈ nd, p.2 (f p.1)) → J f) (hW : Run K cf d m1 t { rs with cs := sOut mk al ty R p mi (some (f, xs)) sent g h nd :: rest } W s) (ht : r.task = t) (hR : R.cc = false ∧ R.sw = false)
    (hS : ∀ calls, SoL E.C al fi (cf.sts d calls) mk J) (hO : ∀ l0, cf.Own (some (mk l0))) (hbq : ValType.beqOpt (some ty) (some ty) = true) (hh : (j, g) ∈ rs.hs)
    (hI : Ind m1 h) (hL : ∀ got, Lds K ty f xs (m1 got)) (hp : ∀ k ≤ xs.length, al p (sent ++ xs.take k)) (hg : Gds K cf d m1 rs.pr rest)
    (hb : ∀ W s, Run K cf d m1 t { rs with cs := sOut mk al ty { R with cc := true } p mi (some (f, xs)) sent g h nd :: rest } W s → Q0 [(.i32, BLOCKED)] r W s)
    (hk : ∀ (gone : Bool) k W s, k ≤ xs.length → Run K cf d m1 t { rs with cs := sOut mk al ty (Rd.nx { R with cc := true } gone) p mi none (sent ++ xs.take k) g h nd :: rest } W s → Q0 [(.i32, Rd.cd { R with cc := true } gone ||| k <<< 4)] r W s) :
    CancelOk E K (Inv K cf) cn true false (some ty) true [(a1, j)] r W s Q0 := by
  obtain ⟨r3, r4⟩ := hR
  refine run_cancelA (c1 := sOut mk al ty { R with cc := true } p mi (some (f, xs)) sent g h nd) (m1 := m1) (m2 := fun _ => m1) ho hW ht
    (fun hd hhd => sOut_cancel hbq r3 r4 (.inr rfl) (hhd _ hh)) sOut_tk ?_ (.cons (fun rs _ => good_sOut hJ hS hO (by rintro _ _ ⟨⟩; exact hp) (by rintro _ _ ⟨⟩; exact hL)) hg) (sOutX_good hJ hS hO hg) hb ?_
  · rintro l got ev c' ⟨rfl, -⟩ g s h; exact (hI _ _ _).mp h
  · rintro l got ev c' W s ⟨-, gone, k, k1, rfl, rfl⟩ h
    exact hk gone k W s k1 h
end

/-! ## 받는 퓨처 -/

section
variable {mk : FLed → Λ}

/-- **기다리지 않는 `future.read`** -/
theorem fut_readA (ho : CfOk K cf) (hW : Run K cf d m t { rs with cs := fIn mk ft R .idle none o e :: rest } W s) (ht : r.task = t) (hR : R.own = true ∧ R.pm = false)
    (hS : ∀ calls, FiL E.C (cf.sts d calls) mk o e) (hpl : ∀ t', ft = some t' → PlainTs [t'] = true) (h0 : E.mi.MEMS[0]? = some 0) (hbq : ValType.beqOpt ft ft = true) (hcc : cc.cx.async_ = true) (hh : (j, o) ∈ rs.hs)
    (hb : GbOk E.mi ft { cc.cx with direction := .lower } ptr s) (hM : ∀ got, m got s → m1 (upd got e []) s)
    (hD : ∀ got v, FitO ft v → Xf K (.host [v] 0 1) (.guest ft cc { cc.cx with direction := .lower } ptr 0 1) v (fun s => m1 (upd got e []) s) (fun s => m1 (upd got e [v]) s))
    (hm : ∀ xs g s, m1 (upd g e xs) s → m2 xs g s) (hg : Gds K cf d m1 rs.pr rest) (hg2 : ∀ xs, Gds K cf d (m2 xs) rs.pr rest)
    (hbl : ∀ W s, Run K cf d m1 t { rs with cs := fIn mk ft R (.busy (.guest ft cc { cc.cx with direction := .lower } ptr 0 1) false) none o e :: rest } W s → Q0 [(.i32, BLOCKED)] r W s)
    (hk : ∀ v W s, FitO ft v → Run K cf d (m2 [v]) t { rs with cs := fIn mk ft R .fin (some v) o e :: rest } W s → Q0 [(.i32, 0)] r W s)
    (hk' : ∀ W s, Run K cf d (m2 []) t { rs with cs := fIn mk ft R .fin none o e :: rest } W s → Q0 [(.i32, 1)] r W s) :
    CopyOk E K (Inv K cf) cn false true ft cc [(a1, j), (a2, ptr)] r W s Q0 := by
  refine run_copyA (m1 := m1) (m2 := m2) ho hW ht hcc (fun hd hhd => fIn_read h0 hbq hR.1 (.inr hcc) (hhd _ hh) hb hM hD) (fIn_tk hR.1) (fun l got ev c' _ g s h => hm _ g s h)
    (.cons (fun _ _ => good_fIn hS hpl (.inl hR) (by rintro _ _ ⟨⟩; exact hD)) hg) (fInX_good hS hpl hR hg2) hbl ?_
  rintro l got ev c' W s (⟨v, hf, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨h, -⟩) h'
  · exact hk v W s hf h'
  · exact hk' W s h'
  · cases h

/-- **퓨처 읽기의 사건을 받는다**: 값(0), 바깥이 닫았다(1), 취소했다(2) -/
theorem fut_takeR {cx : Opts} {cl : Bool} (hW : Run K cf d m1 t { rs with cs := fIn mk ft R (.busy (.guest ft cc cx ptr 0 1) cl) none o e :: rest } W s) (hR : R.own = true ∧ R.pm = false)
    (hS : ∀ calls, FiL E.C (cf.sts d calls) mk o e) (hpl : ∀ t', ft = some t' → PlainTs [t'] = true) (hm : ∀ xs g s, m1 (upd g e xs) s → m2 xs g s) (hg2 : ∀ xs, Gds K cf d (m2 xs) rs.pr rest)
    {T : Prop} {tk : Nat → Prop} {Q1 : Nat × Nat × Nat → HV → Prop}
    (hk : ∀ v V, FitO ft v → Run K cf d (m2 [v]) t { rs with cs := fIn mk ft R .fin (some v) o e :: rest } { W with V := V } s → Q1 (EventCode.FUTURE_READ, R.ix.getD 0, 0) V)
    (hk1 : ∀ V, Run K cf d (m2 []) t { rs with cs := fIn mk ft R .fin none o e :: rest } { W with V := V } s → Q1 (EventCode.FUTURE_READ, R.ix.getD 0, 1) V)
    (hk2 : cl = true → ∀ V, Run K cf d (m2 []) t { rs with cs := fIn mk ft R .idle none o e :: rest } { W with V := V } s → Q1 (EventCode.FUTURE_READ, R.ix.getD 0, 2) V) : TakeEv W.V T tk o Q1 := by
  refine run_take (c1 := fIn mk ft R (.busy (.guest ft cc cx ptr 0 1) cl) none o e) (m2 := m2) hW (fIn_tk hR.1) (fun l got ev c' _ g s h => hm _ g s h) (fInX_good hS hpl hR hg2) ?_
  rintro l got ev c' V (⟨v, hf, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨h, rfl, rfl, rfl⟩) h'
  · exact hk v V hf h'
  · exact hk1 V h'
  · exact hk2 h V h'

/-- **`future.cancel-read`를 부르고 기다린다** -/
theorem fut_cancelR [Inhabited U] {cx : Opts} (ho : CfOk K cf) (hW : Run K cf d m1 t { rs with cs := fIn mk ft R (.busy (.guest ft cc cx ptr 0 1) false) none o e :: rest } W s) (ht : r.task = t) (hr : r.me = none) (hso : r.solo = true) (has : r.ex.ft.async_ = true)
    (hR : R.own = true ∧ R.pm = false ∧ R.sw = false ∧ R.ws = none) (hS : ∀ calls, FiL E.C (cf.sts d calls) mk o e) (hpl : ∀ t', ft = some t' → PlainTs [t'] = true) (hbq : ValType.beqOpt ft ft = true) (hh : (j, o) ∈ rs.hs)
    (hD : ∀ got v, FitO ft v → Xf K (.host [v] 0 1) (.guest ft cc cx ptr 0 1) v (fun s => m1 (upd got e []) s) (fun s => m1 (upd got e [v]) s))
    (hm : ∀ xs g s, m1 (upd g e xs) s → m2 xs g s) (hg : Gds K cf d m1 rs.pr rest) (hg2 : ∀ xs, Gds K cf d (m2 xs) rs.pr rest)
    (hk : ∀ v W s, FitO ft v → Run K cf d (m2 [v]) t { rs with cs := fIn mk ft R .fin (some v) o e :: rest } W s → Q0 [(.i32, 0)] r W s)
    (hk1 : ∀ W s, Run K cf d (m2 []) t { rs with cs := fIn mk ft R .fin none o e :: rest } W s → Q0 [(.i32, 1)] r W s)
    (hk2 : ∀ W s, Run K cf d (m2 []) t { rs with cs := fIn mk ft R .idle none o e :: rest } W s → Q0 [(.i32, 2)] r W s) :
    CancelOk E K (Inv K cf) cn false true ft false [(a1, j)] r W s Q0 := by
  obtain ⟨r1, r2, r3, r4⟩ := hR
  have gd : ∀ R' : Rd, R'.own = true ∧ R'.pm = false → ∀ rs : Rs Λ X, Good K cf d m1 rs (fIn mk ft R' (.busy (.guest ft cc cx ptr 0 1) true) none o e) := fun R' h rs => good_fIn hS hpl (.inl h) (by rintro _ _ ⟨⟩; exact hD)
  refine run_cancel (c1 := fIn mk ft R (.busy (.guest ft cc cx ptr 0 1) true) none o e) (cw := fIn mk ft { R with sw := true } (.busy (.guest ft cc cx ptr 0 1) true) none o e) (m1 := m1) (m2 := m2) ho hW ht hr hso has
    (fun hd hhd => fIn_cancel hbq r1 r3 (.inl r4) (hhd _ hh)) (fIn_tk r1) (fIn_slp r3) (fun l got ev c' _ g s h => hm _ g s h)
    (.cons (fun rs _ => gd R ⟨r1, r2⟩ rs) hg) (gd { R with sw := true } ⟨r1, r2⟩ _) (fInX_good hS hpl ⟨r1, r2⟩ hg2) ?_
  rintro l got ev c' W s (⟨v, hf, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨h, rfl, rfl, rfl⟩) h'
  · exact hk v W s hf h'
  · exact hk1 W s h'
  · exact hk2 W s h'

/-- **기다리지 않는 `future.cancel-read`** -/
theorem fut_cancelRA {cx : Opts} (ho : CfOk K cf) (hW : Run K cf d m1 t { rs with cs := fIn mk ft R (.busy (.guest ft cc cx ptr 0 1) false) none o e :: rest } W s) (ht : r.task = t)
    (hR : R.own = true ∧ R.pm = false ∧ R.sw = false) (hS : ∀ calls, FiL E.C (cf.sts d calls) mk o e) (hpl : ∀ t', ft = some t' → PlainTs [t'] = true) (hbq : ValType.beqOpt ft ft = true) (hh : (j, o) ∈ rs.hs)
    (hD : ∀ got v, FitO ft v → Xf K (.host [v] 0 1) (.guest ft cc cx ptr 0 1) v (fun s => m1 (upd got e []) s) (fun s => m1 (upd got e [v]) s))
    (hm : ∀ xs g s, m1 (upd g e xs) s → m2 xs g s) (hg : Gds K cf d m1 rs.pr rest) (hg2 : ∀ xs, Gds K cf d (m2 xs) rs.pr rest)
    (hb : ∀ W s, Run K cf d m1 t { rs with cs := fIn mk ft R (.busy (.guest ft cc cx ptr 0 1) true) none o e :: rest } W s → Q0 [(.i32, BLOCKED)] r W s)
    (hk : ∀ v W s, FitO ft v → Run K cf d (m2 [v]) t { rs with cs := fIn mk ft R .fin (some v) o e :: rest } W s → Q0 [(.i32, 0)] r W s)
    (hk1 : ∀ W s, Run K cf d (m2 []) t { rs with cs := fIn mk ft R .fin none o e :: rest } W s → Q0 [(.i32, 1)] r W s)
    (hk2 : ∀ W s, Run K cf d (m2 []) t { rs with cs := fIn mk ft R .idle none o e :: rest } W s → Q0 [(.i32, 2)] r W s) :
    CancelOk E K (Inv K cf) cn false true ft true [(a1, j)] r W s Q0 := by
  obtain ⟨r1, r2, r3⟩ := hR
  refine run_cancelA (c1 := fIn mk ft R (.busy (.guest ft cc cx ptr 0 1) true) none o e) (m1 := m1) (m2 := m2) ho hW ht
    (fun hd hhd => fIn_cancel hbq r1 r3 (.inr rfl) (hhd _ hh)) (fIn_tk r1) (fun l got ev c' _ g s h => hm _ g s h)
    (.cons (fun rs _ => good_fIn hS hpl (.inl ⟨r1, r2⟩) (by rintro _ _ ⟨⟩; exact hD)) hg) (fInX_good hS hpl ⟨r1, r2⟩ hg2) hb ?_
  rintro l got ev c' W s (⟨v, hf, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨h, rfl, rfl, rfl⟩) h'
  · exact hk v W s hf h'
  · exact hk1 W s h'
  · exact hk2 W s h'
end

/-! ## 내보내는 퓨처 -/

section
variable {mk : HF P → Λ} {nd : List (Nat × (Option Λ → Prop))} {J : (Nat → Option Λ) → Prop} {al : P → Val → Prop} {p : P} {mi : Option Nat} {v : Val}

/-- **기다리지 않는 `future.write`** -/
theorem fut_writeA (ho : CfOk K cf) (hJ : ∀ f, (∀ p ∈ nd, p.2 (f p.1)) → J f) (hW : Run K cf d m t { rs with cs := fOut mk ft R p mi .idle none g h nd :: rest } W s) (ht : r.task = t) (hR : R.own = true)
    (hS : ∀ calls, FoL E.C al (cf.sts d calls) mk J) (hO : ∀ l0, cf.Own (some (mk l0))) (h0 : E.mi.MEMS[0]? = some 0) (hbq : ValType.beqOpt ft ft = true) (hcc : cc.cx.async_ = true) (hh : (j, g) ∈ rs.hs)
    (hb : GbOk E.mi ft { cc.cx with direction := .lift } ptr s) (hM : ∀ got, m got s → m1 got s) (hI : Ind m1 h) (hL : ∀ got, Xf K (.guest ft cc { cc.cx with direction := .lift } ptr 0 1) (.host [] 0 1) v (m1 got) (m1 got)) (hal : al p v) (hg : Gds K cf d m1 rs.pr rest)
    (hbl : ∀ W s, Run K cf d m1 t { rs with cs := fOut mk ft R p mi (.busy (.guest ft cc { cc.cx with direction := .lift } ptr 0 1) false) (some v) g h nd :: rest } W s → Q0 [(.i32, BLOCKED)] r W s)
    (hk : ∀ (gone : Bool) W s, Run K cf d m1 t { rs with cs := fOut mk ft R p mi .fin (if gone then none else some v) g h nd :: rest } W s → Q0 [(.i32, if gone then 1 else 0)] r W s) :
    CopyOk E K (Inv K cf) cn false false ft cc [(a1, j), (a2, ptr)] r W s Q0 := by
  refine run_copyA (m1 := m1) (m2 := fun _ => m1) ho hW ht hcc (fun hd hhd => fOut_write h0 hbq (.inr hcc) (hhd _ hh) hb hM hL) fOut_tk ?_
    (.cons (fun _ _ => good_fOut hJ hS hO hR (by rintro _ ⟨⟩; exact hal) (by rintro _ _ ⟨⟩; exact ⟨v, rfl, hL⟩)) hg) (fOutX_good hJ hS hO hR hal hg) hbl ?_
  · rintro l got ev c' ⟨rfl, -⟩ g s h; exact (hI _ _ _).mp h
  · rintro l got ev c' W s ⟨-, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h, -⟩)⟩ h'
    · exact hk false W s h'
    · exact hk true W s h'
    · cases h

/-- **퓨처 쓰기의 사건을 받는다**: 건너갔다(0), 바깥이 버렸다(1), 취소했다(2) -/
theorem fut_takeW {cl : Bool} (hJ : ∀ f, (∀ p ∈ nd, p.2 (f p.1)) → J f) (hW : Run K cf d m1 t { rs with cs := fOut mk ft R p mi (.busy bb cl) (some v) g h nd :: rest } W s) (hR : R.own = true)
    (hS : ∀ calls, FoL E.C al (cf.sts d calls) mk J) (hO : ∀ l0, cf.Own (some (mk l0))) (hal : al p v) (hI : Ind m1 h) (hg : Gds K cf d m1 rs.pr rest) {T : Prop} {tk : Nat → Prop} {Q1 : Nat × Nat × Nat → HV → Prop}
    (hk : ∀ (gone : Bool) V, Run K cf d m1 t { rs with cs := fOut mk ft R p mi .fin (if gone then none else some v) g h nd :: rest } { W with V := V } s → Q1 (EventCode.FUTURE_WRITE, R.ix.getD 0, if gone then 1 else 0) V)
    (hk2 : cl = true → ∀ V, Run K cf d m1 t { rs with cs := fOut mk ft R p mi .idle none g h nd :: rest } { W with V := V } s → Q1 (EventCode.FUTURE_WRITE, R.ix.getD 0, 2) V) : TakeEv W.V T tk g Q1 := by
  refine run_take (c1 := fOut mk ft R p mi (.busy bb cl) (some v) g h nd) (m2 := fun _ => m1) hW fOut_tk ?_ (fOutX_good hJ hS hO hR hal hg) ?_
  · rintro l got ev c' ⟨rfl, -⟩ g s h; exact (hI _ _ _).mp h
  · rintro l got ev c' V ⟨-, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h, rfl, rfl⟩)⟩ h'
    · exact hk false V h'
    · exact hk true V h'
    · exact hk2 h V h'

/-- **`future.cancel-write`를 부르고 기다린다** -/
theorem fut_cancelW [Inhabited U] (ho : CfOk K cf) (hJ : ∀ f, (∀ p ∈ nd, p.2 (f p.1)) → J f) (hW : Run K cf d m1 t { rs with cs := fOut mk ft R p mi (.busy bb false) (some v) g h nd :: rest } W s) (ht : r.task = t) (hr : r.me = none) (hso : r.solo = true) (has : r.ex.ft.async_ = true)
    (hR : R.own = true ∧ R.sw = false ∧ R.ws = none) (hS : ∀ calls, FoL E.C al (cf.sts d calls) mk J) (hO : ∀ l0, cf.Own (some (mk l0))) (hbq : ValType.beqOpt ft ft = true) (hh : (j, g) ∈ rs.hs)
    (hI : Ind m1 h) (hL : ∀ got, Xf K bb (.host [] 0 1) v (m1 got) (m1 got)) (hal : al p v) (hg : Gds K cf d m1 rs.pr rest)
    (hk : ∀ (gone : Bool) W s, Run K cf d m1 t { rs with cs := fOut mk ft R p mi .fin (if gone then none else some v) g h nd :: rest } W s → Q0 [(.i32, if gone then 1 else 0)] r W s)
    (hk2 : ∀ W s, Run K cf d m1 t { rs with cs := fOut mk ft R p mi .idle none g h nd :: rest } W s → Q0 [(.i32, 2)] r W s) :
    CancelOk E K (Inv K cf) cn false false ft false [(a1, j)] r W s Q0 := by
  obtain ⟨r1, r2, r3⟩ := hR
  have gd : ∀ R' : Rd, R'.own = true → ∀ rs : Rs Λ X, Good K cf d m1 rs (fOut mk ft R' p mi (.busy bb true) (some v) g h nd) := fun R' h rs => good_fOut hJ hS hO h (by rintro _ ⟨⟩; exact hal) (by rintro _ _ ⟨⟩; exact ⟨v, rfl, hL⟩)
  refine run_cancel (c1 := fOut mk ft R p mi (.busy bb true) (some v) g h nd) (cw := fOut mk ft { R with sw := true } p mi (.busy bb true) (some v) g h nd) (m1 := m1) (m2 := fun _ => m1) ho hW ht hr hso has
    (fun hd hhd => fOut_cancel hbq r2 (.inl r3) (hhd _ hh)) fOut_tk (fOut_slp r2) ?_ (.cons (fun rs _ => gd R r1 rs) hg) (gd { R with sw := true } r1 _) (fOutX_good hJ hS hO r1 hal hg) ?_
  · rintro l got ev c' ⟨rfl, -⟩ g s h; exact (hI _ _ _).mp h
  · rintro l got ev c' W s ⟨-, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h, rfl, rfl⟩)⟩ h'
    · exact hk false W s h'
    · exact hk true W s h'
    · exact hk2 W s h'

/-- **기다리지 않는 `future.cancel-write`** -/
theorem fut_cancelWA (ho : CfOk K cf) (hJ : ∀ f, (∀ p ∈ nd, p.2 (f p.1)) → J f) (hW : Run K cf d m1 t { rs with cs := fOut mk ft R p mi (.busy bb false) (some v) g h nd :: rest } W s) (ht : r.task = t)
    (hR : R.own = true ∧ R.sw = false) (hS : ∀ calls, FoL E.C al (cf.sts d calls) mk J) (hO : ∀ l0, cf.Own (some (mk l0))) (hbq : ValType.beqOpt ft ft = true) (hh : (j, g) ∈ rs.hs)
    (hI : Ind m1 h) (hL : ∀ got, Xf K bb (.host [] 0 1) v (m1 got) (m1 got)) (hal : al p v) (hg : Gds K cf d m1 rs.pr rest)
    (hb : ∀ W s, Run K cf d m1 t { rs with cs := fOut mk ft R p mi (.busy bb true) (some v) g h nd :: rest } W s → Q0 [(.i32, BLOCKED)] r W s)
    (hk : ∀ (gone : Bool) W s, Run K cf d m1 t { rs with cs := fOut mk ft R p mi .fin (if gone then none else some v) g h nd :: rest } W s → Q0 [(.i32, if gone then 1 else 0)] r W s)
    (hk2 : ∀ W s, Run K cf d m1 t { rs with cs := fOut mk ft R p mi .idle none g h nd :: rest } W s → Q0 [(.i32, 2)] r W s) :
    CancelOk E K (Inv K cf) cn false false ft true [(a1, j)] r W s Q0 := by
  refine run_cancelA (c1 := fOut mk ft R p mi (.busy bb true) (some v) g h nd) (m1 := m1) (m2 := fun _ => m1) ho hW ht
    (fun hd hhd => fOut_cancel hbq hR.2 (.inr rfl) (hhd _ hh)) fOut_tk ?_ (.cons (fun rs _ => good_fOut hJ hS hO hR.1 (by rintro _ ⟨⟩; exact hal) (by rintro _ _ ⟨⟩; exact ⟨v, rfl, hL⟩)) hg) (fOutX_good hJ hS hO hR.1 hal hg) hb ?_
  · rintro l got ev c' ⟨rfl, -⟩ g s h; exact (hI _ _ _).mp h
  · rintro l got ev c' W s ⟨-, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h, rfl, rfl⟩)⟩ h'
    · exact hk false W s h'
    · exact hk true W s h'
    · exact hk2 W s h'
end
end

/-! ## 묶음에 넣고 빼기

`run_join`, `run_unjoin`의 `hS`로 쓴다. -/

section
variable {Λ P : Type} {R : Rd} {o e g h : Nat} {ft : Option ValType} {ty : ValType} {w : Option Nat}

/-- 끝 `x`의 묶음을 `w`로 바꾼 것 -/
def End.toSet (x : End) (w : Option Nat) : End := { x with w := { x.w with wset := w } }

theorem _root_.Jeongbon.Assemble.React.FS.ws {t : Option ValType} {rd : Bool} {F : Rd} {oth : Nat} {ph : Ph} {gone : Bool} {z : Option Val} {x : End} (h : FS t rd F oth ph gone z x) : x.w.wset = F.ws ∧ x.w.hasSyncWaiter = F.sw ∧ FS t rd { F with ws := w } oth ph gone z (End.toSet x w) := by
  cases h with
  | idle => exact ⟨rfl, rfl, .idle⟩
  | shut => exact ⟨rfl, rfl, .shut⟩
  | wait => exact ⟨rfl, rfl, .wait⟩
  | stop h1 h2 => exact ⟨rfl, rfl, .stop h1 h2⟩
  | sent => exact ⟨rfl, rfl, .sent⟩
  | fin => exact ⟨rfl, rfl, .fin⟩
  | over => exact ⟨rfl, rfl, .over⟩

theorem fIn_ws {mk : FLed → Λ} {pa : Ph} {rcv : Option Val} {l got x y} (h : (fIn mk ft R pa rcv o e).S l got x y) : x.w.wset = R.ws ∧ x.w.hasSyncWaiter = R.sw ∧ (fIn mk ft { R with ws := w } pa rcv o e).S l got (End.toSet x w) y := by
  obtain ⟨l0, z, h1, h0, h2, h3, h4, h5⟩ := h
  exact ⟨h4.ws (w := w) |>.1, h4.ws (w := w) |>.2.1, l0, z, h1, h0, h2, h3, h4.ws.2.2, h5⟩

theorem fOut_ws {mk : HF P → Λ} {p : P} {mi : Option Nat} {pa : Ph} {snt : Option Val} {nd : List (Nat × (Option Λ → Prop))} {l got x y} (hS : (fOut mk ft R p mi pa snt g h nd).S l got x y) :
    x.w.wset = R.ws ∧ x.w.hasSyncWaiter = R.sw ∧ (fOut mk ft { R with ws := w } p mi pa snt g h nd).S l got (End.toSet x w) y := by
  obtain ⟨h0, l0, z, gone, hl, h1, h2, h3⟩ := hS
  exact ⟨h1.ws (w := w) |>.1, h1.ws (w := w) |>.2.1, h0, l0, z, gone, hl, h1.ws.2.2, h2, h3⟩

theorem sIn_ws {mk : Led → Λ} {bf : Option Buf} {rcv : List Val} {l got x y} (hS : (sIn mk ty R bf rcv o e).S l got x y) : x.w.wset = R.ws ∧ x.w.hasSyncWaiter = R.sw ∧ (sIn mk ty { R with ws := w } bf rcv o e).S l got (End.toSet x w) y := by
  obtain ⟨l0, h1, h2, h3⟩ := hS
  have : x.w.wset = R.ws ∧ x.w.hasSyncWaiter = R.sw ∧ RdS ty { R with ws := w } e bf (End.toSet x w) l0 got := by
    cases h3 with
    | idle a b => exact ⟨rfl, rfl, .idle a b⟩
    | shut a b => exact ⟨rfl, rfl, .shut a b⟩
    | done a b => exact ⟨rfl, rfl, .done a b⟩
    | wait a b c => exact ⟨rfl, rfl, .wait a b c⟩
    | told a b c d => exact ⟨rfl, rfl, .told a b c d⟩
  exact ⟨this.1, this.2.1, l0, h1, h2, this.2.2⟩

theorem sOut_ws {mk : Hst P → Λ} {al : P → List Val → Prop} {p : P} {mi : Option Nat} {cur : Option (Buf × List Val)} {sent : List Val} {nd : List (Nat × (Option Λ → Prop))} {l got x y} (hS : (sOut mk al ty R p mi cur sent g h nd).S l got x y) :
    x.w.wset = R.ws ∧ x.w.hasSyncWaiter = R.sw ∧ (sOut mk al ty { R with ws := w } p mi cur sent g h nd).S l got (End.toSet x w) y := by
  obtain ⟨h0, gone, arr, l0, hl, h1, h2, h3⟩ := hS
  have : x.w.wset = R.ws ∧ x.w.hasSyncWaiter = R.sw ∧ GwS ty { R with ws := w } h sent cur (End.toSet x w) gone arr := by
    cases h1 with
    | idle a => exact ⟨rfl, rfl, .idle a⟩
    | shut a => exact ⟨rfl, rfl, .shut a⟩
    | done a => exact ⟨rfl, rfl, .done a⟩
    | wait a => exact ⟨rfl, rfl, .wait a⟩
    | told a b c d => exact ⟨rfl, rfl, .told a b c d⟩
  exact ⟨this.1, this.2.1, h0, gone, arr, l0, hl, this.2.2, h2, h3⟩
end
end Jeongbon.Assemble.React.Multi
