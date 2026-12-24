import LedgerEx.Fn.ledger_Mutex_lock_contended.Body
import LedgerEx.Thr

namespace LedgerEx.Fn.ledger_Mutex_lock_contended
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Logic.Conc Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib Jeongbon.Assemble

-- 정리마다 메모리를 많이 쓰므로 하나씩 한다
set_option Elab.async false

/-- 지역 변수 셋 -/
abbrev Lc (m : moduleinst) (a b c : Nat) : frame := ⟨[some (.CONST .I32 (uN.«%» a)), some (.CONST .I32 (uN.«%» b)), some (.CONST .I32 (uN.«%» c))], m⟩

theorem Lc_lt {S : store} {m a b c} (h : state.wf (.«%;%» S (Lc m a b c))) : a < 2 ^ 32 ∧ b < 2 ^ 32 ∧ c < 2 ^ 32 := by
  have hf := frame_of_wf h
  cases hf with
  | mk h1 _ =>
    exact ⟨i32_lt (h1 _ (by simp) _ rfl), i32_lt (h1 _ (by simp) _ rfl), i32_lt (h1 _ (by simp) _ rfl)⟩

/-! ## 되돌아오는 자리 넷: 첫 살피기, 맞바꾸기, 잠들기, 깨어난 뒤 살피기 -/

abbrev ao : memarg := ⟨uN.«%» 2, uN.«%» 65536⟩
abbrev i32c (n : Nat) : instr := .CONST .I32 (uN.«%» n)
abbrev get (n : Nat) : instr := .«LOCAL.GET» (uN.«%» n)
abbrev set' (n : Nat) : instr := .«LOCAL.SET» (uN.«%» n)
abbrev tee (n : Nat) : instr := .«LOCAL.TEE» (uN.«%» n)
abbrev brif (n : Nat) : instr := .BR_IF (uN.«%» n)
abbrev void : blocktype := ._RESULT none

abbrev l1 : List instr := [i32c 0, .«ATOMIC.LOAD» .I32 none x0 ao, tee 2, i32c 1, .RELOP .I32 relop_.inst0.NE, brif 1, get 1, i32c 1, .BINOP .I32 binop_.inst0.ADD, set' 0, get 1, brif 0]
abbrev l2 : List instr := [i32c 0, .«ATOMIC.LOAD» .I32 none x0 ao, tee 2, i32c 1, .RELOP .I32 relop_.inst0.NE, brif 1, get 0, .TESTOP .I32 testop_.inst0.EQZ, brif 1, .BR (uN.«%» 0)]
abbrev L2 : instr := .LOOP void ([get 1, tee 0, i32c 1, .BINOP .I32 binop_.inst0.ADD, set' 1] ++ l2)
abbrev w1 : List instr := [i32c 0, i32c 2, .CONST .I64 (uN.«%» 18446744073709551615), .«MEMORY.ATOMIC.WAIT» .I32 x0 ao, .DROP, i32c 4294967196, set' 1, L2]
abbrev x1 : List instr := [i32c 0, i32c 2, .«ATOMIC.RMW» .I32 none .XCHG x0 ao, .TESTOP .I32 testop_.inst0.EQZ, brif 2]
abbrev W : instr := .LOOP void (.BLOCK void ([get 2, i32c 2, .RELOP .I32 relop_.inst0.EQ, brif 0] ++ x1) :: w1)
abbrev c2 : List instr := [i32c 0, i32c 0, i32c 1, .«ATOMIC.CMPXCHG» .I32 none x0 ao, tee 2, .TESTOP .I32 testop_.inst0.EQZ, brif 1]
abbrev c1 : List instr := get 2 :: brif 0 :: c2
abbrev inLoop (l : List instr) : List instr := [.«LABEL_%{%}%» 0 [] [.«LABEL_%{%}%» 0 [] [.«LABEL_%{%}%» 0 [W] l]]]

def s1 : List instr := [.«LABEL_%{%}%» 0 [] [.«LABEL_%{%}%» 0 [] [.«LABEL_%{%}%» 0 [.LOOP void ([get 0, set' 1] ++ l1)] l1], .BLOCK void [.BLOCK void c1, W]]]
def sw : List instr := inLoop (.«LABEL_%{%}%» 0 [] x1 :: w1)
def cs : List instr := [.«LABEL_%{%}%» 0 [] [.«LABEL_%{%}%» 0 [] [.«LABEL_%{%}%» 0 [] c2, W]]]
def wt : List instr := inLoop w1
def s2 : List instr := inLoop [.«LABEL_%{%}%» 0 [L2] l2]

/-- 자리들의 조건. `d`: 진 빚 -/
def G (m : moduleinst) (Fs : List funcinst) (S : store) (d : List Nat) (S' : store) (f' : frame) (b' : List instr) : Prop :=
  Env m Fs S' ∧ Virt S S' ∧ SameOut D0 y0 S S' ∧ ∃ a b c, f' = Lc m a b c ∧ ((b' = s1 ∧ d = []) ∨ b' = sw ∨ (b' = wt ∧ d = []) ∨ b' = s2)

theorem so0 {S S' : store} (h : SameOut (fun _ => false) y0 S S') : SameOut D0 y0 S S' := fun a k _ h2 => h a k rfl h2
theorem so_tr {S S' S'' : store} (h : SameOut D0 y0 S S') (h' : SameOut D0 y0 S' S'') : SameOut D0 y0 S S'' := h.comp h' fun _ h => h

/-- 자리의 이름을 푼다 (루프 안의 원자 명령이 보이게) -/
macro "unf" : tactic => `(tactic| simp only [s1, sw, wt, cs, c2, s2, inLoop, l1, l2, L2, w1, x1, W, c1, ao, i32c, get, set', tee, brif, void, List.cons_append, List.nil_append])

/-- 자리에 닿았다 -/
macro "at_G" : tactic => `(tactic| exact ⟨by first | assumption | wpe_side, by assumption, by assumption, by assumption, _, _, _, rfl,
  by first | exact .inl ⟨rfl, rfl⟩ | exact .inr (.inl rfl) | exact .inr (.inr (.inl ⟨rfl, rfl⟩)) | exact .inr (.inr (.inr rfl))⟩)

/-- 기다리는 동안 변하지 않는 것들 -/
structure W0 (I : Impl) (K : Nat → Meaning (GG ledger.A Unit)) (busy : Bz) (cb dq : Nat) (m : moduleinst) (Fs : List funcinst) (kp : Prop)
    (Φ : TR ledger.A Unit → state → List instr → Prop) (r : TR ledger.A Unit) (S : store) (f0 : frame) (E : Cx) (κ : Cls) : Prop where
  L : Lock0 K busy m
  hE : Fits E dq ledger.depth
  hd : 1 ≤ dq
  hf0 : frame.wf f0
  hR : Rdy r y0 D0 0 cb
  hκ : spinC ledger I kp r 0 f0 E 0 (G m Fs S) = κ
  hk : ∀ S' (s : ledger.A), Env m Fs S' → Virt S S' → SameOut D0 y0 S S' → Inv0 m s S' → TW ledger I K busy kp Φ none (r.lock D0 s 0) (.«%;%» S' f0) (plug E [])

section
variable {I : Impl} {K : Nat → Meaning (GG ledger.A Unit)} {busy : Bz} {cb dq : Nat} {m : moduleinst} {Fs : List funcinst} {kp : Prop}
  {Φ : TR ledger.A Unit → state → List instr → Prop} {r : TR ledger.A Unit} {S : store} {f0 : frame} {E : Cx} {κ : Cls}

/-- 자리 `l`에서 끝까지 간다 -/
abbrev At (I : Impl) (K : Nat → Meaning (GG ledger.A Unit)) (busy : Bz) (m : moduleinst) (Fs : List funcinst) (kp : Prop)
    (Φ : TR ledger.A Unit → state → List instr → Prop) (r : TR ledger.A Unit) (S : store) (f0 : frame) (E : Cx) (κ : Cls) (l : List instr) (d : List Nat) : Prop :=
  ∀ S1 a b c, state.wf (.«%;%» S1 (Lc m a b c)) → Env m Fs S1 → Virt S S1 → SameOut D0 y0 S S1 →
    TW ledger I K busy kp Φ (some κ) (r.owe d) (.«%;%» S1 f0) (plug E [.«FRAME_%{%}%» 0 (Lc m a b c) l])

theorem flt {d : List Nat} (hd : ∀ i ∈ d, i = 0) : d.filter (· ≠ 0) = [] := by
  rw [List.filter_eq_nil_iff]; intro i hi; simp [hd i hi]

theorem own0 (h : r.debt = []) : r.owe [] = r := by rw [← h]; rfl

theorem lk {d : List Nat} (h : r.debt = []) (s : ledger.A) (hd : ∀ i ∈ d, i = 0) : ((r.owe d).lock D0 s 0).owe (d.filter (· ≠ 0)) = r.lock D0 s 0 := by
  rw [flt hd]; show (r.owe []).lock D0 s 0 = _; rw [own0 h]

theorem pay2 {d : List Nat} (hd : ∀ i ∈ d, i = 0) : (r.owe d).owe ((r.owe d).debt.filter (· ≠ 0)) = r.owe [] := by
  show r.owe (d.filter (· ≠ 0)) = _; rw [flt hd]

/-- 자리로 돌아가기 -/
theorem back (h : W0 I K busy cb dq m Fs kp Φ r S f0 E κ) (d : List Nat) (S1 : store) (f1 : frame) (b1 : List instr) (hd0 : ∀ i ∈ d, i = 0) (hf1 : frame.wf f1)
    (h1 : sdepth b1 + 1 ≤ dq)
    (hb : WPA I (Rd ledger kp r (some ⟨0, fun _ _ _ => False⟩) S1 dq).down (fun z b => state.wf z ∧ G m Fs S d («$sof» z) («$fof» z) b) (.«%;%» S1 f1) b1) :
    Nx ledger I K busy kp Φ 0 (some κ) (r.owe d) (.«%;%» S1 f0) (plug E [.«FRAME_%{%}%» 0 f1 b1]) := by
  rw [← h.hκ]
  exact nx_back h.hE h.hf0 hf1 h1 hd0 hb

set_option maxHeartbeats 0 in
/-- 맞바꾸기 자리 -/
theorem swap (h : W0 I K busy cb dq m Fs kp Φ r S f0 E κ) {d : List Nat} (hd0 : ∀ i ∈ d, i = 0) : At I K busy m Fs kp Φ r S f0 E κ sw d := by
  obtain ⟨L, hE, hd, hf0, hR, hκ, hk⟩ := id h
  obtain ⟨hkn, πy, πs, πD, hho, htok, hdb⟩ := id hR
  have hκι : κ.ι = 0 := by rw [← hκ]; rfl
  intro S1 a b c hz1 hE1 hV1 hO1
  obtain ⟨-, hmem, hsh1, hlen1, -⟩ := id hE1
  obtain ⟨ha, hb, hc⟩ := Lc_lt hz1
  unf
  tw_atom L
  case got =>
    intro _ S2 s hz2 hV hO _ _ hinv
    rw [pay_pos trivial, show ((r.owe d).lock D0 s 0).debt = d from rfl, lk hdb s hd0]
    tw_go
    tw_end
    exact hk S2 s (hE1.virt hV (store_of_wf hz2)) (virt_trans hV1 hV) (so_tr hO1 hO) hinv
  case held =>
    intro S2 w hw0 hwl hz2 hV hO _ _
    have g := hE1.virt hV (store_of_wf hz2)
    have gV := virt_trans hV1 hV
    have gO := so_tr hO1 (so0 hO)
    refine ⟨by decide, fun _ => trivial, ?_⟩
    rw [pay_pos trivial, pay2 hd0]
    refine back h [] S2 _ _ (by simp) (frame_of_wf hz2) (by simp [sdepth] <;> omega) ?_
    tw_open
    wpe
    all_goals at_G

set_option maxHeartbeats 0 in
/-- 깨어난 뒤 살피는 자리 -/
theorem load2 (h : W0 I K busy cb dq m Fs kp Φ r S f0 E κ) {d : List Nat} (hd0 : ∀ i ∈ d, i = 0) : At I K busy m Fs kp Φ r S f0 E κ s2 d := by
  obtain ⟨L, hE, hd, hf0, hR, hκ, hk⟩ := id h
  obtain ⟨hkn, πy, πs, πD, hho, htok, hdb⟩ := id hR
  have hκι : κ.ι = 0 := by rw [← hκ]; rfl
  intro S1 a b c hz1 hE1 hV1 hO1
  obtain ⟨-, hmem, hsh1, hlen1, -⟩ := id hE1
  obtain ⟨ha, hb, hc⟩ := Lc_lt hz1
  unf
  tw_atom L
  case zero =>
    intro _ S2 hz2 hV hO _ _
    have g := hE1.virt hV (store_of_wf hz2)
    have gV := virt_trans hV1 hV
    tw_go
    tw_land
    exact swap h hd0 S2 _ _ _ (by first | assumption | wpe_side) g gV (so_tr hO1 hO)
  case held =>
    intro S2 w hw0 hwl hz2 hV hO _ _
    refine ⟨hw0, id, ?_⟩
    have g := hE1.virt hV (store_of_wf hz2)
    have gV := virt_trans hV1 hV
    have gO : SameOut D0 y0 S S2 := so_tr hO1 (so0 hO)
    by_cases h2 : w = 2
    · subst h2
      rw [pay_pos rfl, pay2 hd0]
      refine back h [] S2 _ _ (by simp) (frame_of_wf hz2) (by simp [sdepth] <;> omega) ?_
      tw_open
      wpe
      all_goals at_G
    · rw [pay_neg h2]
      refine back h d S2 _ _ hd0 (frame_of_wf hz2) (by simp [sdepth] <;> omega) ?_
      by_cases h1 : w = 1
      · subst h1
        tw_open
        wpe
        all_goals at_G
      · tw_open
        wpe
        all_goals at_G

set_option maxHeartbeats 0 in
/-- 잠드는 자리 -/
theorem wait (h : W0 I K busy cb dq m Fs kp Φ r S f0 E κ) : At I K busy m Fs kp Φ r S f0 E κ wt [] := by
  obtain ⟨L, hE, hd, hf0, hR, hκ, hk⟩ := id h
  obtain ⟨hkn, πy, πs, πD, hho, htok, hdb⟩ := id hR
  have hκι : κ.ι = 0 := by rw [← hκ]; rfl
  intro S1 a b c hz1 hE1 hV1 hO1
  obtain ⟨-, hmem, hsh1, hlen1, -⟩ := id hE1
  obtain ⟨ha, hb, hc⟩ := Lc_lt hz1
  rw [own0 hdb]
  unf
  tw_wait L
  case ne =>
    tw_go
    tw_land
    rw [← own0 hdb]
    exact load2 h (d := []) (by simp) S1 _ _ _ (by first | assumption | wpe_side) hE1 hV1 hO1
  case woke =>
    tw_go
    tw_land
    exact load2 h (d := [0]) (by simp) S1 _ _ _ (by first | assumption | wpe_side) hE1 hV1 hO1

set_option maxHeartbeats 0 in
/-- 0을 본 뒤의 비교 교환 -/
theorem cas (h : W0 I K busy cb dq m Fs kp Φ r S f0 E κ) (S1 : store) (a b : Nat) (hz1 : state.wf (.«%;%» S1 (Lc m a b 0))) (hE1 : Env m Fs S1) (hV1 : Virt S S1) (hO1 : SameOut D0 y0 S S1) :
    TW ledger I K busy kp Φ (some κ) (r.owe []) (.«%;%» S1 f0) (plug E [.«FRAME_%{%}%» 0 (Lc m a b 0) cs]) := by
  obtain ⟨L, hE, hd, hf0, hR, hκ, hk⟩ := id h
  obtain ⟨hkn, πy, πs, πD, hho, htok, hdb⟩ := id hR
  have hκι : κ.ι = 0 := by rw [← hκ]; rfl
  obtain ⟨-, hmem, hsh1, hlen1, -⟩ := id hE1
  obtain ⟨ha, hb, hc⟩ := Lc_lt hz1
  unf
  tw_atom L
  case got =>
    intro _ S3 s hz3 hV hO _ _ hinv
    simp only [↓reduceIte]
    rw [pay_neg (by decide), own0 hdb]
    tw_go
    tw_end
    exact hk S3 s (hE1.virt hV (store_of_wf hz3)) (virt_trans hV1 hV) (so_tr hO1 hO) hinv
  case held =>
    intro S3 w hw0 hwl hz3 hV hO _ _
    have g := hE1.virt hV (store_of_wf hz3)
    have gV := virt_trans hV1 hV
    have gO : SameOut D0 y0 S S3 := so_tr hO1 (so0 hO)
    simp only [hw0, ↓reduceIte]
    refine ⟨hw0, id, ?_⟩
    rw [pay_nil (show (r.owe []).debt = [] from rfl)]
    refine back h [] S3 _ _ (by simp) (frame_of_wf hz3) (by simp [sdepth] <;> omega) ?_
    by_cases h2 : w = 2
    · subst h2
      tw_open
      wpe
      all_goals at_G
    · tw_open
      wpe
      all_goals at_G

set_option maxHeartbeats 0 in
/-- 처음 살피는 자리 -/
theorem load1 (h : W0 I K busy cb dq m Fs kp Φ r S f0 E κ) : At I K busy m Fs kp Φ r S f0 E κ s1 [] := by
  obtain ⟨L, hE, hd, hf0, hR, hκ, hk⟩ := id h
  obtain ⟨hkn, πy, πs, πD, hho, htok, hdb⟩ := id hR
  have hκι : κ.ι = 0 := by rw [← hκ]; rfl
  intro S1 a b c hz1 hE1 hV1 hO1
  obtain ⟨-, hmem, hsh1, hlen1, -⟩ := id hE1
  obtain ⟨ha, hb, hc⟩ := Lc_lt hz1
  unf
  tw_atom L
  case zero =>
    intro _ S2 hz2 hV hO _ _
    have hE2 := hE1.virt hV (store_of_wf hz2)
    have hV2 := virt_trans hV1 hV
    have hO2 : SameOut D0 y0 S S2 := so_tr hO1 hO
    obtain ⟨-, -, hsh2, hlen2, -⟩ := id hE2
    tw_go
    tw_land
    exact cas h S2 _ _ (by first | assumption | wpe_side) hE2 hV2 hO2
  case held =>
    intro S2 w hw0 hwl hz2 hV hO _ _
    have g := hE1.virt hV (store_of_wf hz2)
    have gV := virt_trans hV1 hV
    have gO : SameOut D0 y0 S S2 := so_tr hO1 (so0 hO)
    refine ⟨hw0, id, ?_⟩
    rw [pay_nil (show (r.owe []).debt = [] from rfl)]
    refine back h [] S2 _ _ (by simp) (frame_of_wf hz2) (by simp [sdepth] <;> omega) ?_
    by_cases h2 : w = 2
    · subst h2
      tw_open
      wpe
      all_goals at_G
    · by_cases h1 : w = 1
      · subst h1
        tw_open
        wpe
        all_goals at_G
      · tw_open
        wpe
        all_goals at_G

end

set_option maxHeartbeats 0 in
theorem thread {I : Impl} {K busy} {cb dq : Nat} {m : moduleinst} {Fs} (ι : Ix) (hm0 : ι.mem 0 = x0) (L : Lock0 K busy m)
    {kp Φ c r} {S : store} {f0 : frame} {E : Cx} (hE : Fits E dq ledger.depth) (hd : 1 ≤ dq) (hf0 : frame.wf f0) (hz : state.wf (.«%;%» S (Lc m 0 0 0)))
    (h : lockC (Env m Fs) y0 D0 (Inv0 m) 0 cb true [] c r S fun c' r' S' vs => TW ledger I K busy kp Φ c' r' (.«%;%» S' f0) (plug E (vs.map val.to_instr))) :
    TW ledger I K busy kp Φ c r (.«%;%» S f0) (plug E [.«FRAME_%{%}%» 0 (Lc m 0 0 0) [.«LABEL_%{%}%» 0 [] (body ι)]]) := by
  obtain ⟨-, rfl, hR, hEv, hk⟩ := h
  obtain ⟨hw, hmem, hsh, hlen, hfs⟩ := id hEv
  obtain ⟨hkn, πy, πs, πD, hho, htok, hdb⟩ := id hR
  unfold body; simp only [hm0]
  tw_go
  tw_land
  refine tw_spin (G m Fs S) 0 hE hf0 (by assumption) hho (by rw [hdb]; simp) (by simp [sdepth] <;> omega) ?_ ?_
  · exact ⟨hEv, virt_refl _, fun _ _ _ _ => rfl, _, _, _, rfl, .inl ⟨rfl, hdb⟩⟩
  have h : W0 I K busy cb dq m Fs kp Φ r S f0 E _ := ⟨L, hE, hd, hf0, hR, rfl, hk⟩
  intro d S1 f1 b1 hd0 hz1 ⟨hE1, hV1, hO1, a, b, c, hf1, hh⟩
  subst hf1
  rcases hh with ⟨rfl, rfl⟩ | rfl | ⟨rfl, rfl⟩ | rfl
  · exact load1 h S1 a b c hz1 hE1 hV1 hO1
  · exact swap h hd0 S1 a b c hz1 hE1 hV1 hO1
  · exact wait h S1 a b c hz1 hE1 hV1 hO1
  · exact load2 h hd0 S1 a b c hz1 hE1 hV1 hO1

end LedgerEx.Fn.ledger_Mutex_lock_contended
