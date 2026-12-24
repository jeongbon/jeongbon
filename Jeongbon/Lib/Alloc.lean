import Jeongbon.Lib.World

/-!
# 크기 등급 할당자 코드의 계약 (무신뢰, design.md 단계 6)

`examples/cart/src/alloc.rs`를 rustc가 옮긴 본문을 정적 자리 `fb`·`ta`로 매개변수화했다. 이 할당자를 쓰는 모든
프로그램은 자기 본문이 이 코드와 같음을 `rfl`로 보이고 아래 계약을 그대로 쓴다.
-/

set_option linter.unusedSectionVars false

namespace Jeongbon.Lib
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Rules Jeongbon.Elab

def deallocCode (fb : Nat) : List instr :=
  [(.BLOCK (.«_RESULT» none) [(.«LOCAL.GET» (.«%» 1)), (.CONST .I32 (.«%» 268435456)), 
    (.RELOP .I32 (relop_.inst0.GT .U : relop_.inst0 .I32)), (.BR_IF (.«%» 0)), (.«LOCAL.GET» (.«%» 0)), (.CONST .I32 (.«%» 32)), 
    (.«LOCAL.GET» (.«%» 1)), (.CONST .I32 (.«%» 8)), (.«LOCAL.GET» (.«%» 1)), (.CONST .I32 (.«%» 8)), 
    (.RELOP .I32 (relop_.inst0.GT .U : relop_.inst0 .I32)), (.SELECT none), (.CONST .I32 (.«%» 4294967295)), (.BINOP .I32 (binop_.inst0.ADD : binop_.inst0 .I32)), 
    (.UNOP .I32 (unop_.inst0.CLZ : unop_.inst0 .I32)), (.BINOP .I32 (binop_.inst0.SUB : binop_.inst0 .I32)), (.CONST .I32 (.«%» 2)), (.BINOP .I32 (binop_.inst0.SHL : binop_.inst0 .I32)), 
    (.«LOCAL.TEE» (.«%» 1)), (.LOAD .I32 none x0 (.mk (.«%» 2) (.«%» fb))), 
    (.STORE .I32 none x0 (.mk (.«%» 2) (.«%» 0))), (.«LOCAL.GET» (.«%» 1)), (.«LOCAL.GET» (.«%» 0)), 
    (.STORE .I32 none x0 (.mk (.«%» 2) (.«%» fb)))])]

def allocCode (fb ta : Nat) : List instr :=
  [(.CONST .I32 (.«%» 0)), (.«LOCAL.SET» (.«%» 1)), 
    (.BLOCK (.«_RESULT» none) [(.BLOCK (.«_RESULT» none) [(.BLOCK (.«_RESULT» none) [(.«LOCAL.GET» (.«%» 0)), 
    (.CONST .I32 (.«%» 268435456)), (.RELOP .I32 (relop_.inst0.GT .U : relop_.inst0 .I32)), (.BR_IF (.«%» 0)), (.CONST .I32 (.«%» 32)), 
    (.«LOCAL.GET» (.«%» 0)), (.CONST .I32 (.«%» 8)), (.«LOCAL.GET» (.«%» 0)), (.CONST .I32 (.«%» 8)), 
    (.RELOP .I32 (relop_.inst0.GT .U : relop_.inst0 .I32)), (.SELECT none), (.CONST .I32 (.«%» 4294967295)), (.BINOP .I32 (binop_.inst0.ADD : binop_.inst0 .I32)), 
    (.UNOP .I32 (unop_.inst0.CLZ : unop_.inst0 .I32)), (.BINOP .I32 (binop_.inst0.SUB : binop_.inst0 .I32)), (.«LOCAL.TEE» (.«%» 2)), (.CONST .I32 (.«%» 2)), 
    (.BINOP .I32 (binop_.inst0.SHL : binop_.inst0 .I32)), (.«LOCAL.TEE» (.«%» 1)), (.LOAD .I32 none x0 (.mk (.«%» 2) (.«%» fb))), 
    (.«LOCAL.TEE» (.«%» 0)), (.BR_IF (.«%» 1)), (.CONST .I32 (.«%» 1)), (.«LOCAL.GET» (.«%» 2)), 
    (.BINOP .I32 (binop_.inst0.SHL : binop_.inst0 .I32)), (.«LOCAL.SET» (.«%» 0)), (.CONST .I32 (.«%» 0)), (.«LOCAL.SET» (.«%» 1)), 
    (.CONST .I32 (.«%» 0)), (.LOAD .I32 none x0 (.mk (.«%» 2) (.«%» ta))), (.«LOCAL.SET» (.«%» 2)), 
    (.«MEMORY.SIZE» x0), (.«LOCAL.SET» (.«%» 3)), (.BLOCK (.«_RESULT» none) [(.«LOCAL.GET» (.«%» 2)), 
    (.TESTOP .I32 (testop_.inst0.EQZ : testop_.inst0 .I32)), (.BR_IF (.«%» 0)), (.«LOCAL.GET» (.«%» 0)), (.«LOCAL.GET» (.«%» 2)), 
    (.BINOP .I32 (binop_.inst0.ADD : binop_.inst0 .I32)), (.CONST .I32 (.«%» 4294967295)), (.BINOP .I32 (binop_.inst0.ADD : binop_.inst0 .I32)), 
    (.CONST .I32 (.«%» 0)), (.«LOCAL.GET» (.«%» 0)), (.BINOP .I32 (binop_.inst0.SUB : binop_.inst0 .I32)), (.BINOP .I32 (binop_.inst0.AND : binop_.inst0 .I32)), 
    (.«LOCAL.TEE» (.«%» 2)), (.«LOCAL.GET» (.«%» 0)), (.BINOP .I32 (binop_.inst0.ADD : binop_.inst0 .I32)), (.«LOCAL.TEE» (.«%» 4)), 
    (.«LOCAL.GET» (.«%» 3)), (.CONST .I32 (.«%» 16)), (.BINOP .I32 (binop_.inst0.SHL : binop_.inst0 .I32)), (.RELOP .I32 (relop_.inst0.LE .U : relop_.inst0 .I32)), 
    (.BR_IF (.«%» 3))]), (.«LOCAL.GET» (.«%» 3)), (.«LOCAL.GET» (.«%» 0)), (.CONST .I32 (.«%» 65535)), 
    (.BINOP .I32 (binop_.inst0.ADD : binop_.inst0 .I32)), (.CONST .I32 (.«%» 16)), (.BINOP .I32 (binop_.inst0.SHR .U : binop_.inst0 .I32)), (.«LOCAL.TEE» (.«%» 2)), 
    (.BINOP .I32 (binop_.inst0.ADD : binop_.inst0 .I32)), (.CONST .I32 (.«%» 57344)), (.RELOP .I32 (relop_.inst0.GT .U : relop_.inst0 .I32)), (.BR_IF (.«%» 0)), 
    (.«LOCAL.GET» (.«%» 2)), (.«MEMORY.GROW» x0), (.CONST .I32 (.«%» 4294967295)), (.RELOP .I32 (relop_.inst0.EQ : relop_.inst0 .I32)), 
    (.BR_IF (.«%» 0)), (.CONST .I32 (.«%» 0)), (.«LOCAL.GET» (.«%» 3)), (.CONST .I32 (.«%» 16)), 
    (.BINOP .I32 (binop_.inst0.SHL : binop_.inst0 .I32)), (.«LOCAL.TEE» (.«%» 1)), (.«LOCAL.GET» (.«%» 0)), (.BINOP .I32 (binop_.inst0.ADD : binop_.inst0 .I32)), 
    (.STORE .I32 none x0 (.mk (.«%» 2) (.«%» ta)))]), (.«LOCAL.GET» (.«%» 1)), (.RETURN)]), 
    (.«LOCAL.GET» (.«%» 1)), (.CONST .I32 (.«%» fb)), (.BINOP .I32 (binop_.inst0.ADD : binop_.inst0 .I32)), (.«LOCAL.GET» (.«%» 0)), 
    (.LOAD .I32 none x0 (.mk (.«%» 2) (.«%» 0))), (.STORE .I32 none x0 (.mk (.«%» 2) (.«%» 0))), 
    (.«LOCAL.GET» (.«%» 0)), (.RETURN)]), (.CONST .I32 (.«%» 0)), (.«LOCAL.GET» (.«%» 4)), 
    (.STORE .I32 none x0 (.mk (.«%» 2) (.«%» ta))), (.«LOCAL.GET» (.«%» 2))]

/-- 정렬 내림 -/
def dn (a k : Nat) : Nat := a / 2 ^ k * 2 ^ k
theorem dn_le (a k : Nat) : dn a k ≤ a := Nat.div_mul_le_self a _
theorem dn_al (a k : Nat) : 2 ^ min k 16 ∣ dn a k :=
  Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.min_le_left ..)) (Nat.dvd_mul_left ..)
theorem lt_dn (a k : Nat) : a < dn a k + 2 ^ k := by
  have := Nat.lt_mul_div_succ a (Nat.two_pow_pos k)
  unfold dn; rw [Nat.mul_succ, Nat.mul_comm] at this; exact this

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]

/-- `32 - clz(max(n, 8) - 1)` = 등급 -/
@[wpe_peep] theorem peep_cls {n : Nat} (hn : n < 2 ^ 32) :
    «$binop_» .I32 binop_.inst0.SUB (uN.«%» 32)
      (uN.«%» (clz32 ((max n 8 + 4294967295) % 2 ^ 32))) = some [uN.«%» (cls n)] := by
  have e : (max n 8 + 4294967295) % 2 ^ 32 = max n 8 - 1 := by omega
  have h : max n 8 - 1 ≠ 0 := by omega
  have h2 : (max n 8 - 1).log2 < 32 := (Nat.log2_lt h).mpr (by omega)
  unfold clz32; rw [e, if_neg h]
  have h3 : cls n = (max n 8 - 1).log2 + 1 := by unfold cls; rw [if_neg h]
  rw [h3]
  generalize (max n 8 - 1).log2 = g at h2
  have h4 : 31 - g ≤ 32 := by omega
  have h5 : 32 - (31 - g) = g + 1 := by omega
  rw [i32_sub_le h4 (by decide), h5]

@[wpe_peep] theorem peep_shl1 {k : Nat} (hk : k < 32) :
    «$binop_» .I32 binop_.inst0.SHL (uN.«%» 1) (uN.«%» k) = some [uN.«%» (2 ^ k)] := by
  have := Nat.pow_lt_pow_right (a := 2) (by decide) hk
  rw [i32_shl, Nat.mod_eq_of_lt hk, Nat.one_mul, Nat.mod_eq_of_lt this]

@[wpe_peep] theorem peep_align {a k : Nat} (ha : a < 2 ^ 32) (hk : k < 32) :
    «$binop_» .I32 binop_.inst0.AND (uN.«%» a) (uN.«%» ((2 ^ 32 + 0 - 2 ^ k) % 2 ^ 32)) = some [uN.«%» (dn a k)] := by
  have h1 := Nat.two_pow_pos k
  have h2 := dn_le a k
  rw [i32_and, Nat.mod_eq_of_lt (show 2 ^ 32 + 0 - 2 ^ k < 2 ^ 32 by omega), Nat.add_zero, land_align k ha (by omega)]
  unfold dn at *; rw [Nat.mod_eq_of_lt (by omega)]

variable {H : HL} {m : moduleinst} {S S' : store} {L : List (Nat × Nat)} {g : Option val}

def deallocPre (H : HL) (fs : List funcinst) (m : moduleinst) (p n : Nat) (L L' : List (Nat × Nat)) (g : Option val) (S : store)
    (args : List val) : Prop :=
  args = [i32c p, i32c n] ∧ p < 2 ^ 32 ∧ n < 2 ^ 32 ∧ World H fs m S L g ∧ Takes L (p, cls n) L'
def deallocPost (H : HL) (fs : List funcinst) (m : moduleinst) (L' : List (Nat × Nat)) (g : Option val) (S : store) (_ : List val)
    (S' : store) (vs : List val) : Prop :=
  vs = [] ∧ Eff m S S' (Kept H L') ∧ World H fs m S' L' g ∧ mlen S m ≤ mlen S' m ∧ H.lo ≤ mlen S' m ∧ mlen S' m ≤ capB

set_option maxHeartbeats 0 in
theorem dealloc_ok {T : Prop} {d : Nat} (hd : 1 ≤ d ∨ T) {a : addr} {fi : funcinst} {x : idx} {t1 t2 : List valtype}
    {fs : List funcinst} {m : moduleinst} (hfa : fs[a]? = some fi) (hmod : fi.MODULE = m)
    (hF : FnFacts fi x [] (deallocCode H.fb) t1 t2 []) (h1 : t1.length = 2) (h2 : t2.length = 0) (p n : Nat)
    (L0 L : List (Nat × Nat)) (g : Option val) :
    Contract (Ft T d) a 2 0 (deallocPre H fs m p n L0 L g) (deallocPost H fs m L g) := by
  subst hmod
  refine contract_of_body' hF h1 h2 hd (fun S args h => get_funcs h.2.2.2.1 hfa) ?_
  rintro S args ⟨rfl, hp, hn, hw, hperm⟩ hz
  have hm := hw.mem
  have hA := hw.ai.perm hperm.perm
  have hc3 := cls_ge n
  have hcl := le_cls n
  obtain ⟨b1, b2, -, b3, b4⟩ := hA.nonzero (List.mem_cons_self ..)
  have h8 := two_le b3
  have hub := two_ub b4
  obtain ⟨F, hF⟩ := id hA
  have := H.h1; have := H.h2; have := hF.cap
  unfold callFrame deallocCode deallocPost i32c at *
  wpe
  · have e1 := Eff.set hm p (leb 4 (sld32 S fi.MODULE x0 (cls n * 4 + H.fb))) (by rw [leb_length]; omega)
    have e2 := Eff.set e1.mem (cls n * 4 + H.fb) (leb 4 p) (by simp only [smbytes_set, splice_length, leb_length]; omega)
    have e := e1.trans e2
    simp only [leb_length] at e
    have fin : ∀ {S'}, Eff fi.MODULE S S' (Kept H L) → AI H fi.MODULE S' L →
        sgval S' fi.MODULE x0 = g → deallocPost H fs fi.MODULE L g S [] S' [] :=
      fun e a hg => have w : World H fs fi.MODULE _ L g := ⟨e.funcs.trans hw.funcs, hg, e.mem, a⟩; ⟨rfl, e, w, e.len, w.lo, w.cap⟩
    refine (fin (e.mono ?_) (hA.push (e.mono ?_) ?_ ?_) (by simp only [sgval_smemSet]; exact hw.glob)).2
    · rintro a ⟨ha, hb⟩
      have hs : InL L a → a < p ∨ p + 2 ^ cls n ≤ a := hA.sep
      unfold Meta at ha
      rcases hb with hb | hb
      · omega
      · have := hs hb
        obtain ⟨b, hb1, hb2, hb3⟩ := hb
        have := hF.rng b.1 b.2 (.inl (List.mem_cons_of_mem _ hb1))
        omega
    · intro a; unfold slot; omega
    · rw [slot, Nat.add_comm, Nat.mul_comm, sld32_set_same (by omega) (by simp only [smbytes_set, splice_length]; omega)]
    · rw [sld32_set_disj (by simp only [smbytes_set, splice_length, leb_length]; omega) (by rw [leb_length]; omega),
        sld32_set_same (sld32_lt _ _ hz) (by omega), slot, Nat.add_comm, Nat.mul_comm]


/-! `alloc`이 끝나는 네 가지 -/

theorem Kept.lo_ne {a : Nat} (hA : AI H m S L) (h : Kept H L a) : ¬ Meta H a := h.1

theorem alloc_pop (hm : MemOk S m x0) (hA : AI H m S L) {c : Nat} (h3 : 3 ≤ c) (h28 : c ≤ 28)
    (hne : sld32 S m x0 (c * 4 + H.fb) ≠ 0) (hv : sld32 S m x0 (sld32 S m x0 (c * 4 + H.fb)) < 2 ^ 32) :
    Eff m S (smemSet S m x0 (c * 4 + H.fb) (leb 4 (sld32 S m x0 (sld32 S m x0 (c * 4 + H.fb))))) (Kept H L) ∧
    AI H m (smemSet S m x0 (c * 4 + H.fb) (leb 4 (sld32 S m x0 (sld32 S m x0 (c * 4 + H.fb)))))
      ((sld32 S m x0 (c * 4 + H.fb), c) :: L) := by
  have hl : H.lo ≤ mlen S m := by obtain ⟨F, h⟩ := hA; exact h.lo
  have := H.h1; have := H.h2
  have hs : c * 4 + H.fb = slot H c := by unfold slot; omega
  rw [hs] at hne hv ⊢
  have e := Eff.set hm (slot H c) (leb 4 (sld32 S m x0 (sld32 S m x0 (slot H c)))) (by rw [leb_length]; unfold slot; omega)
  rw [leb_length] at e
  refine ⟨e.mono ?_, hA.pop h3 h28 hne e (sld32_set_same hv (by unfold slot; omega))⟩
  rintro a ⟨ha, -⟩; unfold Meta at ha; unfold slot; omega

theorem alloc_bump (hm : MemOk S m x0) (hA : AI H m S L) {p c : Nat} (h3 : 3 ≤ c) (h28 : c ≤ 28)
    (hlo : H.lo ≤ p) (ht : sld32 S m x0 H.ta ≤ p) (hl : p + 2 ^ c ≤ mlen S m) (hal : 2 ^ min c 16 ∣ p) :
    Eff m S (smemSet S m x0 H.ta (leb 4 (p + 2 ^ c))) (Kept H L) ∧
    AI H m (smemSet S m x0 H.ta (leb 4 (p + 2 ^ c))) ((p, c) :: L) := by
  obtain ⟨hc, hl0⟩ : mlen S m ≤ capB ∧ H.lo ≤ mlen S m := by obtain ⟨F, h⟩ := hA; exact ⟨h.cap, h.lo⟩
  have := H.h1; have := H.h2
  have e := Eff.set hm H.ta (leb 4 (p + 2 ^ c)) (by rw [leb_length]; omega)
  rw [leb_length] at e
  refine ⟨e.mono ?_, hA.bump h3 h28 e (sld32_set_same (by omega) (by omega)) hlo ht (Nat.le_trans hl e.len) hal⟩
  rintro a ⟨ha, -⟩; unfold Meta at ha; omega

theorem alloc_grow (hm : MemOk S m x0) (hA : AI H m S L) {k n c : Nat} (h3 : 3 ≤ c) (h28 : c ≤ 28)
    (hk : mlen S m = 65536 * k) (hn : k + n ≤ 57344) (hs : 2 ^ c ≤ 65536 * n) :
    Eff m S (smemSet (sgrow S m x0 n) m x0 H.ta (leb 4 (k * 65536 + 2 ^ c))) (Kept H L) ∧
    AI H m (smemSet (sgrow S m x0 n) m x0 H.ta (leb 4 (k * 65536 + 2 ^ c))) ((k * 65536, c) :: L) := by
  obtain ⟨F, h⟩ := id hA
  have := H.h1; have := H.h2; have := h.lo; have := h.top
  have e := Eff.grow hm hk hn
  have hA' : AI H m (sgrow S m x0 n) L := hA.eff e fun _ _ => trivial
  have hl := smbytes_sgrow_len (n := n) hm
  have ht : sld32 (sgrow S m x0 n) m x0 H.ta = sld32 S m x0 H.ta := e.ld _ (by omega) fun _ _ => trivial
  have r := alloc_bump e.mem hA' (p := k * 65536) h3 h28 (by omega) (by omega) (by omega)
    (Nat.dvd_trans (Nat.pow_dvd_pow (n := 16) 2 (Nat.min_le_right ..)) (show 2 ^ 16 ∣ k * 65536 from Nat.dvd_mul_left ..))
  exact ⟨e.trans' r.1 fun a ha => ⟨trivial, ha⟩, r.2⟩

def allocPre (H : HL) (fs : List funcinst) (m : moduleinst) (n : Nat) (L : List (Nat × Nat)) (g : Option val) (S : store)
    (args : List val) : Prop :=
  args = [i32c n] ∧ n < 2 ^ 32 ∧ World H fs m S L g
/-- 0(실패)이거나 `n`바이트 이상의 새 블록. 이미 쓰이던 블록과 낮은 주소는 그대로다. -/
def allocPost (H : HL) (fs : List funcinst) (m : moduleinst) (n : Nat) (L : List (Nat × Nat)) (g : Option val) (S : store) (_ : List val)
    (S' : store) (vs : List val) : Prop :=
  ∃ p, vs = [i32c p] ∧ p < 2 ^ 32 ∧ Eff m S S' (Kept H L) ∧ mlen S m ≤ mlen S' m ∧ H.lo ≤ mlen S' m ∧ mlen S' m ≤ capB ∧
    (p = 0 → World H fs m S' L g) ∧
    (¬ p = 0 → World H fs m S' ((p, cls n) :: L) g ∧ n ≤ 268435456 ∧ H.lo ≤ p ∧ n ≤ 2 ^ cls n ∧ p + 2 ^ cls n ≤ mlen S' m)

theorem allocPost_of {n p : Nat} {args : List val} {fs : List funcinst} (hf : S.FUNCS = fs) (hg : sgval S' m x0 = g) (hp : p < 2 ^ 32)
    (he : Eff m S S' (Kept H L))
    (h : p = 0 ∧ AI H m S' L ∨ p ≠ 0 ∧ n ≤ 268435456 ∧ AI H m S' ((p, cls n) :: L)) :
    allocPost H fs m n L g S args S' [i32c p] := by
  have w : ∀ {L}, AI H m S' L → World H fs m S' L g := fun a => ⟨he.funcs.trans hf, hg, he.mem, a⟩
  refine ⟨p, rfl, hp, he, he.len, ?_, ?_, fun h0 => ?_, fun h0 => ?_⟩
  · rcases h with ⟨-, h⟩ | ⟨-, -, h⟩ <;> exact (w h).lo
  · rcases h with ⟨-, h⟩ | ⟨-, -, h⟩ <;> exact (w h).cap
  · rcases h with ⟨-, h⟩ | ⟨h1, -, h⟩
    · exact w h
    · exact absurd h0 h1
  · rcases h with ⟨h1, -⟩ | ⟨-, h2, h⟩
    · exact absurd h1 h0
    · have r := h.nonzero (List.mem_cons_self ..)
      exact ⟨w h, h2, r.1, le_cls n, r.2.1⟩

theorem allocPost_of' {n p : Nat} {args : List val} {fs : List funcinst} (hf : S.FUNCS = fs) (hg : sgval S' m x0 = g) (hp : p < 2 ^ 32)
    (h : Eff m S S' (Kept H L) ∧ (p = 0 ∧ AI H m S' L ∨ p ≠ 0 ∧ n ≤ 268435456 ∧ AI H m S' ((p, cls n) :: L))) :
    allocPost H fs m n L g S args S' [i32c p] := allocPost_of hf hg hp h.1 h.2

set_option maxHeartbeats 0 in
theorem alloc_ok {T : Prop} {d : Nat} (hd : 1 ≤ d ∨ T) {a : addr} {fi : funcinst} {x : idx} {ts t1 t2 : List valtype}
    {fs : List funcinst} {m : moduleinst} (hfa : fs[a]? = some fi) (hmod : fi.MODULE = m)
    (hF : FnFacts fi x ts (allocCode H.fb H.ta) t1 t2 [some (i32c 0), some (i32c 0), some (i32c 0), some (i32c 0)])
    (h1 : t1.length = 1) (h2 : t2.length = 1) (n : Nat) (L : List (Nat × Nat)) (g : Option val) :
    Contract (Ft T d) a 1 1 (allocPre H fs m n L g) (allocPost H fs m n L g) := by
  subst hmod
  refine contract_of_body' hF h1 h2 hd (fun S args h => get_funcs h.2.2 hfa) ?_
  rintro S args ⟨rfl, hn, hw⟩ hz
  have hm := hw.mem
  have hA := hw.ai
  have hc3 := cls_ge n
  have hcl := le_cls n
  have h8 := two_le hc3
  by_cases hbig : n > 268435456
  · unfold callFrame allocCode i32c at *
    wpe
    · exact allocPost_of hw.funcs hw.glob (by decide) (.refl hm) (.inl ⟨rfl, hA⟩)
  have h28 : cls n ≤ 28 := cls_le (by omega)
  have hub := two_ub h28
  obtain ⟨F, hF⟩ := id hA
  have := H.h1; have := H.h2; have := hF.cap; have := hF.lo; have := hF.top
  have hv2 := sld32_lt x0 (sld32 S fi.MODULE x0 (cls n * 4 + H.fb)) hz
  have htlo : sld32 S fi.MODULE x0 H.ta ≠ 0 → H.lo ≤ sld32 S fi.MODULE x0 H.ta := fun h => hF.tlo.resolve_left h
  have hdn2 := lt_dn ((2 ^ cls n + sld32 S fi.MODULE x0 H.ta + 4294967295) % 2 ^ 32) (cls n)
  have hdn := dn_le ((2 ^ cls n + sld32 S fi.MODULE x0 H.ta + 4294967295) % 2 ^ 32) (cls n)
  have hld : sld32 S fi.MODULE x0 (cls n * 4 + H.fb) + 8 ≤ mlen S fi.MODULE := by
    have hc := hF.chain (cls n) hc3 h28
    rw [Nat.add_comm, Nat.mul_comm] at hc
    revert hc
    cases hFc : F (cls n) with
    | nil => intro hc; have : sld32 S fi.MODULE x0 (cls n * 4 + H.fb) = 0 := hc; omega
    | cons q l =>
      intro hc
      have := hF.rng q (cls n) (.inr ⟨h28, by rw [hFc]; simp⟩)
      rw [hc.1]; omega
  clear hcl hF
  unfold callFrame allocCode i32c at *
  wpe
  all_goals wpe_cases
  all_goals refine allocPost_of' hw.funcs (by (try simp only [sgval_smemSet, sgval_sgrow]); exact hw.glob) (by omega) ?_
  all_goals first
    | exact ⟨.refl hm, .inl ⟨rfl, hA⟩⟩
    | (have r := alloc_pop hm hA hc3 h28 ‹_› hv2
       exact ⟨r.1, .inr ⟨‹_›, by omega, r.2⟩⟩)
    | (have r := alloc_grow (k := _) (n := (2 ^ cls n + 65535) / 65536) hm hA hc3 h28 ‹_› (by omega) (by omega)
       exact ⟨r.1, .inr ⟨by omega, by omega, r.2⟩⟩)
    | (try have h := htlo ‹_›
       have r := alloc_bump hm hA (p := dn ((2 ^ cls n + sld32 S fi.MODULE x0 H.ta + 4294967295) % 2 ^ 32) (cls n)) hc3 h28
         (by omega) (by omega) (by omega) (dn_al ..)
       exact ⟨r.1, .inr ⟨by omega, by omega, r.2⟩⟩)
end
end Jeongbon.Lib
