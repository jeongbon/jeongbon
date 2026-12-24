import Jeongbon.Assemble.Link

/-!
# 최종 정리로 (무신뢰, design.md 단계 6)

`ModProof I m S`(모듈의 증명 재료)에서 `SeqMod`를 만들고(`ModProof.toSeqMod`), 바이트의 디코드·검증 계산과 합쳐
표준 명세 `seqSpec S`의 `Verified`를 낸다(`verified_of`).
-/

set_option linter.unusedSectionVars false

namespace Jeongbon.Assemble
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Rules Jeongbon.Valid Jeongbon.Logic.Conc Jeongbon.Decode

/-! ## 타입이 맞는 인자 -/

def ArgsOk (s : store) : List val → List valtype → Prop
  | [], [] => True
  | v :: vs, t :: ts => Val_ok s v t ∧ ArgsOk s vs ts
  | _, _ => False

theorem argsOk_of {s : store} : ∀ {args : List val} {ts : List valtype}, args.length = ts.length →
    (∀ i (h1 : i < args.length) (h2 : i < ts.length), Val_ok s args[i] ts[i]) → ArgsOk s args ts
  | [], [], _, _ => trivial
  | v :: vs, t :: ts, hl, h => ⟨h 0 (by simp) (by simp), argsOk_of (by simpa using hl) fun i h1 h2 => by
      have := h (i + 1) (by simp; omega) (by simp; omega); simpa using this⟩

theorem argsOk_nil {s : store} {args : List val} (h : ArgsOk s args []) : args = [] := by
  cases args with
  | nil => rfl
  | cons => exact h.elim

theorem argsOk_cons {s : store} {args : List val} {t : valtype} {ts : List valtype} (h : ArgsOk s args (t :: ts)) :
    ∃ v vs, args = v :: vs ∧ Val_ok s v t ∧ ArgsOk s vs ts := by
  cases args with
  | nil => exact h.elim
  | cons v vs => exact ⟨v, vs, rfl, h.1, h.2⟩

theorem num_i32 {c : num_ .I32} (hc : num_.wf .I32 c) : ∃ a, a < 2 ^ 32 ∧ c = (uN.«%» a : num_ .I32) := by
  match c, hc with
  | (uN.«%» a : uN 32), hc =>
    refine ⟨a, ?_, rfl⟩
    cases hc with
    | «%» h => simp [intToNat, «$sizenn», «$size», Inn.to_numtype, Option.bind] at h; omega

theorem val_i32 {s : store} {v : val} (h : Val_ok s v .I32) : ∃ a, a < 2 ^ 32 ∧ v = .CONST .I32 (uN.«%» a) := by
  generalize ht : valtype.I32 = t at h
  cases h with
  | num _ hn hk =>
    cases hk with
    | @_I32 c _ hc =>
      obtain ⟨a, ha, rfl⟩ := num_i32 hc
      exact ⟨a, ha, rfl⟩
    | _ => simp [numtype.to_valtype] at ht
  | vec _ _ hk => cases hk; simp [vectype.to_valtype] at ht
  | ref _ _ _ _ => rename_i rt _ _ _; cases rt; simp [reftype.to_valtype] at ht

theorem args_i32 {s : store} {args : List val} {ts : List valtype} (h : ArgsOk s args (.I32 :: ts)) :
    ∃ a vs, a < 2 ^ 32 ∧ args = .CONST .I32 (uN.«%» a) :: vs ∧ ArgsOk s vs ts := by
  obtain ⟨v, vs, rfl, hv, hs⟩ := argsOk_cons h
  obtain ⟨a, ha, rfl⟩ := val_i32 hv
  exact ⟨a, vs, ha, rfl, hs⟩

theorem val_i64 {s : store} {v : val} (h : Val_ok s v .I64) : ∃ a, a < 2 ^ 64 ∧ v = .CONST .I64 (uN.«%» a) := by
  generalize ht : valtype.I64 = t at h
  cases h with
  | num _ hn hk =>
    cases hk with
    | @_I64 c _ hc =>
      match c, hc with
      | (uN.«%» a : uN 64), hc =>
        refine ⟨a, ?_, rfl⟩
        cases hc with
        | «%» h => simp [intToNat, «$sizenn», «$size», Inn.to_numtype, Option.bind] at h; omega
    | _ => simp [numtype.to_valtype] at ht
  | vec _ _ hk => cases hk; simp [vectype.to_valtype] at ht
  | ref _ _ _ _ => rename_i rt _ _ _; cases rt; simp [reftype.to_valtype] at ht

theorem val_f32 {s : store} {v : val} (h : Val_ok s v .F32) : ∃ c, num_.wf .F32 c ∧ v = .CONST .F32 c := by
  generalize ht : valtype.F32 = t at h
  cases h with
  | num _ hn hk =>
    cases hk with
    | @_F32 c _ hc => exact ⟨c, hc, rfl⟩
    | _ => simp [numtype.to_valtype] at ht
  | vec _ _ hk => cases hk; simp [vectype.to_valtype] at ht
  | ref _ _ _ _ => rename_i rt _ _ _; cases rt; simp [reftype.to_valtype] at ht

theorem val_f64 {s : store} {v : val} (h : Val_ok s v .F64) : ∃ c, num_.wf .F64 c ∧ v = .CONST .F64 c := by
  generalize ht : valtype.F64 = t at h
  cases h with
  | num _ hn hk =>
    cases hk with
    | @_F64 c _ hc => exact ⟨c, hc, rfl⟩
    | _ => simp [numtype.to_valtype] at ht
  | vec _ _ hk => cases hk; simp [vectype.to_valtype] at ht
  | ref _ _ _ _ => rename_i rt _ _ _; cases rt; simp [reftype.to_valtype] at ht

theorem val_v128 {s : store} {v : val} (h : Val_ok s v .V128) : ∃ c, vec_.wf .V128 c ∧ v = .VCONST .V128 c := by
  generalize ht : valtype.V128 = t at h
  cases h with
  | num _ hn hk => cases hk <;> simp [numtype.to_valtype] at ht
  | vec _ _ hk => cases hk with | _ => exact ⟨_, by assumption, rfl⟩
  | ref _ _ _ _ => rename_i rt _ _ _; cases rt; simp [reftype.to_valtype] at ht

theorem args_i64 {s : store} {args : List val} {ts : List valtype} (h : ArgsOk s args (.I64 :: ts)) :
    ∃ a vs, a < 2 ^ 64 ∧ args = .CONST .I64 (uN.«%» a) :: vs ∧ ArgsOk s vs ts := by
  obtain ⟨v, vs, rfl, hv, hs⟩ := argsOk_cons h; obtain ⟨a, ha, rfl⟩ := val_i64 hv; exact ⟨a, vs, ha, rfl, hs⟩
theorem args_f32 {s : store} {args : List val} {ts : List valtype} (h : ArgsOk s args (.F32 :: ts)) :
    ∃ c vs, num_.wf .F32 c ∧ args = .CONST .F32 c :: vs ∧ ArgsOk s vs ts := by
  obtain ⟨v, vs, rfl, hv, hs⟩ := argsOk_cons h; obtain ⟨a, ha, rfl⟩ := val_f32 hv; exact ⟨a, vs, ha, rfl, hs⟩
theorem args_f64 {s : store} {args : List val} {ts : List valtype} (h : ArgsOk s args (.F64 :: ts)) :
    ∃ c vs, num_.wf .F64 c ∧ args = .CONST .F64 c :: vs ∧ ArgsOk s vs ts := by
  obtain ⟨v, vs, rfl, hv, hs⟩ := argsOk_cons h; obtain ⟨a, ha, rfl⟩ := val_f64 hv; exact ⟨a, vs, ha, rfl, hs⟩
theorem args_v128 {s : store} {args : List val} {ts : List valtype} (h : ArgsOk s args (.V128 :: ts)) :
    ∃ c vs, vec_.wf .V128 c ∧ args = .VCONST .V128 c :: vs ∧ ArgsOk s vs ts := by
  obtain ⟨v, vs, rfl, hv, hs⟩ := argsOk_cons h; obtain ⟨a, ha, rfl⟩ := val_v128 hv; exact ⟨a, vs, ha, rfl, hs⟩

/-! ## 함수 사실 -/

def tysAux : List funcinst → List (List valtype × List valtype) → Bool
  | [], [] => true
  | fi :: fs, (a, b) :: ts => expC fi.TYPE (.«FUNC%->%» (list.«%» a) (list.«%» b)) && a.all wfB_valtype && b.all wfB_valtype &&
    tysAux fs ts
  | _, _ => false

/-- 모듈의 함수 타입 표가 `ts`다 (커널 계산) -/
def tysB (m : module) (ts : List (List valtype × List valtype)) : Bool := tysAux (cS m).FUNCS ts

theorem tysAux_get : ∀ {fs : List funcinst} {ts : List (List valtype × List valtype)} {k : Nat}
    {a b : List valtype}, tysAux fs ts = true → ts[k]? = some (a, b) →
    ∃ fi, fs[k]? = some fi ∧ Expand fi.TYPE (.«FUNC%->%» (list.«%» a) (list.«%» b)) ∧
      (∀ t ∈ a, valtype.wf t) ∧ (∀ t ∈ b, valtype.wf t)
  | [], [], k, a, b, _, h => by simp at h
  | [], _ :: _, _, _, _, h, _ => by simp [tysAux] at h
  | _ :: _, [], _, _, _, h, _ => by simp [tysAux] at h
  | fi :: fs, (a', b') :: ts, k, a, b, h, hk => by
    simp only [tysAux, Bool.and_eq_true] at h
    cases k with
    | zero => simp at hk; obtain ⟨rfl, rfl⟩ := hk; exact ⟨fi, rfl, expC_sound h.1.1.1,
        allL (fun _ => wfB_valtype_sound) h.1.1.2, allL (fun _ => wfB_valtype_sound) h.1.2⟩
    | succ k => simpa using tysAux_get h.2 (by simpa using hk)

theorem list_wf_len {X : Type} {l : List X} (h : list.wf X (list.«%» l)) : l.length < 2 ^ 32 := by
  cases h; simp_all

theorem default_f32 : «$default_» .F32 = some (some (.CONST .F32 (fN.POS (fNmag.SUBNORM 0)))) := by
  have : fNmag.SUBNORM.ok? («$size» Fnn.F32.to_numtype) 0 = some (.SUBNORM 0) := by
    unfold fNmag.SUBNORM.ok?; exact if_pos ⟨-126, by rfl⟩
  simp [«$default_», «$fzero», this, bind, Option.bind]; rfl

theorem default_f64 : «$default_» .F64 = some (some (.CONST .F64 (fN.POS (fNmag.SUBNORM 0)))) := by
  have : fNmag.SUBNORM.ok? («$size» Fnn.F64.to_numtype) 0 = some (.SUBNORM 0) := by
    unfold fNmag.SUBNORM.ok?; exact if_pos ⟨-1022, by rfl⟩
  simp [«$default_», «$fzero», this, bind, Option.bind]; rfl

/-- 지역 변수 기본값의 계산판 (IL의 `$default_`는 실수 0에서 존재 명제를 판정해 커널이 계산하지 못한다) -/
def cdflt : valtype → Option (Option val)
  | .F32 => some (some (.CONST .F32 (fN.POS (fNmag.SUBNORM 0))))
  | .F64 => some (some (.CONST .F64 (fN.POS (fNmag.SUBNORM 0))))
  | .I32 => some (some (.CONST .I32 (uN.«%» 0)))
  | .I64 => some (some (.CONST .I64 (uN.«%» 0)))
  | .V128 => some (some (.VCONST .V128 (uN.«%» 0)))
  | .REF none _ => some none
  | .REF (some .NULL) _ => some (some .«REF.NULL_ADDR»)
  | .BOT => none

theorem cdflt_le {t : valtype} {o : Option val} (h : cdflt t = some o) : «$default_» t = some o := by
  match t, h with
  | .F32, h => exact default_f32.trans h
  | .F64, h => exact default_f64.trans h
  | .I32, h => exact h
  | .I64, h => exact h
  | .V128, h => exact h
  | .REF none _, h => exact h
  | .REF (some .NULL) _, h => exact h

theorem default_wf {t : valtype} {o : Option val} (h : «$default_» t = some o) : ∀ w, o = some w → val.wf w := by
  have ne : ∀ {v w : val} {o : Option val}, some (some v) = some o → val.wf v → o = some w → val.wf w := by
    intro v w o h1 h2 h3; subst h3; cases h1; exact h2
  intro w hw
  cases t with
  | I32 =>
    exact ne (v := .CONST .I32 (uN.«%» 0)) ((by rfl : _ = «$default_» .I32).trans h)
      (.CONST (show uN.wf _ _ from uN.wf.«%» (by rfl))) hw
  | I64 =>
    exact ne (v := .CONST .I64 (uN.«%» 0)) ((by rfl : _ = «$default_» .I64).trans h)
      (.CONST (show uN.wf _ _ from uN.wf.«%» (by rfl))) hw
  | F32 =>
    exact ne (v := .CONST .F32 (fN.POS (fNmag.SUBNORM 0))) (default_f32.symm.trans h)
      (.CONST (show fN.wf _ _ from fN.wf.POS (fNmag.wf.SUBNORM ⟨-126, by rfl⟩))) hw
  | F64 =>
    exact ne (v := .CONST .F64 (fN.POS (fNmag.SUBNORM 0))) (default_f64.symm.trans h)
      (.CONST (show fN.wf _ _ from fN.wf.POS (fNmag.wf.SUBNORM ⟨-1022, by rfl⟩))) hw
  | V128 =>
    exact ne (v := .VCONST .V128 (uN.«%» 0)) ((by rfl : _ = «$default_» .V128).trans h)
      (.VCONST (show uN.wf _ _ from uN.wf.«%» (by rfl))) hw
  | REF n ht =>
    cases n with
    | none => cases h; cases hw
    | some n => cases n; cases h; cases hw; exact .«REF.NULL_ADDR»
  | BOT => cases h

theorem defaults_wf : ∀ {ts : List valtype} {ds : List (Option val)}, ts.mapM «$default_» = some ds →
    ∀ v ∈ ds, ∀ w, v = some w → val.wf w
  | [], ds, h, v, hv => by simp at h; subst h; cases hv
  | t :: ts, ds, h, v, hv => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨b, hb, bs, hbs, rfl⟩ := h
    rcases List.mem_cons.mp hv with rfl | hv
    · exact default_wf hb
    · exact defaults_wf hbs v hv

/-- 함수 `K`가 바깥 함수다 (커널 계산) -/
def hostB (m : module) (K : Nat) : Bool :=
  match (cS m).FUNCS[K]? with
  | some fi => match fi.CODE with
    | ._HOSTFUNC s => s == toString K
    | _ => false
  | none => false

/-- 바깥 함수의 정적 사실 -/
structure HostFacts (fi : funcinst) (K : Nat) (t1 t2 : List valtype) : Prop where
  wf : funcinst.wf fi
  code : fi.CODE = ._HOSTFUNC (toString K)
  exp : Expand fi.TYPE (.«FUNC%->%» (list.«%» t1) (list.«%» t2))

theorem hostFacts_of {m : module} {K : Nat} {ts : List (List valtype × List valtype)} (ht : tysB m ts = true) {t1 t2 : List valtype}
    (hty : ts[K]? = some (t1, t2)) (hh : hostB m K = true) {S : store} (hS : S.FUNCS = (cS m).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[K]? = some fi ∧ HostFacts fi K t1 t2 := by
  obtain ⟨fi, hfi, hexp, -, -⟩ := tysAux_get ht hty
  unfold hostB at hh
  rw [hfi] at hh
  refine ⟨fi, hS ▸ hfi, ?_, ?_, hexp⟩
  · cases hw with
    | mk _ _ _ _ hf => exact hf fi (List.mem_of_getElem? (hS ▸ hfi))
  · simp only at hh
    split at hh
    · rename_i s h; rw [h, beq_iff_eq.mp hh]
    · cases hh

theorem fnFacts_of {m : module} (hs : CShape m) {K : Nat} {ts : List (List valtype × List valtype)} (ht : tysB m ts = true)
    {k : Nat} {x : idx} {vts : List valtype} {body : List instr} {t1 t2 : List valtype} {ds : List (Option val)}
    (hf : (funcsOf m)[k]? = some (.FUNC x (vts.map .LOCAL) body)) (hK : K = nI m + k) (hty : ts[K]? = some (t1, t2))
    (hds' : vts.mapM cdflt = some ds) (hfl : flatB body = true)
    {S : store} (hS : S.FUNCS = (cS m).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[K]? = some fi ∧ fi.MODULE = cM m ∧ FnFacts fi x vts body t1 t2 ds := by
  subst hK
  have hds := mapM_le (fun _ _ => cdflt_le) hds'
  obtain ⟨fi, hfi, hexp, hw1, hw2⟩ := tysAux_get ht hty
  obtain ⟨hmod, f, hf', hcode⟩ := hs.func k fi hfi
  rw [hf] at hf'; cases hf'
  have hfiw : funcinst.wf fi := by
    cases hw with
    | mk _ _ _ _ hf => exact hf fi (List.mem_of_getElem? (hS ▸ hfi))
  refine ⟨fi, hS ▸ hfi, hmod, ?_⟩
  have hc : funccode.wf fi.CODE := by cases hfiw; assumption
  rw [hcode] at hc
  have hct : comptype.wf (.«FUNC%->%» (list.«%» t1) (list.«%» t2)) := by cases hexp; assumption
  cases hc with
  | FUNC c1 c2 c3 =>
  cases hct with
  | «FUNC%->%» h1 h2 =>
  exact {
    hfiw := hfiw, hcode := hcode, hexp := hexp
    ht1 := hw1
    ht2 := hw2
    hts := fun t ht => by
      have := c2 (.LOCAL t) (List.mem_map.mpr ⟨t, ht, rfl⟩); cases this; assumption
    hx := c1, hbody := c3, hflat := sdepth_of_flat _ hfl
    h1 := by cases h1; simp_all
    h2 := by cases h2; simp_all
    hds := hds, hdsw := defaults_wf hds }

/-! ## export -/

def nameIs (n : name) (nm : String) : Bool :=
  match n with
  | .«%» cs => decide (cs.map (fun | .«%» i => i) = nm.toList.map (·.toNat))

/-- 이름 `nm`의 함수 export는 `fa`뿐이다 -/
def expB (es : List exportinst) (nm : String) (fa : Nat) : Bool :=
  es.all fun e => match e.ADDR with
    | .FUNC f => decide (f = fa) || !nameIs e.NAME nm
    | _ => true

theorem expB_sound {es : List exportinst} {nm : String} {fa fa' : Nat} (h : expB es nm fa = true) {e : exportinst}
    (he : e ∈ es) (hn : e.NAME = ilName nm) (ha : e.ADDR = .FUNC fa') : fa' = fa := by
  have := List.all_eq_true.mp h e he
  rw [ha] at this
  have hi : nameIs e.NAME nm = true := by
    rw [hn]; simp [nameIs, ilName, List.map_map, Function.comp_def]
  simpa [hi] using this

/-! ## 모듈의 증명 재료 -/

section
variable (I : Impl) (m : module) (S : SeqSpec)

/-- 준비된 저장소: 함수는 인스턴스화 때 그대로, 나머지는 `J` -/
def InvOf (J : S.A → store → Prop) (a : S.A) (s : store) : Prop := s.FUNCS = (cS m).FUNCS ∧ J a s

/-- export 하나의 증명: 불변식에서 허락된 인자로 부르면 쓸 수 있는 계약 -/
def ExportOk (J : S.A → store → Prop) (nm : String) (fa : Nat) (t1 : List valtype) : Prop :=
  ∀ s a args, store.wf s → InvOf m S J a s → S.req a nm args → ArgsOk s args t1 →
    ∃ (n : Nat) (Pre : store → List val → Prop)
      (Post : store → List val → store → List val → Prop),
      ContractI I (callFoot S a nm args) fa t1.length n Pre Post ∧ Pre s args ∧
      ∀ s' vs, Post s args s' vs → S.ok a nm args vs ∧ InvOf m S J (S.next a nm args vs) s'

structure ModProof where
  tys : List (List valtype × List valtype)
  J : S.A → store → Prop
  noImps : importsOf m = [] := by kernel_rfl
  inst : (cinst (S0 m) (ixOf m) m).isSome = true
  code : cI m = (itemsOf m).flatMap Item.code ++ startInstrs (startOf m)
  bootOk : bootB m = true
  tysOk : tysB m tys = true
  startWf : WfL (startInstrs (startOf m))
  start : state.wf (bootZ m) → WPA I (bootFoot S) (BootPost (InvOf m S J S.init)) (bootZ m) (startInstrs (startOf m))
  exports : ∀ nm ∈ S.names, ∃ fa t1 t2, expB (cM m).EXPORTS nm fa = true ∧ tys[fa]? = some (t1, t2) ∧
    ExportOk I m S J nm fa t1
  access : ∀ s a x s', InvOf m S J a s → store.wf s → NoShared s → S.reqAcc a x → HostAccess s x s' →
    store.wf s' ∧ NoShared s' ∧ S.okAcc a x ∧ InvOf m S J (S.nextAcc a x) s'

end

/-- 시작 함수가 없으면 부팅 끝 상태가 불변식을 만족하면 된다 -/
theorem start_none {I : Impl} {m : module} {S : SeqSpec} {J : S.A → store → Prop} (h : startOf m = none)
    (hJ : J S.init («$sof» (bootZ m))) :
    state.wf (bootZ m) → WPA I (bootFoot S) (BootPost (InvOf m S J S.init)) (bootZ m) (startInstrs (startOf m)) := by
  intro hz
  rw [h]
  useI I, noHost
  exact .done ⟨hz, rfl, runItems_FUNCS _ _, hJ⟩

theorem boot_flat (m : module) : sdepth ((itemsOf m).flatMap Item.code ++ startInstrs (startOf m)) = 0 := by
  refine sdepth_flat fun i hi => ?_
  rcases List.mem_append.mp hi with h | h
  · obtain ⟨a, -, h2⟩ := List.mem_flatMap.mp h
    clear h hi
    cases a <;> simp only [Item.code, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at h2 <;>
      (repeat' rcases h2 with h2 | h2) <;> simp [sdepth]
  · cases hs : startOf m with
    | none => rw [hs] at h; simp [startInstrs] at h
    | some s => cases s; rw [hs] at h; simp [startInstrs] at h; subst h; simp [sdepth]

def ModProof.toSeqMod {I : Impl} {m : module} {S : SeqSpec} (P : ModProof I m S)
    (hi : importsOf m = []) (hl : IInstantiate I (S0 m) m (xsOf m) ≠ none) : SeqMod I m S where
  link := by rw [(noImp hi).1, (noImp hi).2.1] at hl; exact hl
  Inv mi a s := mi = cM m ∧ InvOf m S P.J a s
  boot := by
    intro s2 f is h
    have hs := cshape P.inst
    rw [← (noImp hi).1, ← (noImp hi).2.1] at h
    unfold IInstantiate at h
    useI I, noHost
    have hc := cinst_sound (xaOf m) hs.hsome h
    obtain ⟨s', f', is', he, hw, hfw⟩ := instantiate_wf h
    simp only [mkConfig, config.«%;%».injEq, state.«%;%».injEq] at he
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := he
    have e1 : s2 = cS m := by unfold cS; rw [← hc]; rfl
    have e2 : f = cF m := by unfold cF; rw [← hc]; rfl
    have e3 : is = cI m := by unfold cI; rw [← hc]; rfl
    subst e1; subst e2; subst e3
    have hb := P.bootOk
    simp only [bootB, Bool.and_eq_true] at hb
    obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hb
    refine ⟨hw, fun mi hm => ?_, ?_, ?_⟩
    · have := List.all_eq_true.mp hb3 mi hm; simpa using this
    · rw [P.code, boot_flat]; exact Nat.zero_le _
    rw [P.code]
    have := wp_items (R := bootFoot S) (Φ := BootPost (InvOf m S P.J S.init)) (z := cZ m)
      (rest := startInstrs (startOf m)) (fun _ _ => trivial) (fun _ => trivial) P.startWf (itemsOf m) (.«%;%» hw hfw)
      ⟨hs.datas, hs.elems⟩ (fun i hi => okB_sound hs (List.all_eq_true.mp hb1 i hi)) (pairB_sound hb2)
      (fun hz => P.start hz)
    refine WPK.mono ?_ this
    rintro z l ⟨hz, h⟩
    exact ⟨hz, h.1, rfl, h.2⟩
  call := by
    rintro s mi a nm args e fa s' f is ⟨rfl, hinv⟩ hw hns hnm hrq he hn ha h
    obtain ⟨fa', t1, t2, hx, hty, hE⟩ := P.exports nm hnm
    obtain rfl := expB_sound hx he hn ha
    obtain ⟨fi, hfi, hexp, -, -⟩ := tysAux_get P.tysOk hty
    rw [← hinv.1] at hfi
    have hi := invoke_gen hfi hexp h
    obtain ⟨n, Pre, Post, hC, hpre, hpost⟩ := hE s a args hw hinv hrq (argsOk_of hi.2.2.1 hi.2.2.2.1)
    obtain ⟨rfl, hd0, hwp⟩ := callWP_of_contract
      (Q := fun vs s'' => S.ok a nm args vs ∧ cM m = cM m ∧ InvOf m S P.J (S.next a nm args vs) s'')
      hw hfi hexp hC (fun _ _ => hpre) (fun S' vs hp => ⟨(hpost S' vs hp).1, rfl, (hpost S' vs hp).2⟩) h
    exact ⟨hw, hns, hd0 ▸ Nat.zero_le _, hwp⟩
  access := by
    rintro s mi a x s' ⟨rfl, hinv⟩ hw hns hrq hacc
    obtain ⟨h1, h2, h3, h4⟩ := P.access s a x s' hinv hw hns hrq hacc
    exact ⟨h1, h2, h3, rfl, h4⟩

/-! ## 바이트에서 최종 정리까지 -/

theorem allB_bytes (b : Bytes) : AllB ((Bytes.toList b).map (·.toNat)) := by
  intro x hx
  obtain ⟨u, -, rfl⟩ := List.mem_map.mp hx
  exact u.toNat_lt

/-- **표준 명세의 최종 정리**: 바이트 목록 `bl`의 디코드·검증(`#jb_split`)과 모듈 증명 재료에서 -/
theorem verified_of {b : Bytes} {bl : List Nat} {m : module} {mt : moduletype} {S : SeqSpec} {build : Build}
    (he : (Bytes.toList b).map (·.toNat) = bl) (hv : decodeModule bl = some m ∧ Module_ok m mt) (hl : linkTB mt m = true)
    (hM : ∀ I, Nonempty (ModProof I m S)) : Wasm.Verified b (seqSpec S build) := by
  intro I
  subst he
  obtain ⟨hB, hu⟩ := decode_spec hv.1 (allB_bytes b)
  obtain ⟨P⟩ := hM I
  refine ⟨⟨m, hB⟩, fun m' hm => ?_⟩
  obtain rfl := hu m' hm
  refine ⟨⟨_, hv.2⟩, ⟨⟨⟨0, S.depth + 1, .none⟩, quietWorld⟩, ?_, observe_idle _ _⟩, ?_⟩
  · intro a ha
    simp only [seqSpec, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · intro h ev hal; exact hal.elim
    · exact Nat.lt_succ_self S.depth
  · intro e he c hc
    have h1 := he _ (List.mem_cons_self ..)
    have h2 := he _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    simp only [seqSpec, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact always_seq (P.toSeqMod (P.noImps) (linkT_of hv.2 hl)) h1 h2
    · exact noDiverge_seq (P.toSeqMod (P.noImps) (linkT_of hv.2 hl)) h1 h2

end Jeongbon.Assemble
