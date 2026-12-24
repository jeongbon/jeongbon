import Jeongbon.Assemble.Alloc

/-!
# 인스턴스화의 닫힌 꼴 (무신뢰, design.md 단계 6 인스턴스화)

import 없는 모듈의 IL `$allocmodule`과 `$instantiate` 결과를 모듈 성분의 목록 덧붙이기로 적는다.
모듈마다 남는 계산(타입 할당, 타입 치환, 상수 식 값, 내보내기, 부팅 명령)은 작은 항이라 `simp`/`decide`로 끝난다.
-/

namespace Jeongbon.Assemble

open Jeongbon.Wasm Jeongbon.Logic

/-! ## 모듈 성분의 사영 -/

def gtype : global → globaltype | .GLOBAL t _ => t
def gexpr : global → expr | .GLOBAL _ e => e
def ttype : table → tabletype | .TABLE t _ => t
def texpr : table → expr | .TABLE _ e => e
def mtype : mem → memtype | .MEMORY t => t
def tgtype : tag → tagtype | .TAG t => t
def fidx : func → idx | .FUNC x _ _ => x
def flocals : func → List «local» | .FUNC _ ls _ => ls
def fbody : func → expr | .FUNC _ _ e => e
def fcode : func → funccode | .FUNC x ls e => .FUNC x ls e
def dbytes : data → List byte | .DATA bs _ => bs
def dmode : data → datamode | .DATA _ m => m
def ert : elem → reftype | .ELEM rt _ _ => rt
def eexprs : elem → List expr | .ELEM _ es _ => es
def emode : elem → elemmode | .ELEM _ _ m => m

theorem zip2_inv {α β γ : Type} {f : α → β → γ} {pa : γ → α} {pb : γ → β}
    (hpa : ∀ a b, pa (f a b) = a) (hpb : ∀ a b, pb (f a b) = b) :
    ∀ {as : List α} {bs : List β} {cs : List γ}, zipMapM2 (fun a b => some (f a b)) as bs = some cs →
      as = cs.map pa ∧ bs = cs.map pb
  | [], [], cs, h => by simp [zipMapM2] at h; subst h; simp
  | [], _ :: _, _, h => by simp [zipMapM2] at h
  | _ :: _, [], _, h => by simp [zipMapM2] at h
  | a :: as, b :: bs, cs, h => by
    simp only [zipMapM2, Option.bind_some, Option.map_eq_some_iff] at h
    obtain ⟨cs', h1, rfl⟩ := h
    obtain ⟨rfl, rfl⟩ := zip2_inv hpa hpb h1
    simp [hpa, hpb]

theorem zip3_inv {α β γ δ : Type} {f : α → β → γ → δ} {pa : δ → α} {pb : δ → β} {pc : δ → γ}
    (hpa : ∀ a b c, pa (f a b c) = a) (hpb : ∀ a b c, pb (f a b c) = b) (hpc : ∀ a b c, pc (f a b c) = c) :
    ∀ {as : List α} {bs : List β} {cs : List γ} {ds : List δ}, zipMapM3 (fun a b c => some (f a b c)) as bs cs = some ds →
      as = ds.map pa ∧ bs = ds.map pb ∧ cs = ds.map pc
  | [], [], [], ds, h => by simp [zipMapM3] at h; subst h; simp
  | [], [], _ :: _, _, h => by simp [zipMapM3] at h
  | [], _ :: _, _, _, h => by simp [zipMapM3] at h
  | _ :: _, [], _, _, h => by simp [zipMapM3] at h
  | _ :: _, _ :: _, [], _, h => by simp [zipMapM3] at h
  | a :: as, b :: bs, c :: cs, ds, h => by
    simp only [zipMapM3, Option.bind_some, Option.map_eq_some_iff] at h
    obtain ⟨ds', h1, rfl⟩ := h
    obtain ⟨rfl, rfl, rfl⟩ := zip3_inv hpa hpb hpc h1
    simp [hpa, hpb, hpc]

theorem zip3_map {α β γ δ ε : Type} {g : α → β → γ → ε} {pa : δ → α} {pb : δ → β} {pc : δ → γ} :
    ∀ {l : List δ} {es : List ε}, zipMapM3 (fun a b c => some (g a b c)) (l.map pa) (l.map pb) (l.map pc) = some es →
      es = l.map fun x => g (pa x) (pb x) (pc x)
  | [], es, h => by simp [zipMapM3] at h; subst h; rfl
  | x :: l, es, h => by
    simp only [List.map_cons, zipMapM3, Option.bind_some, Option.map_eq_some_iff] at h
    obtain ⟨es', h1, rfl⟩ := h
    rw [zip3_map h1]; rfl

theorem tagsxa_nil : «$tagsxa» [] = some [] := by unfold «$tagsxa»; rfl
theorem globalsxa_nil : «$globalsxa» [] = some [] := by unfold «$globalsxa»; rfl
theorem memsxa_nil : «$memsxa» [] = some [] := by unfold «$memsxa»; rfl
theorem tablesxa_nil : «$tablesxa» [] = some [] := by unfold «$tablesxa»; rfl
theorem funcsxa_nil : «$funcsxa» [] = some [] := by unfold «$funcsxa»; rfl

open Lean Elab Tactic Meta in
/-- 이름이 `n`인(가려진 것 포함) 가정을 모두 지운다. -/
elab "clear_named' " n:ident : tactic => do
  let g ← getMainGoal
  let mut g := g
  for d in (← g.getDecl).lctx do
    if d.userName.eraseMacroScopes == n.getId then
      g ← g.tryClear d.fvarId
  replaceMainGoal [g]

theorem fcode_eq : (fun x => funccode.FUNC (fidx x) (flocals x) (fbody x)) = fcode := by
  funext x; cases x; rfl

theorem mapM_length {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {l' : List β}, l.mapM f = some l' → l'.length = l.length
  | [], l', h => by simp at h; subst h; rfl
  | a :: l, l', h => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨b, -, bs, h, rfl⟩ := h
    simp [mapM_length h]

/-- import로 받은 주소들 (공간마다) -/
structure ImpAddrs where
  tags : List Nat := []
  globals : List Nat := []
  mems : List Nat := []
  tables : List Nat := []
  funcs : List Nat := []

/-- 바깥 값 목록 `xs`의 공간별 주소가 `ix`다 -/
structure XA (xs : List externaddr) (ix : ImpAddrs) : Prop where
  tags : «$tagsxa» xs = some ix.tags
  globals : «$globalsxa» xs = some ix.globals
  mems : «$memsxa» xs = some ix.mems
  tables : «$tablesxa» xs = some ix.tables
  funcs : «$funcsxa» xs = some ix.funcs

theorem XA.nil : XA [] {} := ⟨tagsxa_nil, globalsxa_nil, memsxa_nil, tablesxa_nil, funcsxa_nil⟩

/-- 모듈 인스턴스: 각 표는 import로 받은 주소 뒤에 저장소 `s`의 그 목록 끝에서부터의 주소 -/
def miOf (ix : ImpAddrs) (dts : List deftype) (s : store) (nt ng nm ntb nf nd ne : Nat) (xi : List exportinst) : moduleinst :=
  { TYPES := dts, TAGS := ix.tags ++ addrs s.TAGS.length nt, GLOBALS := ix.globals ++ addrs s.GLOBALS.length ng,
    MEMS := ix.mems ++ addrs s.MEMS.length nm, TABLES := ix.tables ++ addrs s.TABLES.length ntb, FUNCS := ix.funcs ++ addrs s.FUNCS.length nf,
    DATAS := addrs s.DATAS.length nd, ELEMS := addrs s.ELEMS.length ne, EXPORTS := xi }

/-- 내보내기 계산에 쓰는 앞선 모듈 인스턴스 (타입·데이터·원소·내보내기 표가 빔) -/
def mi0Of (ix : ImpAddrs) (s : store) (nt ng nm ntb nf : Nat) : moduleinst :=
  { TYPES := [], TAGS := ix.tags ++ addrs s.TAGS.length nt, GLOBALS := ix.globals ++ addrs s.GLOBALS.length ng,
    MEMS := ix.mems ++ addrs s.MEMS.length nm, TABLES := ix.tables ++ addrs s.TABLES.length ntb, FUNCS := ix.funcs ++ addrs s.FUNCS.length nf,
    DATAS := [], ELEMS := [], EXPORTS := [] }

set_option maxHeartbeats 8000000 in
/-- **`$allocmodule`의 닫힌 꼴**  -/
theorem allocmodule_eq {ims : List «import»} {xs : List externaddr} {ix : ImpAddrs} (hxa : XA xs ix) {s s7 : store} {mi : moduleinst} {types : List type} {tags : List tag}
    {globals : List global} {mems : List mem} {tables : List table} {funcs : List func} {datas : List data}
    {elems : List elem} {start : Option start} {exports : List «export»} {vg : List val} {rt : List ref}
    {re : List (List ref)}
    (h : «$allocmodule» s (.MODULE (list.«%» types) (list.«%» ims) (list.«%» tags) (list.«%» globals)
      (list.«%» mems) (list.«%» tables) (list.«%» funcs) (list.«%» datas) (list.«%» elems) start
      (list.«%» exports)) xs vg rt re = some (s7, mi))
    {dts : List deftype} {tts gts : List _} {mts : List memtype} {tbts : List tabletype} {rts : List reftype}
    {fdts : List deftype}
    (hdt : «$alloctypes» types = some dts)
    (htg : (tags.map tgtype).mapM (fun t => «$subst_all_tagtype» t (dts.map deftype.to_typeuse)) = some tts)
    (hgt : (globals.map gtype).mapM (fun t => «$subst_all_globaltype» t (dts.map deftype.to_typeuse)) = some gts)
    (hmt : (mems.map mtype).mapM (fun t => «$subst_all_memtype» t (dts.map deftype.to_typeuse)) = some mts)
    (htt : (tables.map ttype).mapM (fun t => «$subst_all_tabletype» t (dts.map deftype.to_typeuse)) = some tbts)
    (hrt : (elems.map ert).mapM (fun t => «$subst_all_reftype» t (dts.map deftype.to_typeuse)) = some rts)
    (hfx : (funcs.map fidx).mapM (fun x => dts[x.1]?) = some fdts) :
    ∃ xi, «$allocexports» (mi0Of ix s tags.length globals.length mems.length tables.length funcs.length) exports
        = some xi ∧
      mi = miOf ix dts s tags.length globals.length mems.length tables.length funcs.length datas.length
        elems.length xi ∧
      s7 = { s with
        TAGS := s.TAGS ++ tts.map fun t => { TYPE := t }
        GLOBALS := s.GLOBALS ++ (gts.zip vg).map fun p => { TYPE := p.1, VALUE := p.2 }
        MEMS := s.MEMS ++ mts.map memInit
        TABLES := s.TABLES ++ (tbts.zip rt).map fun p => tableInit p.1 p.2
        FUNCS := s.FUNCS ++ ((fdts.zip (funcs.map fcode)).zip (List.replicate funcs.length mi)).map
          fun p => { TYPE := p.1.1, MODULE := p.2, CODE := p.1.2 }
        DATAS := s.DATAS ++ datas.map fun d => { BYTES := dbytes d }
        ELEMS := s.ELEMS ++ (rts.zip re).map fun p => { TYPE := p.1, REFS := p.2 } } := by
  unfold «$allocmodule» at h
  simp only at h
  split at h
  · simp at h
  · rename_i v hv
    subst h
    obtain ⟨g, -, hk⟩ := guessC_some hv
    destr
    try simp only at hk
    peel hk
    clear hv
    simp only [Option.some.injEq, Prod.mk.injEq] at hk
    destr; subst_vars
    simp only [bind, Option.bind_eq_some_iff, Option.some.injEq] at *
    destr; undec; subst_vars
    simp only [Prod.mk.injEq] at *
    destr; subst_vars
    clear_named' hk
    simp only [hxa.tags, hxa.globals, hxa.mems, hxa.tables, hxa.funcs, Option.some.injEq,
      List.map_id'] at *
    subst_vars
    have e := hdt.symm.trans (by assumption); simp only [Option.some.injEq] at e; subst e
    obtain ⟨rfl, rfl⟩ := zip2_inv (pa := gexpr) (pb := gtype) (fun _ _ => rfl) (fun _ _ => rfl)
      ‹zipMapM2 (fun expr_G globaltype' => _) _ _ = _›
    obtain ⟨rfl, rfl⟩ := zip2_inv (pa := texpr) (pb := ttype) (fun _ _ => rfl) (fun _ _ => rfl)
      ‹zipMapM2 (fun expr_T tabletype' => _) _ _ = _›
    obtain ⟨rfl, rfl⟩ := zip2_inv (pa := dbytes) (pb := dmode) (fun _ _ => rfl) (fun _ _ => rfl)
      ‹zipMapM2 (fun «byte*» datamode' => _) _ _ = _›
    obtain ⟨rfl, rfl, rfl⟩ := zip3_inv (pa := fbody) (pb := flocals) (pc := fidx) (fun _ _ _ => rfl)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) ‹zipMapM3 (fun expr_F «local*» x => some (func.FUNC _ _ _)) _ _ _ = _›
    obtain ⟨rfl, rfl, rfl⟩ := zip3_inv (pa := emode) (pb := ert) (pc := eexprs) (fun _ _ _ => rfl)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) ‹zipMapM3 (fun elemmode' elemtype' «expr_E*» => _) _ _ _ = _›
    obtain rfl := zip3_map ‹zipMapM3 (fun expr_F «local*» x => some (funccode.FUNC _ _ _)) _ _ _ = _›
    rw [fcode_eq] at *
    simp only [List.map_map, Function.comp_def, tgtype, mtype, List.map_id'] at htg hmt
    have l1 := mapM_length htg
    have l2 := mapM_length hgt
    have l3 := mapM_length hmt
    have l4 := mapM_length htt
    have l5 := mapM_length hrt
    have l6 := mapM_length hfx
    simp only [List.length_map] at l1 l2 l3 l4 l5 l6
    simp only [htg, hmt, hgt, htt, hfx, hrt, Option.some.injEq] at *
    subst_vars
    have h1 := alloctags_eq ‹«$alloctags» _ _ = _›
    have h2 := allocglobals_eq ‹«$allocglobals» _ _ _ = _›
    have h3 := allocmems_eq ‹«$allocmems» _ _ = _›
    have h4 := alloctables_eq ‹«$alloctables» _ _ _ = _›
    have h5 := allocdatas_eq ‹«$allocdatas» _ _ _ = _›
    have h6 := allocelems_eq ‹«$allocelems» _ _ _ = _›
    have h7 := allocfuncs_eq ‹«$allocfuncs» _ _ _ _ = _›
    simp only [Prod.mk.injEq] at h1 h2 h3 h4 h5 h6 h7
    obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨-, rfl, rfl⟩ := h2
    obtain ⟨rfl, rfl⟩ := h3
    obtain ⟨-, rfl, rfl⟩ := h4
    obtain ⟨-, rfl, rfl⟩ := h5
    obtain ⟨-, rfl, rfl⟩ := h6
    obtain ⟨-, -, rfl, -⟩ := h7
    have hx := ‹«$allocexports» _ _ = _›
    simp only [mi0Of, miOf, addrs, List.nil_append, List.length_map, List.append_eq,
      l1, l2, l3, l4, l5] at hx ⊢
    refine ⟨_, hx, ?_, ?_⟩
    · rfl
    · cases s; simp

/-! ## `$instantiate`의 닫힌 꼴 -/

theorem concat_eq {X : Type} : ∀ l : List (List X), «$concat_» X l = l.flatten
  | [] => by unfold «$concat_»; rfl
  | a :: l => by unfold «$concat_»; simp [concat_eq l]

/-- 데이터 세그먼트 초기화 명령 -/
def dataInstrs (datas : List data) : Option (List instr) :=
  ((List.range datas.length).mapM fun i =>
    (@uN.«%».ok? 32 i) >>= fun _ => (datas[i]? >>= fun v => some v) >>= fun d => «$rundata_» (uN.«%» i) d).map
    List.flatten

/-- 원소 세그먼트 초기화 명령 -/
def elemInstrs (elems : List elem) : Option (List instr) :=
  ((List.range elems.length).mapM fun i =>
    (@uN.«%».ok? 32 i) >>= fun _ => (elems[i]? >>= fun v => some v) >>= fun e => «$runelem_» (uN.«%» i) e).map
    List.flatten

def startInstrs : Option start → List instr
  | none => []
  | some (.START x) => [.CALL x]

/-- 전역 초기값 평가가 저장소에 남기는 임시 전역 -/
def tempGlobals (s : store) (gts : List globaltype) (vg : List val) : store :=
  { s with GLOBALS := s.GLOBALS ++ (gts.zip vg).map fun p => { TYPE := p.1, VALUE := p.2 } }

/-- `allocmodule_eq`의 저장소 -/
def storeOf (s : store) (mi : moduleinst) (tts : List tagtype) (gts : List globaltype) (vg : List val)
    (mts : List memtype) (tbts : List tabletype) (rt : List ref) (fdts : List deftype) (funcs : List func)
    (datas : List data) (rts : List reftype) (re : List (List ref)) : store :=
  { s with
    TAGS := s.TAGS ++ tts.map fun t => { TYPE := t }
    GLOBALS := s.GLOBALS ++ (gts.zip vg).map fun p => { TYPE := p.1, VALUE := p.2 }
    MEMS := s.MEMS ++ mts.map memInit
    TABLES := s.TABLES ++ (tbts.zip rt).map fun p => tableInit p.1 p.2
    FUNCS := s.FUNCS ++ ((fdts.zip (funcs.map fcode)).zip (List.replicate funcs.length mi)).map
      fun p => { TYPE := p.1.1, MODULE := p.2, CODE := p.1.2 }
    DATAS := s.DATAS ++ datas.map fun d => { BYTES := dbytes d }
    ELEMS := s.ELEMS ++ (rts.zip re).map fun p => { TYPE := p.1, REFS := p.2 } }

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]

set_option maxHeartbeats 16000000 in
/-- **인스턴스화의 닫힌 꼴** . 모듈마다 남는 가정은 작은 계산이다. -/
theorem instantiate_eq {ims : List «import»} {xs : List externaddr} {ix : ImpAddrs} (hxa : XA xs ix) {s : store} {c : config} {types : List type} {tags : List tag}
    {globals : List global} {mems : List mem} {tables : List table} {funcs : List func} {datas : List data}
    {elems : List elem} {start : Option start} {exports : List «export»}
    (h : «$instantiate» s (.MODULE (list.«%» types) (list.«%» ims) (list.«%» tags) (list.«%» globals)
      (list.«%» mems) (list.«%» tables) (list.«%» funcs) (list.«%» datas) (list.«%» elems) start
      (list.«%» exports)) xs = some c)
    {dts : List deftype} {tts : List tagtype} {gts : List globaltype} {mts : List memtype}
    {tbts : List tabletype} {rts : List reftype} {fdts : List deftype} {vg : List val} {rt : List ref}
    {re : List (List ref)} {id ie : List instr}
    (hdt : «$alloctypes» types = some dts)
    (htg : (tags.map tgtype).mapM (fun t => «$subst_all_tagtype» t (dts.map deftype.to_typeuse)) = some tts)
    (hgt : (globals.map gtype).mapM (fun t => «$subst_all_globaltype» t (dts.map deftype.to_typeuse)) = some gts)
    (hmt : (mems.map mtype).mapM (fun t => «$subst_all_memtype» t (dts.map deftype.to_typeuse)) = some mts)
    (htt : (tables.map ttype).mapM (fun t => «$subst_all_tabletype» t (dts.map deftype.to_typeuse)) = some tbts)
    (hrt : (elems.map ert).mapM (fun t => «$subst_all_reftype» t (dts.map deftype.to_typeuse)) = some rts)
    (hfx : (funcs.map fidx).mapM (fun x => dts[x.1]?) = some fdts)
    (hvg : (globals.map gexpr).mapM (cval (ix.funcs ++ addrs s.FUNCS.length funcs.length)) = some vg)
    (hvt : (tables.map texpr).mapM (cval (ix.funcs ++ addrs s.FUNCS.length funcs.length)) = some (rt.map ref.to_val))
    (hve : ∀ (k : Nat) (es : List expr) (rs : List ref), (elems.map eexprs)[k]? = some es → re[k]? = some rs →
      es.mapM (cval (ix.funcs ++ addrs s.FUNCS.length funcs.length)) = some (rs.map ref.to_val))
    (hvl : elems.length = re.length)
    (hid : dataInstrs datas = some id) (hie : elemInstrs elems = some ie) :
    let s1 := tempGlobals s (globals.map gtype) vg
    ∃ xi, «$allocexports» (mi0Of ix s1 tags.length globals.length mems.length tables.length funcs.length) exports
        = some xi ∧
      c = .«%;%» (.«%;%» (storeOf s1 (miOf ix dts s1 tags.length globals.length mems.length tables.length
          funcs.length datas.length elems.length xi) tts gts vg mts tbts rt fdts funcs datas rts re)
        { LOCALS := [], MODULE := miOf ix dts s1 tags.length globals.length mems.length tables.length
            funcs.length datas.length elems.length xi })
        (ie ++ (id ++ startInstrs start)) := by
  intro s1
  unfold «$instantiate» at h
  simp only at h
  split at h
  · simp at h
  · rename_i v hv
    subst h
    obtain ⟨g, -, hk⟩ := guessC_some hv
    clear hv
    destr
    try simp only at hk
    peel hk
    simp only [Option.some.injEq, Prod.mk.injEq] at hk
    destr; subst_vars
    clear_named' hk
    simp only [bind, Option.bind_eq_some_iff, Option.some.injEq] at *
    destr; undec; subst_vars
    simp only [Prod.mk.injEq] at *
    destr; subst_vars
    simp only [hxa.globals, hxa.funcs, Option.some.injEq, List.map_id'] at *
    subst_vars
    have e := hdt.symm.trans ‹«$alloctypes» types = some _›; simp only [Option.some.injEq] at e; subst e
    obtain ⟨rfl, rfl⟩ := zip2_inv (pa := gexpr) (pb := gtype) (fun _ _ => rfl) (fun _ _ => rfl)
      ‹zipMapM2 (fun expr_G globaltype' => _) _ _ = _›
    obtain ⟨rfl, rfl⟩ := zip2_inv (pa := texpr) (pb := ttype) (fun _ _ => rfl) (fun _ _ => rfl)
      ‹zipMapM2 (fun expr_T tabletype' => _) _ _ = _›
    obtain ⟨rfl, rfl⟩ := zip2_inv (pa := dbytes) (pb := dmode) (fun _ _ => rfl) (fun _ _ => rfl)
      ‹zipMapM2 (fun «byte*» datamode' => _) _ _ = _›
    obtain ⟨rfl, rfl, rfl⟩ := zip3_inv (pa := emode) (pb := eexprs) (pc := ert) (fun _ _ _ => rfl)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) ‹zipMapM3 (fun elemmode' «expr_E*» reftype' => _) _ _ _ = _›
    obtain ⟨rfl, hz1⟩ := evalglobals_eq ‹«$evalglobals» _ _ _ = _› hvg
    subst hz1
    obtain ⟨rfl, rfl⟩ := evalexprs_eq ‹«$evalexprs» _ _ = _› (by exact hvt)
    obtain ⟨hz3, rfl⟩ := evalexprss_eq ‹«$evalexprss» _ _ = _›
      (fun k es rs h1 h2 => by exact hve k es rs h1 h2) (by simpa using hvl)
    simp only [state.«%;%».injEq] at hz3
    obtain ⟨rfl, rfl⟩ := hz3
    obtain ⟨xi, hxi, rfl, rfl⟩ := allocmodule_eq hxa ‹«$allocmodule» _ _ _ _ _ _ = _› hdt htg hgt hmt htt hrt hfx
    simp only [dataInstrs, elemInstrs, bind] at hid hie
    rw [‹List.mapM (fun i_D => _) _ = _›] at hid
    rw [‹List.mapM (fun i_E => _) _ = _›] at hie
    simp only [Option.map_some, Option.some.injEq] at hid hie
    subst hid hie
    refine ⟨xi, hxi, ?_⟩
    have hs : ∀ o : Option idx, (Option.map (fun x => instr.CALL x) o).toList =
        startInstrs (Option.map (fun x => start.START x) o) := by
      intro o; cases o <;> rfl
    rw [hs, concat_eq, concat_eq]
    rfl

end

end Jeongbon.Assemble
