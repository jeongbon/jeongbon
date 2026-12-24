import Jeongbon.Assemble.Inst
import Jeongbon.Valid.Comp

/-!
# 계산하는 인스턴스화 (무신뢰, design.md 단계 6 인스턴스화)

IL의 `$alloctypes`·`$subst_*`는 `partial_fixpoint`라 커널이 계산하지 못한다. 검증기의 연료판(`crolldt`,
`csubst_*`, 결과가 `some`이면 IL 함수도 같은 값)을 써서 import 없는 모듈의 인스턴스화 결과 전체를
커널이 계산하는 함수 `cinst`로 만든다. 정리 `cinst_sound`: `cinst s m = some c'`이면 IL 인스턴스화의 결과는
`c'`뿐이다. 모듈마다 할 일은 `cinst emptyStore m`이 `some`인지 커널 계산으로 보이는 것 하나다.
-/

namespace Jeongbon.Assemble

open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Valid

/-! ## 타입 치환과 타입 할당의 계산판 -/

def tvsOf (tu : List typeuse) : Option (List typevar) :=
  List.mapM (fun i => (@uN.«%».ok? 32 i).bind fun _ => some (typevar._IDX (uN.«%» i))) (List.range tu.length)

/-- `$subst_all_X`의 몸체를 치환 함수 `g`로 묶은 것 -/
def sall {α : Type} (g : α → List typevar → List typeuse → Option α) (t : α) (tu : List typeuse) : Option α :=
  (tvsOf tu).bind fun tvs => g t tvs tu

theorem sall_le {α : Type} {g g' : α → List typevar → List typeuse → Option α}
    (hg : ∀ a b c r, g a b c = some r → g' a b c = some r) {t : α} {tu : List typeuse} {r : α}
    (h : sall g t tu = some r) : sall g' t tu = some r := by
  unfold sall at *
  simp only [Option.bind_eq_some_iff] at *
  obtain ⟨tvs, h1, h3⟩ := h
  exact ⟨tvs, h1, hg _ _ _ _ h3⟩

theorem subst_all_globaltype_eq : «$subst_all_globaltype» = sall «$subst_globaltype» := by
  funext t tu; unfold «$subst_all_globaltype» sall tvsOf; simp [bind]
theorem subst_all_tabletype_eq : «$subst_all_tabletype» = sall «$subst_tabletype» := by
  funext t tu; unfold «$subst_all_tabletype» sall tvsOf; simp [bind]
theorem subst_all_reftype_eq : «$subst_all_reftype» = sall «$subst_reftype» := by
  funext t tu; unfold «$subst_all_reftype» sall tvsOf; simp [bind]

theorem csall_globaltype {t : globaltype} {tu : List typeuse} {r : globaltype}
    (h : sall «csubst_globaltype» t tu = some r) : «$subst_all_globaltype» t tu = some r := by
  rw [subst_all_globaltype_eq]; exact sall_le (fun _ _ _ _ h => opt_le_some («csubst_globaltype».le _ _ _) h) h
theorem csall_tabletype {t : tabletype} {tu : List typeuse} {r : tabletype}
    (h : sall «csubst_tabletype» t tu = some r) : «$subst_all_tabletype» t tu = some r := by
  rw [subst_all_tabletype_eq]; exact sall_le (fun _ _ _ _ h => opt_le_some («csubst_tabletype».le _ _ _) h) h
theorem csall_reftype {t : reftype} {tu : List typeuse} {r : reftype}
    (h : sall «csubst_reftype» t tu = some r) : «$subst_all_reftype» t tu = some r := by
  rw [subst_all_reftype_eq]; exact sall_le (fun _ _ _ _ h => opt_le_some («csubst_reftype».le _ _ _) h) h

def csubst_all_deftypes : List deftype → List typeuse → Option (List deftype)
  | [], _ => some []
  | dt :: dts, tu => do
    let a ← «csubst_all_deftype» dt tu
    let b ← csubst_all_deftypes dts tu
    some ([a] ++ b)

theorem csubst_all_deftypes_le : ∀ {dts : List deftype} {tu : List typeuse} {r : List deftype},
    csubst_all_deftypes dts tu = some r → «$subst_all_deftypes» dts tu = some r
  | [], tu, r, h => by
    simp [csubst_all_deftypes] at h; subst h
    unfold «$subst_all_deftypes»; rfl
  | dt :: dts, tu, r, h => by
    simp only [csubst_all_deftypes, bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    unfold «$subst_all_deftypes»
    simp [opt_le_some («csubst_all_deftype».le _ _) ha, csubst_all_deftypes_le hb, bind, Option.bind]

/-- 타입 할당의 계산판: 목록을 뒤집어 앞에서부터(원래로는 끝에서부터) 쌓는다 -/
def calloctypesR : List type → Option (List deftype)
  | [] => some []
  | .TYPE rt :: rest => do
    let d ← calloctypesR rest
    let _ ← @uN.«%».ok? 32 d.length
    let r ← «crolldt» (uN.«%» d.length) rt
    let d' ← csubst_all_deftypes r (d.map deftype.to_typeuse)
    some (d ++ d')

def calloctypes (l : List type) : Option (List deftype) := calloctypesR l.reverse

theorem calloctypesR_le : ∀ {l : List type} {d : List deftype},
    calloctypesR l = some d → «$alloctypes» l.reverse = some d
  | [], d, h => by
    simp [calloctypesR] at h; subst h
    unfold «$alloctypes»; rfl
  | .TYPE rt :: rest, d, h => by
    simp only [calloctypesR, bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨d0, h0, u, hu, r, hr, d', hd', rfl⟩ := h
    have ih := calloctypesR_le h0
    unfold «$alloctypes»
    simp only [List.reverse_cons, List.length_append, List.length_reverse, List.length_cons,
      List.length_nil, Nat.add_sub_cancel]
    rw [List.take_left' (by simp), List.drop_left' (by simp)]
    simp [ih, hu, opt_le_some («crolldt».le _ _) hr, csubst_all_deftypes_le hd', bind, Option.bind]

theorem calloctypes_le {l : List type} {d : List deftype} (h : calloctypes l = some d) :
    «$alloctypes» l = some d := by
  have := calloctypesR_le h
  simpa using this

/-! ## 상수 식의 참조 값 -/

def cref (fa : List Nat) : expr → Option ref
  | [.«REF.NULL» _] => some .«REF.NULL_ADDR»
  | [.«REF.FUNC» x] => (fa[uval x]?).map .«REF.FUNC_ADDR»
  | _ => none

theorem cval_of_cref {fa : List Nat} {e : expr} {r : ref} (h : cref fa e = some r) :
    cval fa e = some r.to_val := by
  match e, h with
  | [.«REF.NULL» _], h => simp [cref] at h; subst h; rfl
  | [.«REF.FUNC» x], h =>
    simp only [cref, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, rfl⟩ := h
    simp [cval, instrVal?, ha, ref.to_val]

theorem mapM_cval_of_cref {fa : List Nat} :
    ∀ {es : List expr} {rs : List ref}, es.mapM (cref fa) = some rs → es.mapM (cval fa) = some (rs.map ref.to_val)
  | [], rs, h => by simp at h; subst h; rfl
  | e :: es, rs, h => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨r, hr, rs', hrs, rfl⟩ := h
    simp [cval_of_cref hr, mapM_cval_of_cref hrs]

/-! ## 계산하는 인스턴스화 -/

/-- 모듈의 인스턴스화 결과 (커널 계산). `ix`는 import로 받은 주소들이다. -/
def cinst (s : store) (ix : ImpAddrs) : module → Option config
  | .MODULE (list.«%» types) (list.«%» _) (list.«%» tags) (list.«%» globals) (list.«%» mems)
      (list.«%» tables) (list.«%» funcs) (list.«%» datas) (list.«%» elems) start (list.«%» exports) => do
    let dts ← calloctypes types
    let tu := dts.map deftype.to_typeuse
    let tts ← (tags.map tgtype).mapM fun t => «csubst_all_tagtype» t tu
    let gts ← (globals.map gtype).mapM fun t => sall «csubst_globaltype» t tu
    let mts ← (mems.map mtype).mapM fun t => «$subst_all_memtype» t tu
    let tbts ← (tables.map ttype).mapM fun t => sall «csubst_tabletype» t tu
    let rts ← (elems.map ert).mapM fun t => sall «csubst_reftype» t tu
    let fdts ← (funcs.map fidx).mapM fun x => dts[x.1]?
    let fa := ix.funcs ++ addrs s.FUNCS.length funcs.length
    let vg ← (globals.map gexpr).mapM (cval fa)
    let rt ← (tables.map texpr).mapM (cref fa)
    let re ← (elems.map eexprs).mapM fun es => es.mapM (cref fa)
    let id ← dataInstrs datas
    let ie ← elemInstrs elems
    let s1 := tempGlobals s (globals.map gtype) vg
    let xi ← «$allocexports» (mi0Of ix s1 tags.length globals.length mems.length tables.length funcs.length) exports
    let mi := miOf ix dts s1 tags.length globals.length mems.length tables.length funcs.length datas.length
      elems.length xi
    some (.«%;%» (.«%;%» (storeOf s1 mi tts gts vg mts tbts rt fdts funcs datas rts re) { LOCALS := [], MODULE := mi })
      (ie ++ (id ++ startInstrs start)))

theorem mapM_le {α β : Type} {f g : α → Option β} (hfg : ∀ a b, f a = some b → g a = some b) :
    ∀ {l : List α} {r : List β}, l.mapM f = some r → l.mapM g = some r
  | [], r, h => h
  | a :: l, r, h => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h ⊢
    obtain ⟨b, hb, bs, hbs, rfl⟩ := h
    exact ⟨b, hfg _ _ hb, bs, mapM_le hfg hbs, rfl⟩

theorem mapM_getElem {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {r : List β} {k : Nat} {a : α} {b : β}, l.mapM f = some r → l[k]? = some a → r[k]? = some b →
      f a = some b
  | [], r, k, a, b, _, h, _ => by simp at h
  | x :: l, r, k, a, b, h, ha, hb => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨y, hy, ys, hys, rfl⟩ := h
    cases k with
    | zero => simp at ha hb; subst ha hb; exact hy
    | succ k => simp at ha hb; exact mapM_getElem hys ha hb

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]

/-- **계산하는 인스턴스화의 건전성** -/
theorem cinst_sound {xs : List externaddr} {ix : ImpAddrs} (hxa : XA xs ix) {s : store} {m : module} {c c' : config} (hc : cinst s ix m = some c')
    (h : «$instantiate» s m xs = some c) : c = c' := by
  match m, hc, h with
  | .MODULE (list.«%» types) (list.«%» ims) (list.«%» tags) (list.«%» globals) (list.«%» mems)
      (list.«%» tables) (list.«%» funcs) (list.«%» datas) (list.«%» elems) start (list.«%» exports), hc, h =>
    simp only [cinst, bind, Option.bind_eq_some_iff, Option.some.injEq] at hc
    obtain ⟨dts, hdt, tts, htg, gts, hgt, mts, hmt, tbts, htt, rts, hrt, fdts, hfx, vg, hvg, rt, hvt, re, hve,
      id, hid, ie, hie, xi, hxi, rfl⟩ := hc
    obtain ⟨xi', hxi', hc⟩ := instantiate_eq hxa h (calloctypes_le hdt)
      (mapM_le (fun a b h => opt_le_some («csubst_all_tagtype».le _ _) h) htg)
      (mapM_le (fun _ _ => csall_globaltype) hgt)
      hmt
      (mapM_le (fun _ _ => csall_tabletype) htt)
      (mapM_le (fun _ _ => csall_reftype) hrt)
      hfx hvg (mapM_cval_of_cref hvt)
      (fun k es rs h1 h2 => mapM_cval_of_cref (mapM_getElem hve h1 h2))
      (by have := mapM_length hve; simpa using this.symm)
      hid hie
    rw [hxi] at hxi'
    simp only [Option.some.injEq] at hxi'
    subst hxi'
    exact hc

end

end Jeongbon.Assemble
