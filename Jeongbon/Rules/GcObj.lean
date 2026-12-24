import Jeongbon.Rules.Heap
import Jeongbon.Rules.Gc

/-!
# GC 구조체·배열 명령 규칙: 만들기, 읽기, 쓰기, 길이 (무신뢰, design.md 8.8)

형은 가리지 않는다. 칸의 형 `zt`가 무엇이든 값과 칸을 오가는 것은 명세의 `$packfield_`, `$unpackfield_`가 정한다.
- `ArrTy m x mt zt`, `StTy m x ts`: 모듈의 형 `x`가 이런 배열·구조체 형이다.
- 결과 저장소는 모두 `sheap`이라 메모리·전역·표의 사실은 그대로 지나간다.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Jeongbon.Rules
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab

/-- 모듈 `m`의 형 `x`는 칸의 형이 `zt`인 배열이다 -/
def ArrTy (m : moduleinst) (x : idx) (mt : Option «mut») (zt : storagetype) : Prop :=
  storagetype.wf zt ∧ ∃ dt, m.TYPES[uval x]? = some dt ∧ Expand dt (.ARRAY (.«%%» mt zt))

/-- 모듈 `m`의 형 `x`는 칸들의 형이 `ts`인 구조체다 -/
def StTy (m : moduleinst) (x : idx) (ts : List (Option «mut» × storagetype)) : Prop :=
  (∀ p ∈ ts, storagetype.wf p.2) ∧ ts.length < 2 ^ 32 ∧
    ∃ dt, m.TYPES[uval x]? = some dt ∧ Expand dt (.STRUCT (list.«%» (ts.map fun p => .«%%» p.1 p.2)))

theorem type_mk {S : store} {F : frame} {x : idx} {dt : deftype} (h : F.MODULE.TYPES[uval x]? = some dt) :
    («$type» (.«%;%» S F) x >>= fun v => some v) = some dt := by
  cases x; simp only [uval] at h; simp [«$type», «$fof», «$frame», h, bind, Option.bind]

theorem type_wf {S : store} {F : frame} {x : idx} {dt : deftype} (hz : state.wf (.«%;%» S F))
    (h : F.MODULE.TYPES[uval x]? = some dt) : deftype.wf dt := by
  cases hz with
  | «%;%» h1 h2 =>
    cases h2 with
    | mk _ h3 =>
      cases h3 with
      | mk h4 _ => exact h4 _ (List.mem_of_getElem? h)

/-! ## 값과 칸 -/

theorem mkuN_wf' {N i : Nat} : uN.wf N (mkuN N i) := by
  have h1 := Nat.two_pow_pos N
  have h2 : (((2 : Nat) ^ N : Nat) : Int) - ((1 : Nat) : Int) = ((2 ^ N - 1 : Nat) : Int) := by omega
  have h3 := Nat.mod_lt i h1
  refine .«%» ?_
  rw [h2]
  simp only [intToNat, Int.natCast_nonneg, if_true, Option.bind, bind, Int.toNat_natCast]
  simp; omega

theorem c32_inj {a b : Nat} (h : instr.CONST .I32 (uN.«%» a) = instr.CONST .I32 (uN.«%» b)) : a = b := by
  injection h with _ h; injection h

theorem v2f_wf {v : val} (h : val.wf v) : fieldval.wf v.to_fieldval := by
  cases h <;> constructor <;> assumption

theorem pack_wf {zt : storagetype} {v : val} {fv : fieldval} (hv : val.wf v) (h : «$packfield_» zt v = some fv) : fieldval.wf fv := by
  cases zt
  case I8 =>
    cases v <;> simp only [«$packfield_», reduceCtorEq] at h
    rename_i t c; cases t <;> simp only [«$packfield_», reduceCtorEq, Option.some.injEq] at h
    subst h; exact .PACK mkuN_wf'
  case I16 =>
    cases v <;> simp only [«$packfield_», reduceCtorEq] at h
    rename_i t c; cases t <;> simp only [«$packfield_», reduceCtorEq, Option.some.injEq] at h
    subst h; exact .PACK mkuN_wf'
  all_goals (simp only [«$packfield_», Option.some.injEq] at h; subst h; exact v2f_wf hv)

set_option maxHeartbeats 4000000 in
theorem unpack_wf {zt : storagetype} {s : Option sx} {v : val} {fv : fieldval} (hf : fieldval.wf fv)
    (h : «$unpackfield_» zt s fv = some v) : val.wf v := by
  cases zt <;> cases s <;> cases fv
  all_goals first
    | (simp only [«$unpackfield_», reduceCtorEq] at h; done)
    | (simp only [«$unpackfield_», Option.some.injEq] at h; subst h; cases hf; constructor <;> assumption)
    | (simp only [«$unpackfield_», Option.some.injEq] at h; subst h; constructor)
    | (rename_i t c; cases t <;> simp only [«$unpackfield_», reduceCtorEq, Option.some.injEq] at h <;> subst h <;>
        exact .CONST (by first | exact mkuN_wf' | (cases ‹sx› <;> exact mkuN_wf')))

theorem mapM_wf {zt : storagetype} : ∀ {vs : List val} {fs : List fieldval}, (∀ v ∈ vs, val.wf v) →
    vs.mapM («$packfield_» zt) = some fs → ∀ f ∈ fs, fieldval.wf f
  | [], fs, _, h => by simp at h; subst h; simp
  | v :: vs, fs, hv, h => by
    simp only [List.mapM_cons, bind, Option.bind] at h
    cases h1 : «$packfield_» zt v with
    | none => simp [h1] at h
    | some f =>
      cases h2 : vs.mapM («$packfield_» zt) with
      | none => simp [h1, h2] at h
      | some fs' =>
        simp [h1, h2, pure] at h; subst h
        have ih := mapM_wf (fun v hv' => hv v (by simp [hv'])) h2
        intro f' hf'; simp at hf'; rcases hf' with rfl | hf'
        · exact pack_wf (hv v (by simp)) h1
        · exact ih f' hf'

theorem mapM_len {α β : Type} {g : α → Option β} : ∀ {vs : List α} {fs : List β}, vs.mapM g = some fs → fs.length = vs.length
  | [], fs, h => by simp at h; subst h; rfl
  | v :: vs, fs, h => by
    simp only [List.mapM_cons, bind, Option.bind] at h
    cases h1 : g v with
    | none => simp [h1] at h
    | some f =>
      cases h2 : vs.mapM g with
      | none => simp [h1, h2] at h
      | some fs' => simp [h1, h2, pure] at h; subst h; simp [mapM_len h2]

theorem mapM_rep {α β : Type} {g : α → Option β} {a : α} {b : β} (h : g a = some b) :
    ∀ n, (List.replicate n a).mapM g = some (List.replicate n b)
  | 0 => rfl
  | n + 1 => by simp [List.replicate_succ, List.mapM_cons, h, mapM_rep h n, bind, Option.bind, pure]

/-- 구조체의 칸을 차례로 싼다 -/
def spacks (vs : List val) (ts : List (Option «mut» × storagetype)) : Option (List fieldval) :=
  zipMapM2 (fun v zt => «$packfield_» zt v) vs (ts.map Prod.snd)

theorem zipM_wf : ∀ {vs : List val} {zs : List storagetype} {fs : List fieldval}, (∀ v ∈ vs, val.wf v) →
    zipMapM2 (fun v zt => «$packfield_» zt v) vs zs = some fs → ∀ f ∈ fs, fieldval.wf f
  | [], [], fs, _, h => by simp [zipMapM2] at h; subst h; simp
  | [], _ :: _, fs, _, h => by simp [zipMapM2] at h
  | _ :: _, [], fs, _, h => by simp [zipMapM2] at h
  | v :: vs, z :: zs, fs, hv, h => by
    simp only [zipMapM2] at h
    cases h1 : «$packfield_» z v with
    | none => simp [h1] at h
    | some f =>
      cases h2 : zipMapM2 (fun v zt => «$packfield_» zt v) vs zs with
      | none => simp [h1, h2] at h
      | some fs' =>
        simp [h1, h2] at h; subst h
        have ih := zipM_wf (fun v hv' => hv v (by simp [hv'])) h2
        intro f' hf'; simp at hf'; rcases hf' with rfl | hf'
        · exact pack_wf (hv v (by simp)) h1
        · exact ih f' hf'

theorem zipM_len : ∀ {vs : List val} {zs : List storagetype} {fs : List fieldval},
    zipMapM2 (fun v zt => «$packfield_» zt v) vs zs = some fs → vs.length = zs.length
  | [], [], fs, h => rfl
  | [], _ :: _, fs, h => by simp [zipMapM2] at h
  | _ :: _, [], fs, h => by simp [zipMapM2] at h
  | v :: vs, z :: zs, fs, h => by
    simp only [zipMapM2] at h
    cases h1 : «$packfield_» z v with
    | none => simp [h1] at h
    | some f =>
      cases h2 : zipMapM2 (fun v zt => «$packfield_» zt v) vs zs with
      | none => simp [h1, h2] at h
      | some fs' => simp [zipM_len h2]

/-- 구조체 형을 목록 둘로 읽는 명세의 식 -/
theorem zipM_ft : ∀ (ts : List (Option «mut» × storagetype)),
    zipMapM2 (fun m zt => some (fieldtype.«%%» m zt)) (ts.map Prod.fst) (ts.map Prod.snd) = some (ts.map fun p => .«%%» p.1 p.2)
  | [] => rfl
  | p :: ts => by simp [zipMapM2, zipM_ft ts]

theorem zipM_ft_inv : ∀ {ms : List (Option «mut»)} {zs : List storagetype} {l : List fieldtype},
    zipMapM2 (fun m zt => some (fieldtype.«%%» m zt)) ms zs = some l →
    ∃ ts : List (Option «mut» × storagetype), ms = ts.map Prod.fst ∧ zs = ts.map Prod.snd ∧ l = ts.map fun p => .«%%» p.1 p.2
  | [], [], l, h => by simp [zipMapM2] at h; subst h; exact ⟨[], rfl, rfl, rfl⟩
  | [], _ :: _, l, h => by simp [zipMapM2] at h
  | _ :: _, [], l, h => by simp [zipMapM2] at h
  | m :: ms, z :: zs, l, h => by
    simp only [zipMapM2, Option.bind_some, Option.map_eq_some_iff] at h
    obtain ⟨l', h1, rfl⟩ := h
    obtain ⟨ts, rfl, rfl, rfl⟩ := zipM_ft_inv h1
    exact ⟨(m, z) :: ts, rfl, rfl, rfl⟩

theorem ft_inj : ∀ {ts ts' : List (Option «mut» × storagetype)},
    (ts.map fun p => fieldtype.«%%» p.1 p.2) = (ts'.map fun p => fieldtype.«%%» p.1 p.2) → ts = ts'
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | (a, b) :: ts, (c, d) :: ts', h => by
    simp only [List.map_cons, List.cons.injEq, fieldtype.«%%».injEq] at h
    obtain ⟨⟨rfl, rfl⟩, h⟩ := h
    rw [ft_inj h]

/-- 명세가 적는 구조체 형의 식 -/
abbrev stE (ms : List (Option «mut»)) (zs : List storagetype) : Option comptype :=
  ((((((zipMapM2 (fun m zt => some (fieldtype.«%%» m zt)) ms zs) >>= fun v => some v) >>= fun v =>
    (@list.«%».ok? fieldtype v) >>= fun _ => some (@list.«%» fieldtype v)) >>= fun v => some v) >>= fun v => some (comptype.STRUCT v)) >>= fun v => some v)

theorem stE_ok {ts : List (Option «mut» × storagetype)} (h : ts.length < 2 ^ 32) :
    stE (ts.map Prod.fst) (ts.map Prod.snd) = some (.STRUCT (list.«%» (ts.map fun p => .«%%» p.1 p.2))) := by
  have h' : ts.length < 4294967296 := h
  simp only [stE, zipM_ft]
  simp [list.«%».ok?, h', bind, Option.bind]

/-- 명세의 조건으로 읽은 구조체 형은 우리가 아는 그것이다 -/
theorem st_inv {dt : deftype} {ts : List (Option «mut» × storagetype)} {ms : List (Option «mut»)} {zs : List storagetype}
    (h : Expand dt (.STRUCT (list.«%» (ts.map fun p => .«%%» p.1 p.2)))) (h1 : (stE ms zs).isSome = true)
    (h2 : ∀ c, stE ms zs = some c → Expand dt c) : zs = ts.map Prod.snd := by
  cases hl : zipMapM2 (fun m zt => some (fieldtype.«%%» m zt)) ms zs with
  | none => simp [stE, hl, bind, Option.bind] at h1
  | some l =>
    obtain ⟨ts', rfl, rfl, rfl⟩ := zipM_ft_inv hl
    by_cases hlen : ts'.length < 2 ^ 32
    · have := expand_det h (h2 _ (stE_ok hlen))
      simp only [comptype.STRUCT.injEq, list.«%».injEq] at this
      rw [ft_inj this]
    · have hlen' : ¬ ts'.length < 4294967296 := hlen
      simp only [stE, zipM_ft] at h1
      simp [list.«%».ok?, hlen', bind, Option.bind] at h1

theorem arr_inv {dt : deftype} {m1 m2 : Option «mut»} {z1 z2 : storagetype} (h1 : Expand dt (.ARRAY (.«%%» m1 z1)))
    (h2 : Expand dt (.ARRAY (.«%%» m2 z2))) : z1 = z2 := by
  have := expand_det h1 h2
  simp only [comptype.ARRAY.injEq, fieldtype.«%%».injEq] at this; exact this.2

/-! ## 힙만 바뀐 저장소의 적격성 -/

theorem arr_push_wf {S : store} {F : frame} {ai : arrayinst} (hz : state.wf (.«%;%» S F)) (h : arrayinst.wf ai) :
    state.wf (.«%;%» (sheap S S.STRUCTS (S.ARRAYS ++ [ai]) S.EXNS) F) := by
  cases hz with
  | «%;%» hS hF =>
    obtain ⟨a, b, c⟩ := store_heap_wf hS
    refine .«%;%» (sheap_wf hS a ?_ c) hF
    intro e he; simp at he; rcases he with he | rfl
    · exact b e he
    · exact h
theorem st_push_wf {S : store} {F : frame} {si : structinst} (hz : state.wf (.«%;%» S F)) (h : structinst.wf si) :
    state.wf (.«%;%» (sheap S (S.STRUCTS ++ [si]) S.ARRAYS S.EXNS) F) := by
  cases hz with
  | «%;%» hS hF =>
    obtain ⟨a, b, c⟩ := store_heap_wf hS
    refine .«%;%» (sheap_wf hS ?_ b c) hF
    intro e he; simp at he; rcases he with he | rfl
    · exact a e he
    · exact h
theorem arr_set_wf {S : store} {F : frame} {p : Nat} {ai : arrayinst} (hz : state.wf (.«%;%» S F)) (h : arrayinst.wf ai) :
    state.wf (.«%;%» (sheap S S.STRUCTS (S.ARRAYS.set p ai) S.EXNS) F) := by
  cases hz with
  | «%;%» hS hF =>
    obtain ⟨a, b, c⟩ := store_heap_wf hS
    refine .«%;%» (sheap_wf hS a ?_ c) hF
    intro e he; rcases List.mem_or_eq_of_mem_set he with he | rfl
    · exact b e he
    · exact h
theorem st_set_wf {S : store} {F : frame} {p : Nat} {si : structinst} (hz : state.wf (.«%;%» S F)) (h : structinst.wf si) :
    state.wf (.«%;%» (sheap S (S.STRUCTS.set p si) S.ARRAYS S.EXNS) F) := by
  cases hz with
  | «%;%» hS hF =>
    obtain ⟨a, b, c⟩ := store_heap_wf hS
    refine .«%;%» (sheap_wf hS ?_ b c) hF
    intro e he; rcases List.mem_or_eq_of_mem_set he with he | rfl
    · exact a e he
    · exact h

theorem arr_wf_of {S : store} {F : frame} {p : Nat} {ai : arrayinst} (hz : state.wf (.«%;%» S F)) (h : S.ARRAYS[p]? = some ai) :
    deftype.wf ai.TYPE ∧ ∀ f ∈ ai.FIELDS, fieldval.wf f := by
  cases hz with
  | «%;%» hS hF =>
    have := (store_heap_wf hS).2.1 _ (List.mem_of_getElem? h)
    cases this with | mk a b => exact ⟨a, b⟩
theorem st_wf_of {S : store} {F : frame} {p : Nat} {si : structinst} (hz : state.wf (.«%;%» S F)) (h : S.STRUCTS[p]? = some si) :
    deftype.wf si.TYPE ∧ ∀ f ∈ si.FIELDS, fieldval.wf f := by
  cases hz with
  | «%;%» hS hF =>
    have := (store_heap_wf hS).1 _ (List.mem_of_getElem? h)
    cases this with | mk a b => exact ⟨a, b⟩

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]
  {R : Foot}

theorem vwfi {v : val} (h : instr.wf v.to_instr) : val.wf v := by
  obtain ⟨vals, h1, h2⟩ := vals_of_allVal (allVal_map [v]) (by simpa [WfL] using h)
  have := map_to_instr_inj h1; subst this; exact h2 v (by simp)

theorem ops_vals {V : List instr} {k : Nat} {vs : List val} (hV : WfL V) (hops : V.drop (V.length - k) = vs.map val.to_instr) :
    ∀ v ∈ vs, val.wf v := by
  have : WfL (vs.map val.to_instr) := by rw [← hops]; exact fun v hv => hV v (List.mem_of_mem_drop hv)
  exact fun v hv => vwfi (this _ (List.mem_map_of_mem hv))

/-! ## 배열 만들기 -/

theorem wp_array_new_fixed_e {Φ : state → List instr → Prop} {S : store} {F : frame} {V rest : List instr} {x : idx} {k : Nat}
    {vs : List val} {mt : Option «mut»} {zt : storagetype} {fs : List fieldval}
    (ht : ArrTy F.MODULE x mt zt) (hops : V.drop (V.length - k) = vs.map val.to_instr) (hl : vs.length = k)
    (hp : vs.mapM («$packfield_» zt) = some fs) (hk32 : k < 2 ^ 32) (hR : ∀ s s', R.keep s s')
    (hz : state.wf (.«%;%» S F)) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest) (hx : idx.wf x)
    (hk : ∀ a dt, a = S.ARRAYS.length → (S.ARRAYS ++ [⟨dt, fs⟩])[a]? = some ⟨dt, fs⟩ →
      state.wf (.«%;%» (sheap S S.STRUCTS (S.ARRAYS ++ [⟨dt, fs⟩]) S.EXNS) F) →
      WPK R Φ (.«%;%» (sheap S S.STRUCTS (S.ARRAYS ++ [⟨dt, fs⟩]) S.EXNS) F) (V.take (V.length - k) ++ [.«REF.ARRAY_ADDR» a] ++ rest)) :
    WPK R Φ (.«%;%» S F) (V ++ [.«ARRAY.NEW_FIXED» x (uN.«%» k)] ++ rest) := by
  subst hl
  obtain ⟨hzt, dt, h1, h2⟩ := ht
  have hvs := ops_vals hV hops
  have hai : arrayinst.wf ⟨dt, fs⟩ := .mk (type_wf hz h1) (mapM_wf hvs hp)
  have hz' := arr_push_wf hz hai
  have e0 := type_mk (S := S) h1
  have hfl := mapM_len hp
  refine wp_ops_e (ops := vs.map val.to_instr) hops (by simp) hz hVa hV hrest rfl (by simp) (by simp) (.«ARRAY.NEW_FIXED» hx (u32wf _ hk32))
    ⟨_, [.«REF.ARRAY_ADDR» S.ARRAYS.length], «Base.ARRAY.NEW_FIXED.sound» (.«s_array.new_fixed» (n' := vs.length) («val*» := vs) (zt := zt) («mut?» := mt) (ai := ⟨dt, fs⟩)
      (by simp [uok32 hk32]) hz hvs hx hai hzt (by rw [e0]; rfl) (fun dt' hd => by rw [e0] at hd; injection hd with hd; subst hd; exact h2) ?_), hz', wfL_one .«REF.ARRAY_ADDR»⟩ ?_
  · rw [e0]; simp [hp, hfl, bind, Option.bind, «$s», «$store»]
  · intro V2 z' l'' hb
    change «Base.ARRAY.NEW_FIXED» _ _ at hb
    generalize hc : config.«%;%» _ (_ ++ _) = cf at hb
    generalize hc' : config.«%;%» z' l'' = cf' at hb
    cases hb with
    | @«s_array.new_fixed» z0 n0 vs' x' ai a mt' zt' g1 g2 g3 g4 g5 g6 g7 g8 g9 =>
      injection hc with e1 e2; injection hc' with e3 e4; subst e1
      obtain ⟨rfl, e5⟩ := snoc_inv (show V2 ++ [_] = vs'.map val.to_instr ++ [_] from e2)
      injection e5 with e5 e6; subst e5; injection e6 with e6; subst e6
      have hlen : vs'.length = vs.length := by
        by_cases h : vs'.length = vs.length
        · exact h
        · simp [h, bind, Option.bind] at g1
      refine ⟨by simpa using hlen, fun he => ?_⟩
      obtain rfl := map_to_instr_inj he
      obtain rfl := arr_inv (g8 _ e0) h2
      rw [e0] at g9
      simp [hp, hfl, bind, Option.bind, «$s», «$store»] at g9
      obtain ⟨g9, g10⟩ := g9
      obtain rfl := ofDec g9; subst g10
      subst e3 e4
      exact ⟨.inr (hR _ _), hk _ dt rfl (get_new _ _) hz'⟩

/-- 값 목록을 막 얹은 뒤의 `array.new_fixed` -/
theorem wp_new_fixed_after {Φ : state → List instr → Prop} {S : store} {F : frame} {A rest : List instr} {x : idx} {k : Nat}
    {vs : List val} {mt : Option «mut»} {zt : storagetype} {fs : List fieldval}
    (ht : ArrTy F.MODULE x mt zt) (hl : vs.length = k) (hvs : ∀ v ∈ vs, val.wf v)
    (hp : vs.mapM («$packfield_» zt) = some fs) (hk32 : k < 2 ^ 32) (hR : ∀ s s', R.keep s s')
    (hz : state.wf (.«%;%» S F)) (hVa : AllVal A) (hV : WfL A) (hrest : WfL rest) (hx : idx.wf x)
    (hk : ∀ a dt, a = S.ARRAYS.length → (S.ARRAYS ++ [⟨dt, fs⟩])[a]? = some ⟨dt, fs⟩ →
      state.wf (.«%;%» (sheap S S.STRUCTS (S.ARRAYS ++ [⟨dt, fs⟩]) S.EXNS) F) →
      WPK R Φ (.«%;%» (sheap S S.STRUCTS (S.ARRAYS ++ [⟨dt, fs⟩]) S.EXNS) F) (A ++ [.«REF.ARRAY_ADDR» a] ++ rest)) :
    WPK R Φ (.«%;%» S F) (A ++ (vs.map val.to_instr ++ [.«ARRAY.NEW_FIXED» x (uN.«%» k)]) ++ rest) := by
  have e : (A ++ vs.map val.to_instr).length - k = A.length := by simp [hl]
  have := wp_array_new_fixed_e (R := R) (Φ := Φ) (V := A ++ vs.map val.to_instr) (rest := rest) (k := k) (vs := vs) ht
    (by rw [e]; simp) hl hp hk32 hR hz (allVal_append.mpr ⟨hVa, allVal_map _⟩) (wfL_append.mpr ⟨hV, wfL_vals hvs⟩) hrest hx
    (by rw [e]; simpa using hk)
  simpa using this

theorem rep_wf {n : Nat} {v : val} (h : val.wf v) : ∀ w ∈ List.replicate n v, val.wf w := fun w hw => by
  rw [(List.mem_replicate.mp hw).2]; exact h

theorem wp_array_new_e {Φ : state → List instr → Prop} {S : store} {F : frame} {V rest : List instr} {x : idx} {n : Nat}
    {v : val} {mt : Option «mut»} {zt : storagetype} {fv : fieldval}
    (ht : ArrTy F.MODULE x mt zt) (hops : V.drop (V.length - 2) = [v.to_instr, .CONST .I32 (uN.«%» n)])
    (hp : «$packfield_» zt v = some fv) (hn : n < 2 ^ 32) (hR : ∀ s s', R.keep s s')
    (hz : state.wf (.«%;%» S F)) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest) (hx : idx.wf x)
    (hk : ∀ a dt, a = S.ARRAYS.length → (S.ARRAYS ++ [⟨dt, List.replicate n fv⟩])[a]? = some ⟨dt, List.replicate n fv⟩ →
      state.wf (.«%;%» (sheap S S.STRUCTS (S.ARRAYS ++ [⟨dt, List.replicate n fv⟩]) S.EXNS) F) →
      WPK R Φ (.«%;%» (sheap S S.STRUCTS (S.ARRAYS ++ [⟨dt, List.replicate n fv⟩]) S.EXNS) F) (V.take (V.length - 2) ++ [.«REF.ARRAY_ADDR» a] ++ rest)) :
    WPK R Φ (.«%;%» S F) (V ++ [.«ARRAY.NEW» x] ++ rest) := by
  have how : WfL [v.to_instr, .CONST .I32 (uN.«%» n)] := by rw [← hops]; exact fun v hv => hV v (List.mem_of_mem_drop hv)
  have hv : val.wf v := vwfi (how _ (by simp))
  have hi : instr.wf (.«ARRAY.NEW» x) := .«ARRAY.NEW» hx
  have hrw : WfL (List.replicate n v.to_instr ++ [.«ARRAY.NEW_FIXED» x (uN.«%» n)]) :=
    wfL_append.mpr ⟨by rw [← List.map_replicate]; exact wfL_vals (rep_wf hv), wfL_one (.«ARRAY.NEW_FIXED» hx (u32wf _ hn))⟩
  refine wp_ops_e hops rfl hz hVa hV hrest rfl (by simp) (by simp) hi
    ⟨_, _, «Base.ARRAY.NEW.sound» (.«p_array.new» (val' := v) (n' := n) (x := x) (by simp [uok32 hn]) (by simp [uok32 hn]) hv hx hz
      (wfL_append.mpr ⟨how, wfL_one hi⟩) hrw), hz, hrw⟩ ?_
  intro V2 z' l'' hb
  change «Base.ARRAY.NEW» _ _ at hb
  generalize hc : config.«%;%» _ (_ ++ _) = cf at hb
  generalize hc' : config.«%;%» z' l'' = cf' at hb
  cases hb with
  | @«p_array.new» v' n' x' zB g1 g2 g3 g4 g5 g6 g7 =>
    injection hc with e1 e2; injection hc' with e3 e4; subst e1
    obtain ⟨rfl, e5⟩ := snoc_inv (show V2 ++ [_] = [_, _] ++ [_] from e2)
    injection e5 with e5; subst e5
    refine ⟨rfl, fun he => ?_⟩
    simp only [List.cons.injEq, and_true] at he
    obtain ⟨h1, h9⟩ := he
    obtain rfl := c32_inj h9
    obtain rfl := val_to_instr_inj h1
    subst e3 e4
    refine ⟨keep_refl _, ?_⟩
    have := wp_new_fixed_after (R := R) (Φ := Φ) (A := V.take (V.length - 2)) (rest := rest) (vs := List.replicate n' v') ht (by simp) (rep_wf hv)
      (mapM_rep hp n') hn hR hz (fun v hv => hVa v (List.mem_of_mem_take hv)) (wfL_take hV _) hrest hx hk
    simpa using this

theorem wp_array_new_default_e {Φ : state → List instr → Prop} {S : store} {F : frame} {V rest : List instr} {x : idx} {n : Nat}
    {v : val} {mt : Option «mut»} {zt : storagetype} {fv : fieldval}
    (ht : ArrTy F.MODULE x mt zt) (hd : «$default_» («$unpack» zt) = some (some v)) (hv : val.wf v)
    (hops : V.drop (V.length - 1) = [.CONST .I32 (uN.«%» n)])
    (hp : «$packfield_» zt v = some fv) (hn : n < 2 ^ 32) (hR : ∀ s s', R.keep s s')
    (hz : state.wf (.«%;%» S F)) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest) (hx : idx.wf x)
    (hk : ∀ a dt, a = S.ARRAYS.length → (S.ARRAYS ++ [⟨dt, List.replicate n fv⟩])[a]? = some ⟨dt, List.replicate n fv⟩ →
      state.wf (.«%;%» (sheap S S.STRUCTS (S.ARRAYS ++ [⟨dt, List.replicate n fv⟩]) S.EXNS) F) →
      WPK R Φ (.«%;%» (sheap S S.STRUCTS (S.ARRAYS ++ [⟨dt, List.replicate n fv⟩]) S.EXNS) F) (V.take (V.length - 1) ++ [.«REF.ARRAY_ADDR» a] ++ rest)) :
    WPK R Φ (.«%;%» S F) (V ++ [.«ARRAY.NEW_DEFAULT» x] ++ rest) := by
  have how : WfL [.CONST .I32 (uN.«%» n)] := by rw [← hops]; exact fun v hv => hV v (List.mem_of_mem_drop hv)
  have hi : instr.wf (.«ARRAY.NEW_DEFAULT» x) := .«ARRAY.NEW_DEFAULT» hx
  obtain ⟨hzt, dt, h1, h2⟩ := id ht
  have e0 := type_mk (S := S) h1
  have hrw : WfL (List.replicate n v.to_instr ++ [.«ARRAY.NEW_FIXED» x (uN.«%» n)]) :=
    wfL_append.mpr ⟨by rw [← List.map_replicate]; exact wfL_vals (rep_wf hv), wfL_one (.«ARRAY.NEW_FIXED» hx (u32wf _ hn))⟩
  refine wp_ops_e hops rfl hz hVa hV hrest rfl (by simp) (by simp) hi
    ⟨_, _, «Base.ARRAY.NEW_DEFAULT.sound» (.«r_array.new_default» (val' := v) (n' := n) (x := x) (zt := zt) («mut?» := mt) (by simp [uok32 hn]) (by simp [uok32 hn]) hz hx hv hzt
      (by rw [e0]; rfl) (fun dt' hd => by rw [e0] at hd; injection hd with hd; subst hd; exact h2) (by rw [hd]; simp [bind, Option.bind]) hz
      (wfL_append.mpr ⟨how, wfL_one hi⟩) hrw), hz, hrw⟩ ?_
  intro V2 z' l'' hb
  change «Base.ARRAY.NEW_DEFAULT» _ _ at hb
  generalize hc : config.«%;%» _ (_ ++ _) = cf at hb
  generalize hc' : config.«%;%» z' l'' = cf' at hb
  cases hb
  injection hc with e1 e2; injection hc' with e3 e4; subst e1
  obtain ⟨rfl, e5⟩ := snoc_inv (show V2 ++ [_] = [_] ++ [_] from e2)
  injection e5 with e5; subst e5
  refine ⟨rfl, fun he => ?_⟩
  simp only [List.cons.injEq, and_true] at he
  obtain rfl := c32_inj he
  have h5 := ‹∀ v2 : deftype, _›
  obtain rfl := arr_inv (h5 _ e0) h2
  rename_i h6 _ _ _ _ _ _ _
  rw [hd] at h6
  simp only [bind, Option.bind, Option.some.injEq] at h6
  obtain rfl := Option.some.inj (ofDec h6)
  subst e3 e4
  refine ⟨keep_refl _, ?_⟩
  have := wp_new_fixed_after (R := R) (Φ := Φ) (A := V.take (V.length - 1)) (rest := rest) (vs := List.replicate _ v) ht (by simp) (rep_wf hv)
    (mapM_rep hp _) hn hR hz (fun v hv => hVa v (List.mem_of_mem_take hv)) (wfL_take hV _) hrest hx hk
  show WPK R Φ (.«%;%» S F) _
  simpa using this

/-! ## 배열 읽기, 길이, 쓰기 -/

theorem wp_array_len_e {Φ : state → List instr → Prop} {S : store} {F : frame} {V rest : List instr} {p : Nat} {ai : arrayinst}
    (hops : V.drop (V.length - 1) = [.«REF.ARRAY_ADDR» p]) (ha : S.ARRAYS[p]? = some ai) (hl : ai.FIELDS.length < 2 ^ 32)
    (hz : state.wf (.«%;%» S F)) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest)
    (hk : WPK R Φ (.«%;%» S F) (V.take (V.length - 1) ++ [.CONST .I32 (uN.«%» ai.FIELDS.length)] ++ rest)) :
    WPK R Φ (.«%;%» S F) (V ++ [.«ARRAY.LEN»] ++ rest) := by
  have how : WfL [.«REF.ARRAY_ADDR» p] := by rw [← hops]; exact fun v hv => hV v (List.mem_of_mem_drop hv)
  have hrw : WfL [.CONST .I32 (uN.«%» ai.FIELDS.length)] := constwf (u32wf _ hl)
  have hpl := (List.getElem?_eq_some_iff.mp ha).1
  refine wp_ops_e hops rfl hz hVa hV hrest rfl (by simp) (by simp) .«ARRAY.LEN»
    ⟨_, _, «Base.ARRAY.LEN.sound» (.«r_array.len-array» (a := p) (v9 := [.CONST .I32 (uN.«%» ai.FIELDS.length)])
      (by simp [«$s», «$store», ha, bind, Option.bind, uok32 hl]; rfl) hz (decide_eq_true hpl) hz (wfL_append.mpr ⟨how, wfL_one .«ARRAY.LEN»⟩) hrw), hz, hrw⟩ ?_
  intro V2 z' l'' hb
  change «Base.ARRAY.LEN» _ _ at hb
  generalize hc : config.«%;%» _ (_ ++ _) = cf at hb
  generalize hc' : config.«%;%» z' l'' = cf' at hb
  cases hb
  all_goals (injection hc with e1 e2; injection hc' with e3 e4; subst e1
             obtain ⟨rfl, -⟩ := snoc_inv (show V2 ++ [_] = [_] ++ [_] from e2)
             refine ⟨rfl, fun he => ?_⟩
             first | (injection he with he; cases he; done) | skip)
  injection he with he; injection he with he; subst he
  subst e4
  have h6 : (_ : Option (List instr)) = some l'' := ‹_›
  simp [«$s», «$store», ha, bind, Option.bind, uok32 hl] at h6
  subst e3 h6
  exact ⟨keep_refl _, hk⟩

theorem wp_array_get_e {Φ : state → List instr → Prop} {S : store} {F : frame} {V rest : List instr} {x : idx} {s : Option sx} {p i : Nat}
    {ai : arrayinst} {mt : Option «mut»} {zt : storagetype} {fv : fieldval} {v : val}
    (ht : ArrTy F.MODULE x mt zt) (hops : V.drop (V.length - 2) = [.«REF.ARRAY_ADDR» p, .CONST .I32 (uN.«%» i)])
    (ha : S.ARRAYS[p]? = some ai) (hf : ai.FIELDS[i]? = some fv) (hu : «$unpackfield_» zt s fv = some v)
    (hz : state.wf (.«%;%» S F)) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest) (hx : idx.wf x)
    (hk : val.wf v → WPK R Φ (.«%;%» S F) (V.take (V.length - 2) ++ [v.to_instr] ++ rest)) :
    WPK R Φ (.«%;%» S F) (V ++ [.«ARRAY.GET» s x] ++ rest) := by
  have how : WfL [.«REF.ARRAY_ADDR» p, .CONST .I32 (uN.«%» i)] := by rw [← hops]; exact fun v hv => hV v (List.mem_of_mem_drop hv)
  have hi : instr.wf (.«ARRAY.GET» s x) := .«ARRAY.GET» hx
  have hiw : num_.wf .I32 (uN.«%» i) := by have := how (.CONST .I32 (uN.«%» i)) (by simp); cases this; assumption
  obtain ⟨hzt, dt, h1, h2⟩ := id ht
  have e0 := type_mk (S := S) h1
  have hv : val.wf v := unpack_wf ((arr_wf_of hz ha).2 _ (List.mem_of_getElem? hf)) hu
  have hrw : WfL [v.to_instr] := by have := wfL_vals (vals := [v]) (by simpa using hv); simpa using this
  have hpl := (List.getElem?_eq_some_iff.mp ha).1
  have hil := (List.getElem?_eq_some_iff.mp hf).1
  refine wp_ops_e hops rfl hz hVa hV hrest rfl (by simp) (by simp) hi
    ⟨_, _, «Base.ARRAY.GET.sound» (.«r_array.get-array» (a := p) (i := uN.«%» i) (zt := zt) («mut?» := mt) (v8 := [v.to_instr])
      (by simp [«$s», «$store», ha, hf, hu, bind, Option.bind]) hz hiw hx hzt (by simp [«$s», «$store», ha, hil, bind, Option.bind]) (decide_eq_true hpl)
      (by rw [e0]; rfl) (fun dt' hd => by rw [e0] at hd; injection hd with hd; subst hd; exact h2) hz (wfL_append.mpr ⟨how, wfL_one hi⟩) hrw), hz, hrw⟩ ?_
  intro V2 z' l'' hb
  change «Base.ARRAY.GET» _ _ at hb
  generalize hc : config.«%;%» _ (_ ++ _) = cf at hb
  generalize hc' : config.«%;%» z' l'' = cf' at hb
  cases hb
  all_goals (injection hc with e1 e2; injection hc' with e3 e4; subst e1
             obtain ⟨rfl, e5⟩ := snoc_inv (show V2 ++ [_] = [_, _] ++ [_] from e2)
             injection e5 with e5 e6; subst e5 e6
             refine ⟨rfl, fun he => ?_⟩
             first | (injection he with he; cases he; done) | skip)
  all_goals (injection he with h3 he; injection h3 with h3; injection he with h4 _; injection h4 with _ h4; subst h3 h4)
  · exfalso
    have h6 : (_ : Option Bool) = some true := ‹_›
    simp [«$s», «$store», ha, bind, Option.bind] at h6; omega
  · have h5 := ‹∀ v14 : deftype, _›
    obtain rfl := arr_inv (h5 _ e0) h2
    subst e4
    have h6 : (_ : Option (List instr)) = some l'' := ‹_›
    simp [«$s», «$store», ha, hf, hu, bind, Option.bind] at h6
    subst e3 h6
    exact ⟨keep_refl _, hk hv⟩

theorem with_array_mk {S : store} {F : frame} {p i : Nat} {ai : arrayinst} {fv : fieldval} (ha : S.ARRAYS[p]? = some ai) (hi : i < ai.FIELDS.length) :
    «$with_array» (.«%;%» S F) p i fv = some (.«%;%» (sheap S S.STRUCTS (S.ARRAYS.set p ⟨ai.TYPE, ai.FIELDS.set i fv⟩) S.EXNS) F) := by
  simp [«$with_array», «$sof», «$store», «$fof», «$frame», listModify, ha, hi, bind, Option.bind, sheap]

theorem with_struct_mk {S : store} {F : frame} {p i : Nat} {si : structinst} {fv : fieldval} (ha : S.STRUCTS[p]? = some si) (hi : i < si.FIELDS.length) :
    «$with_struct» (.«%;%» S F) p i fv = some (.«%;%» (sheap S (S.STRUCTS.set p ⟨si.TYPE, si.FIELDS.set i fv⟩) S.ARRAYS S.EXNS) F) := by
  simp [«$with_struct», «$sof», «$store», «$fof», «$frame», listModify, ha, hi, bind, Option.bind, sheap]

theorem get_set_same {α : Type _} {l : List α} {p : Nat} {a b : α} (h : l[p]? = some a) : (l.set p b)[p]? = some b := by
  have := (List.getElem?_eq_some_iff.mp h).1; simp [this]
theorem get_set_ne {α : Type _} {l : List α} {p q : Nat} {a b : α} (hn : p ≠ q) (h : l[q]? = some a) : (l.set p b)[q]? = some a := by
  simp [hn, h]
theorem get_app_old {α : Type _} {l r : List α} {q : Nat} {a : α} (h : l[q]? = some a) : (l ++ r)[q]? = some a := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]; exact h

theorem fs_set_wf {fs : List fieldval} {i : Nat} {fv : fieldval} (h : ∀ f ∈ fs, fieldval.wf f) (hf : fieldval.wf fv) :
    ∀ f ∈ fs.set i fv, fieldval.wf f := fun f hf' => by
  rcases List.mem_or_eq_of_mem_set hf' with h1 | rfl
  · exact h f h1
  · exact hf

theorem wp_array_set_e {Φ : state → List instr → Prop} {S : store} {F : frame} {V rest : List instr} {x : idx} {p i : Nat}
    {ai : arrayinst} {mt : Option «mut»} {zt : storagetype} {fv : fieldval} {v : val}
    (ht : ArrTy F.MODULE x mt zt) (hops : V.drop (V.length - 3) = [.«REF.ARRAY_ADDR» p, .CONST .I32 (uN.«%» i), v.to_instr])
    (ha : S.ARRAYS[p]? = some ai) (hil : i < ai.FIELDS.length) (hp : «$packfield_» zt v = some fv) (hR : ∀ s s', R.keep s s')
    (hz : state.wf (.«%;%» S F)) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest) (hx : idx.wf x)
    (hk : (S.ARRAYS.set p ⟨ai.TYPE, ai.FIELDS.set i fv⟩)[p]? = some ⟨ai.TYPE, ai.FIELDS.set i fv⟩ →
      state.wf (.«%;%» (sheap S S.STRUCTS (S.ARRAYS.set p ⟨ai.TYPE, ai.FIELDS.set i fv⟩) S.EXNS) F) →
      WPK R Φ (.«%;%» (sheap S S.STRUCTS (S.ARRAYS.set p ⟨ai.TYPE, ai.FIELDS.set i fv⟩) S.EXNS) F) (V.take (V.length - 3) ++ rest)) :
    WPK R Φ (.«%;%» S F) (V ++ [.«ARRAY.SET» x] ++ rest) := by
  have how : WfL [.«REF.ARRAY_ADDR» p, .CONST .I32 (uN.«%» i), v.to_instr] := by rw [← hops]; exact fun v hv => hV v (List.mem_of_mem_drop hv)
  have hi : instr.wf (.«ARRAY.SET» x) := .«ARRAY.SET» hx
  have hiw : num_.wf .I32 (uN.«%» i) := by have := how (.CONST .I32 (uN.«%» i)) (by simp); cases this; assumption
  have hv : val.wf v := vwfi (how _ (by simp))
  obtain ⟨hzt, dt, h1, h2⟩ := id ht
  have e0 := type_mk (S := S) h1
  obtain ⟨hw1, hw2⟩ := arr_wf_of hz ha
  have hz' := arr_set_wf (p := p) (ai := ⟨ai.TYPE, ai.FIELDS.set i fv⟩) hz (.mk hw1 (fs_set_wf hw2 (pack_wf hv hp)))
  refine wp_ops_e hops rfl hz hVa hV hrest rfl (by simp) (by simp) hi
    ⟨_, [], «Base.ARRAY.SET.sound» (.«s_array.set-array» (z := .«%;%» S F) (a := p) (i := uN.«%» i) (val' := v) (zt := zt) («mut?» := mt)
      (by simp only [hp, bind, Option.bind, with_array_mk ha hil]) hz hiw hv hx hzt
      (by rw [e0]; rfl) (fun dt' hd => by rw [e0] at hd; injection hd with hd; subst hd; exact h2)), hz', by simp [WfL]⟩ ?_
  intro V2 z' l'' hb
  change «Base.ARRAY.SET» _ _ at hb
  generalize hc : config.«%;%» _ (_ ++ _) = cf at hb
  generalize hc' : config.«%;%» z' l'' = cf' at hb
  cases hb
  all_goals (injection hc with e1 e2; subst e1
             obtain ⟨rfl, e5⟩ := snoc_inv (show V2 ++ [_] = [_, _, _] ++ [_] from e2)
             injection e5 with e5; subst e5
             refine ⟨rfl, fun he => ?_⟩
             first | (injection he with he; cases he; done) | skip)
  all_goals (injection he with h3 he; injection h3 with h3; injection he with h4 he; injection h4 with _ h4; injection he with h7 _; subst h3 h4; obtain rfl := val_to_instr_inj h7)
  · exfalso
    have h6 : (_ : Option Bool) = some true := ‹_›
    simp [«$s», «$store», ha, bind, Option.bind] at h6; omega
  · have h5 := ‹∀ v8 : deftype, _›
    obtain rfl := arr_inv (h5 _ e0) h2
    have h6 : (_ : Option config) = some cf' := ‹_›
    simp only [hp, bind, Option.bind, with_array_mk ha hil, Option.some.injEq] at h6
    subst h6; injection hc' with e3 e4; subst e3 e4
    exact ⟨.inr (hR _ _), by simpa using hk (get_set_same ha) hz'⟩

/-! ## 구조체 -/

theorem wp_struct_new_e {Φ : state → List instr → Prop} {S : store} {F : frame} {V rest : List instr} {x : idx} {k : Nat}
    {vs : List val} {ts : List (Option «mut» × storagetype)} {fs : List fieldval}
    (ht : StTy F.MODULE x ts) (hk0 : ts.length = k) (hops : V.drop (V.length - k) = vs.map val.to_instr)
    (hp : spacks vs ts = some fs) (hR : ∀ s s', R.keep s s')
    (hz : state.wf (.«%;%» S F)) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest) (hx : idx.wf x)
    (hk : ∀ a dt, a = S.STRUCTS.length → (S.STRUCTS ++ [⟨dt, fs⟩])[a]? = some ⟨dt, fs⟩ →
      state.wf (.«%;%» (sheap S (S.STRUCTS ++ [⟨dt, fs⟩]) S.ARRAYS S.EXNS) F) →
      WPK R Φ (.«%;%» (sheap S (S.STRUCTS ++ [⟨dt, fs⟩]) S.ARRAYS S.EXNS) F) (V.take (V.length - k) ++ [.«REF.STRUCT_ADDR» a] ++ rest)) :
    WPK R Φ (.«%;%» S F) (V ++ [.«STRUCT.NEW» x] ++ rest) := by
  subst hk0
  obtain ⟨hts, htl, dt, h1, h2⟩ := ht
  have hvs := ops_vals hV hops
  have hl : vs.length = ts.length := by simpa using zipM_len hp
  have hsi : structinst.wf ⟨dt, fs⟩ := .mk (type_wf hz h1) (zipM_wf hvs hp)
  have hz' := st_push_wf hz hsi
  have e0 := type_mk (S := S) h1
  have hp' : zipMapM2 (fun v zt => «$packfield_» zt v) vs (ts.map Prod.snd) = some fs := hp
  refine wp_ops_e (ops := vs.map val.to_instr) hops (by simpa using hl) hz hVa hV hrest rfl (by simp) (by simp) (.«STRUCT.NEW» hx)
    ⟨_, [.«REF.STRUCT_ADDR» S.STRUCTS.length], «Base.STRUCT.NEW.sound» (.«s_struct.new» (z := .«%;%» S F) (n' := vs.length) («val*» := vs) («zt*» := ts.map Prod.snd)
      («mut?*» := ts.map Prod.fst) (si := ⟨dt, fs⟩)
      (by simp) hz hvs hx hsi (by simpa using fun a b h => hts (b, a) h) (by rw [e0]; rfl) (fun _ _ => by show (stE _ _).isSome = true; rw [stE_ok htl]; rfl) ?_ (decide_eq_true rfl) ?_), hz', wfL_one .«REF.STRUCT_ADDR»⟩ ?_
  · intro dt' hd c hc
    rw [e0] at hd; injection hd with hd; subst hd
    have : stE (ts.map Prod.fst) (ts.map Prod.snd) = some c := hc
    rw [stE_ok htl] at this; injection this with this; subst this; exact h2
  · rw [e0]; simp only [hp', bind, Option.bind]; simp
  · intro V2 z' l'' hb
    change «Base.STRUCT.NEW» _ _ at hb
    generalize hc : config.«%;%» _ (_ ++ _) = cf at hb
    generalize hc' : config.«%;%» z' l'' = cf' at hb
    cases hb with
    | @«s_struct.new» z0 n0 vs' x' si a ms zs g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 =>
      injection hc with e1 e2; injection hc' with e3 e4; subst e1
      obtain ⟨rfl, e5⟩ := snoc_inv (show V2 ++ [_] = vs'.map val.to_instr ++ [_] from e2)
      injection e5 with e5; subst e5
      obtain rfl := st_inv h2 (g8 _ e0) (g9 _ e0)
      rw [e0] at g11
      have hlen : vs'.length = ts.length := by
        cases hq : zipMapM2 (fun v zt => «$packfield_» zt v) vs' (ts.map Prod.snd) with
        | none => simp only [hq, bind, Option.bind, reduceCtorEq] at g11
        | some q => simpa using zipM_len hq
      refine ⟨by simpa using hlen, fun he => ?_⟩
      obtain rfl := map_to_instr_inj he
      simp only [hp', bind, Option.bind, Option.some.injEq] at g11
      obtain rfl := ofDec g11
      obtain rfl := ofDec g10
      subst e3 e4
      exact ⟨.inr (hR _ _), hk _ dt rfl (get_new _ _) hz'⟩

/-- 기본값으로 채울 때 쌓이는 값들 -/
def Defaults (vs : List val) (ts : List (Option «mut» × storagetype)) : Prop :=
  vs.map some = (ts.map Prod.snd).map (fun zt => («$default_» («$unpack» zt)).getD none) ∧
    ∀ zt ∈ ts.map Prod.snd, («$default_» («$unpack» zt)).isSome

theorem defaults_get {vs : List val} {ts : List (Option «mut» × storagetype)} (h : Defaults vs ts) {i : Nat} {v : val} {zt : storagetype}
    (h1 : vs[i]? = some v) (h2 : (ts.map Prod.snd)[i]? = some zt) : «$default_» («$unpack» zt) = some (some v) := by
  have e := congrArg (fun l => l[i]?) h.1
  simp only [List.getElem?_map (l := vs), List.getElem?_map (l := ts.map Prod.snd), h1, h2, Option.map_some, Option.some.injEq] at e
  have := h.2 zt (List.mem_of_getElem? h2)
  cases hd : «$default_» («$unpack» zt) with
  | none => simp [hd] at this
  | some o => simp [hd] at e; rw [e]

open Classical in
theorem defaults_uniq {vs vs' : List val} {zs : List storagetype} (hl : vs'.length = zs.length)
    (h : ∀ (i : Nat), i < vs'.length → ∀ (v : val) (zt : storagetype), vs'[i]? = some v → zs[i]? = some zt →
      («$default_» («$unpack» zt) >>= fun d => some (decide (d = some v))) = some true)
    (hl2 : vs.length = zs.length) (h2 : ∀ (i : Nat) (v : val) (zt : storagetype), vs[i]? = some v → zs[i]? = some zt → «$default_» («$unpack» zt) = some (some v)) :
    vs' = vs := by
  apply List.ext_getElem? ; intro i
  by_cases hi : i < zs.length
  · have a1 : i < vs'.length := by omega
    have a2 : i < vs.length := by omega
    have b1 := h i a1 _ _ (List.getElem?_eq_getElem a1) (List.getElem?_eq_getElem hi)
    have b2 := h2 i _ _ (List.getElem?_eq_getElem a2) (List.getElem?_eq_getElem hi)
    rw [b2] at b1; simp only [bind, Option.bind, Option.some.injEq] at b1
    have := (ofDec b1).symm
    rw [List.getElem?_eq_getElem a1, List.getElem?_eq_getElem a2, this]
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

theorem wp_struct_new_default_e {Φ : state → List instr → Prop} {S : store} {F : frame} {V rest : List instr} {x : idx}
    {vs : List val} {ts : List (Option «mut» × storagetype)} {fs : List fieldval}
    (ht : StTy F.MODULE x ts) (hd : Defaults vs ts) (hvs : ∀ v ∈ vs, val.wf v)
    (hp : spacks vs ts = some fs) (hR : ∀ s s', R.keep s s')
    (hz : state.wf (.«%;%» S F)) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest) (hx : idx.wf x)
    (hk : ∀ a dt, a = S.STRUCTS.length → (S.STRUCTS ++ [⟨dt, fs⟩])[a]? = some ⟨dt, fs⟩ →
      state.wf (.«%;%» (sheap S (S.STRUCTS ++ [⟨dt, fs⟩]) S.ARRAYS S.EXNS) F) →
      WPK R Φ (.«%;%» (sheap S (S.STRUCTS ++ [⟨dt, fs⟩]) S.ARRAYS S.EXNS) F) (V ++ [.«REF.STRUCT_ADDR» a] ++ rest)) :
    WPK R Φ (.«%;%» S F) (V ++ [.«STRUCT.NEW_DEFAULT» x] ++ rest) := by
  obtain ⟨hts, htl, dt, h1, h2⟩ := id ht
  have hl : vs.length = ts.length := by simpa using zipM_len hp
  have e0 := type_mk (S := S) h1
  have hi : instr.wf (.«STRUCT.NEW_DEFAULT» x) := .«STRUCT.NEW_DEFAULT» hx
  have hrw : WfL (vs.map val.to_instr ++ [.«STRUCT.NEW» x]) := wfL_append.mpr ⟨wfL_vals hvs, wfL_one (.«STRUCT.NEW» hx)⟩
  refine wp_ops_e (ops := []) (k := 0) (by simp) rfl hz hVa hV hrest rfl (by simp) (by simp) hi
    ⟨_, _, «Base.STRUCT.NEW_DEFAULT.sound» (.«r_struct.new_default» (z := .«%;%» S F) («val*» := vs) («zt*» := ts.map Prod.snd) («mut?*» := ts.map Prod.fst)
      hz hx hvs (by simpa using fun a b h => hts (b, a) h) (by rw [e0]; rfl) (fun _ _ => by show (stE _ _).isSome = true; rw [stE_ok htl]; rfl) ?_
      (by simp [hl]) (by simp [hl]) (fun i _ v zt a b => by rw [defaults_get hd a b]; simp [bind, Option.bind]) hz (wfL_one hi) hrw), hz, hrw⟩ ?_
  · intro dt' hd c hc
    rw [e0] at hd; injection hd with hd; subst hd
    have : stE (ts.map Prod.fst) (ts.map Prod.snd) = some c := hc
    rw [stE_ok htl] at this; injection this with this; subst this; exact h2
  · intro V2 z' l'' hb
    change «Base.STRUCT.NEW_DEFAULT» _ _ at hb
    generalize hc : config.«%;%» _ (_ ++ _) = cf at hb
    generalize hc' : config.«%;%» z' l'' = cf' at hb
    cases hb with
    | @«r_struct.new_default» z0 x' vs' ms zs g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 =>
      injection hc with e1 e2; injection hc' with e3 e4; subst e1
      obtain ⟨rfl, e5⟩ := snoc_inv (show V2 ++ [_] = [] ++ [_] from e2)
      injection e5 with e5; subst e5
      refine ⟨rfl, fun _ => ?_⟩
      obtain rfl := st_inv h2 (g6 _ e0) (g7 _ e0)
      obtain rfl := defaults_uniq g9 g10 (by simpa using hl) (fun i v zt a b => defaults_get hd a b)
      subst e3 e4
      refine ⟨keep_refl _, ?_⟩
      have e : (V ++ vs'.map val.to_instr).length - ts.length = V.length := by simp [hl]
      have := wp_struct_new_e (R := R) (Φ := Φ) (V := V ++ vs'.map val.to_instr) (rest := rest) (vs := vs') ht rfl
        (by rw [e]; simp) hp hR hz (allVal_append.mpr ⟨hVa, allVal_map _⟩) (wfL_append.mpr ⟨hV, wfL_vals hvs⟩) hrest hx
        (by rw [e]; simpa using hk)
      show WPK R Φ (.«%;%» S F) _
      simpa using this

theorem wp_struct_get_e {Φ : state → List instr → Prop} {S : store} {F : frame} {V rest : List instr} {x : idx} {s : Option sx} {p i : Nat}
    {si : structinst} {ts : List (Option «mut» × storagetype)} {zt : storagetype} {fv : fieldval} {v : val}
    (ht : StTy F.MODULE x ts) (hti : (ts.map Prod.snd)[i]? = some zt) (hops : V.drop (V.length - 1) = [.«REF.STRUCT_ADDR» p])
    (ha : S.STRUCTS[p]? = some si) (hf : si.FIELDS[i]? = some fv) (hu : «$unpackfield_» zt s fv = some v)
    (hz : state.wf (.«%;%» S F)) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest) (hx : idx.wf x) (hiw : fieldidx.wf (uN.«%» i))
    (hk : val.wf v → WPK R Φ (.«%;%» S F) (V.take (V.length - 1) ++ [v.to_instr] ++ rest)) :
    WPK R Φ (.«%;%» S F) (V ++ [.«STRUCT.GET» s x (uN.«%» i)] ++ rest) := by
  have how : WfL [.«REF.STRUCT_ADDR» p] := by rw [← hops]; exact fun v hv => hV v (List.mem_of_mem_drop hv)
  have hi : instr.wf (.«STRUCT.GET» s x (uN.«%» i)) := .«STRUCT.GET» hx hiw
  obtain ⟨hts, htl, dt, h1, h2⟩ := id ht
  have e0 := type_mk (S := S) h1
  have hv : val.wf v := unpack_wf ((st_wf_of hz ha).2 _ (List.mem_of_getElem? hf)) hu
  have hrw : WfL [v.to_instr] := by have := wfL_vals (vals := [v]) (by simpa using hv); simpa using this
  have hpl := (List.getElem?_eq_some_iff.mp ha).1
  have hil := (List.getElem?_eq_some_iff.mp hf).1
  have hil2 := (List.getElem?_eq_some_iff.mp hti).1
  refine wp_ops_e hops rfl hz hVa hV hrest rfl (by simp) (by simp) hi
    ⟨_, _, «Base.STRUCT.GET.sound» (.«r_struct.get-struct» (a := p) (i := uN.«%» i) («zt*» := ts.map Prod.snd) («mut?*» := ts.map Prod.fst) (v11 := [v.to_instr])
      (by simp only [hti, «$s», «$store», ha, hf, hu, bind, Option.bind]) hz hx hiw (by simpa using fun a b h => hts (b, a) h) (decide_eq_true hil2)
      (by simp [«$s», «$store», ha, hil, bind, Option.bind]) (decide_eq_true hpl)
      (by rw [e0]; rfl) (fun _ _ => by show (stE _ _).isSome = true; rw [stE_ok htl]; rfl) ?_ hz (wfL_append.mpr ⟨how, wfL_one hi⟩) hrw), hz, hrw⟩ ?_
  · intro dt' hd c hc
    rw [e0] at hd; injection hd with hd; subst hd
    have : stE (ts.map Prod.fst) (ts.map Prod.snd) = some c := hc
    rw [stE_ok htl] at this; injection this with this; subst this; exact h2
  intro V2 z' l'' hb
  change «Base.STRUCT.GET» _ _ at hb
  generalize hc : config.«%;%» _ (_ ++ _) = cf at hb
  generalize hc' : config.«%;%» z' l'' = cf' at hb
  cases hb
  all_goals (injection hc with e1 e2; injection hc' with e3 e4; subst e1
             obtain ⟨rfl, e5⟩ := snoc_inv (show V2 ++ [_] = [_] ++ [_] from e2)
             injection e5 with e5 e6 e7; subst e5 e6 e7
             refine ⟨rfl, fun he => ?_⟩
             first | (injection he with he; cases he; done) | skip)
  injection he with h3 _; injection h3 with h3; subst h3
  have g6 : ∀ v22 : deftype, _ → (stE _ _).isSome = true := ‹∀ v22 : deftype, _ → Option.isSome _ = true›
  have g7 : ∀ v22 : deftype, _ → ∀ v23, stE _ _ = some v23 → Expand v22 v23 := ‹∀ v22 : deftype, _ → ∀ v23 : comptype, _›
  obtain rfl := st_inv h2 (g6 _ e0) (g7 _ e0)
  subst e4
  have h6 : (_ : Option (List instr)) = some l'' := ‹_›
  simp only [hti, «$s», «$store», ha, hf, hu, bind, Option.bind, Option.some.injEq] at h6
  subst e3 h6
  exact ⟨keep_refl _, hk hv⟩

theorem wp_struct_set_e {Φ : state → List instr → Prop} {S : store} {F : frame} {V rest : List instr} {x : idx} {p i : Nat}
    {si : structinst} {ts : List (Option «mut» × storagetype)} {zt : storagetype} {fv : fieldval} {v : val}
    (ht : StTy F.MODULE x ts) (hti : (ts.map Prod.snd)[i]? = some zt) (hops : V.drop (V.length - 2) = [.«REF.STRUCT_ADDR» p, v.to_instr])
    (ha : S.STRUCTS[p]? = some si) (hil : i < si.FIELDS.length) (hp : «$packfield_» zt v = some fv) (hR : ∀ s s', R.keep s s')
    (hz : state.wf (.«%;%» S F)) (hVa : AllVal V) (hV : WfL V) (hrest : WfL rest) (hx : idx.wf x) (hiw : fieldidx.wf (uN.«%» i))
    (hk : (S.STRUCTS.set p ⟨si.TYPE, si.FIELDS.set i fv⟩)[p]? = some ⟨si.TYPE, si.FIELDS.set i fv⟩ →
      state.wf (.«%;%» (sheap S (S.STRUCTS.set p ⟨si.TYPE, si.FIELDS.set i fv⟩) S.ARRAYS S.EXNS) F) →
      WPK R Φ (.«%;%» (sheap S (S.STRUCTS.set p ⟨si.TYPE, si.FIELDS.set i fv⟩) S.ARRAYS S.EXNS) F) (V.take (V.length - 2) ++ rest)) :
    WPK R Φ (.«%;%» S F) (V ++ [.«STRUCT.SET» x (uN.«%» i)] ++ rest) := by
  have how : WfL [.«REF.STRUCT_ADDR» p, v.to_instr] := by rw [← hops]; exact fun v hv => hV v (List.mem_of_mem_drop hv)
  have hi : instr.wf (.«STRUCT.SET» x (uN.«%» i)) := .«STRUCT.SET» hx hiw
  have hv : val.wf v := vwfi (how _ (by simp))
  obtain ⟨hts, htl, dt, h1, h2⟩ := id ht
  have e0 := type_mk (S := S) h1
  obtain ⟨hw1, hw2⟩ := st_wf_of hz ha
  have hil2 := (List.getElem?_eq_some_iff.mp hti).1
  have hz' := st_set_wf (p := p) (si := ⟨si.TYPE, si.FIELDS.set i fv⟩) hz (.mk hw1 (fs_set_wf hw2 (pack_wf hv hp)))
  refine wp_ops_e hops rfl hz hVa hV hrest rfl (by simp) (by simp) hi
    ⟨_, [], «Base.STRUCT.SET.sound» (.«s_struct.set-struct» (z := .«%;%» S F) (a := p) (i := uN.«%» i) (val' := v) («zt*» := ts.map Prod.snd) («mut?*» := ts.map Prod.fst)
      (by simp only [hti, hp, bind, Option.bind, with_struct_mk ha hil]) hz hv hx hiw (by simpa using fun a b h => hts (b, a) h) (decide_eq_true hil2)
      (by rw [e0]; rfl) (fun _ _ => by show (stE _ _).isSome = true; rw [stE_ok htl]; rfl) ?_), hz', by simp [WfL]⟩ ?_
  · intro dt' hd c hc
    rw [e0] at hd; injection hd with hd; subst hd
    have : stE (ts.map Prod.fst) (ts.map Prod.snd) = some c := hc
    rw [stE_ok htl] at this; injection this with this; subst this; exact h2
  intro V2 z' l'' hb
  change «Base.STRUCT.SET» _ _ at hb
  generalize hc : config.«%;%» _ (_ ++ _) = cf at hb
  generalize hc' : config.«%;%» z' l'' = cf' at hb
  cases hb
  all_goals (injection hc with e1 e2; subst e1
             obtain ⟨rfl, e5⟩ := snoc_inv (show V2 ++ [_] = [_, _] ++ [_] from e2)
             injection e5 with e5 e6; subst e5 e6
             refine ⟨rfl, fun he => ?_⟩
             first | (injection he with he; cases he; done) | skip)
  injection he with h3 he; injection h3 with h3; injection he with h7 _; subst h3; obtain rfl := val_to_instr_inj h7
  have g6 : ∀ v16 : deftype, _ → (stE _ _).isSome = true := ‹∀ v16 : deftype, _ → Option.isSome _ = true›
  have g7 : ∀ v16 : deftype, _ → ∀ v17, stE _ _ = some v17 → Expand v16 v17 := ‹∀ v16 : deftype, _ → ∀ v17 : comptype, _›
  obtain rfl := st_inv h2 (g6 _ e0) (g7 _ e0)
  have h6 : (_ : Option config) = some cf' := ‹_›
  simp only [hti, hp, bind, Option.bind, with_struct_mk ha hil, Option.some.injEq] at h6
  subst h6; injection hc' with e3 e4; subst e3 e4
  exact ⟨.inr (hR _ _), by simpa using hk (get_set_same ha) hz'⟩

/-! ## 엔진이 쓰는 계산: 싸기, 풀기, 기본값 -/

theorem spacks_nil : spacks [] [] = some [] := rfl
theorem spacks_cons {v : val} {vs : List val} {m : Option «mut»} {zt : storagetype} {ts : List (Option «mut» × storagetype)} {f : fieldval} {fs : List fieldval}
    (h1 : «$packfield_» zt v = some f) (h2 : spacks vs ts = some fs) : spacks (v :: vs) ((m, zt) :: ts) = some (f :: fs) := by
  simp only [spacks] at h2; simp [spacks, zipMapM2, h1, h2]
theorem mpack_nil {zt : storagetype} : [].mapM («$packfield_» zt) = some [] := rfl
theorem mpack_cons {v : val} {vs : List val} {zt : storagetype} {f : fieldval} {fs : List fieldval}
    (h1 : «$packfield_» zt v = some f) (h2 : vs.mapM («$packfield_» zt) = some fs) : (v :: vs).mapM («$packfield_» zt) = some (f :: fs) := by
  simp [List.mapM_cons, h1, h2, bind, Option.bind, pure]

theorem pack_i32 {c : num_ .I32} : «$packfield_» .I32 (.CONST .I32 c) = some (.CONST .I32 c) := rfl
theorem pack_i64 {c : num_ .I64} : «$packfield_» .I64 (.CONST .I64 c) = some (.CONST .I64 c) := rfl
theorem pack_f32 {c : num_ .F32} : «$packfield_» .F32 (.CONST .F32 c) = some (.CONST .F32 c) := rfl
theorem pack_f64 {c : num_ .F64} : «$packfield_» .F64 (.CONST .F64 c) = some (.CONST .F64 c) := rfl
theorem pack_v128 {c : vec_ .V128} : «$packfield_» .V128 (.VCONST .V128 c) = some (.VCONST .V128 c) := rfl
theorem pack_i8 {k : Nat} : «$packfield_» .I8 (.CONST .I32 (uN.«%» k)) = some (.PACK .I8 (uN.«%» (k % 2 ^ 8))) := by
  have e : «$wrap__» 32 8 (uN.«%» k : iN 32) = uN.«%» (k % 2 ^ 8) := by simp [«$wrap__», mkuN, uval]
  show some (fieldval.PACK .I8 («$wrap__» 32 8 (uN.«%» k))) = _
  rw [e]; rfl
theorem pack_i16 {k : Nat} : «$packfield_» .I16 (.CONST .I32 (uN.«%» k)) = some (.PACK .I16 (uN.«%» (k % 2 ^ 16))) := by
  have e : «$wrap__» 32 16 (uN.«%» k : iN 32) = uN.«%» (k % 2 ^ 16) := by simp [«$wrap__», mkuN, uval]
  show some (fieldval.PACK .I16 («$wrap__» 32 16 (uN.«%» k))) = _
  rw [e]; rfl
theorem pack_null {a : Option null} {b : heaptype} : «$packfield_» (.REF a b) .«REF.NULL_ADDR» = some .«REF.NULL_ADDR» := rfl
theorem pack_struct {a : Option null} {b : heaptype} {p : Nat} : «$packfield_» (.REF a b) (.«REF.STRUCT_ADDR» p) = some (.«REF.STRUCT_ADDR» p) := rfl
theorem pack_array {a : Option null} {b : heaptype} {p : Nat} : «$packfield_» (.REF a b) (.«REF.ARRAY_ADDR» p) = some (.«REF.ARRAY_ADDR» p) := rfl
theorem pack_func {a : Option null} {b : heaptype} {p : Nat} : «$packfield_» (.REF a b) (.«REF.FUNC_ADDR» p) = some (.«REF.FUNC_ADDR» p) := rfl
theorem pack_ref {a : Option null} {b : heaptype} {v : val} : «$packfield_» (.REF a b) v = some v.to_fieldval := rfl

theorem unpack_i32 {c : num_ .I32} : «$unpackfield_» .I32 none (.CONST .I32 c) = some (.CONST .I32 c) := rfl
theorem unpack_i64 {c : num_ .I64} : «$unpackfield_» .I64 none (.CONST .I64 c) = some (.CONST .I64 c) := rfl
theorem unpack_f32 {c : num_ .F32} : «$unpackfield_» .F32 none (.CONST .F32 c) = some (.CONST .F32 c) := rfl
theorem unpack_f64 {c : num_ .F64} : «$unpackfield_» .F64 none (.CONST .F64 c) = some (.CONST .F64 c) := rfl
theorem unpack_v128 {c : vec_ .V128} : «$unpackfield_» .V128 none (.VCONST .V128 c) = some (.VCONST .V128 c) := rfl
theorem unpack_ref {a : Option null} {b : heaptype} {v : val} : «$unpackfield_» (.REF a b) none v.to_fieldval = some v := by cases v <;> rfl
theorem unpack_null {a : Option null} {b : heaptype} : «$unpackfield_» (.REF a b) none .«REF.NULL_ADDR» = some .«REF.NULL_ADDR» := rfl
theorem unpack_struct {a : Option null} {b : heaptype} {p : Nat} : «$unpackfield_» (.REF a b) none (.«REF.STRUCT_ADDR» p) = some (.«REF.STRUCT_ADDR» p) := rfl
theorem unpack_array {a : Option null} {b : heaptype} {p : Nat} : «$unpackfield_» (.REF a b) none (.«REF.ARRAY_ADDR» p) = some (.«REF.ARRAY_ADDR» p) := rfl
theorem unpack_func {a : Option null} {b : heaptype} {p : Nat} : «$unpackfield_» (.REF a b) none (.«REF.FUNC_ADDR» p) = some (.«REF.FUNC_ADDR» p) := rfl
theorem unpack_i8 {s : sx} {k : Nat} (h : k < 2 ^ 8) : «$unpackfield_» .I8 (some s) (.PACK .I8 (uN.«%» k)) = some (.CONST .I32 (uN.«%» (extv 8 32 s k))) := by
  have e : «$extend__» 8 32 s (uN.«%» k) = uN.«%» (extv 8 32 s k) := extend_eq s h (by decide) (by decide)
  show some (val.CONST .I32 («$extend__» 8 32 s (uN.«%» k))) = _
  rw [e]; rfl
theorem unpack_i16 {s : sx} {k : Nat} (h : k < 2 ^ 16) : «$unpackfield_» .I16 (some s) (.PACK .I16 (uN.«%» k)) = some (.CONST .I32 (uN.«%» (extv 16 32 s k))) := by
  have e : «$extend__» 16 32 s (uN.«%» k) = uN.«%» (extv 16 32 s k) := extend_eq s h (by decide) (by decide)
  show some (val.CONST .I32 («$extend__» 16 32 s (uN.«%» k))) = _
  rw [e]; rfl

theorem dflt_i32 : «$default_» («$unpack» .I32) = some (some (.CONST .I32 (uN.«%» 0))) := rfl
theorem dflt_i8 : «$default_» («$unpack» .I8) = some (some (.CONST .I32 (uN.«%» 0))) := rfl
theorem dflt_i16 : «$default_» («$unpack» .I16) = some (some (.CONST .I32 (uN.«%» 0))) := rfl
theorem dflt_i64 : «$default_» («$unpack» .I64) = some (some (.CONST .I64 (uN.«%» 0))) := rfl
theorem dflt_v128 : «$default_» («$unpack» .V128) = some (some (.VCONST .V128 (uN.«%» 0))) := rfl
theorem dflt_ref {b : heaptype} : «$default_» («$unpack» (.REF (some .NULL) b)) = some (some .«REF.NULL_ADDR») := rfl
theorem defs_nil : Defaults [] [] := ⟨rfl, by simp⟩
theorem defs_cons {v : val} {vs : List val} {m : Option «mut»} {zt : storagetype} {ts : List (Option «mut» × storagetype)}
    (h1 : «$default_» («$unpack» zt) = some (some v)) (h2 : Defaults vs ts) : Defaults (v :: vs) ((m, zt) :: ts) := by
  constructor
  · simp only [List.map_cons, h1, Option.getD_some, h2.1]
  · intro z hz; simp only [List.map_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · rw [h1]; rfl
    · exact h2.2 z hz

end
end Jeongbon.Rules
