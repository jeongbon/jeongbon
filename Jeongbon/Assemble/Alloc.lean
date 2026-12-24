import Jeongbon.Assemble.ConstExpr
import Jeongbon.Logic.StoreMono

/-!
# 할당 함수의 닫힌 꼴 (무신뢰, design.md 단계 6 인스턴스화)

IL의 `$alloc*`는 `partial_fixpoint`라 커널이 계산하지 못한다. 결과를 목록 덧붙이기의 닫힌 꼴로 적어 둔다.
인스턴스화 결과(`Inst.lean`)는 이 꼴로 계산된다.
-/

namespace Jeongbon.Assemble

open Jeongbon.Wasm Jeongbon.Logic

def memInit : memtype → meminst
  | .«%%PAGE%» at' (.«[%..%]» (.«%» i) j) sh =>
    { TYPE := .«%%PAGE%» at' (.«[%..%]» (.«%» i) j) sh, BYTES := List.replicate (i * (64 * «$Ki»)) (byte.«%» 0) }

def tableInit : tabletype → ref → tableinst
  | .«%%%» at' (.«[%..%]» (.«%» i) j) rt, r => { TYPE := .«%%%» at' (.«[%..%]» (.«%» i) j) rt, REFS := List.replicate i r }

/-- 주소 `n, n+1, …, n+k-1` -/
def addrs (n k : Nat) : List Nat := (List.range k).map (n + ·)

theorem addrs_succ (n k : Nat) : addrs n (k + 1) = [n] ++ addrs (n + 1) k := by
  unfold addrs
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, ih n, List.range_succ, List.map_append]
    simp [Nat.add_assoc, Nat.add_comm 1]

theorem alloctag_eq {s : store} {t : tagtype} {r : store × Nat} (h : «$alloctag» s t = some r) :
    r = ({ s with TAGS := s.TAGS ++ [{ TYPE := t }] }, s.TAGS.length) := by
  cases s; simp [«$alloctag»] at h; subst h; simp

theorem allocglobal_eq {s : store} {t : globaltype} {v : val} {r : store × Nat}
    (h : «$allocglobal» s t v = some r) :
    r = ({ s with GLOBALS := s.GLOBALS ++ [{ TYPE := t, VALUE := v }] }, s.GLOBALS.length) := by
  cases s; simp [«$allocglobal»] at h; subst h; simp

theorem allocmem_eq {s : store} {t : memtype} {r : store × Nat} (h : «$allocmem» s t = some r) :
    r = ({ s with MEMS := s.MEMS ++ [memInit t] }, s.MEMS.length) := by
  obtain ⟨at', ⟨⟨i⟩, j⟩, sh⟩ := t
  cases s; simp [«$allocmem», bind, Option.bind, byte.«%».ok?] at h; subst h; simp [memInit]

theorem alloctable_eq {s : store} {t : tabletype} {x : ref} {r : store × Nat}
    (h : «$alloctable» s t x = some r) :
    r = ({ s with TABLES := s.TABLES ++ [tableInit t x] }, s.TABLES.length) := by
  obtain ⟨at', ⟨⟨i⟩, j⟩, rt⟩ := t
  cases s; simp [«$alloctable»] at h; subst h; simp [tableInit]

theorem allocfunc_eq {s : store} {t : deftype} {c : funccode} {mi : moduleinst} {r : store × Nat}
    (h : «$allocfunc» s t c mi = some r) :
    r = ({ s with FUNCS := s.FUNCS ++ [{ TYPE := t, MODULE := mi, CODE := c }] }, s.FUNCS.length) := by
  cases s; simp [«$allocfunc»] at h; subst h; simp

theorem allocdata_eq {s : store} {bs : List byte} {r : store × Nat} (h : «$allocdata» s .OK bs = some r) :
    r = ({ s with DATAS := s.DATAS ++ [{ BYTES := bs }] }, s.DATAS.length) := by
  cases s; simp [«$allocdata»] at h; subst h; simp

theorem allocelem_eq {s : store} {t : elemtype} {rs : List ref} {r : store × Nat}
    (h : «$allocelem» s t rs = some r) :
    r = ({ s with ELEMS := s.ELEMS ++ [{ TYPE := t, REFS := rs }] }, s.ELEMS.length) := by
  cases s; simp [«$allocelem»] at h; subst h; simp

theorem alloctags_eq : ∀ {ts : List tagtype} {s : store} {r : store × List Nat}, «$alloctags» s ts = some r →
    r = ({ s with TAGS := s.TAGS ++ ts.map fun t => { TYPE := t } }, addrs s.TAGS.length ts.length)
  | [], s, r, h => by unfold «$alloctags» at h; simp at h; subst h; simp [addrs]
  | t :: ts, s, r, h => by
    unfold «$alloctags» at h
    cases h1 : «$alloctag» s t with
    | none => simp [h1, bind, Option.bind] at h
    | some p =>
      obtain rfl := alloctag_eq h1
      cases h2 : «$alloctags» { s with TAGS := s.TAGS ++ [{ TYPE := t }] } ts with
      | none => simp [h1, h2, bind, Option.bind] at h
      | some q =>
        obtain rfl := alloctags_eq h2
        simp [h1, h2, bind, Option.bind] at h
        subst h
        simp [addrs_succ]

theorem allocglobals_eq : ∀ {ts : List globaltype} {vs : List val} {s : store} {r : store × List Nat},
    «$allocglobals» s ts vs = some r → ts.length = vs.length ∧
    r = ({ s with GLOBALS := s.GLOBALS ++ (ts.zip vs).map fun p => { TYPE := p.1, VALUE := p.2 } },
      addrs s.GLOBALS.length ts.length)
  | [], [], s, r, h => by unfold «$allocglobals» at h; simp at h; subst h; simp [addrs]
  | [], _ :: _, s, r, h => by unfold «$allocglobals» at h; simp at h
  | _ :: _, [], s, r, h => by unfold «$allocglobals» at h; simp at h
  | t :: ts, v :: vs, s, r, h => by
    unfold «$allocglobals» at h
    cases h1 : «$allocglobal» s t v with
    | none => simp [h1, bind, Option.bind] at h
    | some p =>
      obtain rfl := allocglobal_eq h1
      cases h2 : «$allocglobals» { s with GLOBALS := s.GLOBALS ++ [{ TYPE := t, VALUE := v }] } ts vs with
      | none => simp [h1, h2, bind, Option.bind] at h
      | some q =>
        obtain ⟨hl, rfl⟩ := allocglobals_eq h2
        simp [h1, h2, bind, Option.bind] at h
        subst h
        simp [addrs_succ, hl]

theorem allocmems_eq : ∀ {ts : List memtype} {s : store} {r : store × List Nat}, «$allocmems» s ts = some r →
    r = ({ s with MEMS := s.MEMS ++ ts.map memInit }, addrs s.MEMS.length ts.length)
  | [], s, r, h => by unfold «$allocmems» at h; simp at h; subst h; simp [addrs]
  | t :: ts, s, r, h => by
    unfold «$allocmems» at h
    cases h1 : «$allocmem» s t with
    | none => simp [h1, bind, Option.bind] at h
    | some p =>
      obtain rfl := allocmem_eq h1
      cases h2 : «$allocmems» { s with MEMS := s.MEMS ++ [memInit t] } ts with
      | none => simp [h1, h2, bind, Option.bind] at h
      | some q =>
        obtain rfl := allocmems_eq h2
        simp [h1, h2, bind, Option.bind] at h
        subst h
        simp [addrs_succ]

theorem alloctables_eq : ∀ {ts : List tabletype} {xs : List ref} {s : store} {r : store × List Nat},
    «$alloctables» s ts xs = some r → ts.length = xs.length ∧
    r = ({ s with TABLES := s.TABLES ++ (ts.zip xs).map fun p => tableInit p.1 p.2 },
      addrs s.TABLES.length ts.length)
  | [], [], s, r, h => by unfold «$alloctables» at h; simp at h; subst h; simp [addrs]
  | [], _ :: _, s, r, h => by unfold «$alloctables» at h; simp at h
  | _ :: _, [], s, r, h => by unfold «$alloctables» at h; simp at h
  | t :: ts, x :: xs, s, r, h => by
    unfold «$alloctables» at h
    cases h1 : «$alloctable» s t x with
    | none => simp [h1, bind, Option.bind] at h
    | some p =>
      obtain rfl := alloctable_eq h1
      cases h2 : «$alloctables» { s with TABLES := s.TABLES ++ [tableInit t x] } ts xs with
      | none => simp [h1, h2, bind, Option.bind] at h
      | some q =>
        obtain ⟨hl, rfl⟩ := alloctables_eq h2
        simp [h1, h2, bind, Option.bind] at h
        subst h
        simp [addrs_succ, hl]

theorem allocfuncs_eq : ∀ {ts : List deftype} {cs : List funccode} {ms : List moduleinst} {s : store}
    {r : store × List Nat}, «$allocfuncs» s ts cs ms = some r → ts.length = cs.length ∧ ts.length = ms.length ∧
    r = ({ s with FUNCS := s.FUNCS ++ ((ts.zip cs).zip ms).map fun p => { TYPE := p.1.1, MODULE := p.2, CODE := p.1.2 } },
      addrs s.FUNCS.length ts.length)
  | [], [], [], s, r, h => by unfold «$allocfuncs» at h; simp at h; subst h; simp [addrs]
  | [], [], _ :: _, s, r, h => by unfold «$allocfuncs» at h; simp at h
  | [], _ :: _, _, s, r, h => by unfold «$allocfuncs» at h; simp at h
  | _ :: _, [], _, s, r, h => by unfold «$allocfuncs» at h; simp at h
  | _ :: _, _ :: _, [], s, r, h => by unfold «$allocfuncs» at h; simp at h
  | t :: ts, c :: cs, m :: ms, s, r, h => by
    unfold «$allocfuncs» at h
    cases h1 : «$allocfunc» s t c m with
    | none => simp [h1, bind, Option.bind] at h
    | some p =>
      obtain rfl := allocfunc_eq h1
      cases h2 : «$allocfuncs» { s with FUNCS := s.FUNCS ++ [{ TYPE := t, MODULE := m, CODE := c }] } ts cs ms with
      | none => simp [h1, h2, bind, Option.bind] at h
      | some q =>
        obtain ⟨hl1, hl2, rfl⟩ := allocfuncs_eq h2
        simp [h1, h2, bind, Option.bind] at h
        subst h
        simp [addrs_succ, hl1]; omega

theorem allocdatas_eq : ∀ {n : Nat} {bss : List (List byte)} {s : store} {r : store × List Nat},
    «$allocdatas» s (List.replicate n .OK) bss = some r → n = bss.length ∧
    r = ({ s with DATAS := s.DATAS ++ bss.map fun bs => { BYTES := bs } }, addrs s.DATAS.length n)
  | 0, [], s, r, h => by unfold «$allocdatas» at h; simp at h; subst h; simp [addrs]
  | 0, _ :: _, s, r, h => by unfold «$allocdatas» at h; simp at h
  | _ + 1, [], s, r, h => by unfold «$allocdatas» at h; simp at h
  | n + 1, bs :: bss, s, r, h => by
    unfold «$allocdatas» at h
    simp only [List.replicate_succ, List.map_id'] at h
    cases h1 : «$allocdata» s .OK bs with
    | none => simp [h1, bind, Option.bind] at h
    | some p =>
      obtain rfl := allocdata_eq h1
      cases h2 : «$allocdatas» { s with DATAS := s.DATAS ++ [{ BYTES := bs }] } (List.replicate n .OK) bss with
      | none => simp [h1, h2, bind, Option.bind] at h
      | some q =>
        obtain ⟨hl, rfl⟩ := allocdatas_eq h2
        simp [h1, h2, bind, Option.bind] at h
        subst h
        simp [addrs_succ, hl]

theorem allocelems_eq : ∀ {ts : List elemtype} {rss : List (List ref)} {s : store} {r : store × List Nat},
    «$allocelems» s ts rss = some r → ts.length = rss.length ∧
    r = ({ s with ELEMS := s.ELEMS ++ (ts.zip rss).map fun p => { TYPE := p.1, REFS := p.2 } },
      addrs s.ELEMS.length ts.length)
  | [], [], s, r, h => by unfold «$allocelems» at h; simp at h; subst h; simp [addrs]
  | [], _ :: _, s, r, h => by unfold «$allocelems» at h; simp at h
  | _ :: _, [], s, r, h => by unfold «$allocelems» at h; simp at h
  | t :: ts, x :: xs, s, r, h => by
    unfold «$allocelems» at h
    simp only [List.map_id'] at h
    cases h1 : «$allocelem» s t x with
    | none => simp [h1, bind, Option.bind] at h
    | some p =>
      obtain rfl := allocelem_eq h1
      cases h2 : «$allocelems» { s with ELEMS := s.ELEMS ++ [{ TYPE := t, REFS := x }] } ts xs with
      | none => simp [h1, h2, bind, Option.bind] at h
      | some q =>
        obtain ⟨hl, rfl⟩ := allocelems_eq h2
        simp [h1, h2, bind, Option.bind] at h
        subst h
        simp [addrs_succ, hl]

theorem ref_to_val_inj {r r' : ref} (h : ref.to_val r = ref.to_val r') : r = r' := by
  cases r <;> cases r' <;> simp_all [ref.to_val]

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]

/-- 상수 식 목록의 평가 -/
theorem evalexprs_eq {es : List expr} :
    ∀ {z z' : state} {rs rs' : List ref}, «$evalexprs» z es = some (z', rs) →
      es.mapM (cval («$f» z).MODULE.FUNCS) = some (rs'.map ref.to_val) → z' = z ∧ rs = rs' := by
  induction es with
  | nil =>
    intro z z' rs rs' h hc
    unfold «$evalexprs» at h
    simp at h hc
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, hc.symm⟩
  | cons e es ih =>
    intro z z' rs rs' h hc
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hc
    obtain ⟨w, hw, ws, hws, hwe⟩ := hc
    cases rs' with
    | nil => simp at hwe
    | cons r0 rs0 =>
      simp only [List.map_cons, List.cons.injEq] at hwe
      obtain ⟨rfl, rfl⟩ := hwe
      unfold «$evalexprs» at h
      simp only at h
      split at h
      · simp at h
      · rename_i v hv
        subst h
        obtain ⟨g, -, hk⟩ := guessC_some hv
        clear hv
        obtain ⟨z2, r1, rs1, z1⟩ := g
        simp only at hk
        split at hk
        · rename_i hE
          obtain ⟨hz1, he⟩ := eval_cexpr hE hw
          subst z1
          simp only [List.cons.injEq, and_true] at he
          have := ref_to_val_inj he; subst r1
          revert hk
          cases hr : «$evalexprs» z es with
          | none => simp [bind, Option.bind]
          | some q =>
            obtain ⟨q1, q2⟩ := q
            obtain ⟨rfl, rfl⟩ := ih hr hws
            simp only [bind, Option.bind]
            split <;> simp_all
        · simp at hk

theorem evalexprss_eq {ess : List (List expr)} :
    ∀ {z z' : state} {rss : List (List ref)} {rss' : List (List ref)}, «$evalexprss» z ess = some (z', rss) →
      (∀ (k : Nat) (es : List expr) (rs : List ref), ess[k]? = some es → rss'[k]? = some rs →
        es.mapM (cval («$f» z).MODULE.FUNCS) = some (rs.map ref.to_val)) → ess.length = rss'.length →
      z' = z ∧ rss = rss' := by
  induction ess with
  | nil =>
    intro z z' rss rss' h _ hl
    unfold «$evalexprss» at h
    simp at h hl
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, (List.eq_nil_of_length_eq_zero hl.symm).symm⟩
  | cons es ess ih =>
    intro z z' rss rss' h hc hl
    cases rss' with
    | nil => simp at hl
    | cons rs0 rss0 =>
      unfold «$evalexprss» at h
      simp only [bind, Option.bind_eq_some_iff, Option.some.injEq, List.map_id'] at h
      obtain ⟨⟨z1, rs1⟩, h1, ⟨z2, rss2⟩, h2, h3⟩ := h
      simp only [Option.some.injEq] at h1 h2
      obtain ⟨rfl, rfl⟩ := evalexprs_eq (by simpa using h1) (hc 0 es rs0 rfl rfl)
      obtain ⟨rfl, rfl⟩ := ih (by simpa using h2) (fun k es' rs' h1 h2 => hc (k + 1) es' rs' h1 h2)
        (by simpa using hl)
      simp only [Prod.mk.injEq] at h3
      obtain ⟨rfl, rfl⟩ := h3
      exact ⟨rfl, by simp⟩

/-- 전역 초기값의 평가: 값을 하나씩 저장소에 넣고 틀의 전역 주소 표를 늘린다 -/
theorem evalglobals_eq {gts : List globaltype} :
    ∀ {es : List expr} {s : store} {f : frame} {z' : state} {vs ws : List val},
      «$evalglobals» (.«%;%» s f) gts es = some (z', vs) → es.mapM (cval f.MODULE.FUNCS) = some ws →
      vs = ws ∧ z' = .«%;%» { s with GLOBALS := s.GLOBALS ++ (gts.zip ws).map fun p => { TYPE := p.1, VALUE := p.2 } }
        { f with MODULE := { f.MODULE with GLOBALS := f.MODULE.GLOBALS ++ addrs s.GLOBALS.length gts.length } } := by
  induction gts with
  | nil =>
    intro es s f z' vs ws h hc
    unfold «$evalglobals» at h
    simp only at h
    split at h
    · simp at h hc
      obtain ⟨rfl, rfl⟩ := h
      subst hc
      cases s; cases f; simp [addrs]
    · simp at h
  | cons gt gts ih =>
    intro es s f z' vs ws h hc
    unfold «$evalglobals» at h
    simp only at h
    split at h
    · rename_i heq
      simp only [List.cons.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      rename_i e es
      simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hc
      obtain ⟨w, hw, ws', hws, rfl⟩ := hc
      split at h
      · simp at h
      · rename_i v hv
        subst h
        obtain ⟨g, -, hk⟩ := guessC_some hv
        clear hv
        obtain ⟨z2, v1, vs1, z1, s1, f1, s2, a⟩ := g
        simp only at hk
        split at hk
        rotate_left
        · simp at hk
        rename_i hE
        obtain ⟨hz1, he⟩ := eval_cexpr hE hw
        subst z1
        simp only [List.cons.injEq, and_true] at he; subst v1
        split at hk
        rotate_left
        · simp at hk
        rename_i hz1
        have hz1 := decEq' hz1
        simp only [state.«%;%».injEq] at hz1
        obtain ⟨rfl, rfl⟩ := hz1
        revert hk
        cases hag : «$allocglobal» s gt w with
        | none => simp [bind, Option.bind]
        | some p =>
          obtain rfl := allocglobal_eq hag
          simp only [bind, Option.bind]
          split
          rotate_left
          · simp
          rename_i hpa
          have hpa := decEq' hpa
          simp only [Prod.mk.injEq] at hpa
          obtain ⟨rfl, rfl⟩ := hpa
          cases hr : «$evalglobals» _ gts es with
          | none => simp
          | some q =>
            obtain ⟨q1, q2⟩ := q
            obtain ⟨rfl, rfl⟩ := ih hr hws
            simp only
            split
            rotate_left
            · simp
            rename_i hq
            have hq := decEq' hq
            simp only [Prod.mk.injEq] at hq
            obtain ⟨rfl, rfl⟩ := hq
            intro hk
            simp only [Option.some.injEq, Prod.mk.injEq] at hk
            obtain ⟨rfl, rfl⟩ := hk
            refine ⟨rfl, ?_⟩
            cases s; cases f
            simp [addrs_succ, List.append_assoc]
    · simp at h

end

end Jeongbon.Assemble
