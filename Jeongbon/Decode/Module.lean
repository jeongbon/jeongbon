import Jeongbon.Decode.Gen4
import Jeongbon.Valid.Comp

/-! # 모듈 디코드 (손으로 씀, 무신뢰)

섹션은 비어 있을 수 있고(`Bsection_`의 빈 갈래) 사용자 정의 섹션(번호 0)은 어느 섹션 사이에나
끼어들 수 있다. 파서는 섹션마다 먼저 사용자 정의 섹션을 건너뛰고(`skipc`), 다음 바이트가 그
섹션 번호이면 읽고 아니면 빈 목록을 낸다. 빈 섹션 뒤에 오는 바이트가 그 번호가 아님은 섹션
순서(`rank`)로 보인다. -/

namespace Jeongbon.Decode
open Jeongbon.Wasm

set_option maxHeartbeats 1000000

noncomputable section

/-! ## LEB128은 적어도 한 바이트를 읽는다 -/

theorem puN_len : ∀ {f : Nat} {N' : N} {s t : List Nat} {v : uN N'}, puN f N' s = some (v, t) → t.length < s.length := by
  intro f
  induction f with
  | zero => intro _ _ _ _ h; simp [puN] at h
  | succ g ih =>
    intro N' s t v h
    cases s with
    | nil => simp [puN] at h
    | cons b s =>
      simp only [puN] at h
      split at h
      · split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨_, rfl⟩ := h
          simp
        · cases h
      · split at h
        · cases h
        · split at h
          · rename_i heq
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨_, rfl⟩ := h
            have := ih heq
            simp only [List.length_cons]; omega
          · simp at h

theorem pu32_len {f : Nat} {s t : List Nat} {v : u32} (h : pu32 f s = some (v, t)) : t.length < s.length :=
  puN_len h

/-! ## 섹션 하나 -/

def psec {en : Type} (N' : Nat) (p : Nat → P (List en)) (f : Nat) : P (List en) := fun s =>
  match s with
  | k :: t =>
    if k = N' then
      match pu32 f t with
      | some (.«%» len, t) =>
        if len ≤ t.length then
          match p f (t.take len) with
          | some (v, []) => some (v, t.drop len)
          | _ => none
        else none
      | none => none
    else some ([], s)
  | [] => some ([], [])

/-- 다음 바이트가 `N'`이 아니다 -/
def NotHd (N' : Nat) (s : List Nat) : Prop := ∀ t, s ≠ N' :: t

theorem cons_sec {en : Type} {BX : List Nat → List en → Prop} {p : Nat → P (List en)}
    (hG : ∀ {b v}, BX b v → ∀ r f, b.length < f → p f (b ++ r) = some (v, r))
    {N' : N} {b : List Nat} {v : List en} (h : Bsection_ en BX N' b v) :
    ∀ r f, b.length < f → (b = [] → NotHd N' r) → psec N' p f (b ++ r) = some (v, r) := by
  cases h with
  | prod0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
    intro r f hf _
    simp only [bind_some_eq] at h3 h6
    destr
    obtain ⟨k, rfl, hk, _⟩ := Bbyte_inv h4
    cases hk
    rename_i v7 v9 _ _ _ _ _ _
    simp only [List.length_append, List.length_cons, List.length_nil] at hf
    have hu := cons_Bu32 h7 (v9 ++ r) f (by omega)
    have hp := hG h9 [] f (by omega)
    simp only [List.append_nil] at hp
    simp only [psec, List.append_assoc, List.cons_append, List.nil_append, ↓reduceIte, hu,
      List.length_append, Nat.le_add_right, List.take_left', List.drop_left', hp]
  | prod1 h1 =>
    intro r f _ hn
    subst h1
    have hn := hn rfl
    simp only [List.nil_append]
    cases r with
    | nil => rfl
    | cons k t =>
      have : k ≠ N' := fun e => hn t (by rw [e])
      simp only [psec, this, ↓reduceIte]

/-- 섹션 바이트는 비었거나 그 번호로 시작한다 -/
theorem sec_hd {en : Type} {BX : List Nat → List en → Prop} {N' : N} {b : List Nat} {v : List en}
    (h : Bsection_ en BX N' b v) : b = [] ∨ ∃ t, b = N' :: t := by
  cases h with
  | prod0 h1 h2 h3 h4 =>
    simp only [bind_some_eq] at h3
    destr
    obtain ⟨k, rfl, hk, _⟩ := Bbyte_inv h4
    cases hk
    exact Or.inr ⟨_, rfl⟩
  | prod1 h1 => exact Or.inl h1

/-! ## 사용자 정의 섹션 건너뛰기 -/

def skipc (s : List Nat) : List Nat :=
  match s with
  | 0 :: t =>
    match h : pu32 (t.length + 1) t with
    | some (.«%» len, t') =>
      if len ≤ t'.length ∧ (pname (t.length + 1) (t'.take len)).isSome = true then skipc (t'.drop len) else s
    | none => s
  | _ => s
termination_by s.length
decreasing_by
  have := pu32_len h
  simp only [List.length_drop, List.length_cons]
  omega

theorem skipc_nz {s : List Nat} (h : NotHd 0 s) : skipc s = s := by
  rw [skipc.eq_def]
  split
  · exact absurd rfl (h _)
  · rfl

/-- 건너뛰지 못하면 그대로다 -/
theorem skipc_cases (t : List Nat) :
    skipc (0 :: t) = 0 :: t ∨ ∃ len t', pu32 (t.length + 1) t = some (.«%» len, t') ∧ len ≤ t'.length ∧
      (pname (t.length + 1) (t'.take len)).isSome = true ∧ skipc (0 :: t) = skipc (t'.drop len) := by
  rw [skipc.eq_def]
  simp only []
  split
  · rename_i len t' h
    split
    · rename_i hc
      exact Or.inr ⟨len, t', h, hc.1, hc.2, rfl⟩
    · exact Or.inl rfl
  · exact Or.inl rfl

theorem skipc_idem : ∀ s, skipc (skipc s) = skipc s := by
  intro s
  induction s using skipc.induct with
  | case1 t len t' h hc ih =>
    have e : skipc (0 :: t) = skipc (t'.drop len) := by
      rw [skipc.eq_def]; simp only []; split
      · rename_i h'; rw [h] at h'; cases h'; rw [if_pos hc]
      · rename_i h'; rw [h] at h'; (try cases h')
    rw [e]; exact ih
  | case2 t len t' h hc =>
    have e : skipc (0 :: t) = 0 :: t := by
      rw [skipc.eq_def]; simp only []; split
      · rename_i h'; rw [h] at h'; cases h'; rw [if_neg hc]
      · rename_i h'; rw [h] at h'; (try cases h')
    rw [e, e]
  | case3 t h =>
    have e : skipc (0 :: t) = 0 :: t := by
      rw [skipc.eq_def]; simp only []; split
      · rename_i h'; rw [h] at h'; (try cases h')
      · rfl
    rw [e, e]
  | case4 s h =>
    rw [skipc_nz (fun t e => h t e), skipc_nz (fun t e => h t e)]

theorem skip_seg {c : List Nat} {u : Unit} (h : Bcustomsec c u) (R : List Nat) : skipc (c ++ R) = skipc R := by
  cases h with
  | prod0 h =>
    cases h with
    | prod0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
      simp only [bind_some_eq] at h3 h6
      destr
      obtain ⟨k, rfl, hk, _⟩ := Bbyte_inv h4
      cases hk
      rename_i _ v7 v9 _ _ _ _ _
      have hu := cons_Bu32 h7 (v9 ++ R) ((v7 ++ (v9 ++ R)).length + 1) (by simp; omega)
      rw [List.append_assoc, List.append_assoc, List.singleton_append, skipc.eq_def]
      simp only []
      split
      · rename_i h'
        rw [hu] at h'
        simp only [Option.some.injEq, Prod.mk.injEq, uN.«%».injEq] at h'
        obtain ⟨rfl, rfl⟩ := h'
        have hn : (pname ((v7 ++ (v9 ++ R)).length + 1) ((v9 ++ R).take v9.length)).isSome = true := by
          rw [List.take_left' rfl]
          cases h9 with
          | prod0 g1 g2 g3 g4 g5 g6 g7 =>
            subst_vars
            rw [cons_Bname g3 _ _ (by simp; omega)]
            rfl
        rw [if_pos ⟨by simp, hn⟩]
        simp
      · rename_i h'
        rw [hu] at h'
        cases h'
    | prod1 h1 => subst h1; rfl

theorem skip_customs {ws : List (List Nat)} {us : List Unit} (hl : us.length = ws.length)
    (hall : ∀ i, i < ws.length → ∀ w u, ws[i]? = some w → us[i]? = some u → Bcustomsec w u) (R : List Nat) :
    skipc (ws.flatten ++ R) = skipc R := by
  induction ws generalizing us with
  | nil => rfl
  | cons w ws ih =>
    cases us with
    | nil => simp at hl
    | cons u us =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      have h0 := hall 0 (by simp) w u rfl rfl
      rw [List.flatten_cons, List.append_assoc, skip_seg h0]
      exact ih hl (fun i hi w' u' hw hu => hall (i + 1) (by simp; omega) w' u' (by simpa using hw) (by simpa using hu))

/-! ## 표: 첫 갈래의 `ht`는 표 타입에서 꺼낸다 -/

def ptable (f : Nat) : P table := fun s =>
  match s with
  | k :: t =>
    if k = 64 then
      match t with
      | 0 :: t =>
        match ptabletype f t with
        | some (tt, t) =>
          match pexpr f t with
          | some (e, t) => some (table.TABLE tt e, t)
          | none => none
        | none => none
      | _ => none
    else
      match ptabletype f (k :: t) with
      | some (tt, t) =>
        match tt with
        | .«%%%» _ _ (.REF _ ht) => some (table.TABLE tt [instr.«REF.NULL» ht], t)
      | none => none
  | [] => none

theorem cons_Btable {b : List Nat} {v : table} (h : Btable b v) : ∀ r f, b.length < f → ptable f (b ++ r) = some (v, r) := by
  cases h with
  | prod0 h1 h2 h3 h4 h5 h6 =>
    intro r f hf
    destr
    obtain ⟨k, t, rfl, hk⟩ := Btabletype_hd h4
    have hk' : k ≠ 64 := by
      simp only [first_Btabletype, Bool.or_eq_true, beq_iff_eq] at hk; omega
    have hc := cons_Btabletype h4 r f hf
    simp only [List.cons_append] at hc ⊢
    simp only [ptable, hk', ↓reduceIte, hc]
  | prod1 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 =>
    intro r f hf
    destr
    rename_i _ v8 v9
    simp only [List.length_append, List.length_cons, List.length_nil] at hf
    have hc := cons_Btabletype h9 (v9 ++ r) f (by omega)
    have he := cons_Bexpr h11 r f (by omega)
    simp only [List.append_assoc, List.cons_append, List.nil_append, ptable, ↓reduceIte, hc, he]

/-! ## 섹션 순서 -/

def rank : Nat → Nat
  | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5 | 13 => 6 | 6 => 7 | 7 => 8 | 8 => 9
  | 9 => 10 | 12 => 11 | 10 => 12 | 11 => 13 | _ => 0

/-- 다음 바이트(있으면)의 순위가 `j`보다 크다 -/
def HdR (j : Nat) (s : List Nat) : Prop := ∀ k t, s = k :: t → j < rank k

theorem rank_ne0 {N' : Nat} (h : 0 < rank N') : N' ≠ 0 := by
  rintro rfl; simp [rank] at h

/-- 섹션 하나를 읽는다: 앞의 사용자 정의 섹션은 이미 건너뛴 상태 -/
theorem step {en : Type} {BX : List Nat → List en → Prop} {p : Nat → P (List en)}
    (hG : ∀ {b v}, BX b v → ∀ r f, b.length < f → p f (b ++ r) = some (v, r))
    {N' : N} {b C R X : List Nat} {v : List en} (hs : Bsection_ en BX N' b v)
    (hC : skipc (C ++ R) = skipc R) (hR : HdR (rank N') (skipc R)) (hN : 0 < rank N')
    (hX : skipc X = skipc (b ++ C ++ R)) (f : Nat) (hf : b.length < f) :
    ∃ X', psec N' p f (skipc X) = some (v, X') ∧ skipc X' = skipc R := by
  rcases sec_hd hs with rfl | ⟨t, rfl⟩
  · simp only [List.nil_append, hC] at hX
    refine ⟨skipc R, ?_, skipc_idem R⟩
    rw [hX]
    have := cons_sec hG hs (skipc R) f hf (fun _ t e => by
      have := hR _ t e; omega)
    simpa using this
  · have hz : skipc (N' :: t ++ C ++ R) = N' :: t ++ C ++ R :=
      skipc_nz (fun t' e => rank_ne0 hN (List.cons.inj e).1)
    rw [hX, hz]
    refine ⟨C ++ R, ?_, hC⟩
    rw [List.append_assoc]
    exact cons_sec hG hs (C ++ R) f hf (fun e => by simp at e)

theorem hd_step {en : Type} {BX : List Nat → List en → Prop} {N' : N} {b C R : List Nat} {v : List en}
    {j : Nat} (hs : Bsection_ en BX N' b v) (hC : skipc (C ++ R) = skipc R) (hR : HdR (rank N') (skipc R))
    (hj : j + 1 = rank N') : HdR j (skipc (b ++ C ++ R)) := by
  rcases sec_hd hs with rfl | ⟨t, rfl⟩
  · simp only [List.nil_append, hC]
    intro k t e; have := hR k t e; omega
  · rw [skipc_nz (s := N' :: t ++ C ++ R) (fun t' e => rank_ne0 (by omega : 0 < rank N') (List.cons.inj e).1)]
    intro k t' e
    simp only [List.cons_append, List.cons.injEq] at e
    rw [← e.1]; omega

theorem HdR_nil (j : Nat) : HdR j (skipc []) := by
  rw [skipc_nz (fun t e => by simp at e)]
  intro k t e; simp at e

theorem zip2 {α β : Type} : ∀ {as : List α} {bs : List β} {cs : List (β × α)},
    zipMapM2 (fun a b => some (b, a)) as bs = some cs → cs = List.zipWith (fun a b => (b, a)) as bs ∧ as.length = bs.length
  | [], [], cs, h => by simp [zipMapM2] at h; subst h; simp
  | a :: as, b :: bs, cs, h => by
    simp only [zipMapM2, Option.bind_eq_bind, Option.bind_some, Option.map_eq_some_iff] at h
    obtain ⟨cs', h', rfl⟩ := h
    obtain ⟨rfl, hl⟩ := zip2 h'
    simp [hl]
  | [], _ :: _, _, h => by simp [zipMapM2] at h
  | _ :: _, [], _, h => by simp [zipMapM2] at h

/-! ## 모듈 -/

/-! ## 코드 항목: 길이만큼 잘라 읽기 -/

/-- LEB128은 읽은 뒤의 바이트를 보지 않는다. -/
theorem puN_ext : ∀ (f : Nat) (N' : N) (s : List Nat) (v : uN N') (t r : List Nat),
    puN f N' s = some (v, t) → puN f N' (s ++ r) = some (v, t ++ r)
  | 0, _, _, _, _, _, h => by simp [puN] at h
  | f + 1, N', [], _, _, _, h => by simp [puN] at h
  | f + 1, N', b :: s, v, t, r, h => by
    simp only [puN] at h ⊢
    simp only [List.cons_append]
    split at h
    · rename_i hb; rw [if_pos hb]
      split at h
      · rename_i hb2; rw [if_pos hb2]; simp only [Option.some.injEq, Prod.mk.injEq] at h ⊢; obtain ⟨rfl, rfl⟩ := h; simp
      · cases h
    · rename_i hb; rw [if_neg hb]
      split at h
      · cases h
      · rename_i hb2; rw [if_neg hb2]
        split at h
        · rename_i m' r' he; rw [puN_ext f _ s _ r' r he]; simp only [Option.some.injEq, Prod.mk.injEq] at h ⊢
          obtain ⟨rfl, rfl⟩ := h; simp
        · cases h

/-- 코드 항목 `len:u32 code`: `len`바이트를 잘라 그 위에서 함수를 읽는다. -/
def pcodeS (f : Nat) : P code := fun s =>
  match pu32 f s with
  | some (.«%» len, t) =>
    if len ≤ t.length then
      match pfunc f (t.take len) with
      | some (c, []) => some (c, t.drop len)
      | _ => none
    else none
  | none => none

theorem cons_BcodeS {b : List Nat} {v : code} (h : Bcode b v) : ∀ r f, b.length < f → pcodeS f (b ++ r) = some (v, r) := by
  cases h with
  | prod0 h1 h2 h3 h4 h5 h6 h7 h8 =>
    intro r f hf
    simp only [bind_some_eq] at h4
    destr
    subst_vars
    simp only [List.length_append] at hf
    rename_i v4 v6 _ _
    have hu := cons_Bu32 h5 (v6 ++ r) f (by omega)
    have hc := cons_Bfunc h7 [] f (by omega)
    simp only [List.append_nil] at hc
    simp only [pcodeS, List.append_assoc, hu]
    rw [if_pos (by simp)]
    simp [List.take_left', hc]

/-- 잘라 읽기는 뒤 바이트와 무관하다: 항목 하나를 따로 계산한 결과를 어느 자리에서나 쓴다. -/
theorem pcodeS_ext {f : Nat} {s : List Nat} {c : code} (h : pcodeS f s = some (c, [])) (r : List Nat) :
    pcodeS f (s ++ r) = some (c, r) := by
  unfold pcodeS at h ⊢
  split at h
  · rename_i len t hu
    have hu' := puN_ext f 32 s _ t r hu
    simp only [pu32] at hu' ⊢
    rw [hu']
    split at h
    · rename_i hl
      have hl' : len ≤ (t ++ r).length := by simp; omega
      simp only [hl', if_true, List.take_append_of_le_length hl]
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h ⊢
        obtain ⟨rfl, hd⟩ := h
        refine ⟨rfl, ?_⟩
        rw [List.drop_append_of_le_length hl, hd]; simp
      · cases h
    · cases h
  · cases h

def pmoduleA (f : Nat) : P (List type × List «import» × List typeidx × List table × List mem × List tag × List global × List «export» × List start × List elem × List u32) := fun s =>
  match pmagic f s with
  | some (_, s) =>
    match pversion f s with
    | some (_, s) =>
      match psec 1 (plist (fun f => ptype f)) f (skipc s) with
      | some (tys, s) =>
        match psec 2 (plist (fun f => pimport f)) f (skipc s) with
        | some (ims, s) =>
          match psec 3 (plist (fun f => ptypeidx f)) f (skipc s) with
          | some (xs, s) =>
            match psec 4 (plist (fun f => ptable f)) f (skipc s) with
            | some (tabs, s) =>
              match psec 5 (plist (fun f => pmem f)) f (skipc s) with
              | some (mems, s) =>
                match psec 13 (plist (fun f => ptag f)) f (skipc s) with
                | some (tags, s) =>
                  match psec 6 (plist (fun f => pglobal f)) f (skipc s) with
                  | some (globs, s) =>
                    match psec 7 (plist (fun f => pexport f)) f (skipc s) with
                    | some (exs, s) =>
                      match psec 8 (pstart) f (skipc s) with
                      | some (sts, s) =>
                        match psec 9 (plist (fun f => pelem f)) f (skipc s) with
                        | some (els, s) =>
                          match psec 12 (pdatacnt) f (skipc s) with
                          | some (dcs, s) =>
                            some ((tys, ims, xs, tabs, mems, tags, globs, exs, sts, els, dcs), s)
                          | none => none
                        | none => none
                      | none => none
                    | none => none
                  | none => none
                | none => none
              | none => none
            | none => none
          | none => none
        | none => none
      | none => none
    | none => none
  | none => none

/-- 데이터 색인 조건(`$dataidx_funcs`가 정의되고, 데이터 개수 섹션이 없으면 함수가 데이터를 참조하지 않는다)의
계산되는 검사. 함수마다 따로 보므로 함수 단위로 나눠 계산할 수 있다. -/
def chkFunc (dcs : List u32) (fn : func) : Bool :=
  match Jeongbon.Valid.«cfree_func» fn with
  | some fr => !dcs.isEmpty || fr.DATAS.isEmpty
  | none => false

def chkData (dcs : List u32) (fs : List func) : Bool := fs.all (chkFunc dcs)

theorem free_list_datas : ∀ (l : List free), («$free_list» l).DATAS = l.flatMap (·.DATAS)
  | [] => rfl
  | a :: l => by
    rw [«$free_list».eq_def]; simp only [List.flatMap_cons]
    rw [← free_list_datas l]; rfl

/-- 검사를 통과하면 명세의 데이터 색인 조건이 성립한다. -/
theorem chkData_sound {dcs : List u32} {fs : List func} (h : chkData dcs fs = true) :
    ∃ ds, «$dataidx_funcs» fs = some ds ∧ (dcs ≠ [] ∨ ds = []) := by
  have hm : ∀ (fs : List func), chkData dcs fs = true → ∃ l : List free, fs.mapM «$free_func» = some l ∧
      (dcs ≠ [] ∨ ∀ fr ∈ l, fr.DATAS = []) := by
    intro fs
    induction fs with
    | nil => intro _; exact ⟨[], rfl, Or.inr (by simp)⟩
    | cons a fs ih =>
      intro h
      simp only [chkData, List.all_cons, Bool.and_eq_true] at h
      obtain ⟨l, hl, hd⟩ := ih h.2
      have ha := h.1
      unfold chkFunc at ha
      split at ha
      · rename_i fr hfr
        have hfr' := Jeongbon.Valid.opt_le_some (Jeongbon.Valid.«cfree_func».le a) hfr
        refine ⟨fr :: l, ?_, ?_⟩
        · simp [List.mapM_cons, hfr', hl]
        · by_cases hd0 : dcs = []
          · subst hd0
            simp only [List.isEmpty_nil, Bool.not_true, Bool.false_or, List.isEmpty_iff] at ha
            rcases hd with hd | hd
            · exact absurd rfl hd
            · right; intro x hx; simp only [List.mem_cons] at hx
              rcases hx with rfl | hx
              · exact ha
              · exact hd x hx
          · exact Or.inl hd0
      · cases ha
  obtain ⟨l, hl, hd⟩ := hm fs h
  refine ⟨l.flatMap (·.DATAS), ?_, ?_⟩
  · unfold «$dataidx_funcs»
    simp [hl, free_list_datas]
  · rcases hd with hd | hd
    · exact Or.inl hd
    · right; simp only [List.flatMap_eq_nil_iff]; exact hd

/-- 모듈 파서. 코드 섹션 안의 파서 `pc`와 데이터 색인 검사 `chk`를 매개변수로 둔다(함수 단위 분할: 커널 계산에서는
이미 증명한 결과를 쓴다. 완전성은 `chk := true`로, 건전성은 `chkData`로). -/
def pmoduleQ (chk : List u32 → List func → Bool) (pc : Nat → P (List code)) (f : Nat) : P module := fun s =>
  match pmoduleA f s with
  | some ((tys, ims, xs, tabs, mems, tags, globs, exs, sts, els, dcs), s) =>
    match psec 10 pc f (skipc s) with
    | some (codes, s) =>
      match psec 11 (plist (fun f => pdata f)) f (skipc s) with
      | some (datas, s) =>
        match «$opt_» start sts with
        | some st =>
          let «type*» := tys; let «import*» := ims; let «tag*» := tags; let «global*» := globs
          let «mem*» := mems; let «table*» := tabs; let «data*» := datas; let «elem*» := els
          let «start?» := st; let «export*» := exs
          let «func*» := List.zipWith (fun x c => func.FUNC x c.1 c.2) xs codes
          if xs.length = codes.length ∧ (∀ n ∈ dcs, n = .«%» datas.length) ∧ chk dcs «func*» = true then
          match (((@list.«%».ok? (type) («type*»)) >>= fun _ => (@list.«%».ok? («import») («import*»)) >>= fun _ => (@list.«%».ok? (tag) («tag*»)) >>= fun _ => (@list.«%».ok? (global) («global*»)) >>= fun _ => (@list.«%».ok? (mem) («mem*»)) >>= fun _ => (@list.«%».ok? (table) («table*»)) >>= fun _ => (@list.«%».ok? (func) («func*»)) >>= fun _ => (@list.«%».ok? (data) («data*»)) >>= fun _ => (@list.«%».ok? (elem) («elem*»)) >>= fun _ => (@list.«%».ok? («export») («export*»))) >>= fun _ => some (@module.MODULE (@list.«%» (type) («type*»)) (@list.«%» («import») («import*»)) (@list.«%» (tag) («tag*»)) (@list.«%» (global) («global*»)) (@list.«%» (mem) («mem*»)) (@list.«%» (table) («table*»)) (@list.«%» (func) («func*»)) (@list.«%» (data) («data*»)) (@list.«%» (elem) («elem*»)) («start?») (@list.«%» («export») («export*»)))) with
          | some m => some (m, skipc s)
          | none => none
          else none
        | none => none
      | none => none
    | none => none
  | none => none

/-- 너그러운 판(완전성용) -/
def pmodule (f : Nat) : P module := pmoduleQ (fun _ _ => true) (fun f => plist (fun f => pcodeS f) f) f

/-- 엄격한 판(디코드 함수) -/
def pmoduleS (f : Nat) : P module := pmoduleQ chkData (fun f => plist (fun f => pcodeS f) f) f

theorem psec_mono {en : Type} {N' : Nat} {p q : Nat → P (List en)} {f : Nat}
    (hp : ∀ s v, p f s = some (v, []) → q f s = some (v, [])) {s : List Nat} {y : List en × List Nat}
    (h : psec N' p f s = some y) : psec N' q f s = some y := by
  unfold psec at h ⊢
  split at h
  · rename_i k t
    split at h
    · split at h
      · split at h
        · split at h
          · rename_i hpe
            rw [if_pos (by assumption), hp _ _ hpe]; simp_all
          · cases h
        · cases h
      · cases h
    · simp_all
  · simp_all

theorem pmoduleQ_mono {chk : List u32 → List func → Bool} {p q : Nat → P (List code)} {f : Nat}
    (hp : ∀ s v, p f s = some (v, []) → q f s = some (v, [])) {b : List Nat} {y : module × List Nat}
    (h : pmoduleQ chk p f b = some y) : pmoduleQ chk q f b = some y := by
  unfold pmoduleQ at h ⊢
  split at h
  · split at h
    · rename_i hc
      rw [psec_mono hp hc]
      exact h
    · cases h
  · cases h

/-- 데이터 개수 섹션의 값은 데이터 수다(유도의 조건에서) -/
theorem dcnt_ok {dcs : List u32} {np : Option Nat} {o : Option u32} {L : Nat}
    (h1 : («$opt_» u32 dcs >>= fun v2 => some v2) = some o)
    (h2 : ∃ a, optMapM (fun n' => (uN.«%».ok? 32 n') >>= fun _ => some (uN.«%» n')) np = some a ∧ some a = some o)
    (h3 : ∀ n', np = some n' → decide (n' = L) = true) : ∀ x ∈ dcs, x = uN.«%» L := by
  obtain ⟨a, ha, he⟩ := h2
  simp only [Option.some.injEq] at he
  subst he
  intro x hx
  match dcs, hx, h1 with
  | [w], hx, h1 =>
    simp only [List.mem_singleton] at hx
    subst hx
    simp [«$opt_»] at h1
    subst h1
    cases np with
    | none => simp [optMapM] at ha
    | some n' =>
      simp only [optMapM, Option.map_eq_some_iff] at ha
      obtain ⟨y, hy, he⟩ := ha
      cases he
      simp only [bind_some_eq] at hy
      obtain ⟨_, _, hy⟩ := hy
      cases hy
      have := h3 n' rfl
      simp only [decide_eq_true_eq] at this
      rw [this]
  | _ :: _ :: _, _, h1 => simp [«$opt_»] at h1

theorem cons_Bmodule {b : List Nat} {m : module} (h : Bmodule b m) (f : Nat) (hf : b.length < f) :
    pmodule f b = some (m, []) := by
  cases h with
  | @prod0 «type*» «import*» «tag*» «global*» «mem*» «table*» «func*» «data*» «elem*» «start?» «export*» «typeidx*» «n?» «expr*» «local**» v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 v32 v33 v34 v35 v36 v37 v38 v39 v40 v41 v42 v43 v44 v45 v46 v47 v48 v49 v51 v54 v55 v56 v58 v61 v62 v63 v65 v68 v69 v70 v72 v75 v76 v77 v79 v82 v83 v84 v86 v89 v90 v91 v93 v96 v97 v98 v100 v103 v104 v105 v107 v110 v111 v112 v114 v117 v118 v119 v121 v124 v126 v127 v128 v130 v133 v135 v136 v137 v139 v142 v143 v144 v146 v149 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 h37 h38 h39 h40 h41 h42 h43 h44 h45 h46 h47 h48 h49 h50 h51 h52 h53 h54 h55 h56 h57 h58 h59 h60 h61 h62 h63 h64 h65 h66 h67 h68 h69 h70 h71 h72 h73 h74 h75 h76 h77 h78 h79 h80 h81 h82 h83 h84 h85 h86 h87 h88 h89 h90 h91 h92 h93 h94 h95 h96 h97 h98 h99 h100 h101 h102 h103 h104 h105 h106 h107 h108 =>
  simp only [bind_some_eq] at h84 h91
  obtain ⟨v134, h91, h91e⟩ := h91
  simp only [Option.some.injEq] at h91e
  subst h91e
  obtain ⟨_, s1⟩ := h24
  obtain ⟨_, s2⟩ := h30
  obtain ⟨_, s3⟩ := h36
  obtain ⟨_, s4⟩ := h42
  obtain ⟨_, s5⟩ := h48
  obtain ⟨_, s13⟩ := h54
  obtain ⟨_, s6⟩ := h60
  obtain ⟨_, s7⟩ := h66
  obtain ⟨hopt, _, s8⟩ := h72
  obtain ⟨_, s9⟩ := h78
  obtain ⟨_, _, s12⟩ := h85
  obtain ⟨_, s10⟩ := h92
  obtain ⟨_, s11⟩ := h98
  have hb : b = v17 ++ (v18 ++ (List.flatten v49 ++ (v54 ++ List.flatten v56 ++ (v61 ++ List.flatten v63 ++ (v68 ++ List.flatten v70 ++ (v75 ++ List.flatten v77 ++ (v82 ++ List.flatten v84 ++ (v89 ++ List.flatten v91 ++ (v96 ++ List.flatten v98 ++ (v103 ++ List.flatten v105 ++ (v110 ++ List.flatten v112 ++ (v117 ++ List.flatten v119 ++ (v124 ++ List.flatten v128 ++ (v133 ++ List.flatten v137 ++ (v142 ++ List.flatten v144 ++ ([] : List Nat)))))))))))))))) := by
    rw [h16, h19, h20, h23, h29, h35, h41, h47, h53, h59, h65, h71, h77, h83, h90, h97, h25, h31, h37, h43, h49, h55, h61, h67, h73, h79, h86, h93, h99, h26, h32, h38, h44, h50, h56, h62, h68, h74, h80, h87, h94, h100]
    simp only [List.append_assoc, List.append_nil]
  rw [hb] at hf ⊢
  simp only [List.length_append, List.length_nil] at hf
  have q12 : HdR (rank 11) (skipc ([] : List Nat)) := HdR_nil _
  have q11 : HdR (rank 10) (skipc (v142 ++ List.flatten v144 ++ ([] : List Nat))) := hd_step s11 (skip_customs h101 h102 ([] : List Nat)) q12 rfl
  have q10 : HdR (rank 12) (skipc (v133 ++ List.flatten v137 ++ (v142 ++ List.flatten v144 ++ ([] : List Nat)))) := hd_step s10 (skip_customs h95 h96 (v142 ++ List.flatten v144 ++ ([] : List Nat))) q11 rfl
  have q9 : HdR (rank 9) (skipc (v124 ++ List.flatten v128 ++ (v133 ++ List.flatten v137 ++ (v142 ++ List.flatten v144 ++ ([] : List Nat))))) := hd_step s12 (skip_customs h88 h89 (v133 ++ List.flatten v137 ++ (v142 ++ List.flatten v144 ++ ([] : List Nat)))) q10 rfl
  have q8 : HdR (rank 8) (skipc (v117 ++ List.flatten v119 ++ (v124 ++ List.flatten v128 ++ (v133 ++ List.flatten v137 ++ (v142 ++ List.flatten v144 ++ ([] : List Nat)))))) := hd_step s9 (skip_customs h81 h82 (v124 ++ List.flatten v128 ++ (v133 ++ List.flatten v137 ++ (v142 ++ List.flatten v144 ++ ([] : List Nat))))) q9 rfl
  have q7 : HdR (rank 7) (skipc (v110 ++ List.flatten v112 ++ (v117 ++ List.flatten v119 ++ (v124 ++ List.flatten v128 ++ (v133 ++ List.flatten v137 ++ (v142 ++ List.flatten v144 ++ ([] : List Nat))))))) := hd_step s8 (skip_customs h75 h76 (v117 ++ List.flatten v119 ++ (v124 ++ List.flatten v128 ++ (v133 ++ List.flatten v137 ++ (v142 ++ List.flatten v144 ++ ([] : List Nat)))))) q8 rfl
  have q6 : HdR (rank 6) (skipc (v103 ++ List.flatten v105 ++ (v110 ++ List.flatten v112 ++ (v117 ++ List.flatten v119 ++ (v124 ++ List.flatten v128 ++ (v133 ++ List.flatten v137 ++ (v142 ++ List.flatten v144 ++ ([] : List Nat)))))))) := hd_step s7 (skip_customs h69 h70 (v110 ++ List.flatten v112 ++ (v117 ++ List.flatten v119 ++ (v124 ++ List.flatten v128 ++ (v133 ++ List.flatten v137 ++ (v142 ++ List.flatten v144 ++ ([] : List Nat))))))) q7 rfl
  have q5 : HdR (rank 13) (skipc (v96 ++ List.flatten v98 ++ (v103 ++ List.flatten v105 ++ (v110 ++ List.flatten v112 ++ (v117 ++ List.flatten v119 ++ (v124 ++ List.flatten v128 ++ (v133 ++ List.flatten v137 ++ (v142 ++ List.flatten v144 ++ ([] : List Nat))))))))) := hd_step s6 (skip_customs h63 h64 (v103 ++ List.flatten v105 ++ (v110 ++ List.flatten v112 ++ (v117 ++ List.flatten v119 ++ (v124 ++ List.flatten v128 ++ (v133 ++ List.flatten v137 ++ (v142 ++ List.flatten v144 ++ ([] : List Nat)))))))) q6 rfl
  have q4 : HdR (rank 5) (skipc (v89 ++ List.flatten v91 ++ (v96 ++ List.flatten v98 ++ (v103 ++ List.flatten v105 ++ (v110 ++ List.flatten v112 ++ (v117 ++ List.flatten v119 ++ (v124 ++ List.flatten v128 ++ (v133 ++ List.flatten v137 ++ (v142 ++ List.flatten v144 ++ ([] : List Nat)))))))))) := hd_step s13 (skip_customs h57 h58 (v96 ++ List.flatten v98 ++ (v103 ++ List.flatten v105 ++ (v110 ++ List.flatten v112 ++ (v117 ++ List.flatten v119 ++ (v124 ++ List.flatten v128 ++ (v133 ++ List.flatten v137 ++ (v142 ++ List.flatten v144 ++ ([] : List Nat))))))))) q5 rfl
  have q3 : HdR (rank 4) (skipc (v82 ++ List.flatten v84 ++ (v89 ++ List.flatten v91 ++ (v96 ++ List.flatten v98 ++ (v103 ++ List.flatten v105 ++ (v110 ++ List.flatten v112 ++ (v117 ++ List.flatten v119 ++ (v124 ++ List.flatten v128 ++ (v133 ++ List.flatten v137 ++ (v142 ++ List.flatten v144 ++ ([] : List Nat))))))))))) := hd_step s5 (skip_customs h51 h52 (v89 ++ List.flatten v91 ++ (v96 ++ List.flatten v98 ++ (v103 ++ List.flatten v105 ++ (v110 ++ List.flatten v112 ++ (v117 ++ List.flatten v119 ++ (v124 ++ List.flatten v128 ++ (v133 ++ List.flatten v137 ++ (v142 ++ List.flatten v144 ++ ([] : List Nat)))))))))) q4 rfl
  have q2 : HdR (rank 3) (skipc (v75 ++ List.flatten v77 ++ (v82 ++ List.flatten v84 ++ (v89 ++ List.flatten v91 ++ (v96 ++ List.flatten v98 ++ (v103 ++ List.flatten v105 ++ (v110 ++ List.flatten v112 ++ (v117 ++ List.flatten v119 ++ (v124 ++ List.flatten v128 ++ (v133 ++ List.flatten v137 ++ (v142 ++ List.flatten v144 ++ ([] : List Nat)))))))))))) := hd_step s4 (skip_customs h45 h46 (v82 ++ List.flatten v84 ++ (v89 ++ List.flatten v91 ++ (v96 ++ List.flatten v98 ++ (v103 ++ List.flatten v105 ++ (v110 ++ List.flatten v112 ++ (v117 ++ List.flatten v119 ++ (v124 ++ List.flatten v128 ++ (v133 ++ List.flatten v137 ++ (v142 ++ List.flatten v144 ++ ([] : List Nat))))))))))) q3 rfl
  have q1 : HdR (rank 2) (skipc (v68 ++ List.flatten v70 ++ (v75 ++ List.flatten v77 ++ (v82 ++ List.flatten v84 ++ (v89 ++ List.flatten v91 ++ (v96 ++ List.flatten v98 ++ (v103 ++ List.flatten v105 ++ (v110 ++ List.flatten v112 ++ (v117 ++ List.flatten v119 ++ (v124 ++ List.flatten v128 ++ (v133 ++ List.flatten v137 ++ (v142 ++ List.flatten v144 ++ ([] : List Nat))))))))))))) := hd_step s3 (skip_customs h39 h40 (v75 ++ List.flatten v77 ++ (v82 ++ List.flatten v84 ++ (v89 ++ List.flatten v91 ++ (v96 ++ List.flatten v98 ++ (v103 ++ List.flatten v105 ++ (v110 ++ List.flatten v112 ++ (v117 ++ List.flatten v119 ++ (v124 ++ List.flatten v128 ++ (v133 ++ List.flatten v137 ++ (v142 ++ List.flatten v144 ++ ([] : List Nat)))))))))))) q2 rfl
  have q0 : HdR (rank 1) (skipc (v61 ++ List.flatten v63 ++ (v68 ++ List.flatten v70 ++ (v75 ++ List.flatten v77 ++ (v82 ++ List.flatten v84 ++ (v89 ++ List.flatten v91 ++ (v96 ++ List.flatten v98 ++ (v103 ++ List.flatten v105 ++ (v110 ++ List.flatten v112 ++ (v117 ++ List.flatten v119 ++ (v124 ++ List.flatten v128 ++ (v133 ++ List.flatten v137 ++ (v142 ++ List.flatten v144 ++ ([] : List Nat)))))))))))))) := hd_step s2 (skip_customs h33 h34 (v68 ++ List.flatten v70 ++ (v75 ++ List.flatten v77 ++ (v82 ++ List.flatten v84 ++ (v89 ++ List.flatten v91 ++ (v96 ++ List.flatten v98 ++ (v103 ++ List.flatten v105 ++ (v110 ++ List.flatten v112 ++ (v117 ++ List.flatten v119 ++ (v124 ++ List.flatten v128 ++ (v133 ++ List.flatten v137 ++ (v142 ++ List.flatten v144 ++ ([] : List Nat))))))))))))) q1 rfl
  have hm := cons_Bmagic h17 (v18 ++ (List.flatten v49 ++ (v54 ++ List.flatten v56 ++ (v61 ++ List.flatten v63 ++ (v68 ++ List.flatten v70 ++ (v75 ++ List.flatten v77 ++ (v82 ++ List.flatten v84 ++ (v89 ++ List.flatten v91 ++ (v96 ++ List.flatten v98 ++ (v103 ++ List.flatten v105 ++ (v110 ++ List.flatten v112 ++ (v117 ++ List.flatten v119 ++ (v124 ++ List.flatten v128 ++ (v133 ++ List.flatten v137 ++ (v142 ++ List.flatten v144 ++ ([] : List Nat)))))))))))))))) f (by omega)
  have hv := cons_Bversion h18 (List.flatten v49 ++ (v54 ++ List.flatten v56 ++ (v61 ++ List.flatten v63 ++ (v68 ++ List.flatten v70 ++ (v75 ++ List.flatten v77 ++ (v82 ++ List.flatten v84 ++ (v89 ++ List.flatten v91 ++ (v96 ++ List.flatten v98 ++ (v103 ++ List.flatten v105 ++ (v110 ++ List.flatten v112 ++ (v117 ++ List.flatten v119 ++ (v124 ++ List.flatten v128 ++ (v133 ++ List.flatten v137 ++ (v142 ++ List.flatten v144 ++ ([] : List Nat))))))))))))))) f (by omega)
  have x0 : skipc (List.flatten v49 ++ (v54 ++ List.flatten v56 ++ (v61 ++ List.flatten v63 ++ (v68 ++ List.flatten v70 ++ (v75 ++ List.flatten v77 ++ (v82 ++ List.flatten v84 ++ (v89 ++ List.flatten v91 ++ (v96 ++ List.flatten v98 ++ (v103 ++ List.flatten v105 ++ (v110 ++ List.flatten v112 ++ (v117 ++ List.flatten v119 ++ (v124 ++ List.flatten v128 ++ (v133 ++ List.flatten v137 ++ (v142 ++ List.flatten v144 ++ ([] : List Nat))))))))))))))) = skipc (v54 ++ List.flatten v56 ++ (v61 ++ List.flatten v63 ++ (v68 ++ List.flatten v70 ++ (v75 ++ List.flatten v77 ++ (v82 ++ List.flatten v84 ++ (v89 ++ List.flatten v91 ++ (v96 ++ List.flatten v98 ++ (v103 ++ List.flatten v105 ++ (v110 ++ List.flatten v112 ++ (v117 ++ List.flatten v119 ++ (v124 ++ List.flatten v128 ++ (v133 ++ List.flatten v137 ++ (v142 ++ List.flatten v144 ++ ([] : List Nat)))))))))))))) := skip_customs h21 h22 _
  obtain ⟨X1, e1, x1⟩ := step (fun h => cons_Blist (fun h => cons_Btype h) h) s1 (skip_customs h27 h28 (v61 ++ List.flatten v63 ++ (v68 ++ List.flatten v70 ++ (v75 ++ List.flatten v77 ++ (v82 ++ List.flatten v84 ++ (v89 ++ List.flatten v91 ++ (v96 ++ List.flatten v98 ++ (v103 ++ List.flatten v105 ++ (v110 ++ List.flatten v112 ++ (v117 ++ List.flatten v119 ++ (v124 ++ List.flatten v128 ++ (v133 ++ List.flatten v137 ++ (v142 ++ List.flatten v144 ++ ([] : List Nat)))))))))))))) q0 (by decide) x0 f (by omega)
  obtain ⟨X2, e2, x2⟩ := step (fun h => cons_Blist (fun h => cons_Bimport h) h) s2 (skip_customs h33 h34 (v68 ++ List.flatten v70 ++ (v75 ++ List.flatten v77 ++ (v82 ++ List.flatten v84 ++ (v89 ++ List.flatten v91 ++ (v96 ++ List.flatten v98 ++ (v103 ++ List.flatten v105 ++ (v110 ++ List.flatten v112 ++ (v117 ++ List.flatten v119 ++ (v124 ++ List.flatten v128 ++ (v133 ++ List.flatten v137 ++ (v142 ++ List.flatten v144 ++ ([] : List Nat))))))))))))) q1 (by decide) x1 f (by omega)
  obtain ⟨X3, e3, x3⟩ := step (fun h => cons_Blist (fun h => cons_Btypeidx h) h) s3 (skip_customs h39 h40 (v75 ++ List.flatten v77 ++ (v82 ++ List.flatten v84 ++ (v89 ++ List.flatten v91 ++ (v96 ++ List.flatten v98 ++ (v103 ++ List.flatten v105 ++ (v110 ++ List.flatten v112 ++ (v117 ++ List.flatten v119 ++ (v124 ++ List.flatten v128 ++ (v133 ++ List.flatten v137 ++ (v142 ++ List.flatten v144 ++ ([] : List Nat)))))))))))) q2 (by decide) x2 f (by omega)
  obtain ⟨X4, e4, x4⟩ := step (fun h => cons_Blist (fun h => cons_Btable h) h) s4 (skip_customs h45 h46 (v82 ++ List.flatten v84 ++ (v89 ++ List.flatten v91 ++ (v96 ++ List.flatten v98 ++ (v103 ++ List.flatten v105 ++ (v110 ++ List.flatten v112 ++ (v117 ++ List.flatten v119 ++ (v124 ++ List.flatten v128 ++ (v133 ++ List.flatten v137 ++ (v142 ++ List.flatten v144 ++ ([] : List Nat))))))))))) q3 (by decide) x3 f (by omega)
  obtain ⟨X5, e5, x5⟩ := step (fun h => cons_Blist (fun h => cons_Bmem h) h) s5 (skip_customs h51 h52 (v89 ++ List.flatten v91 ++ (v96 ++ List.flatten v98 ++ (v103 ++ List.flatten v105 ++ (v110 ++ List.flatten v112 ++ (v117 ++ List.flatten v119 ++ (v124 ++ List.flatten v128 ++ (v133 ++ List.flatten v137 ++ (v142 ++ List.flatten v144 ++ ([] : List Nat)))))))))) q4 (by decide) x4 f (by omega)
  obtain ⟨X6, e6, x6⟩ := step (fun h => cons_Blist (fun h => cons_Btag h) h) s13 (skip_customs h57 h58 (v96 ++ List.flatten v98 ++ (v103 ++ List.flatten v105 ++ (v110 ++ List.flatten v112 ++ (v117 ++ List.flatten v119 ++ (v124 ++ List.flatten v128 ++ (v133 ++ List.flatten v137 ++ (v142 ++ List.flatten v144 ++ ([] : List Nat))))))))) q5 (by decide) x5 f (by omega)
  obtain ⟨X7, e7, x7⟩ := step (fun h => cons_Blist (fun h => cons_Bglobal h) h) s6 (skip_customs h63 h64 (v103 ++ List.flatten v105 ++ (v110 ++ List.flatten v112 ++ (v117 ++ List.flatten v119 ++ (v124 ++ List.flatten v128 ++ (v133 ++ List.flatten v137 ++ (v142 ++ List.flatten v144 ++ ([] : List Nat)))))))) q6 (by decide) x6 f (by omega)
  obtain ⟨X8, e8, x8⟩ := step (fun h => cons_Blist (fun h => cons_Bexport h) h) s7 (skip_customs h69 h70 (v110 ++ List.flatten v112 ++ (v117 ++ List.flatten v119 ++ (v124 ++ List.flatten v128 ++ (v133 ++ List.flatten v137 ++ (v142 ++ List.flatten v144 ++ ([] : List Nat))))))) q7 (by decide) x7 f (by omega)
  obtain ⟨X9, e9, x9⟩ := step (fun h => cons_Bstart h) s8 (skip_customs h75 h76 (v117 ++ List.flatten v119 ++ (v124 ++ List.flatten v128 ++ (v133 ++ List.flatten v137 ++ (v142 ++ List.flatten v144 ++ ([] : List Nat)))))) q8 (by decide) x8 f (by omega)
  obtain ⟨X10, e10, x10⟩ := step (fun h => cons_Blist (fun h => cons_Belem h) h) s9 (skip_customs h81 h82 (v124 ++ List.flatten v128 ++ (v133 ++ List.flatten v137 ++ (v142 ++ List.flatten v144 ++ ([] : List Nat))))) q9 (by decide) x9 f (by omega)
  obtain ⟨X11, e11, x11⟩ := step (fun h => cons_Bdatacnt h) s12 (skip_customs h88 h89 (v133 ++ List.flatten v137 ++ (v142 ++ List.flatten v144 ++ ([] : List Nat)))) q10 (by decide) x10 f (by omega)
  obtain ⟨X12, e12, x12⟩ := step (fun h => cons_Blist (fun h => cons_BcodeS h) h) s10 (skip_customs h95 h96 (v142 ++ List.flatten v144 ++ ([] : List Nat))) q11 (by decide) x11 f (by omega)
  obtain ⟨X13, e13, x13⟩ := step (fun h => cons_Blist (fun h => cons_Bdata h) h) s11 (skip_customs h101 h102 ([] : List Nat)) q12 (by decide) x12 f (by omega)
  have xe : skipc X13 = [] := by rw [x13]; exact skipc_nz (fun t e => by simp at e)
  simp only [pmodule, pmoduleQ, pmoduleA, hm, hv, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, xe]
  simp only [bind_some_eq] at hopt
  obtain ⟨_, hopt, hopt'⟩ := hopt
  simp only [Option.some.injEq] at hopt'
  subst hopt'
  obtain ⟨hc, hlen⟩ := zip2 h91
  subst hc
  have hfun : List.zipWith (fun x c => func.FUNC x c.fst c.snd) «typeidx*» (List.zipWith (fun a b => (b, a)) «expr*» «local**») = «func*» := by
    apply List.ext_getElem?
    intro i
    by_cases hi : i < «expr*».length
    · obtain ⟨e, he⟩ : ∃ e, «expr*»[i]? = some e := ⟨_, List.getElem?_eq_getElem hi⟩
      obtain ⟨x, hx⟩ : ∃ x, «typeidx*»[i]? = some x := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨l, hl⟩ : ∃ l, «local**»[i]? = some l := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨fn, hfn⟩ : ∃ fn, «func*»[i]? = some fn := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      have := h108 i hi e fn l x he hfn hl hx
      simp only [decide_eq_true_eq] at this
      simp [List.getElem?_zipWith, he, hx, hl, hfn, this]
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
  have hd := dcnt_ok ‹_› h84 h103
  have hl3 : «typeidx*».length = (List.zipWith (fun a b => (b, a)) «expr*» «local**»).length := by
    simp; omega
  simp only [hopt, hfun, h1, hl3, true_and, and_true]
  rw [if_pos hd]

/-- 엄격한 결과는 너그러운 결과이기도 하다 -/
theorem pmoduleQ_chk {c1 c2 : List u32 → List func → Bool} {p : Nat → P (List code)} {f : Nat}
    (hc : ∀ d fs, c1 d fs = true → c2 d fs = true) {b : List Nat} {y : module × List Nat}
    (h : pmoduleQ c1 p f b = some y) : pmoduleQ c2 p f b = some y := by
  unfold pmoduleQ at h ⊢
  split at h
  · split at h
    · split at h
      · split at h
        · simp only [] at h ⊢
          split at h
          · rename_i hcc
            rw [if_pos ⟨hcc.1, hcc.2.1, hc _ _ hcc.2.2⟩]
            exact h
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

/-- 디코드 함수: 바이트 전체를 모듈로 읽는다(엄격). -/
def decodeModule (b : List Nat) : Option module :=
  match pmoduleS (b.length + 1) b with
  | some (m, []) => some m
  | _ => none

/-- 디코드 결과는 너그러운 파서의 결과다. -/
theorem decode_lenient {b : List Nat} {m : module} (h : decodeModule b = some m) : pmodule (b.length + 1) b = some (m, []) := by
  unfold decodeModule at h
  split at h
  · rename_i hp
    cases h
    exact pmoduleQ_chk (fun _ _ _ => rfl) hp
  · cases h

/-- 모듈 디코드는 하나뿐이다. -/
theorem Bmodule_unique {b : List Nat} {m m' : module} (h : Bmodule b m) (h' : Bmodule b m') : m = m' := by
  have := (cons_Bmodule h (b.length + 1) (by omega)).symm.trans (cons_Bmodule h' (b.length + 1) (by omega))
  simp at this
  exact this

/-- 디코드되면, 같은 바이트의 모든 모듈 유도는 그 결과다. -/
theorem decode_unique {b : List Nat} {m m' : module} (h : decodeModule b = some m) (h' : Bmodule b m') : m' = m := by
  have := (cons_Bmodule h' (b.length + 1) (by omega)).symm.trans (decode_lenient h)
  simp at this
  exact this

end

end Jeongbon.Decode
