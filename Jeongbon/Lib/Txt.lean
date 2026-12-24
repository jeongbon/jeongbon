import Jeongbon.Lib.World

/-!
# 메모리의 바이트열 (무신뢰, design.md 8.12의 3)

`txt S m p n`: `p`부터 `n`바이트의 값. 문자열과 버퍼의 내용은 모두 이것으로 말한다. `wpe_txt`가 이어 붙인 조각을 나누어
복사·틀·상수마다 닫는다.
-/

namespace Jeongbon.Lib
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Rules Jeongbon.Elab
set_option linter.unusedSectionVars false

/-- `p`부터 `n`바이트의 값 (엘라보레이터가 아는 1바이트 읽기로) -/
def txt (s : store) (m : moduleinst) (p n : Nat) : List Nat := (List.range n).map fun i => sld 1 s m x0 (p + i)

@[simp] theorem txt_len {s : store} {m : moduleinst} {p n : Nat} : (txt s m p n).length = n := by simp [txt]

theorem txt_congr {s s' : store} {m : moduleinst} {p n : Nat} (h : ∀ i, i < n → sld 1 s' m x0 (p + i) = sld 1 s m x0 (p + i)) : txt s' m p n = txt s m p n :=
  List.map_congr_left fun i hi => h i (List.mem_range.mp hi)

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]

/-- 떨어진 자리의 쓰기는 글을 바꾸지 않는다 -/
@[wpe_ld] theorem txt_set {s : store} {m : moduleinst} {p n ea : Nat} {bs : List byte} (h : ea + bs.length ≤ mlen s m) (hd : p + n ≤ ea ∨ ea + bs.length ≤ p) :
    txt (smemSet s m x0 ea bs) m p n = txt s m p n := txt_congr fun i hi => sld_set_disj h (by omega)

@[wpe_ld] theorem txt_sgSet {s : store} {m m' : moduleinst} {x : idx} {v : val} {p n : Nat} : txt (sgSet s m' x v) m p n = txt s m p n :=
  txt_congr fun _ _ => sld_sgSet ..

end

/-- 글의 일부 -/
theorem txt_part {s : store} {m : moduleinst} {p n k l : Nat} (h : k + l ≤ n) : txt s m (p + k) l = ((txt s m p n).drop k).take l := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2; simp [txt, Nat.add_assoc]

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]
variable {S S' S'' : store} {m : moduleinst} {P : Nat → Prop} {p q n k : Nat}

@[simp] theorem txt_zero : txt S m p 0 = [] := rfl

theorem txt_app (a b : Nat) : txt S m p (a + b) = txt S m p a ++ txt S m (p + a) b := by
  simp [txt, List.range_add, Function.comp_def, Nat.add_assoc]

theorem txt_succ : txt S m p (n + 1) = sld 1 S m x0 p :: txt S m (p + 1) n := by
  rw [Nat.add_comm, txt_app]; rfl

theorem Eff.txt (h : Eff m S S' P) (hl : p + n ≤ mlen S m) (hp : ∀ i, i < n → P (p + i)) : txt S' m p n = txt S m p n :=
  txt_congr fun i hi => h.ldk 1 _ (by omega) fun j hj => by rw [show p + i + j = p + i by omega]; exact hp _ hi

theorem Copied.txt (h : Copied m S S' p q k) (hl : n ≤ k) : txt S' m p n = txt S m q n :=
  List.map_congr_left fun i hi => h.ldk 1 i (by have := List.mem_range.mp hi; omega)

/-- 이어 붙인 글: 앞 조각의 길이에서 나눈다 -/
theorem txt_split {l r : List Nat} (h : n = l.length + r.length) (h1 : Lib.txt S m p l.length = l) (h2 : Lib.txt S m (p + l.length) r.length = r) :
    Lib.txt S m p n = l ++ r := by rw [h, txt_app, h1, h2]

theorem txt_len_of {l : List Nat} (h : Lib.txt S m p k = l) : l.length = k := by rw [← h]; simp

theorem txt_ext (h : ∀ i, i < n → sld 1 S' m x0 (p + i) = sld 1 S m x0 (q + i)) : Lib.txt S' m p n = Lib.txt S m q n :=
  List.map_congr_left fun i hi => h i (List.mem_range.mp hi)

/-- 이미 아는 글 `l`과 바이트마다 같다 -/
theorem txt_known {l : List Nat} (h : Lib.txt S m q k = l) (h' : ∀ i, i < k → sld 1 S' m x0 (p + i) = sld 1 S m x0 (q + i)) :
    Lib.txt S' m p l.length = l := by
  have : l.length = k := by rw [← h]; simp
  rw [this, txt_ext h', h]

theorem txt_one {a : Nat} (h : sld 1 S m x0 p = a) : Lib.txt S m p 1 = [a] := by rw [← h]; rfl

theorem txt_cons {a : Nat} {l : List Nat} (h : sld 1 S m x0 p = a) (h' : Lib.txt S m (p + 1) l.length = l) :
    Lib.txt S m p (l.length + 1) = a :: l := by rw [txt_succ, h, h']

/-- 바이트 하나를 틀 너머로 -/
theorem Eff.byte {c : Nat} (h : Eff m S S' P) (hl : p + 1 ≤ mlen S m) (hp : ∀ a, a = p ∧ True → P a) (h' : sld 1 S m x0 p = c) : sld 1 S' m x0 p = c :=
  (h.ldk 1 _ hl fun j hj => hp _ ⟨by omega, trivial⟩).trans h'

theorem byte_set {ea k v : Nat} (h : ea + k ≤ mlen S m) :
    sld 1 (smemSet S m x0 ea (leb k v)) m x0 p = if ea ≤ p ∧ p < ea + k then v % 256 ^ k / 256 ^ (p - ea) % 256 else sld 1 S m x0 p := by
  split
  · rw [sld_set_in 1 k (p - ea) (by omega) (by omega) h]
  · exact sld_set_disj (by rw [leb_length]; exact h) (by rw [leb_length]; omega)

/-- 읽은 단어를 그대로 쓴 것은 복사이다 -/
theorem byte_word {ea e : Nat} (hb : BW S' m x0) (h : ea + 4 ≤ mlen S m) :
    sld 1 (smemSet S m x0 ea (leb 4 (sld32 S' m x0 e))) m x0 p = if ea ≤ p ∧ p < ea + 4 then sld 1 S' m x0 (e + (p - ea)) else sld 1 S m x0 p := by
  rw [byte_set h]; split
  · exact word_byte hb (by omega)
  · rfl

theorem byte_copy {ea e k : Nat} (h : ea + k ≤ mlen S m) (h' : e + k ≤ mlen S' m) :
    sld 1 (smemSet S m x0 ea (((smbytes S' m x0).drop e).take k)) m x0 p =
      if ea ≤ p ∧ p < ea + k then sld 1 S' m x0 (e + (p - ea)) else sld 1 S m x0 p := by
  have hl : (((smbytes S' m x0).drop e).take k).length = k := by simp; omega
  split
  · obtain ⟨j, rfl⟩ : ∃ j, p = ea + j := ⟨p - ea, by omega⟩
    rw [show e + (ea + j - ea) = e + j by omega]
    refine Copied.ldk (p := ea) (q := e) (n := k) (fun i hi => ?_) 1 j (by omega)
    rw [get_set _ _ (by omega) _ (by omega), List.getElem?_take_of_lt hi, List.getElem?_drop]
  · exact sld_set_disj (by omega) (by omega)

theorem byte_set' {ea k v c : Nat} (h : ea + k ≤ mlen S m) (h1 : ea ≤ p ∧ p < ea + k → v % 256 ^ k / 256 ^ (p - ea) % 256 = c)
    (h2 : ¬(ea ≤ p ∧ p < ea + k) → sld 1 S m x0 p = c) : sld 1 (smemSet S m x0 ea (leb k v)) m x0 p = c := by
  rw [byte_set h]; split <;> simp_all

theorem byte_one {ea v c : Nat} (he : p = ea) (h : ea + 1 ≤ mlen S m) (hv : v % 256 = c) : sld 1 (smemSet S m x0 ea (leb 1 v)) m x0 p = c := by
  subst he; rw [byte_set h, if_pos (by omega), Nat.sub_self, Nat.pow_zero, Nat.div_one, Nat.pow_one, Nat.mod_mod]; exact hv

theorem sld1_bw (hb : BW S m x0) (a : Nat) : sld 1 S m x0 a < 256 := by
  have h1 : ∀ b ∈ ((smbytes S m x0).drop a).take 1, bval b < 256 := fun b h => hb b (List.mem_of_mem_drop (List.mem_of_mem_take h))
  exact Nat.lt_of_lt_of_le (ldv_lt _ h1) (Nat.pow_le_pow_right (by decide) (List.length_take_le _ _))

/-- 글 속의 바이트 하나를 고쳐 쓰기 -/
theorem txt_upd {ea i v : Nat} (he : ea = p + i) (hi : i < n) (h : ea + 1 ≤ mlen S m) : Lib.txt (smemSet S m x0 ea (leb 1 v)) m p n = (Lib.txt S m p n).set i (v % 256) := by
  subst he
  apply List.ext_getElem
  · simp
  · intro j h1 h2
    simp only [txt_len] at h1
    rw [List.getElem_set]
    simp only [Lib.txt, List.getElem_map, List.getElem_range]
    rw [byte_set h]
    by_cases hj : i = j
    · subst hj; rw [if_pos (by omega), if_pos rfl]; simp
    · rw [if_neg (by omega), if_neg hj]

theorem txt_get {i : Nat} (hi : i < n) : (Lib.txt S m p n)[i]? = some (sld 1 S m x0 (p + i)) := by
  simp [Lib.txt, List.getElem?_map, List.getElem?_range hi]

/-- 글을 앞에서부터 한 바이트씩 `f`로 바꾸는 루프의 한 걸음 -/
theorem txt_map_step {f : Nat → Nat} {A : List Nat} {i v ea : Nat} (hA : A.length = n) (h : Lib.txt S m p n = (A.take i).map f ++ A.drop i) (he : ea = p + i) (hi : i < n)
    (hl : ea + 1 ≤ mlen S m) (hv : v % 256 = f (sld 1 S m x0 ea)) : Lib.txt (smemSet S m x0 ea (leb 1 v)) m p n = (A.take (i + 1)).map f ++ A.drop (i + 1) := by
  rw [txt_upd he hi hl, hv, he]
  have h1 := txt_get (S := S) (m := m) (p := p) hi
  have hi' : i < A.length := by omega
  have hlen : ((A.take i).map f).length = i := by simp; omega
  rw [h, List.getElem?_append_right (by omega), hlen, Nat.sub_self, List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem hi'] at h1
  rw [h, ← Option.some.inj h1, List.set_append_right _ _ (by omega), hlen, Nat.sub_self, List.drop_eq_getElem_cons hi', List.set_cons_zero, List.take_succ_eq_append_getElem hi', List.map_append, List.append_assoc]
  rfl

/-- 그 루프의 마지막 걸음 -/
theorem txt_map_last {f : Nat → Nat} {A : List Nat} {i v ea : Nat} (hA : A.length = n) (h : Lib.txt S m p n = (A.take i).map f ++ A.drop i) (he : ea = p + i) (hi : n = i + 1)
    (hl : ea + 1 ≤ mlen S m) (hv : v % 256 = f (sld 1 S m x0 ea)) : Lib.txt (smemSet S m x0 ea (leb 1 v)) m p n = A.map f := by
  rw [txt_map_step hA h he (by omega) hl hv, ← hi, ← hA, List.take_length, List.drop_length, List.append_nil]

theorem byte_word' {ea e c : Nat} (hb : BW S' m x0) (h : ea + 4 ≤ mlen S m) (h1 : ea ≤ p ∧ p < ea + 4 → sld 1 S' m x0 (e + (p - ea)) = c)
    (h2 : ¬(ea ≤ p ∧ p < ea + 4) → sld 1 S m x0 p = c) : sld 1 (smemSet S m x0 ea (leb 4 (sld32 S' m x0 e))) m x0 p = c := by
  rw [byte_word hb h]; split <;> simp_all

theorem byte_copy' {ea e k c : Nat} (h : ea + k ≤ mlen S m) (h' : e + k ≤ mlen S' m) (h1 : ea ≤ p ∧ p < ea + k → sld 1 S' m x0 (e + (p - ea)) = c)
    (h2 : ¬(ea ≤ p ∧ p < ea + k) → sld 1 S m x0 p = c) : sld 1 (smemSet S m x0 ea (((smbytes S' m x0).drop e).take k)) m x0 p = c := by
  rw [byte_copy h h']; split <;> simp_all

theorem byte_at {a b : Nat} (h : a = b) : sld 1 S m x0 a = sld 1 S m x0 b := by rw [h]

end

/-- 바이트 하나의 값: 쓰기(단어 옮기기, 복사, 상수)를 바깥부터 벗기고 틀을 지난다. 자리가 겹칠 수 있으면 나눈다. -/
syntax "wpe_byte" : tactic
macro_rules
  | `(tactic| wpe_byte) => `(tactic| first
      | (with_reducible assumption)
      | (with_reducible exact byte_at (by omega))
      | (rw [sld_sgSet]; wpe_byte)
      | (with_reducible apply byte_one; (focus (omega; done)); (focus (wpe_mrng; done)); (first | rfl | omega))
      | (with_reducible apply byte_word'; (with_reducible assumption); (focus (wpe_mrng; done)); (all_goals (intro _hr; (first | (exfalso; omega; done) | wpe_byte))))
      | (with_reducible apply byte_copy'; (focus wpe_mrng; done); (focus (wpe_mrng; done)); (all_goals (intro _hr; (first | (exfalso; omega; done) | wpe_byte))))
      | (with_reducible apply byte_set'; (focus (wpe_mrng; done)); (all_goals (intro _hr; (first | (exfalso; omega; done) | wpe_byte))))
      | ((simp only [Nat.sub_self, Nat.pow_zero, Nat.div_one, Nat.reduceMod, Nat.reducePow]); done)
      | (apply Eff.byte; (with_reducible assumption); (focus wpe_mrng; done); (focus wpe_addr; done); wpe_byte))

/-- 쓰이는 두 블록은 떨어져 있다 -/
theorem World.sepAt {S : store} {m : moduleinst} {H : HL} {fs : List funcinst} {L : List (Nat × Nat)} {g : Option val} (hw : World H fs m S L g) (i j : Nat) {p c q d : Nat}
    (hij : i < j) (hi : L[i]? = some (p, c)) (hj : L[j]? = some (q, d)) : p + 2 ^ c ≤ q ∨ q + 2 ^ d ≤ p := by
  obtain ⟨F, hF⟩ := hw.ai
  obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.mp hi
  obtain ⟨h3, h4⟩ := List.getElem?_eq_some_iff.mp hj
  have := List.pairwise_iff_getElem.mp hF.sepL i j h1 h3 hij
  rw [h2, h4] at this; exact this

open Lean Meta Elab Tactic in
/-- 목표가 글의 등식일 때, 아는 글마다 그 길이를, `World`에 드러난 블록 쌍마다 떨어져 있음을 가정으로 더한다 -/
elab "wpe_txt_facts" : tactic => do
  let mut g ← getMainGoal
  let some (_, a, _) := (← instantiateMVars (← g.getType)).eq? | throwError "wpe_txt: 글의 등식 아님"
  unless a.getAppFn.isConstOf ``txt do throwError "wpe_txt: 글의 등식 아님"
  let pfs ← g.withContext do
    let mut out : Array Expr := #[]
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let t ← instantiateMVars d.type
      if let some (_, a, _) := t.eq? then
        if a.getAppFn.isConstOf ``txt then
          if let some pf ← try some <$> mkAppM ``txt_len_of #[mkFVar d.fvarId] catch _ => pure none then out := out.push pf
      if t.isAppOf ``World then
        let mut l := t.appFn!.appArg!
        let mut n := 0
        let mut bs := #[]
        for _ in [:16] do
          unless l.isAppOfArity ``List.cons 3 do break
          bs := bs.push (l.getArg! 1); n := n + 1; l := l.getArg! 2
        for i in [0:n] do
          for j in [i+1:n] do
            let hij ← mkDecideProof (← mkAppM ``LT.lt #[mkNatLit i, mkNatLit j])
            let some' (b : Expr) : MetaM Expr := do mkEqRefl (← mkAppM ``Option.some #[b])
            if let some pf ← try some <$> mkAppM ``World.sepAt #[mkFVar d.fvarId, mkNatLit i, mkNatLit j, hij, ← some' bs[i]!, ← some' bs[j]!] catch _ => pure none then
              out := out.push pf
    return out
  for pf in pfs do
    let (_, g') ← (← g.assert `_hl (← g.withContext (inferType pf)) pf).intro1P
    g := g'
  replaceMainGoal [g]

/-- `txt S p n = 조각 ++ …` 목표 -/
syntax "wpe_txt" : tactic
macro_rules
  | `(tactic| wpe_txt) => `(tactic| first
      | wpe_rfl
      | (with_reducible assumption)
      | exact txt_zero
      | (refine txt_split ?_ ?_ ?_
         · (try simp only [List.length_cons, List.length_nil, List.length_append, txt_len]) <;> omega
         all_goals wpe_txt)
      | (simp only [List.length_append, List.length_cons, List.length_nil, txt_len, Nat.zero_add]; wpe_txt)
      | (refine txt_known (by with_reducible assumption) fun _ _ => ?_; wpe_byte)
      | (refine txt_ext fun _ _ => ?_; wpe_byte)
      | (refine txt_one ?_; wpe_byte)
      | (refine txt_cons (l := _ :: _) ?_ ?_; (focus wpe_byte; done); (simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd, Nat.add_assoc]); wpe_txt))
macro_rules
  | `(tactic| wpe_fin_hook) => `(tactic| wpe_safe (wpe_txt_facts; wpe_txt))

end Jeongbon.Lib
