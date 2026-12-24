import Jeongbon.Rules.LaneOps

/-!
# 레인 연산을 `v128` 연산으로 (무신뢰, design.md 8.13)

명세의 도우미 함수(`$ivbinop_` 등)마다 한 정리: 레인마다 정의되면 전체가 정의된다.
-/
namespace Jeongbon.Rules
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Decode
set_option linter.unusedSectionVars false

theorem bind_ok {α β : Type} {o : Option α} {f : α → Option β} {a : α} {b : β} (h1 : o = some a) (h2 : f a = some b) :
    (o >>= f) = some b := by rw [h1]; exact h2

/-- 중간 결과를 이름 붙인 가정으로 바꾸어 가며 계산을 끝까지 따라간다 -/
macro "vrun " x:ident : tactic => `(tactic| unfold $x <;> (try dsimp only) <;> repeat' first
  | with_reducible exact rfl
  | assumption
  | with_reducible apply bind_ok
  | rw [ite_eq_left (by decide)]
  | rw [ite_eq_right (by decide)]
  | exact rfl)

theorem mapM_tot {α β : Type} {f : α → Option β} {P : α → Prop} {Q : β → Prop} : ∀ {cs : List α}, (∀ c ∈ cs, P c) →
    (∀ c, P c → Tot Q (f c)) → ∃ rs, List.mapM f cs = some rs ∧ rs.length = cs.length ∧ ∀ r ∈ rs, Q r
  | [], _, _ => ⟨[], rfl, rfl, by simp⟩
  | c :: cs, h, hf => by
    obtain ⟨r, h1, h2⟩ := hf c (h c (by simp))
    obtain ⟨rs, h3, h4, h5⟩ := mapM_tot (cs := cs) (fun c hc => h c (by simp [hc])) hf
    refine ⟨r :: rs, ?_, by simp [h4], ?_⟩
    · rw [List.mapM_cons, h1, h3]; rfl
    · intro x hx; rcases List.mem_cons.mp hx with rfl | hx
      · exact h2
      · exact h5 x hx

theorem zip2_tot {α β γ : Type} {f : α → β → Option γ} {P : α → Prop} {P2 : β → Prop} {Q : γ → Prop} :
    ∀ {as : List α} {bs : List β}, as.length = bs.length → (∀ c ∈ as, P c) → (∀ c ∈ bs, P2 c) →
    (∀ a b, P a → P2 b → Tot Q (f a b)) → ∃ rs, zipMapM2 f as bs = some rs ∧ rs.length = as.length ∧ ∀ r ∈ rs, Q r
  | [], [], _, _, _, _ => ⟨[], rfl, rfl, by simp⟩
  | [], _ :: _, h, _, _, _ => by simp at h
  | _ :: _, [], h, _, _, _ => by simp at h
  | a :: as, b :: bs, hl, h, h', hf => by
    obtain ⟨r, h1, h2⟩ := hf a b (h a (by simp)) (h' b (by simp))
    obtain ⟨rs, h3, h4, h5⟩ := zip2_tot (as := as) (bs := bs) (by simpa using hl) (fun c hc => h c (by simp [hc]))
      (fun c hc => h' c (by simp [hc])) hf
    refine ⟨r :: rs, by simp only [zipMapM2, h1, h3, Option.bind, Option.map], by simp [h4], ?_⟩
    intro x hx; rcases List.mem_cons.mp hx with rfl | hx
    · exact h2
    · exact h5 x hx

theorem zip3_tot {α γ : Type} {f : α → α → α → Option γ} {P : α → Prop} {Q : γ → Prop} :
    ∀ {as bs ds : List α}, as.length = bs.length → as.length = ds.length → (∀ c ∈ as, P c) → (∀ c ∈ bs, P c) → (∀ c ∈ ds, P c) →
    (∀ a b d, P a → P b → P d → Tot Q (f a b d)) →
    ∃ rs, zipMapM3 f as bs ds = some rs ∧ rs.length = as.length ∧ ∀ r ∈ rs, Q r
  | [], [], [], _, _, _, _, _, _ => ⟨[], rfl, rfl, by simp⟩
  | [], _ :: _, _, h, _, _, _, _, _ => by simp at h
  | _ :: _, [], _, h, _, _, _, _, _ => by simp at h
  | [], [], _ :: _, _, h, _, _, _, _ => by simp at h
  | _ :: _, _ :: _, [], _, h, _, _, _, _ => by simp at h
  | a :: as, b :: bs, d :: ds, hl, hl', h, h', h'', hf => by
    obtain ⟨r, h1, h2⟩ := hf a b d (h a (by simp)) (h' b (by simp)) (h'' d (by simp))
    obtain ⟨rs, h3, h4, h5⟩ := zip3_tot (as := as) (bs := bs) (ds := ds) (by simpa using hl) (by simpa using hl')
      (fun c hc => h c (by simp [hc])) (fun c hc => h' c (by simp [hc])) (fun c hc => h'' c (by simp [hc])) hf
    refine ⟨r :: rs, by simp only [zipMapM3, h1, h3, Option.bind, Option.map], by simp [h4], ?_⟩
    intro x hx; rcases List.mem_cons.mp hx with rfl | hx
    · exact h2
    · exact h5 x hx

theorem sp2_mem {X : Type} {x : X} : ∀ {ls : List (List X)} {l : List X}, l ∈ «$setproduct2_» X x ls ↔ ∃ t ∈ ls, l = x :: t
  | [], l => by simp [«$setproduct2_»]
  | t :: ls, l => by
    simp only [«$setproduct2_», List.map_id', List.append_eq, List.mem_append, List.mem_singleton, sp2_mem (ls := ls),
      List.mem_cons, List.cons_append, List.nil_append]
    constructor
    · rintro (h | ⟨t', h, h'⟩)
      · exact ⟨t, .inl rfl, h⟩
      · exact ⟨t', .inr h, h'⟩
    · rintro ⟨t', (rfl | h), h'⟩
      · exact .inl h'
      · exact .inr ⟨t', h, h'⟩
theorem sp1_mem {X : Type} {ls : List (List X)} : ∀ {xs : List X} {l : List X},
    l ∈ «$setproduct1_» X xs ls ↔ ∃ x ∈ xs, ∃ t ∈ ls, l = x :: t
  | [], l => by simp [«$setproduct1_»]
  | x :: xs, l => by
    simp only [«$setproduct1_», List.map_id', List.append_eq, List.mem_append, sp2_mem, sp1_mem (xs := xs), List.mem_cons]
    constructor
    · rintro (h | ⟨x', h, h'⟩)
      · exact ⟨x, .inl rfl, h⟩
      · exact ⟨x', .inr h, h'⟩
    · rintro ⟨x', (rfl | h), h'⟩
      · exact .inl h'
      · exact .inr ⟨x', h, h'⟩
/-- 자리마다 고를 것이 있으면 고른 목록이 하나는 있고, 모두 길이와 조건이 맞다 -/
theorem sp_ok {X : Type} {P : X → Prop} : ∀ {ls : List (List X)}, (∀ l ∈ ls, AllP P l) →
    AllP (fun l => l.length = ls.length ∧ ∀ c ∈ l, P c) («$setproduct_» X ls)
  | [], _ => ⟨by simp [«$setproduct_»], by simp [«$setproduct_»]⟩
  | l :: ls, h => by
    obtain ⟨h1, h2⟩ := sp_ok (ls := ls) (fun l hl => h l (by simp [hl]))
    obtain ⟨h3, h4⟩ := h l (by simp)
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ h3
    obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ h1
    simp only [«$setproduct_», List.map_id']
    refine ⟨fun e => ?_, ?_⟩
    · have : x :: t ∈ «$setproduct1_» X l («$setproduct_» X ls) := sp1_mem.mpr ⟨x, hx, t, ht, rfl⟩
      rw [e] at this; cases this
    · intro l' hl'; obtain ⟨x', hx', t', ht', rfl⟩ := sp1_mem.mp hl'
      obtain ⟨h5, h6⟩ := h2 t' ht'
      exact ⟨by simp [h5], by intro c hc; rcases List.mem_cons.mp hc with rfl | hc; exact h4 _ hx'; exact h6 c hc⟩

/-- 고른 목록들을 모두 묶는다 -/
theorem pack_tot {t : lanetype} {M : dim} {ls : List (List (lane_ t))} (hM : ShOk t (dimv M)) (hl : ls.length = dimv M)
    (h : ∀ l ∈ ls, AllP (lane_.wf t) l) {g : List (lane_ t) → Option (vec_ .V128)}
    (hg : ∀ cs, g cs = «$inv_lanes_» (.«%X%» t M) cs) :
    ∃ vs, List.mapM g («$setproduct_» (lane_ t) ls) = some vs ∧ AllP (vec_.wf .V128) vs := by
  obtain ⟨h1, h2⟩ := sp_ok h
  obtain ⟨vs, h3, h4, h5⟩ := mapM_tot (f := g) (Q := vec_.wf .V128) h2 (fun cs hcs => by
    obtain ⟨v, e1, e2, -⟩ := inv_lanes_ok hM ⟨hcs.1.trans hl, hcs.2⟩
    exact ⟨v, (hg cs).trans e1, e2⟩)
  refine ⟨vs, h3, fun e => h1 ?_, h5⟩
  subst e; exact List.length_eq_zero_iff.mp h4.symm

section
variable [«$ND.Impl»] {M : dim} {v v1 v2 v3 : vec_ .V128}

/-- 정수 레인 / 실수 레인 -/
def IL (t : lanetype) : Prop := t = .I8 ∨ t = .I16 ∨ t = .I32 ∨ t = .I64
def FL (t : lanetype) : Prop := t = .F32 ∨ t = .F64

theorem pack1 {t : lanetype} {cs cs0 : List (lane_ t)} (hM : ShOk t (dimv M)) (h0 : LOk t (dimv M) cs0)
    (h1 : cs.length = cs0.length) (h2 : ∀ c ∈ cs, lane_.wf t c) : ∃ v, «$inv_lanes_» (.«%X%» t M) cs = some v ∧ vec_.wf .V128 v := by
  obtain ⟨v, h3, h4, -⟩ := inv_lanes_ok hM ⟨h1.trans h0.1, h2⟩; exact ⟨v, h3, h4⟩

theorem ivunop_tot {t : lanetype} (ht : IL t) (hM : ShOk t (dimv M)) {f : (N : N) → iN N → Option (iN N)}
    (hf : ∀ N c, IW N → uN.wf N c → Tot (uN.wf N) (f N c)) :
    ∃ c, «$ivunop_» (.«%X%» t M) f v = some (some [c]) ∧ vec_.wf .V128 c := by
  have hs := sh_ok hM
  have h0 := lanes_ok (t := t) (M := M) (v := v)
  rcases ht with rfl | rfl | rfl | rfl
  · obtain ⟨rs, h1, h2, h3⟩ := mapM_tot h0.2 (fun c hc => hf 8 c iw8 hc)
    obtain ⟨c, h4, h5⟩ := pack1 hM h0 h2 h3; exact ⟨c, by vrun «$ivunop_», h5⟩
  · obtain ⟨rs, h1, h2, h3⟩ := mapM_tot h0.2 (fun c hc => hf 16 c iw16 hc)
    obtain ⟨c, h4, h5⟩ := pack1 hM h0 h2 h3; exact ⟨c, by vrun «$ivunop_», h5⟩
  · obtain ⟨rs, h1, h2, h3⟩ := mapM_tot h0.2 (fun c hc => hf 32 c iw32 hc)
    obtain ⟨c, h4, h5⟩ := pack1 hM h0 h2 h3; exact ⟨c, by vrun «$ivunop_», h5⟩
  · obtain ⟨rs, h1, h2, h3⟩ := mapM_tot h0.2 (fun c hc => hf 64 c iw64 hc)
    obtain ⟨c, h4, h5⟩ := pack1 hM h0 h2 h3; exact ⟨c, by vrun «$ivunop_», h5⟩

theorem fvunop_tot {t : lanetype} (ht : FL t) (hM : ShOk t (dimv M)) {f : (N : N) → fN N → Option (List (fN N))}
    (hf : ∀ N c, FW N → fN.wf N c → Tot (AllP (fN.wf N)) (f N c)) :
    ∃ vs, «$fvunop_» (.«%X%» t M) f v = some vs ∧ AllP (vec_.wf .V128) vs := by
  have hs := sh_ok hM
  have h00 := lanes_ok (t := t) (M := M) (v := v)
  rcases ht with rfl | rfl
  · obtain ⟨rs, h1, h2, h3⟩ := mapM_tot h00.2 (fun c hc => hf 32 c fw32 hc)
    obtain ⟨vs, h4, h5⟩ := pack_tot (t := .F32) hM (h2.trans h00.1) h3
      (g := fun cs => shape.«%X%».ok? .F32 M >>= fun _ => «$inv_lanes_» (.«%X%» .F32 M) cs) (fun cs => by rw [hs]; rfl)
    exact ⟨vs, by vrun «$fvunop_», h5⟩
  · obtain ⟨rs, h1, h2, h3⟩ := mapM_tot h00.2 (fun c hc => hf 64 c fw64 hc)
    obtain ⟨vs, h4, h5⟩ := pack_tot (t := .F64) hM (h2.trans h00.1) h3
      (g := fun cs => shape.«%X%».ok? .F64 M >>= fun _ => «$inv_lanes_» (.«%X%» .F64 M) cs) (fun cs => by rw [hs]; rfl)
    exact ⟨vs, by vrun «$fvunop_», h5⟩

theorem ivbinop_tot {t : lanetype} (ht : IL t) (hM : ShOk t (dimv M)) {f : (N : N) → iN N → iN N → Option (iN N)}
    (hf : ∀ N a b, IW N → uN.wf N a → uN.wf N b → Tot (uN.wf N) (f N a b)) :
    ∃ c, «$ivbinop_» (.«%X%» t M) f v1 v2 = some (some [c]) ∧ vec_.wf .V128 c := by
  have hs := sh_ok hM
  have h00 := lanes_ok (t := t) (M := M) (v := v1)
  have h01 := lanes_ok (t := t) (M := M) (v := v2)
  rcases ht with rfl | rfl | rfl | rfl
  · obtain ⟨rs, h1, h2, h3⟩ := zip2_tot (h00.1.trans h01.1.symm) h00.2 h01.2 (fun a b ha hb => hf 8 a b iw8 ha hb)
    obtain ⟨c, h4, h5⟩ := pack1 hM h00 h2 h3; exact ⟨c, by vrun «$ivbinop_», h5⟩
  · obtain ⟨rs, h1, h2, h3⟩ := zip2_tot (h00.1.trans h01.1.symm) h00.2 h01.2 (fun a b ha hb => hf 16 a b iw16 ha hb)
    obtain ⟨c, h4, h5⟩ := pack1 hM h00 h2 h3; exact ⟨c, by vrun «$ivbinop_», h5⟩
  · obtain ⟨rs, h1, h2, h3⟩ := zip2_tot (h00.1.trans h01.1.symm) h00.2 h01.2 (fun a b ha hb => hf 32 a b iw32 ha hb)
    obtain ⟨c, h4, h5⟩ := pack1 hM h00 h2 h3; exact ⟨c, by vrun «$ivbinop_», h5⟩
  · obtain ⟨rs, h1, h2, h3⟩ := zip2_tot (h00.1.trans h01.1.symm) h00.2 h01.2 (fun a b ha hb => hf 64 a b iw64 ha hb)
    obtain ⟨c, h4, h5⟩ := pack1 hM h00 h2 h3; exact ⟨c, by vrun «$ivbinop_», h5⟩

theorem ivbinopsx_tot {t : lanetype} (ht : IL t) (hM : ShOk t (dimv M)) {s : sx} {f : (N : N) → sx → iN N → iN N → Option (iN N)}
    (hf : ∀ N a b, IW N → uN.wf N a → uN.wf N b → Tot (uN.wf N) (f N s a b)) :
    ∃ c, «$ivbinopsx_» (.«%X%» t M) f s v1 v2 = some (some [c]) ∧ vec_.wf .V128 c := by
  have hs := sh_ok hM
  have h00 := lanes_ok (t := t) (M := M) (v := v1)
  have h01 := lanes_ok (t := t) (M := M) (v := v2)
  rcases ht with rfl | rfl | rfl | rfl
  · obtain ⟨rs, h1, h2, h3⟩ := zip2_tot (h00.1.trans h01.1.symm) h00.2 h01.2 (fun a b ha hb => hf 8 a b iw8 ha hb)
    obtain ⟨c, h4, h5⟩ := pack1 hM h00 h2 h3; exact ⟨c, by vrun «$ivbinopsx_», h5⟩
  · obtain ⟨rs, h1, h2, h3⟩ := zip2_tot (h00.1.trans h01.1.symm) h00.2 h01.2 (fun a b ha hb => hf 16 a b iw16 ha hb)
    obtain ⟨c, h4, h5⟩ := pack1 hM h00 h2 h3; exact ⟨c, by vrun «$ivbinopsx_», h5⟩
  · obtain ⟨rs, h1, h2, h3⟩ := zip2_tot (h00.1.trans h01.1.symm) h00.2 h01.2 (fun a b ha hb => hf 32 a b iw32 ha hb)
    obtain ⟨c, h4, h5⟩ := pack1 hM h00 h2 h3; exact ⟨c, by vrun «$ivbinopsx_», h5⟩
  · obtain ⟨rs, h1, h2, h3⟩ := zip2_tot (h00.1.trans h01.1.symm) h00.2 h01.2 (fun a b ha hb => hf 64 a b iw64 ha hb)
    obtain ⟨c, h4, h5⟩ := pack1 hM h00 h2 h3; exact ⟨c, by vrun «$ivbinopsx_», h5⟩

theorem ivbinopsxnd_tot {t : lanetype} (ht : IL t) (hM : ShOk t (dimv M)) {s : sx} {f : (N : N) → sx → iN N → iN N → Option (List (iN N))}
    (hf : ∀ N a b, IW N → uN.wf N a → uN.wf N b → Tot (AllP (uN.wf N)) (f N s a b)) :
    ∃ vs, «$ivbinopsxnd_» (.«%X%» t M) f s v1 v2 = some vs ∧ AllP (vec_.wf .V128) vs := by
  have hs := sh_ok hM
  have h00 := lanes_ok (t := t) (M := M) (v := v1)
  have h01 := lanes_ok (t := t) (M := M) (v := v2)
  rcases ht with rfl | rfl | rfl | rfl
  · obtain ⟨rs, h1, h2, h3⟩ := zip2_tot (h00.1.trans h01.1.symm) h00.2 h01.2 (fun a b ha hb => hf 8 a b iw8 ha hb)
    obtain ⟨vs, h4, h5⟩ := pack_tot (t := .I8) hM (h2.trans h00.1) h3
      (g := fun cs => shape.«%X%».ok? .I8 M >>= fun _ => «$inv_lanes_» (.«%X%» .I8 M) cs) (fun cs => by rw [hs]; rfl)
    exact ⟨vs, by vrun «$ivbinopsxnd_», h5⟩
  · obtain ⟨rs, h1, h2, h3⟩ := zip2_tot (h00.1.trans h01.1.symm) h00.2 h01.2 (fun a b ha hb => hf 16 a b iw16 ha hb)
    obtain ⟨vs, h4, h5⟩ := pack_tot (t := .I16) hM (h2.trans h00.1) h3
      (g := fun cs => shape.«%X%».ok? .I16 M >>= fun _ => «$inv_lanes_» (.«%X%» .I16 M) cs) (fun cs => by rw [hs]; rfl)
    exact ⟨vs, by vrun «$ivbinopsxnd_», h5⟩
  · obtain ⟨rs, h1, h2, h3⟩ := zip2_tot (h00.1.trans h01.1.symm) h00.2 h01.2 (fun a b ha hb => hf 32 a b iw32 ha hb)
    obtain ⟨vs, h4, h5⟩ := pack_tot (t := .I32) hM (h2.trans h00.1) h3
      (g := fun cs => shape.«%X%».ok? .I32 M >>= fun _ => «$inv_lanes_» (.«%X%» .I32 M) cs) (fun cs => by rw [hs]; rfl)
    exact ⟨vs, by vrun «$ivbinopsxnd_», h5⟩
  · obtain ⟨rs, h1, h2, h3⟩ := zip2_tot (h00.1.trans h01.1.symm) h00.2 h01.2 (fun a b ha hb => hf 64 a b iw64 ha hb)
    obtain ⟨vs, h4, h5⟩ := pack_tot (t := .I64) hM (h2.trans h00.1) h3
      (g := fun cs => shape.«%X%».ok? .I64 M >>= fun _ => «$inv_lanes_» (.«%X%» .I64 M) cs) (fun cs => by rw [hs]; rfl)
    exact ⟨vs, by vrun «$ivbinopsxnd_», h5⟩

theorem fvbinop_tot {t : lanetype} (ht : FL t) (hM : ShOk t (dimv M)) {f : (N : N) → fN N → fN N → Option (List (fN N))}
    (hf : ∀ N a b, FW N → fN.wf N a → fN.wf N b → Tot (AllP (fN.wf N)) (f N a b)) :
    ∃ vs, «$fvbinop_» (.«%X%» t M) f v1 v2 = some vs ∧ AllP (vec_.wf .V128) vs := by
  have hs := sh_ok hM
  have h00 := lanes_ok (t := t) (M := M) (v := v1)
  have h01 := lanes_ok (t := t) (M := M) (v := v2)
  rcases ht with rfl | rfl
  · obtain ⟨rs, h1, h2, h3⟩ := zip2_tot (h00.1.trans h01.1.symm) h00.2 h01.2 (fun a b ha hb => hf 32 a b fw32 ha hb)
    obtain ⟨vs, h4, h5⟩ := pack_tot (t := .F32) hM (h2.trans h00.1) h3
      (g := fun cs => shape.«%X%».ok? .F32 M >>= fun _ => «$inv_lanes_» (.«%X%» .F32 M) cs) (fun cs => by rw [hs]; rfl)
    exact ⟨vs, by vrun «$fvbinop_», h5⟩
  · obtain ⟨rs, h1, h2, h3⟩ := zip2_tot (h00.1.trans h01.1.symm) h00.2 h01.2 (fun a b ha hb => hf 64 a b fw64 ha hb)
    obtain ⟨vs, h4, h5⟩ := pack_tot (t := .F64) hM (h2.trans h00.1) h3
      (g := fun cs => shape.«%X%».ok? .F64 M >>= fun _ => «$inv_lanes_» (.«%X%» .F64 M) cs) (fun cs => by rw [hs]; rfl)
    exact ⟨vs, by vrun «$fvbinop_», h5⟩

theorem ivternopnd_tot {t : lanetype} (ht : IL t) (hM : ShOk t (dimv M)) {f : (N : N) → iN N → iN N → iN N → Option (List (iN N))}
    (hf : ∀ N a b d, IW N → uN.wf N a → uN.wf N b → uN.wf N d → Tot (AllP (uN.wf N)) (f N a b d)) :
    ∃ vs, «$ivternopnd_» (.«%X%» t M) f v1 v2 v3 = some vs ∧ AllP (vec_.wf .V128) vs := by
  have hs := sh_ok hM
  have h00 := lanes_ok (t := t) (M := M) (v := v1)
  have h01 := lanes_ok (t := t) (M := M) (v := v2)
  have h02 := lanes_ok (t := t) (M := M) (v := v3)
  rcases ht with rfl | rfl | rfl | rfl
  · obtain ⟨rs, h1, h2, h3⟩ := zip3_tot (h00.1.trans h01.1.symm) (h00.1.trans h02.1.symm) h00.2 h01.2 h02.2 (fun a b d ha hb hd => hf 8 a b d iw8 ha hb hd)
    obtain ⟨vs, h4, h5⟩ := pack_tot (t := .I8) hM (h2.trans h00.1) h3
      (g := fun cs => shape.«%X%».ok? .I8 M >>= fun _ => «$inv_lanes_» (.«%X%» .I8 M) cs) (fun cs => by rw [hs]; rfl)
    exact ⟨vs, by vrun «$ivternopnd_», h5⟩
  · obtain ⟨rs, h1, h2, h3⟩ := zip3_tot (h00.1.trans h01.1.symm) (h00.1.trans h02.1.symm) h00.2 h01.2 h02.2 (fun a b d ha hb hd => hf 16 a b d iw16 ha hb hd)
    obtain ⟨vs, h4, h5⟩ := pack_tot (t := .I16) hM (h2.trans h00.1) h3
      (g := fun cs => shape.«%X%».ok? .I16 M >>= fun _ => «$inv_lanes_» (.«%X%» .I16 M) cs) (fun cs => by rw [hs]; rfl)
    exact ⟨vs, by vrun «$ivternopnd_», h5⟩
  · obtain ⟨rs, h1, h2, h3⟩ := zip3_tot (h00.1.trans h01.1.symm) (h00.1.trans h02.1.symm) h00.2 h01.2 h02.2 (fun a b d ha hb hd => hf 32 a b d iw32 ha hb hd)
    obtain ⟨vs, h4, h5⟩ := pack_tot (t := .I32) hM (h2.trans h00.1) h3
      (g := fun cs => shape.«%X%».ok? .I32 M >>= fun _ => «$inv_lanes_» (.«%X%» .I32 M) cs) (fun cs => by rw [hs]; rfl)
    exact ⟨vs, by vrun «$ivternopnd_», h5⟩
  · obtain ⟨rs, h1, h2, h3⟩ := zip3_tot (h00.1.trans h01.1.symm) (h00.1.trans h02.1.symm) h00.2 h01.2 h02.2 (fun a b d ha hb hd => hf 64 a b d iw64 ha hb hd)
    obtain ⟨vs, h4, h5⟩ := pack_tot (t := .I64) hM (h2.trans h00.1) h3
      (g := fun cs => shape.«%X%».ok? .I64 M >>= fun _ => «$inv_lanes_» (.«%X%» .I64 M) cs) (fun cs => by rw [hs]; rfl)
    exact ⟨vs, by vrun «$ivternopnd_», h5⟩

theorem fvternop_tot {t : lanetype} (ht : FL t) (hM : ShOk t (dimv M)) {f : (N : N) → fN N → fN N → fN N → Option (List (fN N))}
    (hf : ∀ N a b d, FW N → fN.wf N a → fN.wf N b → fN.wf N d → Tot (AllP (fN.wf N)) (f N a b d)) :
    ∃ vs, «$fvternop_» (.«%X%» t M) f v1 v2 v3 = some vs ∧ AllP (vec_.wf .V128) vs := by
  have hs := sh_ok hM
  have h00 := lanes_ok (t := t) (M := M) (v := v1)
  have h01 := lanes_ok (t := t) (M := M) (v := v2)
  have h02 := lanes_ok (t := t) (M := M) (v := v3)
  rcases ht with rfl | rfl
  · obtain ⟨rs, h1, h2, h3⟩ := zip3_tot (h00.1.trans h01.1.symm) (h00.1.trans h02.1.symm) h00.2 h01.2 h02.2 (fun a b d ha hb hd => hf 32 a b d fw32 ha hb hd)
    obtain ⟨vs, h4, h5⟩ := pack_tot (t := .F32) hM (h2.trans h00.1) h3
      (g := fun cs => shape.«%X%».ok? .F32 M >>= fun _ => «$inv_lanes_» (.«%X%» .F32 M) cs) (fun cs => by rw [hs]; rfl)
    exact ⟨vs, by vrun «$fvternop_», h5⟩
  · obtain ⟨rs, h1, h2, h3⟩ := zip3_tot (h00.1.trans h01.1.symm) (h00.1.trans h02.1.symm) h00.2 h01.2 h02.2 (fun a b d ha hb hd => hf 64 a b d fw64 ha hb hd)
    obtain ⟨vs, h4, h5⟩ := pack_tot (t := .F64) hM (h2.trans h00.1) h3
      (g := fun cs => shape.«%X%».ok? .F64 M >>= fun _ => «$inv_lanes_» (.«%X%» .F64 M) cs) (fun cs => by rw [hs]; rfl)
    exact ⟨vs, by vrun «$fvternop_», h5⟩

/-- 비교 결과 0/1을 레인 전체로 펼친다 -/
theorem rel1 {N : Nat} {o : Option u32} (h : Tot B01 o) : Tot (uN.wf N) (((((((o >>= fun v => some (match v with | uN.«%» x => x)) >>=
    fun v => some v) >>= fun v => some v) >>= fun v => (uN.«%».ok? 1 v) >>= fun _ => some (@uN.«%» 1 v)) >>= fun v => some v)) >>=
    fun v => some («$extend__» 1 N .S v)) := by
  obtain ⟨r, rfl, h⟩ := h
  cases r with | «%» r => ?_
  have h : r ≤ 1 := h
  simp only [obind, uok' (N := 1) (show r < 2 ^ 1 by omega)]
  exact .mk extend_wf

theorem ivrelop_tot {t : lanetype} (ht : IL t) (hM : ShOk t (dimv M)) {f : (N : N) → iN N → iN N → Option u32}
    (hf : ∀ N a b, IW N → uN.wf N a → uN.wf N b → Tot B01 (f N a b)) :
    ∃ c, «$ivrelop_» (.«%X%» t M) f v1 v2 = some c ∧ vec_.wf .V128 c := by
  have hs := sh_ok hM
  have h00 := lanes_ok (t := t) (M := M) (v := v1)
  have h01 := lanes_ok (t := t) (M := M) (v := v2)
  rcases ht with rfl | rfl | rfl | rfl
  · obtain ⟨rs, h1, h2, h3⟩ := zip2_tot (h00.1.trans h01.1.symm) h00.2 h01.2 (fun a b ha hb => rel1 (N := 8) (hf 8 a b iw8 ha hb))
    obtain ⟨c, h4, h5⟩ := pack1 hM h00 h2 h3; exact ⟨c, by vrun «$ivrelop_», h5⟩
  · obtain ⟨rs, h1, h2, h3⟩ := zip2_tot (h00.1.trans h01.1.symm) h00.2 h01.2 (fun a b ha hb => rel1 (N := 16) (hf 16 a b iw16 ha hb))
    obtain ⟨c, h4, h5⟩ := pack1 hM h00 h2 h3; exact ⟨c, by vrun «$ivrelop_», h5⟩
  · obtain ⟨rs, h1, h2, h3⟩ := zip2_tot (h00.1.trans h01.1.symm) h00.2 h01.2 (fun a b ha hb => rel1 (N := 32) (hf 32 a b iw32 ha hb))
    obtain ⟨c, h4, h5⟩ := pack1 hM h00 h2 h3; exact ⟨c, by vrun «$ivrelop_», h5⟩
  · obtain ⟨rs, h1, h2, h3⟩ := zip2_tot (h00.1.trans h01.1.symm) h00.2 h01.2 (fun a b ha hb => rel1 (N := 64) (hf 64 a b iw64 ha hb))
    obtain ⟨c, h4, h5⟩ := pack1 hM h00 h2 h3; exact ⟨c, by vrun «$ivrelop_», h5⟩

theorem ivrelopsx_tot {t : lanetype} (ht : IL t) (hM : ShOk t (dimv M)) {s : sx} {f : (N : N) → sx → iN N → iN N → Option u32}
    (hf : ∀ N a b, IW N → uN.wf N a → uN.wf N b → Tot B01 (f N s a b)) :
    ∃ c, «$ivrelopsx_» (.«%X%» t M) f s v1 v2 = some c ∧ vec_.wf .V128 c := by
  have hs := sh_ok hM
  have h00 := lanes_ok (t := t) (M := M) (v := v1)
  have h01 := lanes_ok (t := t) (M := M) (v := v2)
  rcases ht with rfl | rfl | rfl | rfl
  · obtain ⟨rs, h1, h2, h3⟩ := zip2_tot (h00.1.trans h01.1.symm) h00.2 h01.2 (fun a b ha hb => rel1 (N := 8) (hf 8 a b iw8 ha hb))
    obtain ⟨c, h4, h5⟩ := pack1 hM h00 h2 h3; exact ⟨c, by vrun «$ivrelopsx_», h5⟩
  · obtain ⟨rs, h1, h2, h3⟩ := zip2_tot (h00.1.trans h01.1.symm) h00.2 h01.2 (fun a b ha hb => rel1 (N := 16) (hf 16 a b iw16 ha hb))
    obtain ⟨c, h4, h5⟩ := pack1 hM h00 h2 h3; exact ⟨c, by vrun «$ivrelopsx_», h5⟩
  · obtain ⟨rs, h1, h2, h3⟩ := zip2_tot (h00.1.trans h01.1.symm) h00.2 h01.2 (fun a b ha hb => rel1 (N := 32) (hf 32 a b iw32 ha hb))
    obtain ⟨c, h4, h5⟩ := pack1 hM h00 h2 h3; exact ⟨c, by vrun «$ivrelopsx_», h5⟩
  · obtain ⟨rs, h1, h2, h3⟩ := zip2_tot (h00.1.trans h01.1.symm) h00.2 h01.2 (fun a b ha hb => rel1 (N := 64) (hf 64 a b iw64 ha hb))
    obtain ⟨c, h4, h5⟩ := pack1 hM h00 h2 h3; exact ⟨c, by vrun «$ivrelopsx_», h5⟩

theorem fvrelop_tot {t : lanetype} (ht : FL t) (hM : ShOk t (dimv M)) {f : (N : N) → fN N → fN N → Option u32}
    (hf : ∀ N a b, FW N → fN.wf N a → fN.wf N b → Tot B01 (f N a b)) :
    ∃ c, «$fvrelop_» (.«%X%» t M) f v1 v2 = some c ∧ vec_.wf .V128 c := by
  have hs := sh_ok hM
  have h00 := lanes_ok (t := t) (M := M) (v := v1)
  have h01 := lanes_ok (t := t) (M := M) (v := v2)
  rcases ht with rfl | rfl
  · obtain ⟨rs, h1, h2, h3⟩ := zip2_tot (h00.1.trans h01.1.symm) h00.2 h01.2 (fun a b ha hb => rel1 (N := 32) (hf 32 a b fw32 ha hb))
    have hs' := sh_ok (t := .I32) (M := M) hM
    obtain ⟨rs', h1', h2', h3'⟩ := mapM_tot (f := fun c : uN 32 => (uN.«%».ok? 32 (uval c)) >>= fun _ => some (@uN.«%» 32 (uval c)))
      h3 (fun c hc => tot_ok (uval_lt hc))
    obtain ⟨c, h4, h5⟩ := pack1 (t := .I32) (cs0 := «$lanes_» (.«%X%» .I32 M) v1) hM lanes_ok ((h2'.trans h2).trans (h00.1.trans lanes_ok.1.symm)) h3'
    exact ⟨c, by vrun «$fvrelop_», h5⟩
  · obtain ⟨rs, h1, h2, h3⟩ := zip2_tot (h00.1.trans h01.1.symm) h00.2 h01.2 (fun a b ha hb => rel1 (N := 64) (hf 64 a b fw64 ha hb))
    have hs' := sh_ok (t := .I64) (M := M) hM
    obtain ⟨rs', h1', h2', h3'⟩ := mapM_tot (f := fun c : uN 64 => (uN.«%».ok? 64 (uval c)) >>= fun _ => some (@uN.«%» 64 (uval c)))
      h3 (fun c hc => tot_ok (uval_lt hc))
    obtain ⟨c, h4, h5⟩ := pack1 (t := .I64) (cs0 := «$lanes_» (.«%X%» .I64 M) v1) hM lanes_ok ((h2'.trans h2).trans (h00.1.trans lanes_ok.1.symm)) h3'
    exact ⟨c, by vrun «$fvrelop_», h5⟩

theorem ivshiftop_tot {t : lanetype} (ht : IL t) (hM : ShOk t (dimv M)) {i : u32} (hi : ∀ N, IW N → uval i < 2 ^ N) {f : (N : N) → iN N → iN N → Option (iN N)}
    (hf : ∀ N a b, IW N → uN.wf N a → Tot (uN.wf N) (f N a b)) :
    ∃ c, «$ivshiftop_» (.«%X%» t M) f v i = some (some c) ∧ vec_.wf .V128 c := by
  have hs := sh_ok hM
  have h00 := lanes_ok (t := t) (M := M) (v := v)
  rcases ht with rfl | rfl | rfl | rfl
  · obtain ⟨rs, h1, h2, h3⟩ := mapM_tot (f := fun c : uN 8 => (uN.«%».ok? 8 (uval i)) >>= fun _ => f 8 c (@uN.«%» 8 (uval i))) h00.2
      (fun c hc => by rw [uok' (hi 8 iw8)]; exact hf 8 c _ iw8 hc)
    obtain ⟨c, h4, h5⟩ := pack1 hM h00 h2 h3; exact ⟨c, by vrun «$ivshiftop_», h5⟩
  · obtain ⟨rs, h1, h2, h3⟩ := mapM_tot (f := fun c : uN 16 => (uN.«%».ok? 16 (uval i)) >>= fun _ => f 16 c (@uN.«%» 16 (uval i))) h00.2
      (fun c hc => by rw [uok' (hi 16 iw16)]; exact hf 16 c _ iw16 hc)
    obtain ⟨c, h4, h5⟩ := pack1 hM h00 h2 h3; exact ⟨c, by vrun «$ivshiftop_», h5⟩
  · obtain ⟨rs, h1, h2, h3⟩ := mapM_tot (f := fun c : uN 32 => (uN.«%».ok? 32 (uval i)) >>= fun _ => f 32 c (@uN.«%» 32 (uval i))) h00.2
      (fun c hc => by rw [uok' (hi 32 iw32)]; exact hf 32 c _ iw32 hc)
    obtain ⟨c, h4, h5⟩ := pack1 hM h00 h2 h3; exact ⟨c, by vrun «$ivshiftop_», h5⟩
  · obtain ⟨rs, h1, h2, h3⟩ := mapM_tot (f := fun c : uN 64 => (uN.«%».ok? 64 (uval i)) >>= fun _ => f 64 c (@uN.«%» 64 (uval i))) h00.2
      (fun c hc => by rw [uok' (hi 64 iw64)]; exact hf 64 c _ iw64 hc)
    obtain ⟨c, h4, h5⟩ := pack1 hM h00 h2 h3; exact ⟨c, by vrun «$ivshiftop_», h5⟩

theorem ivshiftopsx_tot {t : lanetype} (ht : IL t) (hM : ShOk t (dimv M)) {s : sx} {i : u32} (hi : ∀ N, IW N → uval i < 2 ^ N) {f : (N : N) → sx → iN N → iN N → Option (iN N)}
    (hf : ∀ N a b, IW N → uN.wf N a → Tot (uN.wf N) (f N s a b)) :
    ∃ c, «$ivshiftopsx_» (.«%X%» t M) f s v i = some (some c) ∧ vec_.wf .V128 c := by
  have hs := sh_ok hM
  have h00 := lanes_ok (t := t) (M := M) (v := v)
  rcases ht with rfl | rfl | rfl | rfl
  · obtain ⟨rs, h1, h2, h3⟩ := mapM_tot (f := fun c : uN 8 => (uN.«%».ok? 8 (uval i)) >>= fun _ => f 8 s c (@uN.«%» 8 (uval i))) h00.2
      (fun c hc => by rw [uok' (hi 8 iw8)]; exact hf 8 c _ iw8 hc)
    obtain ⟨c, h4, h5⟩ := pack1 hM h00 h2 h3; exact ⟨c, by vrun «$ivshiftopsx_», h5⟩
  · obtain ⟨rs, h1, h2, h3⟩ := mapM_tot (f := fun c : uN 16 => (uN.«%».ok? 16 (uval i)) >>= fun _ => f 16 s c (@uN.«%» 16 (uval i))) h00.2
      (fun c hc => by rw [uok' (hi 16 iw16)]; exact hf 16 c _ iw16 hc)
    obtain ⟨c, h4, h5⟩ := pack1 hM h00 h2 h3; exact ⟨c, by vrun «$ivshiftopsx_», h5⟩
  · obtain ⟨rs, h1, h2, h3⟩ := mapM_tot (f := fun c : uN 32 => (uN.«%».ok? 32 (uval i)) >>= fun _ => f 32 s c (@uN.«%» 32 (uval i))) h00.2
      (fun c hc => by rw [uok' (hi 32 iw32)]; exact hf 32 c _ iw32 hc)
    obtain ⟨c, h4, h5⟩ := pack1 hM h00 h2 h3; exact ⟨c, by vrun «$ivshiftopsx_», h5⟩
  · obtain ⟨rs, h1, h2, h3⟩ := mapM_tot (f := fun c : uN 64 => (uN.«%».ok? 64 (uval i)) >>= fun _ => f 64 s c (@uN.«%» 64 (uval i))) h00.2
      (fun c hc => by rw [uok' (hi 64 iw64)]; exact hf 64 c _ iw64 hc)
    obtain ⟨c, h4, h5⟩ := pack1 hM h00 h2 h3; exact ⟨c, by vrun «$ivshiftopsx_», h5⟩

theorem ivswizzlop_tot {t : lanetype} (ht : IL t) (hM : ShOk t (dimv M)) {f : (N : N) → List (iN N) → iN N → Option (iN N)}
    (hf : ∀ N cs a, IW N → cs.length = dimv M → (∀ c ∈ cs, uN.wf N c) → uN.wf N a → Tot (uN.wf N) (f N cs a)) :
    ∃ c, «$ivswizzlop_» (.«%X%» t M) f v1 v2 = some (some c) ∧ vec_.wf .V128 c := by
  have hs := sh_ok hM
  have h00 := lanes_ok (t := t) (M := M) (v := v1)
  have h01 := lanes_ok (t := t) (M := M) (v := v2)
  rcases ht with rfl | rfl | rfl | rfl
  · obtain ⟨rs, h1, h2, h3⟩ := mapM_tot h01.2 (fun c hc => hf 8 _ c iw8 h00.1 h00.2 hc)
    obtain ⟨c, h4, h5⟩ := pack1 hM h01 h2 h3; exact ⟨c, by vrun «$ivswizzlop_», h5⟩
  · obtain ⟨rs, h1, h2, h3⟩ := mapM_tot h01.2 (fun c hc => hf 16 _ c iw16 h00.1 h00.2 hc)
    obtain ⟨c, h4, h5⟩ := pack1 hM h01 h2 h3; exact ⟨c, by vrun «$ivswizzlop_», h5⟩
  · obtain ⟨rs, h1, h2, h3⟩ := mapM_tot h01.2 (fun c hc => hf 32 _ c iw32 h00.1 h00.2 hc)
    obtain ⟨c, h4, h5⟩ := pack1 hM h01 h2 h3; exact ⟨c, by vrun «$ivswizzlop_», h5⟩
  · obtain ⟨rs, h1, h2, h3⟩ := mapM_tot h01.2 (fun c hc => hf 64 _ c iw64 h00.1 h00.2 hc)
    obtain ⟨c, h4, h5⟩ := pack1 hM h01 h2 h3; exact ⟨c, by vrun «$ivswizzlop_», h5⟩

theorem ivshufflop_tot {t : lanetype} (ht : IL t) (hM : ShOk t (dimv M)) {is : List laneidx} (hl : is.length = dimv M) (hi : ∀ i ∈ is, uval i < 2 * dimv M) :
    ∃ c, «$ivshufflop_» (.«%X%» t M) is v1 v2 = some (some c) ∧ vec_.wf .V128 c := by
  have hs := sh_ok hM
  have h00 := lanes_ok (t := t) (M := M) (v := v1)
  have h01 := lanes_ok (t := t) (M := M) (v := v2)
  rcases ht with rfl | rfl | rfl | rfl
  · obtain ⟨rs, h1, h2, h3⟩ := mapM_tot (f := fun i : laneidx => (List.append («$lanes_» (.«%X%» .I8 M) v1) («$lanes_» (.«%X%» .I8 M) v2))[uval i]?)
      (Q := uN.wf 8) hi (fun i hi => by
        have hh : uval i < (List.append («$lanes_» (.«%X%» .I8 M) v1) («$lanes_» (.«%X%» .I8 M) v2)).length := by
          have e : (List.append («$lanes_» (.«%X%» .I8 M) v1) («$lanes_» (.«%X%» .I8 M) v2)).length = dimv M + dimv M :=
            List.length_append.trans (congr (congrArg HAdd.hAdd h00.1) h01.1)
          omega
        rw [List.getElem?_eq_getElem hh]
        refine .mk ?_
        rcases List.mem_append.mp (List.getElem_mem hh) with h | h
        · exact h00.2 _ h
        · exact h01.2 _ h)
    obtain ⟨c, h4, h5⟩ := pack1 hM h00 (h2.trans (hl.trans h00.1.symm)) h3; exact ⟨c, by vrun «$ivshufflop_», h5⟩
  · obtain ⟨rs, h1, h2, h3⟩ := mapM_tot (f := fun i : laneidx => (List.append («$lanes_» (.«%X%» .I16 M) v1) («$lanes_» (.«%X%» .I16 M) v2))[uval i]?)
      (Q := uN.wf 16) hi (fun i hi => by
        have hh : uval i < (List.append («$lanes_» (.«%X%» .I16 M) v1) («$lanes_» (.«%X%» .I16 M) v2)).length := by
          have e : (List.append («$lanes_» (.«%X%» .I16 M) v1) («$lanes_» (.«%X%» .I16 M) v2)).length = dimv M + dimv M :=
            List.length_append.trans (congr (congrArg HAdd.hAdd h00.1) h01.1)
          omega
        rw [List.getElem?_eq_getElem hh]
        refine .mk ?_
        rcases List.mem_append.mp (List.getElem_mem hh) with h | h
        · exact h00.2 _ h
        · exact h01.2 _ h)
    obtain ⟨c, h4, h5⟩ := pack1 hM h00 (h2.trans (hl.trans h00.1.symm)) h3; exact ⟨c, by vrun «$ivshufflop_», h5⟩
  · obtain ⟨rs, h1, h2, h3⟩ := mapM_tot (f := fun i : laneidx => (List.append («$lanes_» (.«%X%» .I32 M) v1) («$lanes_» (.«%X%» .I32 M) v2))[uval i]?)
      (Q := uN.wf 32) hi (fun i hi => by
        have hh : uval i < (List.append («$lanes_» (.«%X%» .I32 M) v1) («$lanes_» (.«%X%» .I32 M) v2)).length := by
          have e : (List.append («$lanes_» (.«%X%» .I32 M) v1) («$lanes_» (.«%X%» .I32 M) v2)).length = dimv M + dimv M :=
            List.length_append.trans (congr (congrArg HAdd.hAdd h00.1) h01.1)
          omega
        rw [List.getElem?_eq_getElem hh]
        refine .mk ?_
        rcases List.mem_append.mp (List.getElem_mem hh) with h | h
        · exact h00.2 _ h
        · exact h01.2 _ h)
    obtain ⟨c, h4, h5⟩ := pack1 hM h00 (h2.trans (hl.trans h00.1.symm)) h3; exact ⟨c, by vrun «$ivshufflop_», h5⟩
  · obtain ⟨rs, h1, h2, h3⟩ := mapM_tot (f := fun i : laneidx => (List.append («$lanes_» (.«%X%» .I64 M) v1) («$lanes_» (.«%X%» .I64 M) v2))[uval i]?)
      (Q := uN.wf 64) hi (fun i hi => by
        have hh : uval i < (List.append («$lanes_» (.«%X%» .I64 M) v1) («$lanes_» (.«%X%» .I64 M) v2)).length := by
          have e : (List.append («$lanes_» (.«%X%» .I64 M) v1) («$lanes_» (.«%X%» .I64 M) v2)).length = dimv M + dimv M :=
            List.length_append.trans (congr (congrArg HAdd.hAdd h00.1) h01.1)
          omega
        rw [List.getElem?_eq_getElem hh]
        refine .mk ?_
        rcases List.mem_append.mp (List.getElem_mem hh) with h | h
        · exact h00.2 _ h
        · exact h01.2 _ h)
    obtain ⟨c, h4, h5⟩ := pack1 hM h00 (h2.trans (hl.trans h00.1.symm)) h3; exact ⟨c, by vrun «$ivshufflop_», h5⟩

end
end Jeongbon.Rules
