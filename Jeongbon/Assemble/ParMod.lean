import Jeongbon.Rules.ParFn
import Jeongbon.Assemble.Par

/-!
# 여러 스레드 모듈의 증명 재료 (무신뢰, design.md 8.6)

`ConcProof I m S U`: 순차의 `ModProof`에 해당한다. 모듈 계산(인스턴스화, 함수 타입 표, export 표)은 커널 계산으로 채우고,
사람은 락(이름, 위치, 불변식), 시작 함수의 스레드 증명, export마다의 스레드 증명을 낸다.
`concVerified`가 최종 정리를 낸다.
-/

set_option linter.unusedSectionVars false

namespace Jeongbon.Logic.Conc
open Jeongbon.Wasm
theorem Good.imp {S : ConcSpec} {U : Type} [RA U] {I : Impl} {K : Nat → Meaning (GG S.A U)} {busy : Bz} {kp : Prop}
    {Φ Φ' : TR S.A U → state → List instr → Prop} (h : ∀ r z l, Φ r z l → Φ' r z l) :
    ∀ (t : Tr (TX S.A U)) {c r z l}, Good S I K busy kp Φ t c r z l → Good S I K busy kp Φ' t c r z l
  | .leaf, _, _, _, _, hg => hg
  | .node f, c, r, z, l, hg => by
    rcases hg with ⟨h1, h2⟩ | h1 | h1 | h1 | h1 | h1 | ⟨h1, k, h2, h3, h4⟩
    · exact .inl ⟨h1, h _ _ _ h2⟩
    · exact .inr (.inl h1)
    · exact .inr (.inr (.inl (h1.mono fun _ _ ⟨a, ha⟩ => ⟨a, Good.imp h (f a) ha⟩)))
    · exact .inr (.inr (.inr (.inl (h1.mono fun _ _ _ _ ⟨a, ha⟩ => ⟨a, Good.imp h (f a) ha⟩))))
    · exact .inr (.inr (.inr (.inr (.inl (h1.mono fun _ _ _ ⟨a, ha⟩ => ⟨a, Good.imp h (f a) ha⟩)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inl (h1.mono fun _ _ _ ⟨a, ha⟩ => ⟨a, Good.imp h (f a) ha⟩))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr ⟨h1, k, h2, h3, fun d z' l' hj => ⟨(h4 d z' l' hj).1, let ⟨a, ha⟩ := (h4 d z' l' hj).2; ⟨a, Good.imp h (f a) ha⟩⟩⟩)))))

/-- 끝의 조건은 약하게 할 수 있다 -/
theorem TW.imp {S : ConcSpec} {U : Type} [RA U] {I : Impl} {K : Nat → Meaning (GG S.A U)} {busy : Bz} {kp : Prop}
    {Φ Φ' : TR S.A U → state → List instr → Prop} (h : ∀ r z l, Φ r z l → Φ' r z l) {c r z l} (ht : TW S I K busy kp Φ c r z l) :
    TW S I K busy kp Φ' c r z l := let ⟨t, ht⟩ := ht; ⟨t, ht.imp h t⟩

/-- 구역이 없다 -/
def NoRest {U : Type} [RA U] (π : Perm) (g : U) : Prop := π = (fun _ => none) ∧ g = RA.unit

theorem keeps0 {S : ConcSpec} {U : Type} [RA U] {r : TR S.A U} {V : store} : Keeps S U (fun _ => NoRest) r V :=
  ⟨_, _, ⟨rfl, rfl⟩, fun _ _ h => (by cases h), upd_unit _⟩

theorem parts0 {S : ConcSpec} {U : Type} [RA U] {K : Nat → Meaning (GG S.A U)} {busy : Bz} {Ys : List (Nat × ILoc)} {r : TR S.A U} {V : store}
    (h : Splits K busy Ys (hp r.π V) (tokG r.tok, r.g)) : Parts S U K busy Ys [] NoRest r V :=
  ⟨_, r.π, _, r.g, ⟨rfl, rfl⟩, fun _ => .inl ⟨rfl, rfl⟩, by
    show RA.Upd _ ((r.g ⊙ RA.unit) ⊙ RA.unit); rw [RA.op_unit, RA.op_unit]; exact .refl _, h⟩

end Jeongbon.Logic.Conc

namespace Jeongbon.Assemble
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Rules Jeongbon.Valid Jeongbon.Logic.Conc Jeongbon.Decode

theorem virt_FUNCS {s s' : store} (h : Virt s s') : s'.FUNCS = s.FUNCS := virt_fs h

section
variable (I : Impl) (m : module) (S : ConcSpec) (U : Type) [RA U]

structure ConcProof where
  tys : List (List valtype × List valtype)
  K : Nat → Meaning (GG S.A U)
  busy : Bz
  Ys : List (Nat × ILoc)
  Yn : (Ys.map (·.1)).Nodup
  Yd : ∀ ι ι' y y', (ι, y) ∈ Ys → (ι', y') ∈ Ys → y'.a = y.a → (∃ k, inY y k ∧ inY y' k) → ι' = ι
  g0 : U
  g0v : RA.valid g0
  /-- 준비된 저장소의 공유되지 않은 부분 (함수 표는 따로 지켜진다) -/
  Base : store → Prop
  baseV : ∀ s s', Base s → Virt s s' → Base s'
  noImps : importsOf m = [] := by kernel_rfl
  inst : (cinst (S0 m) (ixOf m) m).isSome = true
  code : cI m = startInstrs (startOf m)
  tysOk : tysB m tys = true
  depth : 1 ≤ S.depth
  start : store.wf (cS m) → frame.wf (cF m) →
    TW S I K busy False (fun (r : TR S.A U) z l => state.wf z ∧ l = [] ∧ ((«$sof» z).FUNCS = (cS m).FUNCS ∧ Base («$sof» z)) ∧ r.hold = [] ∧ r.debt = [] ∧
      Splits K busy Ys (hp r.π («$sof» z)) (tokG r.tok, r.g))
    none ⟨πall (cS m), fun _ => none, some S.init, g0, .idle, [], []⟩ (.«%;%» (cS m) (cF m)) (startInstrs (startOf m))
  exports : ∀ nm ∈ S.names, ∃ fa t1 t2, expB (cM m).EXPORTS nm fa = true ∧ tys[fa]? = some (t1, t2) ∧
    ∀ s args cb f0 yy, store.wf s → s.FUNCS = (cS m).FUNCS → Base s → S.req nm args → ArgsOk s args t1 → frame.wf f0 → typeuse.wf yy →
      TW S I K busy True (CPost S U) none (callR S U Ys cb nm args) (.«%;%» s f0) (args.map val.to_instr ++ [.«REF.FUNC_ADDR» fa, .CALL_REF yy])

end

theorem post_eq {S : ConcSpec} {U : Type} (Φ : TR S.A U → state → List instr → Prop) (B : state → Prop) :
    (fun r z l => Φ r z l ∧ (False → B z)) = Φ := by
  funext r z l; simp

theorem start_flat (m : module) : sdepth (startInstrs (startOf m)) = 0 := by
  cases startOf m with
  | none => simp [startInstrs]
  | some s => cases s; simp [startInstrs, sdepth]

def ConcProof.toMod {I : Impl} {m : module} {S : ConcSpec} {U : Type} [RA U] (P : ConcProof I m S U)
    (hl : IInstantiate I (S0 m) m (xsOf m) ≠ none) : { M : ConcMod I m S U // M.xs0 = [] ∧ ¬ M.sep } := by
  have hs := cshape P.inst
  rw [(noImp P.noImps).1, (noImp P.noImps).2.1] at hl
  have key : IInstantiate I emptyStore m [] = some (mkConfig (cS m) (cF m) (cI m)) ∧ store.wf (cS m) ∧ frame.wf (cF m) := by
    cases h : IInstantiate I emptyStore m [] with
    | none => exact absurd h hl
    | some c =>
      rw [← (noImp P.noImps).1, ← (noImp P.noImps).2.1] at h
      unfold IInstantiate at h
      useI I, noHost
      have hc := cinst_sound (xaOf m) hs.hsome h
      obtain ⟨s', f', is', rfl, hw, hfw⟩ := instantiate_wf h
      have e1 : s' = cS m := by unfold cS; rw [← hc]; rfl
      have e2 : f' = cF m := by unfold cF; rw [← hc]; rfl
      have e3 : is' = cI m := by unfold cI; rw [← hc]; rfl
      subst e1; subst e2; subst e3
      exact ⟨rfl, hw, hfw⟩
  refine ⟨{
    K := P.K, busy := P.busy, Ys := P.Ys, Yn := P.Yn, Yd := P.Yd, g0 := P.g0, g0v := P.g0v
    sep := False
    Rest := fun _ _ => NoRest, rest0 := fun _ _ _ => ⟨rfl, rfl⟩, cap := none, tick := []
    Base := fun _ s => s.FUNCS = (cS m).FUNCS ∧ P.Base s
    xs0 := [], s1 := emptyStore, as0 := []
    alloc0 := by rw [resolve_nil]; rfl
    sh0 := fun h => h.elim
    own0 := fun h => h.elim
    rng0 := fun h => h.elim
    boot1 := fun h => h.elim
    baseV := fun _ s s' h hv => ⟨(virt_FUNCS hv).trans h.1, P.baseV s s' h.2 hv⟩
    s0 := cS m, f0 := cF m, is0 := cI m
    link := key.1
    s0wf := key.2.1
    bootD := by rw [P.code, start_flat]; exact Nat.zero_le _
    boot := by rw [P.code]; exact (P.start key.2.1 key.2.2).imp fun r z l ⟨k1, k2, k3, k4, k5, k6⟩ => ⟨k1, k2, k3, k4, k5, parts0 k6⟩
    call := by
      rintro mi A s nm args e fa s' f is hor ⟨hfs, hB⟩ hw - hnm hrq he hn ha h
      obtain ⟨-, rfl, rfl⟩ : ¬ False ∧ A = s ∧ mi = (cF m).MODULE := hor.resolve_right fun h => h.1
      obtain ⟨fa', t1, t2, hx, hty, hE⟩ := P.exports nm hnm
      obtain rfl := expB_sound hx he hn ha
      obtain ⟨fi, hfi, hexp, -, -⟩ := tysAux_get P.tysOk hty
      rw [← hfs] at hfi
      obtain ⟨rfl, rfl, hlen, hty', rfl⟩ := invoke_gen hfi hexp h
      have hyy : typeuse.wf fi.TYPE.to_typeuse := by
        useI I, noHost
        exact typeuse_wf_of (store_func_wf hw hfi)
      refine ⟨rfl, by rw [sdepth_append, sdepth_flat (l := args.map val.to_instr) (by simp)]; simp [sdepth], fun h => h.elim, ?_⟩
      rintro cb π g ⟨rfl, rfl⟩
      rw [not_false_eq_true]
      exact (hE _ args cb _ _ hw hfs hB hrq (argsOk_of hlen hty') frame0_wf hyy).imp fun r z l h => ⟨h, fun h => h.elim⟩ }, rfl, fun h => h⟩

/-- **여러 스레드 표준 명세의 최종 정리** -/
theorem concVerified {b : Bytes} {bl : List Nat} {m : module} {mt : moduletype} {S : ConcSpec} {build : Build} {U : Type} [RA U]
    (he : (Bytes.toList b).map (·.toNat) = bl) (hv : decodeModule bl = some m ∧ Module_ok m mt) (hl : linkTB mt m = true)
    (hM : ∀ I, Nonempty (ConcProof I m S U)) : Wasm.Verified b (concSpec S build) :=
  verified_conc he hv fun I => let ⟨P⟩ := hM I; ⟨(P.toMod (linkT_of hv.2 hl)).1, (P.toMod (linkT_of hv.2 hl)).2⟩

end Jeongbon.Assemble
