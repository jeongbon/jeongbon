import Jeongbon.Rules.ParFn
import Jeongbon.Assemble.InstAt
import Jeongbon.Assemble.ParMod

/-!
# 스레드마다 인스턴스를 만드는 모듈의 증명 재료 (무신뢰, design.md 8.12)

`InstProof I m S mt U`: `ConcProof`와 같되 인스턴스가 여럿이다. 메모리는 import한 공유 메모리 하나이고, 전역과 표는 인스턴스의
것이라 그 인스턴스를 부르는 스레드가 마음대로 읽고 쓴다. 사람은 락과 불변식, 쉬는 인스턴스의 조건 `Base`, 첫 시작 함수(메모리
전부를 갖고 시작해 불변식을 세운다), 나중 시작 함수(불변식을 알고 시작한다), export마다의 증명을 낸다. `instVerified`가 최종 정리다.
-/

set_option linter.unusedSectionVars false

namespace Jeongbon.Assemble
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Rules Jeongbon.Valid Jeongbon.Logic.Conc Jeongbon.Decode Jeongbon.Lib

section
variable (I : Impl) (m : module) (S : ConcSpec) (mt : memtype) (U : Type) [RA U]

structure InstProof where
  tys : List (List valtype × List valtype)
  K : Nat → Meaning (GG S.A U)
  busy : Bz
  Ys : List (Nat × ILoc)
  Yn : (Ys.map (·.1)).Nodup
  Yd : ∀ ι ι' y y', (ι, y) ∈ Ys → (ι', y') ∈ Ys → y'.a = y.a → (∃ k, inY y k ∧ inY y' k) → ι' = ι
  g0 : U
  g0v : RA.valid g0
  /-- 쉬는 인스턴스: 그 전역과 표, 공유 메모리의 모양 (함수 표는 따로 지켜진다) -/
  Base : moduleinst → store → Prop
  baseV : ∀ mi s s', IsI m mi s → Base mi s → Virt s s' → Base mi s'
  imps : importsLen m = 1 := by kernel_rfl
  shr : isShared (memInit mt) = true := by rfl
  inst : ∀ A, (cinst A ix1 m).isSome = true
  sep : sepB m = true
  /-- 인스턴스화가 도는 코드 -/
  is0 : List instr
  code : ∀ A, iI A m = is0
  own0 : srcB is0 = true
  dep0 : sdepth is0 ≤ S.depth
  tysOk : tysI m tys = true
  depth : 1 ≤ S.depth
  /-- 첫 인스턴스 -/
  start : ∀ s mi, s = iS (B0 mt) m → mi = iM (B0 mt) m → IsI m mi s → store.wf s → frame.wf ⟨[], mi⟩ → s.MEMS = [memInit mt] →
    TW S I K busy False (fun (r : TR S.A U) z l => state.wf z ∧ l = [] ∧ ((«$sof» z).FUNCS = s.FUNCS ∧ Base mi («$sof» z)) ∧ r.hold = [] ∧ r.debt = [] ∧
      Splits K busy Ys (hp r.π («$sof» z)) (tokG r.tok, r.g))
    none ⟨πall s, fun _ => none, some S.init, g0, .idle, [], []⟩ (.«%;%» s ⟨[], mi⟩) is0
  /-- 나중 인스턴스: 전역은 처음 값이고(`IShape.glob`) 메모리는 지금 것이다 -/
  start1 : ∀ A s mi cb, IShape m A → s = iS A m → mi = iM A m → IsI m mi s → store.wf s → frame.wf ⟨[], mi⟩ → MV [memInit mt] s.MEMS → AllSh s.MEMS →
    TW S I K busy False (fun (r : TR S.A U) z l => state.wf z ∧ l = [] ∧ ((«$sof» z).FUNCS = s.FUNCS ∧ Base mi («$sof» z)) ∧ r.hold = [] ∧ r.debt = [])
      none (instR S U Ys cb) (.«%;%» s ⟨[], mi⟩) is0
  exports : ∀ nm ∈ S.names, ∃ k t1 t2, expM m nm k = true ∧ tys[k]? = some (t1, t2) ∧
    ∀ mi A s args cb f0 yy fa, IsI m mi s → Base mi s → store.wf s → S.req nm args → ArgsOk A args t1 → mi.FUNCS[k]? = some fa → frame.wf f0 → typeuse.wf yy →
      (∀ v ∈ args, ownV mi v) ∧
      TW S I K busy False (fun (r : TR S.A U) z l => CPost S U r z l ∧ («$sof» z).FUNCS = s.FUNCS ∧ Base mi («$sof» z)) none (callR S U Ys cb nm args) (.«%;%» s f0)
        (args.map val.to_instr ++ [.«REF.FUNC_ADDR» fa, .CALL_REF yy])


/-- `InstProof`에 인스턴스마다의 구역을 더한 것: 쉬는 인스턴스가 공유 메모리의 구역과 고스트(`Rest`)를 호출 사이에 계속 갖는다.
섀도 스택과 TLS 구역이 여기 든다. 나중 인스턴스는 만들어질 때 표(`tick`)를 하나씩 받고, `cap`이 인스턴스의 수를 막는다. -/
structure RegionProof where
  tys : List (List valtype × List valtype)
  K : Nat → Meaning (GG S.A U)
  busy : Bz
  Ys : List (Nat × ILoc)
  Yn : (Ys.map (·.1)).Nodup
  Yd : ∀ ι ι' y y', (ι, y) ∈ Ys → (ι', y') ∈ Ys → y'.a = y.a → (∃ k, inY y k ∧ inY y' k) → ι' = ι
  g0 : U
  g0v : RA.valid g0
  /-- 쉬는 인스턴스: 그 전역과 표, 공유 메모리의 모양 (함수 표는 따로 지켜진다) -/
  Base : moduleinst → store → Prop
  baseV : ∀ mi s s', IsI m mi s → Base mi s → Virt s s' → Base mi s'
  /-- 쉬는 인스턴스가 갖는 구역과 고스트 -/
  Rest : moduleinst → store → Perm → U → Prop
  cap : Option Nat
  tick : List U
  imps : importsLen m = 1 := by kernel_rfl
  shr : isShared (memInit mt) = true := by rfl
  inst : ∀ A, (cinst A ix1 m).isSome = true
  sep : sepB m = true
  /-- 인스턴스화가 도는 코드 -/
  is0 : List instr
  code : ∀ A, iI A m = is0
  own0 : srcB is0 = true
  dep0 : sdepth is0 ≤ S.depth
  tysOk : tysI m tys = true
  depth : 1 ≤ S.depth
  /-- 첫 인스턴스 -/
  start : ∀ s mi, s = iS (B0 mt) m → mi = iM (B0 mt) m → IsI m mi s → store.wf s → frame.wf ⟨[], mi⟩ → s.MEMS = [memInit mt] →
    TW S I K busy False (fun (r : TR S.A U) z l => state.wf z ∧ l = [] ∧ ((«$sof» z).FUNCS = s.FUNCS ∧ Base mi («$sof» z)) ∧ r.hold = [] ∧ r.debt = [] ∧
      Parts S U K busy Ys tick (Rest mi («$sof» z)) r («$sof» z))
    none ⟨πall s, fun _ => none, some S.init, g0, .idle, [], []⟩ (.«%;%» s ⟨[], mi⟩) is0
  /-- 나중 인스턴스: 전역은 처음 값이고(`IShape.glob`) 메모리는 지금 것이다 -/
  start1 : ∀ A s mi cb i, 0 < i → (∀ n, cap = some n → i < n) → IShape m A → s = iS A m → mi = iM A m → IsI m mi s → store.wf s → frame.wf ⟨[], mi⟩ → MV [memInit mt] s.MEMS → AllSh s.MEMS →
    TW S I K busy False (fun (r : TR S.A U) z l => state.wf z ∧ l = [] ∧ ((«$sof» z).FUNCS = s.FUNCS ∧ Base mi («$sof» z)) ∧ r.hold = [] ∧ r.debt = [] ∧ Keeps S U (Rest mi) r («$sof» z))
      none (instP S U Ys cb (tick[i - 1]?.getD RA.unit)) (.«%;%» s ⟨[], mi⟩) is0
  exports : ∀ nm ∈ S.names, ∃ k t1 t2, expM m nm k = true ∧ tys[k]? = some (t1, t2) ∧
    ∀ mi A s args cb f0 yy fa, IsI m mi s → Base mi s → store.wf s → S.req nm args → ArgsOk A args t1 → mi.FUNCS[k]? = some fa → frame.wf f0 → typeuse.wf yy →
      (∀ v ∈ args, ownV mi v) ∧ ∀ π g, Rest mi s π g →
      TW S I K busy False (fun (r : TR S.A U) z l => CPost S U r z l ∧ («$sof» z).FUNCS = s.FUNCS ∧ Base mi («$sof» z) ∧ Keeps S U (Rest mi) r («$sof» z)) none (callP S U Ys cb nm args π g) (.«%;%» s f0)
        (args.map val.to_instr ++ [.«REF.FUNC_ADDR» fa, .CALL_REF yy])

end

/-! ## 갓 만든 것에 대한 사실 -/

/-- 새 인스턴스의 데이터 세그먼트 `j` (커널 계산으로 닫는다) -/
theorem IShape.data' {m : module} {A : store} (h : IShape m A) (j : Nat) {bs : List byte} (hv : (datasOf m)[j]?.map dbytes = some bs) :
    sdbytes (iS A m) (iM A m) (.«%» j) = bs := by
  cases hd : (datasOf m)[j]? with
  | none => rw [hd] at hv; cases hv
  | some d => rw [hd] at hv; cases hv; exact h.data j d hd

/-- 새 인스턴스의 전역 `j`의 처음 값 (커널 계산으로 닫는다) -/
theorem IShape.glob' {m : module} {A : store} (h : IShape m A) (j : Nat) {v : val} (hv : ((globalsOf m)[j]?.bind fun g => cval [] (gexpr g)) = some v) :
    sgval (iS A m) (iM A m) (.«%» j) = some v := by
  obtain ⟨g, h1, h2⟩ := Option.bind_eq_some_iff.1 hv; exact h.glob j g v h1 h2

/-- 갓 만든 공유 메모리는 모두 0이다 -/
theorem fresh_mem {m : module} {mi : moduleinst} {s : store} {mt : memtype} (hI : IsI m mi s) (h : s.MEMS = [memInit mt]) (hs : isShared (memInit mt) = true) :
    Shr s 0 ∧ (smbytes s mi x0).length = (memInit mt).BYTES.length ∧ ∀ k e, sld k s mi x0 e = 0 := by
  have hb : smbytes s mi x0 = (memInit mt).BYTES := by
    unfold smbytes; rw [show uval x0 = 0 from rfl, hI.mem0]; simp only [h]; rfl
  refine ⟨by unfold Shr; rw [h]; exact hs, by rw [hb], fun k e => ?_⟩
  unfold sld
  rw [hb]
  refine zb_iff.2 fun b hb => ?_
  have h1 := List.mem_of_mem_drop (List.mem_of_mem_take hb)
  obtain ⟨at', ⟨⟨i⟩, j⟩, sh⟩ := mt
  rw [List.eq_of_mem_replicate h1]; rfl

/-- 나중 인스턴스가 보는 메모리: 크기와 공유 여부는 처음 그대로다 -/
theorem later_mem {m : module} {mi : moduleinst} {s : store} {mt : memtype} (hI : IsI m mi s) (h : MV [memInit mt] s.MEMS) (hs : AllSh s.MEMS) :
    Shr s 0 ∧ (smbytes s mi x0).length = (memInit mt).BYTES.length := by
  have hl : 0 < s.MEMS.length := by rw [← h.1]; simp
  have h0 := List.getElem?_eq_getElem hl
  refine ⟨by unfold Shr; rw [h0]; exact hs _ (List.getElem_mem hl), ?_⟩
  unfold smbytes; rw [show uval x0 = 0 from rfl, hI.mem0]; simp only [h0]
  exact (h.2 0 _ _ rfl h0).2.symm

theorem emptyInst_sub (mi : moduleinst) : SubM emptyInst mi := by constructor <;> (intro a h; cases h)

theorem B0_wf {mt : memtype} (h : wfB_externtype (.MEM mt) = true) : store.wf (B0 mt) := by
  have hm : memtype.wf mt := by have := wfB_externtype_sound h; cases this; assumption
  refine .mk ?_ ?_ (fun x hx => ?_) ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> try (simp [B0, emptyStore]; done)
  rw [List.mem_singleton.1 hx]; exact memInit_wf hm

/-- 구역이 없는 모듈 -/
def InstProof.toRegion {I : Impl} {m : module} {S : ConcSpec} {mt : memtype} {U : Type} [RA U] (P : InstProof I m S mt U) : RegionProof I m S mt U :=
  { P with
    Rest := fun _ _ => NoRest, cap := none, tick := []
    start := fun s mi h1 h2 h3 h4 h5 h6 => (P.start s mi h1 h2 h3 h4 h5 h6).imp fun r z l ⟨k1, k2, k3, k4, k5, k6⟩ => ⟨k1, k2, k3, k4, k5, parts0 k6⟩
    start1 := fun A s mi cb i _ _ h1 h2 h3 h4 h5 h6 h7 h8 => (P.start1 A s mi cb h1 h2 h3 h4 h5 h6 h7 h8).imp fun r z l ⟨k1, k2, k3, k4, k5⟩ => ⟨k1, k2, k3, k4, k5, keeps0⟩
    exports := fun nm h => by
      obtain ⟨k, t1, t2, h1, h2, h3⟩ := P.exports nm h
      refine ⟨k, t1, t2, h1, h2, ?_⟩
      intro mi A s args cb f0 yy fa k1 k2 k3 k4 k5 k6 k7 k8
      obtain ⟨j1, j2⟩ := h3 mi A s args cb f0 yy fa k1 k2 k3 k4 k5 k6 k7 k8
      refine ⟨j1, ?_⟩
      rintro π g ⟨rfl, rfl⟩
      exact j2.imp fun r z l ⟨i1, i2, i3⟩ => ⟨i1, i2, i3, keeps0⟩ }

def RegionProof.toMod {I : Impl} {m : module} {S : ConcSpec} {mt : memtype} {U : Type} [RA U] (P : RegionProof I m S mt U) {mty : moduletype}
    (hok : Module_ok m mty) (hl : ∀ A, linkI mt mty m A = true) : { M : ConcMod I m S U // M.xs0 = [.mem mt] ∧ M.sep ∧ M.cap = P.cap } := by
  have sh : ∀ A, IShape m A := fun A => ishape (P.inst A) P.sep
  have hmw : wfB_externtype (.MEM mt) = true := by
    have := hl (B0 mt)
    obtain ⟨xt, xe⟩ := mty
    simp only [linkI, Bool.and_eq_true] at this
    exact this.1.2
  have key : ∀ A, store.wf A → (∃ mi, A.MEMS[0]? = some mi ∧ mi.TYPE = mt) →
      IInstantiate I A m [.MEM 0] = some (mkConfig (iS A m) ⟨[], iM A m⟩ P.is0) ∧ store.wf (iS A m) ∧ frame.wf ⟨[], iM A m⟩ := by
    intro A hA ⟨mi, h0, ht⟩
    rw [← P.code A]
    exact inst_at (sh A) (link_at hok (hl A) hA h0 ht)
  have k0 := key (B0 mt) (B0_wf hmw) ⟨memInit mt, rfl, memInit_ty mt⟩
  have m0 : (iS (B0 mt) m).MEMS = [memInit mt] := (sh (B0 mt)).app.mems
  have ow : ∀ A, OwnC (iM A m) (mkConfig (iS A m) ⟨[], iM A m⟩ P.is0) := fun A => ⟨(sh A).own, ⟨.refl _, by simp⟩, srcB_own _ P.own0⟩
  refine ⟨{
    K := P.K, busy := P.busy, Ys := P.Ys, Yn := P.Yn, Yd := P.Yd, g0 := P.g0, g0v := P.g0v
    sep := True
    Base := fun mi s => IsI m mi s ∧ P.Base mi s
    baseV := fun mi s s' h hv => ⟨h.1.keep (virt_FUNCS hv), P.baseV mi s s' h.1 h.2 hv⟩
    Rest := P.Rest, rest0 := fun h => absurd trivial h, cap := P.cap, tick := P.tick
    xs0 := [.mem mt], s1 := B0 mt, as0 := [.MEM 0]
    alloc0 := by rw [(resolve_mem P.imps mt).1]; exact alloc_mem mt
    s0 := iS (B0 mt) m, f0 := ⟨[], iM (B0 mt) m⟩, is0 := P.is0
    link := k0.1
    s0wf := k0.2.1
    bootD := P.dep0
    boot := ?_
    sh0 := fun _ => by rw [m0]; intro x hx; rw [List.mem_singleton.1 hx]; exact P.shr
    own0 := fun _ => ow _
    rng0 := fun _ => (sh _).rng
    boot1 := ?_
    call := ?_ }, rfl, trivial, rfl⟩
  · refine (P.start _ _ rfl rfl (.mk0 (sh _)) k0.2.1 k0.2.2 m0).imp fun r z l ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, ⟨(IsI.mk0 (sh _)).keep h3.1, h3.2⟩, h4⟩
  · intro _ A hA hmv
    rw [m0] at hmv
    have hA0 : ∃ mi, A.MEMS[0]? = some mi ∧ mi.TYPE = mt := by
      have hlen : 0 < A.MEMS.length := by rw [← hmv.1]; simp
      exact ⟨_, List.getElem?_eq_getElem hlen, ((hmv.2 0 _ _ rfl (List.getElem?_eq_getElem hlen)).1.symm.trans (memInit_ty mt))⟩
    have k1 := key A hA hA0
    have hs0 : AllSh [memInit mt] := fun x hx => by rw [List.mem_singleton.1 hx]; exact P.shr
    refine ⟨[.MEM 0], iS A m, ⟨[], iM A m⟩, P.is0, by rw [(resolve_mem P.imps mt).2]; rfl, k1.1, k1.2.1, (sh A).app, (sh A).new, (sh A).rng, ow A, P.dep0, fun cb i hi hc => ?_⟩
    have hmv' : MV [memInit mt] (iS A m).MEMS := by rw [(sh A).app.mems]; exact hmv
    exact (P.start1 A _ _ cb i hi hc (sh A) rfl rfl (.mk0 (sh A)) k1.2.1 k1.2.2 hmv' (hs0.mv hmv')).imp fun r z l ⟨h1, h2, h3, h4⟩ =>
      ⟨h1, h2, ⟨(IsI.mk0 (sh _)).keep h3.1, h3.2⟩, h4⟩
  · rintro mi A V nm args e fa s' f is hor ⟨hI, hB⟩ hA hV hnm hrq he hn ha h
    obtain ⟨-, hvs, -⟩ : True ∧ Vs mi A V ∧ OwnS mi V := hor.resolve_left fun h => h.1 trivial
    obtain ⟨k, t1, t2, hx, hty, hE⟩ := P.exports nm hnm
    obtain ⟨A0, hs, hmi, hfs⟩ := id hI
    have hfa : fa = A0.FUNCS.length + k := by subst hmi; exact hs.exp hx he hn ha
    obtain ⟨dt, hdt, hexp, -, -⟩ := tysAux_get P.tysOk hty
    simp only [List.getElem?_map, Option.map_eq_some_iff] at hdt
    obtain ⟨dt, hdt, rfl⟩ := hdt
    have hk : k < (funcsOf m).length := by
      have h1 := (List.getElem?_eq_some_iff.mp hdt).1
      unfold ftys at h1
      cases h2 : (calloctypes (typesOf m)).bind fun dts => ((funcsOf m).map fidx).mapM fun x => dts[x.1]? with
      | none => rw [h2] at h1; simp at h1
      | some l =>
        rw [h2] at h1
        obtain ⟨d, -, h3⟩ := Option.bind_eq_some_iff.1 h2
        have := mapM_length h3
        simp only [List.length_map] at this
        rw [← this]; exact h1
    obtain ⟨a, fi, h1, h2, h3, h4, h5⟩ := hI.get (List.getElem?_eq_getElem hk)
    have hka : mi.FUNCS[k]? = some fa := by rw [hmi, hs.funcs, hfa]; exact addrs_get hk
    obtain rfl : a = fa := by rw [h1] at hka; cases hka; rfl
    rw [hdt] at h5; cases h5
    have hfiA : A.FUNCS[a]? = some fi := (hvs.sees.funcs a (List.mem_of_getElem? h1)).symm.trans h2
    obtain ⟨rfl, rfl, hlen, hty', rfl⟩ := invoke_gen hfiA hexp h
    have hyy : typeuse.wf fi.TYPE.to_typeuse := by
      useI I, noHost
      exact typeuse_wf_of (store_func_wf hV h2)
    have hE' := fun cb => hE mi _ V args cb _ _ _ hI hB hV hrq (argsOk_of hlen hty') h1 frame0_wf hyy
    refine ⟨rfl, by rw [sdepth_append, sdepth_flat (l := args.map val.to_instr) (by simp)]; simp [sdepth],
      fun _ => ⟨⟨emptyInst_sub mi, by simp⟩, ownB_append.2 ⟨ownB_vals.2 (hE' 0).1, by simp [ownI]; exact List.mem_of_getElem? h1⟩⟩, fun cb π g hR => ?_⟩
    rw [not_true_eq_false]
    exact ((hE' cb).2 π g hR).imp fun r z l ⟨g1, g2, g3, g4⟩ => ⟨g1, fun _ => ⟨⟨hI.keep g2, g3⟩, g4⟩⟩

/-- **구역을 갖는 모듈의 최종 정리** -/
theorem regionVerified {b : Bytes} {bl : List Nat} {m : module} {mty : moduletype} {S : ConcSpec} {mt : memtype} {build : Build} {cap : Option Nat} {U : Type} [RA U]
    (he : (Bytes.toList b).map (·.toNat) = bl) (hv : decodeModule bl = some m ∧ Module_ok m mty) (hl : ∀ A, linkI mt mty m A = true)
    (hM : ∀ I, ∃ P : RegionProof I m S mt U, P.cap = cap) : Wasm.Verified b (instSpec S mt build cap) :=
  verified_inst he hv fun I => let ⟨P, hc⟩ := hM I; let M := P.toMod hv.2 hl; ⟨M.1, M.2.1, M.2.2.1, M.2.2.2.trans hc⟩

/-- **스레드마다 인스턴스를 만드는 모듈의 최종 정리** -/
theorem instVerified {b : Bytes} {bl : List Nat} {m : module} {mty : moduletype} {S : ConcSpec} {mt : memtype} {build : Build} {U : Type} [RA U]
    (he : (Bytes.toList b).map (·.toNat) = bl) (hv : decodeModule bl = some m ∧ Module_ok m mty) (hl : ∀ A, linkI mt mty m A = true)
    (hM : ∀ I, Nonempty (InstProof I m S mt U)) : Wasm.Verified b (instSpec S mt build) :=
  regionVerified he hv hl fun I => let ⟨P⟩ := hM I; ⟨P.toRegion, rfl⟩

end Jeongbon.Assemble
