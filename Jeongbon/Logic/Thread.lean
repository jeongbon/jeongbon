import Jeongbon.Logic.AtomStep
import Jeongbon.Logic.Create
import Jeongbon.Logic.Obl
import Jeongbon.Logic.Escape
import Jeongbon.Logic.Spin
import Jeongbon.Trusted.Wasm.Conc
import Jeongbon.Assemble.Seq

/-!
# 스레드 논리 (무신뢰, design.md 8.6)

스레드 하나의 증명 `TW Φ c r z l`: 가상 저장소와 자원 `r`로 명령 목록 `l`을 돌면, 자기 것만 만지고(또는 아는 불변식
위치에 원자 접근하고), 막히지 않으며, `Φ`에 닿거나 허락된 trap에 이르거나, 남이 쥔 락을 기다리며 돈다.

- 저장소는 스레드마다 따로 두는 가상 저장소다. 자기 권한(`π`)이 있는 바이트만 진짜 값이다. 그래서 순차 WP(`WPK`)가
  그대로 쓰인다(`tw_of_wp`): 원자 명령 사이의 구간은 지금까지의 자동화로 증명한다.
- 원자 스텝(`AStep`): 불변식의 내용과 자기 자원을 맞바꾼다. 같은 순간에 호출이 "일어날" 수 있다(`LinT`).
- 기다림(`tw_wait`): `memory.atomic.wait`는 갈래 안에서, 기대한 값이 "쥐었고 다툼이 있다"(`Cont`)는 뜻일 때만 한다.
  다툼 표시를 지우는 스레드는 깨움 빚(`debt`)을 지고, 깨우거나(`notify`) 표시를 다시 써야 갚는다. 깨어난 스레드도 빚을 진다.
  그래서 멈춘 스레드가 있으면 쥔 이나 빚진 이가 있다: 잃어버린 깨움이 없다.
- 스핀(`tw_spin`): 이름 `ι`의 불변식을 남이 쥐어서 실패할 때만 되돌아간다. 이미 쥔 이름은 모두 `ι`보다 작다.
  그래서 가장 큰 이름을 기다리는 스레드의 상대는 기다리고 있지 않다: 아무도 영원히 돌지 않는다.
- `Good`은 유도의 나무 `Tr`를 드러낸 꼴이다. 스텝마다 나무가 작아지고, 되돌아갈 때만 스핀에 들어온 나무 아래로
  돌아간다. 끝남 증명이 이 척도를 쓴다.
-/

namespace Jeongbon.Logic.Conc
open Jeongbon.Wasm Jeongbon.Wasm.ScDrf Relaxed RA Obl Jeongbon.Assemble

/-! ## 자원 -/

/-- 불변식 값의 표시: `b`는 누군가 빌려 갔다, `cont`는 깨움을 기다리는 스레드가 있을 수 있다(빌린 이가 놓을 때 깨운다) -/
structure Bz where
  b : Nat → (Nat → Nat) → Prop
  cont : Nat → (Nat → Nat) → Prop := fun _ _ => False
  cb : ∀ ι f, cont ι f → b ι f := by exact fun _ _ h => h.elim

instance : CoeFun Bz (fun _ => Nat → (Nat → Nat) → Prop) := ⟨Bz.b⟩

/-- 스레드가 쥔 것: 공유 메모리 권한, 아는 불변식, 추상 상태 열쇠, 사용자 고스트, 호출 상태, 쥐고 있는(빌린) 불변식 이름,
깨움 빚이 있는 불변식 이름 -/
structure TR (A U : Type) where
  π : Perm
  kn : Know
  tok : Option A
  g : U
  st : CallSt
  hold : List Nat
  debt : List Nat

/-- 깨움 빚만 바꾼 자원 -/
def TR.owe {A U : Type} (r : TR A U) (d : List Nat) : TR A U := { r with debt := d }

/-- 스핀의 갈래: 기다리는 불변식 이름과 되돌아올 상태들 (깨움 빚마다) -/
structure Cls where
  ι : Nat
  J : List Nat → state → List instr → Prop

def tokG {A : Type} : Option A → ExR A
  | none => .none
  | some a => .some a

abbrev GG (A U : Type) := ExR A × U

/-- 스레드 자원을 상태 해석의 자원으로 -/
def TR.own {A U : Type} (r : TR A U) (S : store) : OwnR (GG A U) := ⟨hp r.π S, r.kn, (tokG r.tok, r.g)⟩

/-- 저장소 `S`에 칸 `h`의 값을 넣는다 -/
def putR (S : store) (h : SHeap) : store :=
  pm (S.MEMS.mapIdx fun a mi => if isShared mi then { mi with BYTES := mi.BYTES.mapIdx fun k b => match h (a, k) with
      | .own _ v => .«%» v
      | _ => b } else mi) S

theorem mapIdx_get {α β : Type} (f : Nat → α → β) (l : List α) (i : Nat) : (l.mapIdx f)[i]? = (l[i]?).map (f i) := by
  simp

theorem putR_get (S : store) (h : SHeap) (a : Nat) : (putR S h).MEMS[a]? = (S.MEMS[a]?).map fun mi =>
    if isShared mi then { mi with BYTES := mi.BYTES.mapIdx fun k b => match h (a, k) with
      | .own _ v => .«%» v
      | _ => b } else mi := by
  show (S.MEMS.mapIdx _)[a]? = _
  rw [mapIdx_get]

theorem putR_virt (S : store) (h : SHeap) : Virt S (putR S h) := by
  refine ⟨rfl, by simp [putR], fun a mb ms h1 h2 => ?_⟩
  rw [putR_get, h1] at h2
  simp only [Option.map_some, Option.some.injEq] at h2
  subst h2
  split
  · exact ⟨rfl, by simp, fun h => by simp_all⟩
  · exact ⟨rfl, rfl, fun _ => rfl⟩

theorem putR_wf {S : store} {h : SHeap} (hw : store.wf S) (hv : ∀ a k q v, h (a, k) = .own q v → v < 256) :
    store.wf (putR S h) := by
  cases hw with
  | mk h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
    refine .mk h0 h1 (fun m hm => ?_) h3 h4 h5 h6 h7 h8 h9
    obtain ⟨a, ha⟩ := List.mem_iff_getElem?.1 hm
    replace ha := (mapIdx_get _ _ _).symm.trans ha
    rename_i M _ _ _ _ _ _ _
    change Option.map _ (M[a]?) = some m at ha
    cases hc : M[a]? with
    | none => rw [hc] at ha; cases ha
    | some m0 =>
      rw [hc] at ha
      simp only [Option.map_some, Option.some.injEq] at ha
      have hw0 := h2 m0 (List.mem_of_getElem? hc)
      subst ha
      split
      · cases hw0 with
        | mk e1 e2 =>
          refine .mk e1 fun b hb => ?_
          obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hb
          rw [mapIdx_get] at hk
          rename_i bs0 _; cases hb0 : bs0[k]? with
          | none => rw [hb0] at hk; cases hk
          | some b0 =>
            rw [hb0] at hk
            simp only [Option.map_some, Option.some.injEq] at hk
            subst hk
            split
            · rename_i q v he; have := hv a k q v he; exact .«%» (by simp; omega)
            · exact e2 b0 (List.mem_of_getElem? hb0)
      · exact hw0

theorem putR_bval {S : store} {h : SHeap} {a : Nat} (hs : Shr S a) (k : Nat) :
    bval (putR S h) a k = (bval S a k).map fun v0 => match h (a, k) with
      | .own _ v => v
      | _ => v0 := by
  unfold Shr at hs
  unfold bval bytesOf
  rw [putR_get]
  cases hc : S.MEMS[a]? with
  | none => rfl
  | some m =>
    rw [hc] at hs
    simp only [Option.any_some] at hs
    simp only [Option.map_some, Option.getD_some, hs, ite_true, mapIdx_get, Option.map_map]
    congr 1; funext b
    simp only [Function.comp]
    cases h (a, k) <;> rfl

/-! ## 스레드 증명 -/

section
set_option linter.unusedSectionVars false

variable (S : ConcSpec) {U : Type} [RA U] (I : Impl)
  (K : Nat → Meaning (GG S.A U)) (busy : Bz) (kp : Prop)

/-- 지금 trap해도 된다: 명세가 허락한 호출이고 아직 일어나지 않았고 아무것도 빌리지 않았다 -/
def Mt (r : TR S.A U) (c : Option Cls) : Prop :=
  c = none ∧ r.hold = [] ∧ r.debt = [] ∧ ∃ nm args, r.st = .pend nm args ∧ S.mayTrap nm args

/-- 누군가 불변식을 빌려 간 값이다 (위치 `y`의 바이트에만 기댄다) -/
def Busy (ι : Nat) (y : ILoc) (f : Nat → Nat) : Prop := ∃ f', (∀ k, inY y k → f' k = f k) ∧ busy ι f'

/-- 기다리는 스레드가 있을 수 있는 값이다 (위치 `y`의 바이트에만 기댄다) -/
def Cont (ι : Nat) (y : ILoc) (f : Nat → Nat) : Prop := ∃ f', (∀ k, inY y k → f' k = f k) ∧ busy.cont ι f'

theorem cont_busy {busy : Bz} {ι : Nat} {y : ILoc} {f : Nat → Nat} (h : Cont busy ι y f) : Busy busy ι y f :=
  ⟨h.choose, h.choose_spec.1, busy.cb _ _ h.choose_spec.2⟩

/-- 스텝이 저장소를 바꾸는 범위: 메모리의 길이와 공유 여부는 그대로다. `kp`이면(호출) 공유되지 않은 상태도 그대로다.
시작 함수는 혼자 돌므로 공유되지 않은 상태를 마음대로 바꾼다(`kp = False`). -/
structure KR (kp : Prop) (S0 S1 : store) : Prop where
  len : ∀ a, (bytesOf S1 a).length = (bytesOf S0 a).length
  shr : ∀ a, Shr S1 a ↔ Shr S0 a
  virt : kp → Virt S0 S1

theorem KR.of_virt {kp : Prop} {S0 S1 : store} (h : Virt S0 S1) : KR kp S0 S1 :=
  ⟨fun a => (virt_len h a).symm, fun _ => shr_virt h, fun _ => h⟩

theorem KR.refl (kp : Prop) (S0 : store) : KR kp S0 S0 := .of_virt (virt_refl _)

theorem KR.trans {kp : Prop} {S0 S1 S2 : store} (h : KR kp S0 S1) (h' : KR kp S1 S2) : KR kp S0 S2 :=
  ⟨fun a => (h'.len a).trans (h.len a), fun a => (h'.shr a).trans (h.shr a), fun k => virt_trans (h.virt k) (h'.virt k)⟩

/-- 자기 것만 만지는 스텝 -/
structure PStep (Q : state → List instr → Prop) (c : Option Cls) (r : TR S.A U) (z : state) (l : List instr) : Prop where
  act : Active l ∨ Trapped l
  acc : ∀ x ∈ fpF («$fof» z) l, AccP r.π («$sof» z) x
  prog : ∃ z' l', IStep I noHost (.«%;%» z l) (.«%;%» z' l')
  next : ∀ z' l', IStep I noHost (.«%;%» z l) (.«%;%» z' l') →
    state.wf z' ∧ KR kp («$sof» z) («$sof» z') ∧ (sdepth l' ≤ S.depth ∨ Mt S r c) ∧ Q z' l'

/-- 새 칸은 옛 자기 칸이거나 (읽어서 연) 불변식의 칸이다 -/
def FromL (h ri : SHeap) (rd : Bool) (h' : SHeap) : Prop :=
  ∀ a k q v, h' (a, k) = .own q v → (∃ q0, h (a, k) = .own q0 v) ∨ (rd = true ∧ ∃ q0, ri (a, k) = .own q0 v)

/-- 열쇠와 호출 상태: 그대로이거나, 이 순간 호출이 일어난다 -/
def LinT (r r' : TR S.A U) (gi gi' : GG S.A U) : Prop :=
  (r'.st = r.st ∧ ∀ b, r'.tok = some b ∨ gi'.1 = .some b → r.tok = some b ∨ gi.1 = .some b) ∨
  ∃ a nm args vs, (r.tok = some a ∨ gi.1 = .some a) ∧ r.st = .pend nm args ∧ S.ok a nm args vs ∧ r'.st = .done vs ∧
    ∀ b, r'.tok = some b ∨ gi'.1 = .some b → b = S.next a nm args vs

/-- 원자 스텝에서 불변식의 내용과 자원을 맞바꾸는 의무 -/
structure AOk (ι : Nat) (y : ILoc) (rd w : Bool) (r r' : TR S.A U) (S0 S1 S2 : store) (f0 f1 : Nat → Nat)
    (ri ri' : SHeap) (gi gi' : GG S.A U) (ki ki' : Know) : Prop where
  val : ∀ k, inY y k → bval S1 y.a k = some (f1 k)
  fh : FromL (hp r.π S0) ri rd (hp r'.π S2)
  fi : FromL (hp r.π S0) ri rd ri'
  kn : ∀ ι' p, r'.kn ι' = some p → r.kn ι' = some p ∨ (rd = true ∧ ki ι' = some p)
  kni : ∀ ι' p, ki' ι' = some p → r.kn ι' = some p ∨ (rd = true ∧ ki ι' = some p)
  nw : w = false → (∀ a k q v, ri' (a, k) = .own q v → ∃ q0, ri (a, k) = .own q0 v ∧ q ≤ q0) ∧ ∀ ι' p, ki' ι' = some p → ki ι' = some p
  nr : rd = false → ∀ c, ri c = .none
  uh : Upd (hp r.π S0 ⊙ ri) (hp r'.π S2 ⊙ ri')
  ug : Upd (((tokG r.tok, r.g) : GG S.A U) ⊙ gi) (((tokG r'.tok, r'.g) : GG S.A U) ⊙ gi')
  mean : K ι f1 ri' gi' ki'
  lin : LinT S r r' gi gi'
  bsy : Busy busy ι y f1 → ι ∈ r'.hold ∨ (Busy busy ι y f0 ∧ ι ∉ r.hold)
  hld : ∀ ι', ι' ≠ ι → ι' ∈ r.hold → ι' ∈ r'.hold
  shr : ∀ a k q, r'.π (a, k) = some q → Shr S0 a
  dbt : Cont busy ι y f0 ∨ ι ∈ r.debt → Cont busy ι y f1 ∨ ι ∈ r'.debt
  dho : ∀ ι', ι' ≠ ι → ι' ∈ r.debt → ι' ∈ r'.debt

/-- 아는 불변식 위치의 원자 스텝. 뒤의 갈래는 셋이다: 남이 쥐고 있어서 스핀의 머리로 되돌아가거나, 갈래에 머물거나(자원은 빚만
바뀐다), 갈래를 떠난다. -/
def AStep (Q : Option Cls → TR S.A U → state → List instr → Prop) (c : Option Cls) (r : TR S.A U) (z : state) (l : List instr) : Prop :=
  ∃ ι y cb rd wr, r.kn ι = some (y, cb) ∧ AtomAt («$fof» z) l y rd wr ∧ Shr («$sof» z) y.a ∧ y.off % y.len = 0 ∧ 0 < y.len ∧
    (∀ x ∈ fpF («$fof» z) l, AccY x) ∧
    (∃ z' l', IStep I noHost (.«%;%» z l) (.«%;%» z' l')) ∧
    ∀ f0 ri gi ki, K ι f0 ri gi ki → RA.valid (hp r.π («$sof» z) ⊙ ri) → RA.valid (((tokG r.tok, r.g) : GG S.A U) ⊙ gi) →
    ∀ S2 bs, Virt («$sof» z) S2 → store.wf S2 →
      (∀ a k, ¬ (a = y.a ∧ inY y k) → bval S2 a k = bval («$sof» z) a k) → bs.length = y.len →
      (rd = true → ∀ i, i < y.len → bval S2 y.a (y.off + i) = some (f0 (y.off + i)) ∧ (bs[i]?).map byteVal = some (f0 (y.off + i))) →
    ∀ S' f' l', IStep I noHost (mkConfig S2 («$fof» z) l) (mkConfig S' f' l') →
      Virt S2 S' ∧
      ∃ r' f1 ri' gi' ki', AOk S K busy ι y rd (wr bs) r r' («$sof» z) S' (putR S' ri) f0 f1 ri ri' gi gi' ki ki' ∧
        ((∃ k d, c = some k ∧ k.ι = ι ∧ r' = r.owe d ∧ sdepth l' ≤ S.depth ∧ Busy busy ι y f0 ∧ k.J d (.«%;%» (putR S' ri) f') l') ∨
         ∃ c', (c' = none ∨ (c' = c ∧ ∃ d, r' = r.owe d ∧ ∀ i ∈ d, i ∈ r.debt)) ∧ (sdepth l' ≤ S.depth ∨ Mt S r' c') ∧
           Q c' r' (.«%;%» (putR S' ri) f') l')

/-- 공유 메모리의 `memory.atomic.notify`: 깨운 수 `j`는 무엇이든 될 수 있다. 불변식 위치에서 하나 이상 깨우려 하면 그 빚을 갚는다. -/
def NStep (Q : TR S.A U → state → List instr → Prop) (c : Option Cls) (r : TR S.A U) (z : state) (l : List instr) : Prop :=
  ∃ g vs vs0 x ao k aty i kk a, focus («$fof» z) l = some (g, vs, .«MEMORY.ATOMIC.NOTIFY» x ao, k) ∧
    vs = vs0 ++ [.CONST aty i, .CONST .I32 kk] ∧ maddr g x = some a ∧ Shr («$sof» z) a ∧
    numNat aty i + uNval ao.OFFSET + 4 ≤ (bytesOf («$sof» z) a).length ∧ (numNat aty i + uNval ao.OFFSET) % 4 = 0 ∧
    ∃ r', (r' = r ∨ (1 ≤ numNat .I32 kk ∧ ∃ ι y cb, r.kn ι = some (y, cb) ∧ y.a = a ∧ y.off = numNat aty i + uNval ao.OFFSET ∧
        r' = r.owe (r.debt.filter (· ≠ ι)))) ∧
    ∀ j, j ≤ numNat .I32 kk → (sdepth (k (vs0 ++ [.CONST .I32 (mkuN 32 j)])) ≤ S.depth ∨ Mt S r' c) ∧
      Q r' z (k (vs0 ++ [.CONST .I32 (mkuN 32 j)]))

/-- 공유 메모리의 `memory.atomic.wait`: 갈래의 이름 `ι`의 위치에서, 기대한 값이 다툼이 있다는 뜻일 때만 한다.
값이 다르면 1, 깨어나면 0(빚을 진다), 제한 시간이 지나면 2를 돌려준다. -/
def WtStep (Q : TR S.A U → state → List instr → Prop) (c : Option Cls) (r : TR S.A U) (z : state) (l : List instr) : Prop :=
  ∃ g vs vs0 nt x ao k aty i cv kt y cb κ, focus («$fof» z) l = some (g, vs, .«MEMORY.ATOMIC.WAIT» nt x ao, k) ∧
    vs = vs0 ++ [.CONST aty i, .CONST (Inn.to_numtype nt) cv, .CONST .I64 kt] ∧ maddr g x = some y.a ∧ Shr («$sof» z) y.a ∧
    y.off = numNat aty i + uNval ao.OFFSET ∧ y.len = «$size» (Inn.to_numtype nt) / 8 ∧ y.off + y.len ≤ (bytesOf («$sof» z) y.a).length ∧ y.off % y.len = 0 ∧
    c = some κ ∧ r.kn κ.ι = some (y, cb) ∧ r.debt = [] ∧
    (∀ f, (∀ i, i < y.len → ((«$ibytes_» («$size» (Inn.to_numtype nt)) (uN.«%» (numNat _ cv)))[i]?).map byteVal = some (f (y.off + i))) →
      Cont busy κ.ι y f) ∧
    (∀ v, sdepth (k (vs0 ++ [.CONST .I32 v])) ≤ S.depth) ∧
    Q r z (k (vs0 ++ [.CONST .I32 (mkuN 32 1)])) ∧ Q (r.owe [κ.ι]) z (k (vs0 ++ [.CONST .I32 (mkuN 32 0)])) ∧
    (0 ≤ ((«$signed_» 64 (numNat .I64 kt)).getD 0) → Q r z (k (vs0 ++ [.CONST .I32 (mkuN 32 2)])))

abbrev TX (A U : Type) := Option Cls × TR A U × state × List instr

/-- 나무를 드러낸 스레드 증명 -/
def Good (Φ : TR S.A U → state → List instr → Prop) : Tr (TX S.A U) → Option Cls → TR S.A U → state → List instr → Prop
  | .leaf, _, _, _, _ => False
  | .node f, c, r, z, l =>
    (c = none ∧ Φ r z l) ∨ (Mt S r c ∧ l = [.TRAP]) ∨
    PStep S I kp (fun z' l' => ∃ a, Good Φ (f a) c r z' l') c r z l ∨
    AStep S I K busy (fun c' r' z' l' => ∃ a, Good Φ (f a) c' r' z' l') c r z l ∨
    NStep S (fun r' z' l' => ∃ a, Good Φ (f a) c r' z' l') c r z l ∨
    WtStep S busy (fun r' z' l' => ∃ a, Good Φ (f a) c r' z' l') c r z l ∨
    (c = none ∧ ∃ k : Cls, (∀ i ∈ r.hold, i < k.ι) ∧ k.J r.debt z l ∧
      ∀ d z' l', k.J d z' l' → (∀ i ∈ d, i = k.ι) ∧ ∃ a, Good Φ (f a) (some k) (r.owe d) z' l')

/-- 스레드 증명 -/
def TW (Φ : TR S.A U → state → List instr → Prop) (c : Option Cls) (r : TR S.A U) (z : state) (l : List instr) : Prop :=
  ∃ t, Good S I K busy kp Φ t c r z l

variable {S I K busy kp}

theorem PStep.mono {Q Q' : state → List instr → Prop} (h : ∀ z l, Q z l → Q' z l) {c r z l}
    (hp : PStep S (U := U) I kp Q c r z l) : PStep S I kp Q' c r z l :=
  ⟨hp.act, hp.acc, hp.prog, fun z' l' hs => ⟨(hp.next z' l' hs).1, (hp.next z' l' hs).2.1, (hp.next z' l' hs).2.2.1, h _ _ (hp.next z' l' hs).2.2.2⟩⟩

theorem AStep.mono {Q Q' : Option Cls → TR S.A U → state → List instr → Prop} (h : ∀ c r z l, Q c r z l → Q' c r z l) {c r z l}
    (hp : AStep S I K busy Q c r z l) : AStep S I K busy Q' c r z l := by
  obtain ⟨ι, y, cb, rd, wr, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hp
  refine ⟨ι, y, cb, rd, wr, h1, h2, h3, h4, h5, h6, h7, ?_⟩
  intro f0 ri gi ki a1 a2 a3 S2 bs a4 a5 a6 a7 a8 S' f' l' a9
  obtain ⟨b1, b3⟩ := h8 f0 ri gi ki a1 a2 a3 S2 bs a4 a5 a6 a7 a8 S' f' l' a9
  obtain ⟨r', f1, ri', gi', ki', c0, c1⟩ := b3
  exact ⟨b1, r', f1, ri', gi', ki', c0, c1.imp id fun ⟨c', d1, d2, d3⟩ => ⟨c', d1, d2, h _ _ _ _ d3⟩⟩

theorem NStep.mono {Q Q' : TR S.A U → state → List instr → Prop} (h : ∀ r z l, Q r z l → Q' r z l) {c r z l}
    (hp : NStep S (U := U) Q c r z l) : NStep S Q' c r z l := by
  obtain ⟨g, vs, vs0, x, ao, k, aty, i, kk, a, h1, h2, h3, h4, h5, h6, r', h8, h7⟩ := hp
  exact ⟨g, vs, vs0, x, ao, k, aty, i, kk, a, h1, h2, h3, h4, h5, h6, r', h8, fun j hj => ⟨(h7 j hj).1, h _ _ _ (h7 j hj).2⟩⟩

theorem WtStep.mono {Q Q' : TR S.A U → state → List instr → Prop} (h : ∀ r z l, Q r z l → Q' r z l) {c r z l}
    (hp : WtStep S (U := U) busy Q c r z l) : WtStep S busy Q' c r z l := by
  obtain ⟨g, vs, vs0, nt, x, ao, k, aty, i, cv, kt, y, cb, κ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := hp
  exact ⟨g, vs, vs0, nt, x, ao, k, aty, i, cv, kt, y, cb, κ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h _ _ _ h14, h _ _ _ h15, fun h' => h _ _ _ (h16 h')⟩

variable {Φ : TR S.A U → state → List instr → Prop}

/-- 갈래마다의 나무를 하나로 모은다 -/
theorem tw_collect : ∃ f : TX S.A U → Tr (TX S.A U), ∀ c r z l, TW S I K busy kp Φ c r z l → Good S I K busy kp Φ (f (c, r, z, l)) c r z l := by
  classical
  refine ⟨fun x => if h : TW S I K busy kp Φ x.1 x.2.1 x.2.2.1 x.2.2.2 then h.choose else .leaf, fun c r z l h => ?_⟩
  simp only [h, dite_true]; exact h.choose_spec

theorem tw_done {r z l} (h : Φ r z l) : TW S I K busy kp Φ none r z l := ⟨.node fun _ => .leaf, .inl ⟨rfl, h⟩⟩

theorem tw_trap1 {c r z} (h : Mt S r c) : TW S I K busy kp Φ c r z [.TRAP] := ⟨.node fun _ => .leaf, .inr (.inl ⟨h, rfl⟩)⟩

theorem tw_plain {c r z l} (h : PStep S I kp (TW S I K busy kp Φ c r) c r z l) : TW S I K busy kp Φ c r z l := by
  obtain ⟨f, hf⟩ := tw_collect (S := S) (I := I) (K := K) (busy := busy) (kp := kp) (Φ := Φ)
  exact ⟨.node f, .inr (.inr (.inl (h.mono fun z' l' h' => ⟨_, hf c r z' l' h'⟩)))⟩

theorem tw_atom {c r z l} (h : AStep S I K busy (TW S I K busy kp Φ) c r z l) : TW S I K busy kp Φ c r z l := by
  obtain ⟨f, hf⟩ := tw_collect (S := S) (I := I) (K := K) (busy := busy) (kp := kp) (Φ := Φ)
  exact ⟨.node f, .inr (.inr (.inr (.inl (h.mono fun c r z' l' h' => ⟨_, hf c r z' l' h'⟩))))⟩

theorem tw_notify {c r z l} (h : NStep S (TW S I K busy kp Φ c) c r z l) : TW S I K busy kp Φ c r z l := by
  obtain ⟨f, hf⟩ := tw_collect (S := S) (I := I) (K := K) (busy := busy) (kp := kp) (Φ := Φ)
  exact ⟨.node f, .inr (.inr (.inr (.inr (.inl (h.mono fun r z' l' h' => ⟨_, hf c r z' l' h'⟩)))))⟩

theorem tw_wait {c r z l} (h : WtStep S busy (TW S I K busy kp Φ c) c r z l) : TW S I K busy kp Φ c r z l := by
  obtain ⟨f, hf⟩ := tw_collect (S := S) (I := I) (K := K) (busy := busy) (kp := kp) (Φ := Φ)
  exact ⟨.node f, .inr (.inr (.inr (.inr (.inr (.inl (h.mono fun r z' l' h' => ⟨_, hf c r z' l' h'⟩))))))⟩

theorem tw_enter {r z l} (k : Cls) (hh : ∀ i ∈ r.hold, i < k.ι) (hJ : k.J r.debt z l)
    (h : ∀ d z' l', k.J d z' l' → (∀ i ∈ d, i = k.ι) ∧ TW S I K busy kp Φ (some k) (r.owe d) z' l') : TW S I K busy kp Φ none r z l := by
  obtain ⟨f, hf⟩ := tw_collect (S := S) (I := I) (K := K) (busy := busy) (kp := kp) (Φ := Φ)
  exact ⟨.node f, .inr (.inr (.inr (.inr (.inr (.inr ⟨rfl, k, hh, hJ, fun d z' l' h' => ⟨(h d z' l' h').1, _, hf _ _ z' l' (h d z' l' h').2⟩⟩)))))⟩

theorem fpF_trapped {f : frame} {l : List instr} (h : Trapped l) : fpF f l = [] := by
  obtain ⟨ws, r, -, rfl⟩ := h
  have := fpF_mid (F := f) (rest := r) (allVal_map ws) (i := .TRAP) rfl
  rw [show ws.map val.to_instr ++ .TRAP :: r = ws.map val.to_instr ++ [.TRAP] ++ r by simp, this]
  rfl

theorem tw_trapped {c r} (hm : Mt S r c) : ∀ (n : Nat) {z l}, l.length ≤ n → state.wf z → WfL l → Trapped l → TW S I K busy kp Φ c r z l := by
  intro n
  induction n with
  | zero => intro z l hl _ _ h; obtain ⟨ws, r, -, rfl⟩ := h; simp at hl
  | succ n ih =>
    intro z l hl hz hw h
    obtain ⟨ws, r0, hws, e⟩ := id h
    by_cases hne : ws = [] ∧ r0 = []
    · obtain ⟨rfl, rfl⟩ := hne; subst e; exact tw_trap1 hm
    · refine tw_plain ⟨.inr h, (by rw [fpF_trapped h]; intro x hx; cases hx), ?_, fun z' l' hs => ?_⟩
      · useI I, noHost
        subst e
        exact ⟨z, _, trap_step_exists hz hws (fun v hv => hw v (by simp [hv])) hne⟩
      · useI I, noHost
        have hw' := step_trap_wf hs h
        obtain ⟨rfl, h2, h3, -⟩ := step_trap hs h
        exact ⟨hz, .refl _ _, .inr hm, ih (by omega) hz hw' h2⟩

/-- 스레드가 자기 구간에서 지킬 발자국 -/
def Rt (S : ConcSpec) (kp : Prop) (r : TR S.A U) (c : Option Cls) (S0 : store) : Foot :=
  ⟨KR kp, Mt S r c, S.depth, AccP r.π S0⟩

theorem accP_kr {kp : Prop} {π : Perm} {S0 S1 : store} (h : KR kp S0 S1) {x : Fp} (hx : AccP π S0 x) : AccP π S1 x := by
  cases x with
  | mem a ea n w =>
    cases a <;> cases ea <;> try exact hx
    rcases hx with hx | hx
    · exact .inl fun h' => hx ((h.shr _).1 h')
    · refine .inr fun k h1 h2 h3 => hx k h1 h2 (by rw [← h.len]; exact h3)
  | al ea n => cases ea <;> exact hx
  | _ => exact hx

/-- **순차 WP에서 스레드 증명으로**: 자기 것만 만지는 구간 -/
theorem tw_of_wp {c r} {S0 : store} {z l}
    (h : @WPK I.nd I.fmadd I.fmin I.fmax I.idot I.idotAdd I.iq15mulr I.truncU I.truncS I.swizzle I.laneselect I.rtrunc noHost
      (Rt S kp r c S0) (fun z l => state.wf z ∧ (KR kp S0 («$sof» z) → (sdepth l ≤ S.depth ∨ Mt S r c) → TW S I K busy kp Φ c r z l)) z l)
    (hv : KR kp S0 («$sof» z)) (hd : sdepth l ≤ S.depth ∨ Mt S r c) : TW S I K busy kp Φ c r z l := by
  useI I, noHost
  induction h with
  | done h => exact h.2 hv hd
  | trap ht hz hl h => exact tw_trapped ht _ (Nat.le_refl _) hz hl h
  | @step z l ha hz hl hf hp hk hw ih =>
    refine tw_plain ⟨.inl ha, fun x hx => accP_kr hv (hf x hx), ?_, fun z' l' hs => ?_⟩
    · obtain ⟨z', l', hs, -⟩ := hp; exact ⟨z', l', hs⟩
    · obtain ⟨h1, h2⟩ := hk z' l' hs
      have hv' : KR kp («$sof» z) («$sof» z') := by
        rcases h1 with h1 | h1
        · rw [h1]; exact .refl _ _
        · exact h1
      have hd' : sdepth l' ≤ S.depth ∨ Mt S r c := by
        rcases h2 with h2 | h2
        · exact .inr h2
        · rcases hd with hd | hd
          · exact .inl (Nat.le_trans h2 (Nat.max_le.2 ⟨hd, Nat.le_refl _⟩))
          · exact .inr hd
      exact ⟨by cases hw z' l' hs with | done h => exact h.1 | trap _ h _ _ => exact h | step _ h _ _ _ _ _ => exact h, hv', hd', ih z' l' hs (hv.trans hv') hd'⟩

end

end Jeongbon.Logic.Conc
