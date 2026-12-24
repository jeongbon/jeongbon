import Jeongbon.Logic.Decomp
import Jeongbon.Trusted.Wasm.Sem

/-!
# 메모리 발자국 (무신뢰, design.md 8.6 "가상 저장소")

`fpF F l`: 명령 목록 `l`의 redex가 건드리는 선형 메모리 범위. 동시 실행에서 스레드가 자기 것만
만지는지 따지는 데 쓴다. 범위를 아직 정하지 않은 메모리 명령은 `wild`다.
새 메모리 명령을 지원하려면 `fpP`에 줄을 더하고 `Local.lean`의 자동 증명을 다시 돌린다.
-/

namespace Jeongbon.Logic
open Jeongbon.Wasm

inductive Fp where
  /-- 메모리 주소 `a`의 `ea`부터 `n`바이트, 쓰는가 -/
  | mem (a ea : Option Nat) (n : Nat) (w : Bool)
  | wild
  /-- 원자 접근의 주소 정렬 (안 맞으면 trap이라 바이트를 만지지 않는다) -/
  | al (ea : Option Nat) (n : Nat)
  /-- 비교-교환의 기대 바이트 (읽은 바이트가 이것이 아니면 쓰지 않는다) -/
  | cx (exp : Option (List byte))

/-- 프레임에서 메모리 색인이 가리키는 주소 -/
def maddr (F : frame) (x : memidx) : Option Nat := F.MODULE.MEMS[uNval x]?

/-- redex 명령(블록 문맥 아님)의 발자국. `vs`는 앞선 값들. 읽고 쓰는 명령은 둘 다 적는다. -/
def fpP (F : frame) (vs : List instr) : instr → List Fp
  | .LOAD t lo x ao => [.mem (maddr F x) (effAddr vs 0 ao) (loadN t lo / 8) false]
  | .STORE t so x ao => [.mem (maddr F x) (effAddr vs 1 ao) (storeN t so / 8) true]
  | .«ATOMIC.LOAD» t so x ao => [.mem (maddr F x) (effAddr vs 0 ao) («$atomsize» (Inn.to_numtype t) so / 8) false, .al (effAddr vs 0 ao) («$atomsize» (Inn.to_numtype t) so / 8)]
  | .«ATOMIC.STORE» t so x ao => [.mem (maddr F x) (effAddr vs 1 ao) («$atomsize» (Inn.to_numtype t) so / 8) true, .al (effAddr vs 1 ao) («$atomsize» (Inn.to_numtype t) so / 8)]
  | .«ATOMIC.RMW» t so _ x ao => [.mem (maddr F x) (effAddr vs 1 ao) («$atomsize» (Inn.to_numtype t) so / 8) false, .mem (maddr F x) (effAddr vs 1 ao) («$atomsize» (Inn.to_numtype t) so / 8) true, .al (effAddr vs 1 ao) («$atomsize» (Inn.to_numtype t) so / 8)]
  | .«ATOMIC.CMPXCHG» t so x ao => [.mem (maddr F x) (effAddr vs 2 ao) («$atomsize» (Inn.to_numtype t) so / 8) false, .mem (maddr F x) (effAddr vs 2 ao) («$atomsize» (Inn.to_numtype t) so / 8) true, .al (effAddr vs 2 ao) («$atomsize» (Inn.to_numtype t) so / 8),
      .cx (((vs.reverse[1]?).bind constNat).map fun c2 =>
        «$ibytes_» («$atomsize» (Inn.to_numtype t) so) («$wrap__» («$size» (Inn.to_numtype t)) («$atomsize» (Inn.to_numtype t) so) (uN.«%» c2)))]
  | .VLOAD .. | .VLOAD_LANE .. | .VSTORE .. | .VSTORE_LANE .. | .«MEMORY.GROW» _
  | .«MEMORY.ATOMIC.NOTIFY» .. | .«MEMORY.ATOMIC.WAIT» .. => [.wild]
  | _ => []

/-- redex와 그 자리의 프레임, 같은 층의 앞선 값들 (`focus`는 바깥 층의 값들도 모은다) -/
def foc (F : frame) (acc : List instr) : List instr → Option (frame × List instr × instr)
  | [] => none
  | i :: r =>
    if isValI i then foc F (acc ++ [i]) r else
    match i with
    | .«LABEL_%{%}%» n c b => some ((foc F [] b).getD (F, acc, .«LABEL_%{%}%» n c b))
    | .«HANDLER_%{%}%» n c b => some ((foc F [] b).getD (F, acc, .«HANDLER_%{%}%» n c b))
    | .«FRAME_%{%}%» n f b => some ((foc f [] b).getD (F, acc, .«FRAME_%{%}%» n f b))
    | i => some (F, acc, i)

/-- 명령 목록의 redex가 건드리는 메모리 -/
def fpF (F : frame) (l : List instr) : List Fp :=
  match foc F [] l with
  | some (g, vs, i) => fpP g vs i
  | none => []

/-- 값들 뒤 명령 하나의 발자국: 블록 문맥이면 몸체의 redex -/
def fpI (F : frame) (vs : List instr) : instr → List Fp
  | .«LABEL_%{%}%» _ _ b => fpF F b
  | .«HANDLER_%{%}%» _ _ b => fpF F b
  | .«FRAME_%{%}%» _ f b => fpF f b
  | i => fpP F vs i

theorem instrVal_none {i : instr} (h : isValI i = false) : instrVal? i = none := by
  cases i <;> simp [instrVal?, isValI] at h ⊢

theorem instrVal_some {i : instr} (h : isValI i = true) : ∃ v, instrVal? i = some v := by
  cases i <;> simp [instrVal?, isValI] at h ⊢

theorem foc_vals {F : frame} {V : List instr} (hV : AllVal V) (acc l : List instr) :
    foc F acc (V ++ l) = foc F (acc ++ V) l := by
  induction V generalizing acc with
  | nil => simp
  | cons v V ih =>
    have hv : isValI v = true := hV v (by simp)
    rw [List.cons_append, foc, ite_eq_left hv, ih (fun x hx => hV x (by simp [hx]))]
    · simp
    all_goals (intros; subst_vars; simp [isValI] at hv)

theorem foc_allVal {F : frame} {V : List instr} (hV : AllVal V) (acc : List instr) : foc F acc V = none := by
  have := foc_vals (F := F) hV acc []
  rw [List.append_nil] at this; rw [this]; simp [foc]

theorem fpF_allVal {F : frame} {l : List instr} (h : AllVal l) : fpF F l = [] := by
  simp [fpF, foc_allVal h]

/-- 값들 뒤 명령 하나, 그 뒤 나머지의 발자국 -/
theorem fpF_mid {F : frame} {V rest : List instr} {i : instr} (hV : AllVal V) (hi : isValI i = false) :
    fpF F (V ++ [i] ++ rest) = fpI F V i := by
  rw [fpF, List.append_assoc, foc_vals hV, List.nil_append, List.singleton_append]
  cases i <;> simp only [foc, hi, fpI, Bool.false_eq_true, ite_false] <;> first
    | rfl
    | (rename_i n c b; simp only [fpF]; rcases foc F [] b with _ | ⟨_, _, _⟩ <;> rfl)
    | (rename_i n c b; simp only [fpF]; rcases foc c [] b with _ | ⟨_, _, _⟩ <;> rfl)
    | (simp [isValI] at hi)

theorem fpF_mid' {F : frame} {V rest : List instr} {i : instr} (hV : AllVal V) (hi : isValI i = false) :
    fpF F (V ++ i :: rest) = fpI F V i := by
  have := fpF_mid (F := F) (rest := rest) hV hi; simpa using this

theorem fpF_app {F : frame} {A B : List instr} (h : HasNV A) : fpF F (A ++ B) = fpF F A := by
  obtain ⟨V, i, r, rfl, hV, hi⟩ := h
  rw [fpF_mid' hV hi, List.append_assoc, List.cons_append, fpF_mid' hV hi]

/-- 앞 값들은 발자국을 바꾸지 않는다: 문맥 밖의 값들은 피연산자가 충분하면 쓰이지 않는다. 여기서는 redex가
같다는 것만 말한다. -/
theorem foc_ctx {F : frame} {V A B : List instr} (hV : AllVal V) (h : HasNV A) :
    ∃ g vs i, foc F [] A = some (g, vs, i) ∧
      (foc F [] (V ++ (A ++ B)) = some (g, vs, i) ∨ foc F [] (V ++ (A ++ B)) = some (g, V ++ vs, i)) := by
  obtain ⟨W, i, r, rfl, hW, hi⟩ := h
  rw [foc_vals hW, foc_vals hV, List.append_assoc, foc_vals hW, List.cons_append]
  cases i <;> simp only [List.nil_append, foc, hi, Bool.false_eq_true, ite_false] <;> first
    | exact ⟨_, _, _, rfl, .inr rfl⟩
    | (rename_i n c b
       cases h : foc F [] b with
       | none => exact ⟨_, _, _, rfl, .inr rfl⟩
       | some p => exact ⟨_, _, _, rfl, .inl rfl⟩)
    | (rename_i n c b
       cases h : foc c [] b with
       | none => exact ⟨_, _, _, rfl, .inr rfl⟩
       | some p => exact ⟨_, _, _, rfl, .inl rfl⟩)
    | (simp [isValI] at hi)

theorem uNval_uval {N : Nat} (i : uN N) : uNval i = uval i := by cases i; rfl

theorem effAddr_1 {V : List instr} {ao : memarg} {n : Nat}
    (h : V.drop (V.length - 1) = [.CONST .I32 (uN.«%» n)]) : effAddr V 0 ao = some (n + uval ao.OFFSET) := by
  have e : V = V.take (V.length - 1) ++ [.CONST .I32 (uN.«%» n)] := by rw [← h]; exact (List.take_append_drop _ _).symm
  rw [e]; simp [effAddr, constNat, numNat, uNval, ← uNval_uval]

theorem effAddr_2 {V : List instr} {ao : memarg} {n : Nat} {i : instr}
    (h : V.drop (V.length - 2) = [.CONST .I32 (uN.«%» n), i]) : effAddr V 1 ao = some (n + uval ao.OFFSET) := by
  have e : V = V.take (V.length - 2) ++ [.CONST .I32 (uN.«%» n), i] := by rw [← h]; exact (List.take_append_drop _ _).symm
  rw [e]; simp [effAddr, constNat, numNat, uNval, ← uNval_uval]

theorem effAddr_1' (V : List instr) (ao : memarg) (n : Nat) :
    effAddr (V ++ [.CONST .I32 (uN.«%» n)]) 0 ao = some (n + uval ao.OFFSET) := effAddr_1 (by simp)

theorem effAddr_2' (V : List instr) (ao : memarg) (n : Nat) (i : instr) :
    effAddr (V ++ [.CONST .I32 (uN.«%» n), i]) 1 ao = some (n + uval ao.OFFSET) := effAddr_2 (i := i) (by simp)

/-- 발자국이 비었음을 계산으로 보인다 (메모리를 만지지 않는 redex) -/
macro "fp_none" : tactic => `(tactic| first
  | exact fun _ h => absurd h List.not_mem_nil
  | (intro x h
     simp [fpI, fpF, foc_vals (allVal_map _), foc_allVal (allVal_map _), foc, isValI, fpP] at h; done))

end Jeongbon.Logic
