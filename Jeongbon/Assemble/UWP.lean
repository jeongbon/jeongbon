import Jeongbon.Assemble.HView
import Jeongbon.Assemble.CompFns
import Jeongbon.Assemble.CompCall

/-!
# 값 변환 프로그램의 WP: 자원 핸들까지 (무신뢰, design.md 8.12.1의 2)

`VWP`는 저장소만 말한다. `UWP`는 여기에 호스트 상태의 그림 `HV`를 더해, 핸들을 주고받는 값 변환도 다룬다.
명세의 단계와 스레드는 나오지 않으므로 성분마다 다시 증명할 것이 없다. `ReactV.lean`이 이것을 `TWP`로 옮긴다.
-/

namespace Jeongbon.Assemble.React
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Rules Jeongbon.Abi Jeongbon.Assemble

/-- `T`: trap해도 되는가. `tk`: 빌린 핸들의 태스크인가 -/
inductive UWP (K : Contracts) (cn : Canon) (T : Prop) (tk : Nat → Prop) {α : Type} (Q : α → HV → store → Prop) : Prog α → HV → store → Prop
  | ret {a V s} : Q a V s → UWP K cn T tk Q (.ret a) V s
  | trap {V s} : T → UWP K cn T tk Q .trap V s
  | read {a p n k V s} : (∀ bs : List byte, bs.length = n → HostAccess s (.memRead a p bs false) s → UWP K cn T tk Q (k (bs.map byteNat)) V s) →
      UWP K cn T tk Q (.read a p n k) V s
  | write {a p bs k V s} : (∀ s', HostAccess s (.memWrite a p (bs.map byte.«%») false) s' → UWP K cn T tk Q k V s') → UWP K cn T tk Q (.write a p bs k) V s
  | size {a k V s} : (∀ n, HostAccess s (.memSize a n) s → UWP K cn T tk Q (k n) V s) → UWP K cn T tk Q (.size a k) V s
  | pick {P k V s} : (∀ n, P n → UWP K cn T tk Q (k n) V s) → UWP K cn T tk Q (.pick P k) V s
  | realloc {o os al ns k V s} (R : Nat → store → Prop) (f : String) : cn.realloc = some f → f ∈ K.names →
      (∀ vs, CarriesAll (let pt : CoreValType := if cn.cx.mem64 then .i64 else .i32; [(pt, o), (pt, os), (pt, al), (pt, ns)]) vs → K.pre f T s vs ∧
        ∀ s' vs', K.post f s vs s' vs' → ∃ r, coreResults vs' = some [r] ∧ r < 2 ^ (if cn.cx.mem64 then 64 else 32) ∧ R r s') →
      (∀ r s', R r s' → UWP K cn T tk Q (k r) V s') → UWP K cn T tk Q (.realloc o os al ns k) V s
  | op {o k V s} (R : Nat → HV → Prop) : V.op T tk o R → (∀ r V', R r V' → UWP K cn T tk Q (k r) V' s) → UWP K cn T tk Q ((handleOp o).bind k) V s

section
variable {K : Contracts} {cn : Canon} {T : Prop} {tk : Nat → Prop} {α β : Type}

theorem UWP.mono {Q Q' : α → HV → store → Prop} (h : ∀ a V s, Q a V s → Q' a V s) {p : Prog α} {V : HV} {s : store} (h1 : UWP K cn T tk Q p V s) : UWP K cn T tk Q' p V s := by
  induction h1 with
  | ret h1 => exact .ret (h _ _ _ h1)
  | trap h1 => exact .trap h1
  | read _ ih => exact .read ih
  | write _ ih => exact .write ih
  | size _ ih => exact .size ih
  | pick _ ih => exact .pick ih
  | realloc R f h1 h2 h3 _ ih => exact .realloc R f h1 h2 h3 ih
  | op R h1 _ ih => exact .op R h1 ih

theorem UWP.bind {p : Prog α} {f : α → Prog β} {Q : β → HV → store → Prop} {V : HV} {s : store}
    (h1 : UWP K cn T tk (fun a V s => UWP K cn T tk Q (f a) V s) p V s) : UWP K cn T tk Q (p.bind f) V s := by
  induction h1 with
  | ret h1 => exact h1
  | trap h1 => exact .trap h1
  | read _ ih => exact .read ih
  | write _ ih => exact .write ih
  | size _ ih => exact .size ih
  | pick _ ih => exact .pick ih
  | realloc R f h1 h2 h3 _ ih => exact .realloc R f h1 h2 h3 ih
  | op R h1 _ ih => rw [prog_assoc]; exact .op R h1 ih

/-- 핸들이 없는 값 변환은 `VWP`로 충분하다 -/
theorem UWP.of {p : Prog α} {Q : α → store → Prop} {V : HV} : ∀ {s : store}, VWP K cn T p Q s → UWP K cn T tk (fun a V' s => V' = V ∧ Q a s) p V s := by
  induction p with
  | ret a => exact fun h => .ret ⟨rfl, h⟩
  | trap => exact fun h => .trap h
  | read a p n k ih => exact fun h => .read fun bs h1 h2 => ih _ (h bs h1 h2)
  | write a p bs k ih => exact fun h => .write fun s' h1 => ih (h s' h1)
  | size a k ih => exact fun h => .size fun n h1 => ih _ (h n h1)
  | pick P k ih => exact fun h => .pick fun n h1 => ih _ (h n h1)
  | realloc o os al ns k ih => exact fun ⟨f, h1, h2, h3⟩ => .realloc (fun r s' => VWP K cn T (k r) Q s') f h1 h2 h3 fun r s' h => ih _ h
  | _ => exact fun h => h.elim

theorem UWP.op' {o : HandleOp} {Q : Nat → HV → store → Prop} {V : HV} {s : store} (h : V.op T tk o fun r V' => Q r V' s) : UWP K cn T tk Q (handleOp o) V s := by
  have := UWP.op (K := K) (cn := cn) (T := T) (tk := tk) (Q := Q) (o := o) (k := .ret) (s := s) (fun r V' => Q r V' s) h fun r V' h => .ret h
  rwa [bind_ret] at this

end
end Jeongbon.Assemble.React
