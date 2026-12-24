import UpperEx.Fn.upper_upper.Deps
import UpperEx.Mem

/-! # `upper`: 버퍼의 앞 `n`바이트를 대문자로 -/

namespace UpperEx
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab Jeongbon.Rules Jeongbon.Tool Jeongbon.Lib

/-- 컴파일러가 만든 셈은 `up`이다 -/
theorem up_eq : ∀ b, b < 256 → ((if (b + 4294967199) % 4294967296 % 256 < 26 then 32 else 0) ^^^ b) % 4294967296 % 256 = up b := by
  have : ∀ h l : Fin 16, ((if (16 * h.val + l.val + 4294967199) % 4294967296 % 256 < 26 then 32 else 0) ^^^ (16 * h.val + l.val)) % 4294967296 % 256 = up (16 * h.val + l.val) := by decide +kernel
  intro b h
  have := this ⟨b / 16, by omega⟩ ⟨b % 16, by omega⟩
  rwa [show 16 * (b / 16) + b % 16 = b by omega] at this

jb_fn UpperEx.Fn.upper_upper (n : Nat)
  requires args = [i32c n] ∧ S.FUNCS = fs ∧ Mem m S ∧ 0 < n ∧ n ≤ 1024
  ensures vs = [] ∧ S'.FUNCS = fs ∧ Mem m S' ∧ txt S' m 1048576 n = (txt S m 1048576 n).map up
  by
    unfold Mem at *
    jb_split
    jb_loop 0 (X : store) (i t : Nat)
      locals [i32c n, i32c i, i32c t]
      invariant i < n ∧ t < 2 ^ 32 ∧ X.FUNCS = S.FUNCS ∧ sgval X m x0 = some (i32c 1048576) ∧ mlen X m = 1114112 ∧
        txt X m 1048576 n = ((txt S m 1048576 n).take i).map up ++ (txt S m 1048576 n).drop i
      decreasing n - i
    wpe_run
    · exact Nat.lt_of_lt_of_le (sld1_bw (by assumption) _) (by decide)
    · exact txt_map_step (by simp) _post5 (by omega) (by assumption) (by wpe_mem) (up_eq _ (sld1_bw (by assumption) _))
    · exact _post2.trans (by assumption)
    · exact txt_map_last (by simp) _post5 (by omega) (by assumption) (by wpe_mem) (up_eq _ (sld1_bw (by assumption) _))

end UpperEx
