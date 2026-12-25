import PerThreadEx.Inv

/-! `digit`가 섀도 스택에 둔 배열을 읽은 값. 메모리를 덜 쓰도록 본문의 증명과 따로 짓는다. -/

namespace PerThreadEx.Fn.digit
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Logic.Conc Jeongbon.Elab Jeongbon.Rules Jeongbon.Lib Jeongbon.Assemble

/-- 배열에 둔 숫자 가운데 `q`번째 -/
theorem val (I : Impl) {S : store} {m : moduleinst} {b n q : Nat} (hlen : (smbytes S m x0).length = 131072) (hb : b + 40 ≤ 131072) (hn : n < 2 ^ 32) (hq : q < 8) :
    sld32 (smemSet (smemSet (smemSet (smemSet (smemSet (smemSet (smemSet (smemSet S m x0 (b + 28) (leb 4 (n / 268435456))) m x0 b (leb 4 (n % 16)))
      m x0 (b + 24) (leb 4 (n / 16777216 % 16))) m x0 (b + 20) (leb 4 (n / 1048576 % 16))) m x0 (b + 16) (leb 4 (n / 65536 % 16)))
      m x0 (b + 12) (leb 4 (n / 4096 % 16))) m x0 (b + 8) (leb 4 (n / 256 % 16))) m x0 (b + 4) (leb 4 (n / 16 % 16))) m x0 (b + q * 4) = n / 16 ^ q % 16 := by
  useI I, noHost
  have ll : ∀ v, (leb 4 v).length = 4 := leb_length 4
  by_cases h7 : q = 7
  · subst h7
    simp (disch := (simp only [len_smemSet', leb_length, hlen]; omega)) only [sld32_set_disj]
    rw [show b + 7 * 4 = b + 28 by omega, sld32_set_same (by omega) (by omega)]
    have : 16 ^ 7 = 268435456 := rfl
    rw [this]; omega
  have h : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp (disch := first | omega | (simp only [len_smemSet', leb_length, hlen]; omega)) only [sld32_set_same', sld32_set_disj]
  all_goals omega

end PerThreadEx.Fn.digit
