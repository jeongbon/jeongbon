import Jeongbon.Valid.ModSplit
import Jeongbon.Decode.Module

/-! # 함수 단위 분할의 조립 정리

모듈 하나를 여러 선언으로 나눠 커널에 보인다(`Jeongbon/Tool/Split.lean`이 선언을 만든다).
- 함수마다: 코드 항목의 디코드 `pcodeS F kᵢ = some (cᵢ, [])`, 판정 `fchk FC dtᵢ fᵢ = true`.
- 모듈 하나: 코드 섹션을 바이트 비교로만 확인하는 디코드(`pmoduleQ`)와 함수 판정을 가정으로 받는 판정(`sol_Module_okF`).
아래 정리가 이것들을 원래 디코더와 `Module_ok`로 묶는다.
-/

namespace Jeongbon.Tool
open Jeongbon.Wasm Jeongbon.Decode Jeongbon.Valid

/-- 코드 항목마다의 디코드 결과 -/
inductive ChunksOk (f : Nat) : List (List Nat) → List code → Prop
  | nil : ChunksOk f [] []
  | cons {k : List Nat} {c : code} {ks : List (List Nat)} {cs : List code} :
      pcodeS f k = some (c, []) → ChunksOk f ks cs → ChunksOk f (k :: ks) (c :: cs)

theorem prep_chunks {f : Nat} : ∀ {ks : List (List Nat)} {cs : List code},
    ChunksOk f ks cs →
    prep (fun f => pcodeS f) f ks.length ks.flatten = some (cs, [])
  | [], [], .nil => rfl
  | k :: ks, c :: cs, .cons h t => by
    simp only [List.length_cons, List.flatten_cons, prep, pcodeS_ext h, prep_chunks t]

theorem plist_chunks {f n : Nat} {hdr : List Nat} {ks : List (List Nat)} {cs : List code}
    (hh : pu32 f hdr = some (.«%» n, [])) (hn : ks.length = n)
    (hk : ChunksOk f ks cs) :
    plist (fun f => pcodeS f) f (hdr ++ ks.flatten) = some (cs, []) := by
  have hu := puN_ext f 32 hdr _ [] ks.flatten hh
  simp only [List.nil_append] at hu
  simp only [plist, pu32, hu]
  subst hn
  exact prep_chunks hk

/-- 조립: 모듈 쪽 두 계산과 함수마다의 결과에서 디코드와 `Module_ok`를 얻는다. -/
theorem split_ok {b SEC : List Nat} {CS : List code} {M : module} {FC : context} {DT : List deftype}
    {MT : moduletype}
    (hdec : pmoduleQ chkData (fun _ s => if s = SEC then some (CS, []) else none) (b.length + 1) b = some (M, []))
    (hsec : plist (fun f => pcodeS f) (b.length + 1) SEC = some (CS, []))
    (hF : FuncsOk FC DT (modFuncs M))
    (hv : solV (sol_Module_okF FC DT M hF) = some MT) :
    decodeModule b = some M ∧ Module_ok M MT := by
  refine ⟨?_, checkF_sound hv⟩
  have h : pmoduleS (b.length + 1) b = some (M, []) := by
    unfold pmoduleS
    refine pmoduleQ_mono (fun s v hs => ?_) hdec
    by_cases e : s = SEC
    · subst e; simp only [if_true] at hs; rw [hsec, hs]
    · simp [e] at hs
  simp only [decodeModule, h]

end Jeongbon.Tool
