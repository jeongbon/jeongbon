import Jeongbon.Trusted.Wasm.Spec
import Jeongbon.Valid.Deq

/-! # 모양 생성자 (손으로 씀, 무신뢰, design.md 8.2 검사기 설계 2)

`ishape.«%».ok?`는 유한 열거 `Jnn` 위의 고전적 `∃`를, `bshape.«%».ok?`는 같음 판정이 없는
`lanetype`의 고전적 `decide`를 쓴다. 명령 생성자 `VEXTRACT_LANE`/`VSHUFFLE`의 `ok?`도 같음 판정이 없던
타입(`Option sx`, `lanetype`, `dim`)의 `decide`를 쓴다: 본문을 그대로 두고 `Deq`의 판정으로 다시 만든다. 커널이 계산하지 못하므로 레인 타입에 대한 `match`로 쓰고
같음을 보인다.
-/

namespace Jeongbon.Decode
open Jeongbon.Wasm

def ishapeOk (s : shape) : Option ishape :=
  match «$lanetype» s with
  | .I32 | .I64 | .I8 | .I16 => some (.«%» s)
  | _ => none

def bshapeOk (s : shape) : Option bshape :=
  match «$lanetype» s with
  | .I8 => some (.«%» s)
  | _ => none

theorem ishape_ok_eq (s : shape) : ishape.«%».ok? s = ishapeOk s := by
  unfold ishape.«%».ok? ishapeOk
  cases h : «$lanetype» s
  · exact if_pos ⟨.I32, by simp [Jnn.to_lanetype]⟩
  · exact if_pos ⟨.I64, by simp [Jnn.to_lanetype]⟩
  · exact if_neg (by rintro ⟨j, hj⟩; cases j <;> simp [Jnn.to_lanetype] at hj)
  · exact if_neg (by rintro ⟨j, hj⟩; cases j <;> simp [Jnn.to_lanetype] at hj)
  · exact if_pos ⟨.I8, by simp [Jnn.to_lanetype]⟩
  · exact if_pos ⟨.I16, by simp [Jnn.to_lanetype]⟩

theorem bshape_ok_eq (s : shape) : bshape.«%».ok? s = bshapeOk s := by
  unfold bshape.«%».ok? bshapeOk
  cases h : «$lanetype» s <;> simp

def vextractOk (shape' : shape) («sx?» : Option (sx)) (laneidx' : laneidx) : Option (instr) :=
  if ((decide (decide («sx?» ≠ none) = decide («$lanetype» (shape') ≠ numtype.to_lanetype («$lunpack» («$lanetype» (shape')))))) = true) then some (@instr.VEXTRACT_LANE (shape') («sx?») (laneidx')) else none

theorem vextract_ok_eq (s : shape) (x : Option sx) (l : laneidx) :
    instr.VEXTRACT_LANE.ok? s x l = vextractOk s x l := by
  unfold instr.VEXTRACT_LANE.ok? vextractOk
  congr

def vshuffleOk (bshape' : bshape) («laneidx*» : List (laneidx)) : Option (instr) :=
  if ((((@dim.«%».ok? (List.length («laneidx*»)))) >>= fun _ => some (decide (@dim.«%» (List.length («laneidx*»)) = «$dim» (((match bshape' with | bshape.«%» x0 => x0)))))) = some true) then some (@instr.VSHUFFLE (bshape') («laneidx*»)) else none

theorem vshuffle_ok_eq (b : bshape) (ls : List laneidx) : instr.VSHUFFLE.ok? b ls = vshuffleOk b ls := by
  unfold instr.VSHUFFLE.ok? vshuffleOk
  congr
  funext _
  congr

end Jeongbon.Decode
