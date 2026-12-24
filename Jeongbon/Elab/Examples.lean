import Jeongbon.Elab.Tactic

/-! # 엘라보레이터 예제: `wp_go`가 구체 프로그램의 WP를 끝까지 증명한다. -/
open Jeongbon.Wasm Jeongbon.Logic Jeongbon.Elab

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]

example (z : state) (hz : state.wf z) :
    WP (fun _ l => l = [.CONST .I32 (uN.«%» 3)]) z
      [.CONST .I32 (uN.«%» 1), .CONST .I32 (uN.«%» 2), .BINOP .I32 binop_.inst0.ADD] := by
  wp_go
end

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]

example (z : state) (hz : state.wf z) :
    WP (fun _ l => l = [.CONST .I32 (uN.«%» 3)]) z
      [.BLOCK (._RESULT (some .I32)) [.CONST .I32 (uN.«%» 1), .CONST .I32 (uN.«%» 2),
        .BINOP .I32 binop_.inst0.ADD, .BR (uN.«%» 0), .UNREACHABLE]] := by
  wp_go
end

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]

/-- 루프 안에서 바깥 블록으로 빠져나간다. -/
example (z : state) (hz : state.wf z) :
    WP (fun _ l => l = []) z
      [.BLOCK (._RESULT none) [.LOOP (._RESULT none) [.NOP, .BR (uN.«%» 1)]]] := by
  wp_go

/-- 블록 안의 trap은 밖으로 퍼진다. -/
example (z : state) (hz : state.wf z) :
    WP (fun _ l => l = [.CONST .I32 (uN.«%» 7), .TRAP]) z
      [.CONST .I32 (uN.«%» 7), .BLOCK (._RESULT none) [.UNREACHABLE, .NOP]] := by
  wp_go

example (z : state) (hz : state.wf z) :
    WP (fun _ l => l = []) z [.CONST .I32 (uN.«%» 5), .DROP] := by
  wp_go
end

section
variable [«$ND.Impl»] [«$R_fmadd.Impl»] [«$R_fmin.Impl»] [«$R_fmax.Impl»] [«$R_idot.Impl»]
  [«$R_idot_add.Impl»] [«$R_iq15mulr.Impl»] [«$R_trunc_u.Impl»] [«$R_trunc_s.Impl»]
  [«$R_swizzle.Impl»] [«$R_laneselect.Impl»] [«$relaxed_trunc_R».Impl] [«$hostcall.Impl»]

/-- 조건이 기호인 `br_if`: 두 갈래가 모두 사후조건에 닿는다. -/
example (z : state) (hz : state.wf z) (c : Nat) (hc : c < 2^32) :
    WP (fun _ l => l = [] ∨ l = [.CONST .I32 (uN.«%» 1)]) z
      [.BLOCK (._RESULT none) [.CONST .I32 (uN.«%» c), .BR_IF (uN.«%» 0),
        .CONST .I32 (uN.«%» 1), .DROP]] := by
  wp_go

/-- 절단점 규칙: 같은 자리로 돌아오면 귀납 가정으로 닫는다(여기서는 첫 바퀴에서 끝나는 경우). -/
example (z : state) (hz : state.wf z) :
    WP (fun _ l => l = []) z [.BLOCK (._RESULT none) [.LOOP (._RESULT none) [.BR (uN.«%» 1)]]] := by
  refine wp_cut (P := fun z' (_ : List instr) => state.wf z') (G := fun _ _ =>
    [.BLOCK (._RESULT none) [.LOOP (._RESULT none) [.BR (uN.«%» 1)]]]) (fun _ _ => 0) ?_ z [] hz
  intro z W hP ih
  wp_go
end
