import HilbertLogCommutatorSquareOperator
import HilbertLogCommutatorCheb
import HilbertChebSecondSeries
import FourierC5
open Filter Set Finset
open scoped Topology ENNReal InnerProductSpace
namespace HilbertLogCommutatorSquareCheb
open HilbertLogCommutatorOperator HilbertLogCommutatorSquareOperator HilbertBoundedDiagonal
  HilbertLogCommutatorCheb ChebyshevCommutator GreenChebyshev GreenSmoothFunctional GreenTraceShift
  HilbertChebSecondSeries
set_option maxHeartbeats 1500000
local instance : Nontrivial Seq := ⟨⟨GreenTraceShift.w 0,0,by
  intro H
  have HH := congrArg (fun x : Seq => x 0) H
  simpa [GreenTraceShift.w_apply] using HH⟩⟩
theorem dX_eq (α:ℝ) (ha:1/2≤α) (P:Seq→L[ℝ] Seq) :
    d P (X α ha)=(1/2:ℝ) • d P (greenOp α ha) := by
  unfold d X
  apply ContinuousLinearMap.ext
  intro z
  simp only [ContinuousLinearMap.mul_apply,ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,ContinuousLinearMap.smul_apply,map_sub,map_smul]
  module

theorem d_smul (P A:Seq→L[ℝ] Seq) (c:ℝ) : d P (c • A)=c • d P A := by
  unfold d
  apply ContinuousLinearMap.ext
  intro z
  simp only [ContinuousLinearMap.mul_apply,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,map_smul,smul_sub]

theorem diag_dX_bounds (α:ℝ) (ha:1/2≤α) :
    ∃ M>0,∀ f:ℕ→ℝ,∀ L:ℝ,∀ hL:0≤L,∀ hf:∀ j,|f j|≤L,
    (∀ i j,|f i-f j|≤|Real.log (CenteredGreenTail.X α i)-Real.log (CenteredGreenTail.X α j)|) →
    let P:=diagOp f L hL hf
    ‖d P (X α ha)‖≤M ∧ ‖d P (d P (X α ha))‖≤M := by
  obtain ⟨M1,hM1,F1⟩:=diag_comm_norm_uniform α ha
  obtain ⟨M2,hM2,F2⟩:=diag_comm2_norm_uniform α ha
  refine ⟨M1+M2,by positivity,?_⟩
  intro f L hL hf hlip
  dsimp only
  let P:=diagOp f L hL hf
  have H1:=F1 f L hL hf hlip
  have H2:=F2 f L hL hf hlip
  change ‖d P (greenOp α ha)‖≤M1 at H1
  change ‖d P (d P (greenOp α ha))‖≤M2 at H2
  change ‖d P (X α ha)‖≤M1+M2 ∧ ‖d P (d P (X α ha))‖≤M1+M2
  rw [dX_eq,d_smul,norm_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : 0≤(1/2:ℝ))]
  constructor <;> linarith

theorem d2_smooth_bound (α:ℝ) (ha:1/2≤α) (P:Seq→L[ℝ] Seq)
    (M:ℝ) (hM:0≤M) (H1:‖d P (X α ha)‖≤M) (H2:‖d P (d P (X α ha))‖≤M)
    (U:ℝ→ℝ) (hU:Summable (fun n=> |a U n| *((n:ℝ)+1)^4)) :
    ‖d P (d P (smoothOp α ha U))‖≤(4*M^2+3*M)*(∑' n,|a U n| *((n:ℝ)+1)^4) := by
  unfold smoothOp GreenChebyshev.chebOp
  exact d2_series (X α ha) P (T_norm_bound α ha) (U_norm_bound α ha) (a0 U) (a U) hU M hM H1 H2

#print axioms dX_eq
#print axioms d_smul
#print axioms diag_dX_bounds
#print axioms d2_smooth_bound
end HilbertLogCommutatorSquareCheb
