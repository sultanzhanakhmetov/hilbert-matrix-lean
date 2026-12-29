import HilbertLogCommutatorOperator
import GreenSmoothFunctional
import HilbertChebSeriesCommutator
open Filter Set Finset
open scoped Topology ENNReal InnerProductSpace
namespace HilbertLogCommutatorCheb
open HilbertLogCommutatorOperator ChebyshevDifference ChebyshevCommutator GreenChebyshev GreenSmoothFunctional GreenTraceShift
set_option maxHeartbeats 1000000

theorem dX_norm (α : ℝ) (ha : 1/2≤α) :
    ∃ M>0,∀ L (hL : 0≤L), ‖d (D α L ha hL) (X α ha)‖≤M := by
  obtain ⟨M,hM,H⟩ := comm_norm_uniform α ha
  refine ⟨M, hM,?_⟩
  intro L hL
  have E : d (D α L ha hL) (X α ha) = (1/2:ℝ) • HilbertLogCommutatorOperator.comm α L ha hL := by
    unfold d X HilbertLogCommutatorOperator.comm
    apply ContinuousLinearMap.ext
    intro z
    simp only [ContinuousLinearMap.mul_apply,ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,ContinuousLinearMap.smul_apply,map_sub,map_smul]
    module
  rw [E,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : 0≤(1/2:ℝ))]
  linarith [H L hL]

local instance : Nontrivial Seq := ⟨⟨GreenTraceShift.w 0,0,by
  intro H
  have HH := congrArg (fun x : Seq => x 0) H
  simpa [GreenTraceShift.w_apply] using HH⟩⟩

theorem d_T_norm (α : ℝ) (ha : 1/2≤α) (p : Seq→L[ℝ] Seq)
    (n : ℕ) : ‖d p (T (X α ha) (n+1))‖≤((n:ℝ)+1)^2*‖d p (X α ha)‖ :=
  HilbertChebOperatorBound.d_T_norm (X α ha) p (T_norm_bound α ha) (U_norm_bound α ha) n

theorem d_smooth_bound (α : ℝ) (ha : 1/2≤α) (p : Seq→L[ℝ] Seq)
    (M : ℝ) (hM : 0≤M) (hbound : ‖d p (X α ha)‖≤M)
    (U : ℝ→ℝ) (hU : ContDiffOn ℝ 3 U (Icc 0 4)) :
    ‖d p (smoothOp α ha U)‖≤M*(∑' n, |a U n| *((n:ℝ)+1)^2) := by
  unfold smoothOp chebOp
  exact HilbertChebSeriesCommutator.commutation_bound (X α ha) p (T_norm_bound α ha)
    (U_norm_bound α ha) (a0 U) (a U) (a_weighted U hU) M hM hbound

theorem d_smooth_norm (α : ℝ) (ha : 1/2≤α) :
    ∃ M>0,∀ L (hL : 0≤L) (U : ℝ→ℝ) (hU : ContDiffOn ℝ 3 U (Icc 0 4)),
      ‖d (D α L ha hL) (smoothOp α ha U)‖≤
      M*(∑' n, |a U n| *((n:ℝ)+1)^2) := by
  obtain ⟨M,hM,H⟩ := dX_norm α ha
  exact ⟨M,hM,fun L hL U hU=>d_smooth_bound α ha _ M hM.le (H L hL) U hU⟩

#print axioms d_T_norm
#print axioms d_smooth_bound
#print axioms d_smooth_norm
end HilbertLogCommutatorCheb
