import HilbertLogCommutatorCheb
import HilbertWeightConjugation
open Filter Set Finset
open scoped Topology ENNReal InnerProductSpace
namespace HilbertWeightedCutoff
open HilbertWeightConjugation HilbertBoundedDiagonal HilbertLogCommutatorOperator HilbertLogCommutatorCheb ChebyshevCommutator GreenTraceShift GreenSmoothFunctional
set_option maxHeartbeats 1000000

theorem weighted_smooth_bound (α : ℝ) (ha : 1/2≤α) :
    ∃ M>0,∀ b L : ℝ,∀ hL : 0≤L,∀ U : ℝ→ℝ,∀ hU : ContDiffOn ℝ 3 U (Icc 0 4),
    ‖(1+P α b L hL)*smoothOp α ha U*invW α b L hL‖≤
      ‖smoothOp α ha U‖+M*(∑' n,|a U n| *((n:ℝ)+1)^2) := by
  obtain ⟨M,hM,H⟩ := diag_comm_norm_uniform α ha
  refine ⟨M,hM,?_⟩
  intro b L hL U hU
  apply (conjugate_norm _ _ _ (invW_bound α b L hL) (W_inv_eq α b L hL)).trans
  apply add_le_add_left
  apply d_smooth_bound _ _ _ M hM.le _ _ hU
  have E : d (P α b L hL) (GreenChebyshev.X α ha)=
      (1/2:ℝ) • (P α b L hL*greenOp α ha-greenOp α ha*P α b L hL) := by
    unfold d GreenChebyshev.X
    apply ContinuousLinearMap.ext
    intro z
    simp only [ContinuousLinearMap.mul_apply,ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,ContinuousLinearMap.smul_apply,map_sub,map_smul]
    module
  rw [E,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : 0≤(1/2:ℝ))]
  have HH := H (tlog α b L) L hL (tlog_bound α b L hL) (tlog_lipschitz α b L)
  change ‖P α b L hL*greenOp α ha-greenOp α ha*P α b L hL‖≤M at HH
  linarith

#print axioms weighted_smooth_bound
end HilbertWeightedCutoff
