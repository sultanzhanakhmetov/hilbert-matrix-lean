import HilbertKWSymmetricBounds
import HilbertOddKernel
open Filter Set MeasureTheory
open scoped Topology ENNReal
namespace HilbertKWDerivativeOdd
open HilbertKernelRegularity HilbertKWSymmetricBounds
set_option maxHeartbeats 1000000

theorem derivative_odd (a:ℝ) (ha:0<a) (t:ℝ) : deriv (HilbertRetainedTail.kW a) (-t)= -deriv (HilbertRetainedTail.kW a) t := by
  have E : (fun x:ℝ=>HilbertRetainedTail.kW a (-x))=HilbertRetainedTail.kW a := funext (fun x=>kW_even a x ha)
  have D := congrArg (fun f:ℝ→ℝ=>iteratedDeriv 1 f t) E
  change iteratedDeriv 1 (fun x=>HilbertRetainedTail.kW a (-x)) t=iteratedDeriv 1 (HilbertRetainedTail.kW a) t at D
  rw [iteratedDeriv_comp_neg] at D
  simp only [pow_one,smul_eq_mul,iteratedDeriv_succ,iteratedDeriv_zero] at D
  linarith

theorem derivative_bound (a:ℝ) (ha:0<a) : ∃ C>0,∀ t,|deriv (HilbertRetainedTail.kW a) t|≤C := by
  obtain ⟨C,hC,H⟩:=kW_deriv_abs_decay a (1/4) ha (by norm_num) (by norm_num) 1
  refine ⟨C,hC,?_⟩
  intro t
  have Ht:=H t
  simp only [iteratedDeriv_succ,iteratedDeriv_zero] at Ht
  exact Ht.trans (mul_le_of_le_one_right hC.le (Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg t])))

theorem kw_derivative_pair (a:ℝ) (ha:0<a) (p:ℝ→ℝ) (hp:Continuous p)
    (hpi:IntegrableOn p (Ici 0)) :
    (∫ t in Ici (0:ℝ),(∫ u in Ici (0:ℝ),deriv (HilbertRetainedTail.kW a) (t-u)*p u)*p t)=0 := by
  obtain ⟨C,hC,HC⟩:=derivative_bound a ha
  have hK : Continuous (deriv (HilbertRetainedTail.kW a)) := (kW_smooth a 2).differentiable_deriv_two.continuous
  exact HilbertOddKernel.odd_pair _ p C hC.le hK.measurable (derivative_odd a ha) HC hp.measurable hpi

#print axioms derivative_odd
#print axioms derivative_bound
#print axioms kw_derivative_pair
end HilbertKWDerivativeOdd
