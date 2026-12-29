import WeightedConvolution
import HilbertKernelRegularity
open Filter Set MeasureTheory
open scoped Topology ENNReal InnerProductSpace Convolution
namespace HilbertWeightedKernelPoint
open WeightedConvolution OneSidedConvolution
set_option maxHeartbeats 1000000

/-- Cauchy–Schwarz with exponential weights, for a zero-extended
half-line input. The kernel may be any of the ordinary one-sided derivatives. -/
theorem pointwise_bound (k z : ℝ→ℝ) (δ : ℝ) (hδ : 0≤δ)
    (hk : MemLp k 2 volume) (hz : MemLp z 2 volume)
    (K : MemLp (fun x=>Real.exp (δ*|x|)*|k x|) 2 volume)
    (Z : MemLp (fun x=>Real.exp (δ*x)*|z x|) 2 volume)
    (t : ℝ) :
    Real.exp (δ*t)*|conv k z t|≤
       ‖K.toLp (fun x=>Real.exp (δ*|x|)*|k x|)‖*‖Z.toLp (fun x=>Real.exp (δ*x)*|z x|)‖ := by
  let Kf:=fun x:ℝ=>Real.exp (δ*|x|)*|k x|
  let Zf:=fun x:ℝ=>Real.exp (δ*x)*|z x|
  have HI := conv_integrand Kf Zf K Z t
  have H : Real.exp (δ*t)*|conv k z t|≤conv Kf Zf t := by
    rw [conv_apply,conv_apply,← Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (Real.exp_nonneg _)).trans ?_
    -- compare the integral of the weighted absolute integrand
    rw [← integral_const_mul]
    apply integral_mono_of_nonneg (ae_of_all _ (fun _=>by positivity)) HI
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_mul]
    dsimp [Kf,Zf]
    have Hexp : Real.exp (δ*t)≤Real.exp (δ*|x|)*Real.exp (δ*(t-x)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left (le_abs_self x) hδ])
    calc
      _ ≤ (Real.exp (δ*|x|)*Real.exp (δ*(t-x)))*(|k x| *|z (t-x)|) :=
        mul_le_mul_of_nonneg_right Hexp (by positivity)
      _ = _ := by ring
  refine H.trans ?_
  have H' := conv_L2_bound Kf Zf K Z t
  exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using H')

#print axioms pointwise_bound
end HilbertWeightedKernelPoint
