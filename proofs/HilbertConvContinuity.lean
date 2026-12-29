import HilbertSmoothConvolutionDerivative
import Mathlib.MeasureTheory.Integral.DominatedConvergence
open Filter Set MeasureTheory
open scoped Topology ENNReal
namespace HilbertConvContinuity
open HilbertSmoothConvolutionDerivative
set_option maxHeartbeats 1000000

theorem conv_continuous (k z : ℝ→ℝ) (hk : Continuous k) (hz : Integrable z)
    (C : ℝ) (hC : 0≤C) (H : ∀ t,|k t|≤C) : Continuous (conv k z) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  apply tendsto_integral_filter_of_dominated_convergence (l:=𝓝 t) (F:=fun s u=>k (s-u)*z u)
    (f:=fun u=>k (t-u)*z u) (fun u=>C*‖z u‖)
  · exact Eventually.of_forall (fun s=>(hk.comp (by fun_prop : Continuous (fun u:ℝ=>s-u))).aestronglyMeasurable.mul hz.aestronglyMeasurable)
  · exact Eventually.of_forall (fun s=>ae_of_all _ (fun u=>by
      rw [norm_mul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (H _) (norm_nonneg _)))
  · exact hz.norm.const_mul C
  · filter_upwards with u
    exact (((hk.continuousAt (x:=t-u)).tendsto.comp ((continuous_id.sub continuous_const).continuousAt.tendsto)).mul_const (z u))

#print axioms conv_continuous
end HilbertConvContinuity
