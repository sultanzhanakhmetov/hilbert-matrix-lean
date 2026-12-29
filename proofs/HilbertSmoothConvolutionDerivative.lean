import HilbertKWSymmetricBounds
import Mathlib.Analysis.Calculus.ParametricIntegral
open Filter Set MeasureTheory
open scoped Topology ENNReal
namespace HilbertSmoothConvolutionDerivative
open HilbertKernelRegularity HilbertRetainedTail HilbertKWSymmetricBounds
set_option maxHeartbeats 1000000

noncomputable def conv (k z : ℝ→ℝ) (t : ℝ) := ∫ u:ℝ,k (t-u)*z u

theorem conv_derivative (k k1 z : ℝ→ℝ) (hk : Continuous k) (hk1 : Continuous k1)
    (D : ∀ t,HasDerivAt k (k1 t) t)
    (C C1 : ℝ) (hC : 0≤C) (hC1 : 0≤C1)
    (H : ∀ t,|k t|≤C) (H1 : ∀ t,|k1 t|≤C1) (hz : Integrable z) (t : ℝ) :
    HasDerivAt (conv k z) (conv k1 z t) t := by
  let F:=fun t u:ℝ=>k (t-u)*z u
  let F1:=fun t u:ℝ=>k1 (t-u)*z u
  have Hm (t:ℝ) : AEStronglyMeasurable (F t) volume :=
    (hk.comp (by fun_prop : Continuous (fun u:ℝ=>t-u))).aestronglyMeasurable.mul hz.aestronglyMeasurable
  have Hm1 (t:ℝ) : AEStronglyMeasurable (F1 t) volume :=
    (hk1.comp (by fun_prop : Continuous (fun u:ℝ=>t-u))).aestronglyMeasurable.mul hz.aestronglyMeasurable
  have HI : Integrable (F t) := (hz.norm.const_mul C).mono' (Hm t) (ae_of_all _ (fun u=>by
    dsimp [F];simp only [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_right (H _) (abs_nonneg _)))
  have Hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=F) (F':=F1)
    (bound:=fun u=>C1*‖z u‖) (μ:=volume) (ε:=1) (by norm_num) ?_ HI (Hm1 t) ?_ (hz.norm.const_mul C1) ?_).2
  · exact Hd
  · filter_upwards with x
    exact Hm x
  · filter_upwards with u
    intro x hx
    dsimp [F1]
    simp only [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_right (H1 _) (abs_nonneg _)
  · filter_upwards with u
    intro x hx
    have Hx := ((D (x-u)).comp x ((hasDerivAt_id x).sub_const u)).mul_const (z u)
    simpa [F,F1] using Hx

theorem conv_kW_derivative (a : ℝ) (ha : 0<a) (z : ℝ→ℝ) (hz : Integrable z) (m : ℕ) (t : ℝ) :
    HasDerivAt (conv (iteratedDeriv m (kW a)) z)
      (conv (iteratedDeriv (m+1) (kW a)) z t) t := by
  obtain ⟨C,hC,H⟩:=kW_deriv_abs_decay a (1/4) ha (by norm_num) (by norm_num) m
  obtain ⟨D,hD,HD⟩:=kW_deriv_abs_decay a (1/4) ha (by norm_num) (by norm_num) (m+1)
  have hcont : Continuous (iteratedDeriv m (kW a)) := (kW_smooth a m).continuous_iteratedDeriv m (by simp)
  have hcont1 : Continuous (iteratedDeriv (m+1) (kW a)) := (kW_smooth a (m+1)).continuous_iteratedDeriv (m+1) (by simp)
  have Hdiff : Differentiable ℝ (iteratedDeriv m (kW a)) :=
    (kW_smooth a (m+1)).differentiable_iteratedDeriv m (by exact_mod_cast Nat.lt_succ_self m)
  apply conv_derivative _ _ z hcont hcont1 (fun x=>by
    rw [iteratedDeriv_succ]
    exact (Hdiff x).hasDerivAt) C D hC.le hD.le _ _ hz t
  · intro x;exact (H x).trans (mul_le_of_le_one_right hC.le (Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg x])))
  · intro x;exact (HD x).trans (mul_le_of_le_one_right hD.le (Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg x])))

#print axioms conv_derivative
#print axioms conv_kW_derivative
end HilbertSmoothConvolutionDerivative
