import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic
open Filter Set MeasureTheory
open scoped Topology Interval
namespace HilbertGreenConvolutionDeriv
set_option maxHeartbeats 1000000

noncomputable def A (z : ℝ→ℝ) (t : ℝ) := Real.exp (-t/2)*(∫ u:ℝ in (0:ℝ)..t,Real.exp (u/2)*z u)
noncomputable def B (z : ℝ→ℝ) (b t : ℝ) := Real.exp (t/2)*(b-∫ u:ℝ in (0:ℝ)..t,Real.exp (-u/2)*z u)
noncomputable def G (z : ℝ→ℝ) (b t : ℝ) := A z t+B z b t
noncomputable def G1 (z : ℝ→ℝ) (b t : ℝ) := (-1/2:ℝ)*A z t+(1/2:ℝ)*B z b t

theorem A_deriv (z : ℝ→ℝ) (hz : Continuous z) (t : ℝ) :
    HasDerivAt (A z) ((-1/2:ℝ)*A z t+z t) t := by
  have hc : Continuous (fun u:ℝ=>Real.exp (u/2)*z u) := (by fun_prop : Continuous (fun u:ℝ=>Real.exp (u/2))).mul hz
  have HI := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t) hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have HE : HasDerivAt (fun t:ℝ=>Real.exp (-t/2)) (Real.exp (-t/2)*(-1/2)) t := by
    convert ((Real.hasDerivAt_exp (-t/2)).comp t (((hasDerivAt_id t).neg).div_const 2)) using 1 <;> ring
  convert HE.mul HI using 1
  unfold A
  rw [show Real.exp (-t/2)*(Real.exp (t/2)*z t)=z t by rw [← mul_assoc,← Real.exp_add,show -t/2+t/2=0 by ring,Real.exp_zero,one_mul] ]
  ring

theorem B_deriv (z : ℝ→ℝ) (hz : Continuous z) (b t : ℝ) :
    HasDerivAt (B z b) ((1/2:ℝ)*B z b t-z t) t := by
  have hc : Continuous (fun u:ℝ=>Real.exp (-u/2)*z u) := (by fun_prop : Continuous (fun u:ℝ=>Real.exp (-u/2))).mul hz
  have HI := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t) hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have HE : HasDerivAt (fun t:ℝ=>Real.exp (t/2)) (Real.exp (t/2)*(1/2)) t := by
    convert ((Real.hasDerivAt_exp (t/2)).comp t ((hasDerivAt_id t).div_const 2)) using 1 <;> ring
  convert HE.mul (HI.const_sub b) using 1
  unfold B
  have HX : Real.exp (t/2)*(Real.exp (-t/2)*z t)=z t := by
    rw [← mul_assoc,← Real.exp_add,show t/2+ -t/2=0 by ring,Real.exp_zero,one_mul]
  rw [mul_neg,HX]
  ring

theorem G_deriv (z : ℝ→ℝ) (hz : Continuous z) (b t : ℝ) :
    HasDerivAt (G z b) (G1 z b t) t := by
  convert (A_deriv z hz t).add (B_deriv z hz b t) using 1
  unfold G1
  ring

theorem G_second (z : ℝ→ℝ) (hz : Continuous z) (b t : ℝ) :
    HasDerivAt (G1 z b) (G z b t/4-z t) t := by
  convert ((A_deriv z hz t).const_mul (-1/2:ℝ)).add ((B_deriv z hz b t).const_mul (1/2:ℝ)) using 1
  unfold G
  ring

#print axioms G_deriv
#print axioms G_second
end HilbertGreenConvolutionDeriv
