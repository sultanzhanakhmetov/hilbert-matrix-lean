import Hilbert18MinusIntegrable
import HilbertShiftedCot
open Set Filter MeasureTheory
open scoped Topology
namespace Hilbert18MinusFourierDerivative
open Hilbert18MinusKernel Hilbert18MinusIntegrable HilbertShiftedCot
set_option maxHeartbeats 1500000
noncomputable def F (a x:ℝ):ℝ:=2*(∫ t in Ioi (0:ℝ),w a t*Real.cos (x*t))
theorem F_deriv (a x : ℝ) (ha:0≤a) (ha1:True) :
    HasDerivAt (F a) (-2*(∫ t in Ioi (0:ℝ), t*w a t*Real.sin (x*t))) x := by
  let G : ℝ → ℝ → ℝ := fun x t => w a t*Real.cos (x*t)
  let G' : ℝ → ℝ → ℝ := fun x t => -(t*w a t*Real.sin (x*t))
  have hi : IntegrableOn (G x) (Ioi 0) := by
    apply Integrable.mono' (w_integrable_half a ha ha1).abs ((w_measurable a).mul (by fun_prop)).aestronglyMeasurable
    filter_upwards with t
    rw [Real.norm_eq_abs,abs_mul]
    simpa using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (x*t)) (abs_nonneg (w a t))
  have Hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=G) (F':=G')
    (bound:=fun t => |t*w a t|) (μ:=volume.restrict (Ioi (0:ℝ))) (ε:=1)
    (by norm_num) ?_ hi ?_ ?_ (tw_integrable a ha ha1).abs ?_).2
  · have H := Hd.const_mul (2:ℝ)
    convert H using 1
    simp only [G',integral_neg]
    ring
  · filter_upwards with u
    exact ((w_measurable a).mul (by fun_prop : Measurable (fun t : ℝ => Real.cos (u*t)))).aestronglyMeasurable
  · exact (((measurable_id.mul (w_measurable a)).mul (by fun_prop : Measurable (fun t : ℝ => Real.sin (x*t)))).neg).aestronglyMeasurable
  · filter_upwards with t
    intro u _
    dsimp [G']
    rw [abs_neg,abs_mul]
    simpa using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (u*t)) (abs_nonneg (t*w a t))
  · filter_upwards with t
    intro u _
    dsimp [G,G']
    convert (((Real.hasDerivAt_cos (u*t)).comp u ((hasDerivAt_id u).mul_const t)).const_mul (w a t)) using 1 <;> ring


#print axioms F_deriv
end Hilbert18MinusFourierDerivative
