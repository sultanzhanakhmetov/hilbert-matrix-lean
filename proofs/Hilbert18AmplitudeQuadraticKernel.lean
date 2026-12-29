import HilbertStatement
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
open Set Filter
namespace Hilbert18AmplitudeQuadraticKernel
open HilbertStatement
set_option maxHeartbeats 500000

theorem v_difference (a t:ℝ)(ht:0<t):
    v a t-v 0 t=2*(1-Real.cos (a*t))/(t*(Real.exp (2*t)-1)):=by
  unfold v
  simp only [if_neg ht.ne',abs_of_pos ht,zero_mul,Real.cos_zero]
  have hd:Real.exp (2*t)-1≠0:=(sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))).ne'
  field_simp [ht.ne',hd]
  ring

theorem v_difference_bound (a t:ℝ)(ht:0<t):
    0≤v a t-v 0 t ∧ v a t-v 0 t≤a^2*t/(Real.exp (2*t)-1):=by
  rw [v_difference a t ht]
  have hd:0<Real.exp (2*t)-1:=sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  constructor
  · exact div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.cos_le_one _))) (by positivity)
  · apply (div_le_div_iff₀ (mul_pos ht hd) hd).mpr
    have H:2*(1-Real.cos (a*t))≤a^2*t^2:=by nlinarith [Real.one_sub_sq_div_two_le_cos (x:=a*t)]
    have HH:=mul_le_mul_of_nonneg_right H hd.le
    linarith only [show (a^2*t)*(t* (Real.exp (2*t)-1))=a^2*t^2*(Real.exp (2*t)-1) by ring,HH]

theorem v_difference_uniform (a t:ℝ)(ht:0<t):
    |v a t-v 0 t|≤a^2/2:=by
  obtain ⟨H0,H1⟩:=v_difference_bound a t ht
  rw [abs_of_nonneg H0]
  refine H1.trans ?_
  have hd:0<Real.exp (2*t)-1:=sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  apply (div_le_iff₀ hd).mpr
  have HH:2*t≤Real.exp (2*t)-1:=by linarith [Real.add_one_le_exp (2*t)]
  nlinarith [mul_le_mul_of_nonneg_left HH (sq_nonneg a)]

#print axioms v_difference
#print axioms v_difference_bound
#print axioms v_difference_uniform
end Hilbert18AmplitudeQuadraticKernel
