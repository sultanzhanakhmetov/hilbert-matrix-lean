import Hilbert18BelowComplexNear
open Complex Set Filter
namespace Hilbert18BelowComplexLinear
open Hilbert18BelowComplexKernel Hilbert18BelowComplexNear HilbertContinuationIntegralDefinitions HilbertContinuationLinearBounds
set_option maxHeartbeats 1700000
noncomputable def L (z:ℂ)(t:ℝ):ℂ:=W z t/(G t:ℂ)-W0 z*cut t
noncomputable def Ld (z:ℂ)(t:ℝ):ℂ:=Wd z t/(G t:ℂ)+z*cut t
theorem W0_norm (w:ℂ) (R:ℝ)(hR:0≤R)(hw:‖w‖≤R):‖W0 w‖≤1+R^2:=by
  unfold W0
  refine (norm_sub_le _ _).trans ?_
  rw [norm_div,norm_div,norm_pow]
  norm_num
  nlinarith [pow_le_pow_left₀ (norm_nonneg w) hw 2]

theorem W_near_norm (w:ℂ) (t:ℝ) (R M:ℝ)(hR:0≤R)(hw:‖w‖≤R) (ht:0<t) (ht1:t≤1)(hM:0≤M)(HM:∀ t∈Icc (0:ℝ) 1,|HilbertBelowKernel.w 1 t-1/8|≤M*t):‖W w t‖≤A R M+(1+R^2):=by
  have H:=W_near w R M t hR hw ht ht1 hM HM
  have H0:=W0_norm w R hR hw
  calc
    _ = ‖(W w t-W0 w)+W0 w‖:=by rw [sub_add_cancel]
    _ ≤ ‖W w t-W0 w‖+‖W0 w‖:=norm_add_le _ _
    _ ≤ _:=by nlinarith [mul_le_mul_of_nonneg_left ht1 (show 0≤A R M by unfold A;positivity)]

theorem Wd_near_norm (w:ℂ) (t:ℝ) (R:ℝ)(hR:0≤R)(hw:‖w‖≤R) (ht:0<t) (ht1:t≤1):‖Wd w t‖≤B R+R:=by
  have H:=Wd_near w R t hR hw ht ht1
  calc
    _ = ‖(Wd w t+w)-w‖:=by rw [add_sub_cancel_right]
    _ ≤ ‖Wd w t+w‖+‖w‖:=norm_sub_le _ _
    _ ≤ _:=by nlinarith [mul_le_mul_of_nonneg_left ht1 (show 0≤B R by unfold B;positivity)]

theorem L_near (w:ℂ) (t:ℝ) (R M:ℝ)(hR:0≤R)(hw:‖w‖≤R) (ht:0<t) (ht1:t<1)(hM:0≤M)(HM:∀ t∈Icc (0:ℝ) 1,|HilbertBelowKernel.w 1 t-1/8|≤M*t):‖L w t‖≤A R M+(1+R^2)*Real.exp 1:=by
  have hg:0<G t:=ht.trans_le (G_lower t ht)
  have H1:‖(W w t-W0 w)/(G t:ℂ)‖≤A R M:=by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hg]
    apply (div_le_iff₀ hg).mpr
    have HI:=W_near w R M t hR hw ht ht1.le hM HM
    change ‖W w t-W0 w‖≤A R M*t at HI
    exact HI.trans (mul_le_mul_of_nonneg_left (G_lower t ht) (by unfold A;positivity))
  have H2:‖W0 w*((1:ℂ)/(G t:ℂ)-1/(t:ℂ))‖≤(1+R^2)*Real.exp 1:=by
    rw [norm_mul]
    refine (mul_le_mul (W0_norm w R hR hw) (reciprocal_error t ht ht1.le) (norm_nonneg _) (by positivity)).trans ?_
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (Real.exp_nonneg 1) ht1.le) (by positivity)
  unfold L cut
  rw [if_pos ht1,Complex.ofReal_div,Complex.ofReal_one]
  rw [show W w t/(G t:ℂ)-W0 w*(1/(t:ℂ))=(W w t-W0 w)/(G t:ℂ)+W0 w*(1/(G t:ℂ)-1/(t:ℂ)) by field_simp [Complex.ofReal_ne_zero.mpr hg.ne',Complex.ofReal_ne_zero.mpr ht.ne'];ring]
  exact (norm_add_le _ _).trans (add_le_add H1 H2)

theorem Ld_near (w:ℂ) (t:ℝ) (R:ℝ)(hR:0≤R)(hw:‖w‖≤R) (ht:0<t) (ht1:t<1):‖Ld w t‖≤B R+R*Real.exp 1:=by
  have hg:0<G t:=ht.trans_le (G_lower t ht)
  have H1:‖(Wd w t+w)/(G t:ℂ)‖≤B R:=by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hg]
    apply (div_le_iff₀ hg).mpr
    have HI:=Wd_near w R t hR hw ht ht1.le
    change ‖Wd w t+w‖≤B R*t at HI
    exact HI.trans (mul_le_mul_of_nonneg_left (G_lower t ht) (by unfold B;positivity))
  have H2:‖w*((1:ℂ)/(G t:ℂ)-1/(t:ℂ))‖≤R*Real.exp 1:=by
    rw [norm_mul]
    refine (mul_le_mul hw (reciprocal_error t ht ht1.le) (norm_nonneg _) (by positivity)).trans ?_
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (Real.exp_nonneg 1) ht1.le) (by positivity)
  unfold Ld cut
  rw [if_pos ht1,Complex.ofReal_div,Complex.ofReal_one]
  rw [show Wd w t/(G t:ℂ)+w*(1/(t:ℂ))=(Wd w t+w)/(G t:ℂ)-w*(1/(G t:ℂ)-1/(t:ℂ)) by field_simp [Complex.ofReal_ne_zero.mpr hg.ne',Complex.ofReal_ne_zero.mpr ht.ne'];ring]
  exact (norm_sub_le _ _).trans (add_le_add H1 H2)



#print axioms W0_norm
#print axioms W_near_norm
#print axioms Wd_near_norm
#print axioms L_near
#print axioms Ld_near
end Hilbert18BelowComplexLinear
