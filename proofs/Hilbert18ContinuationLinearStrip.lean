import Hilbert18ContinuationNearStrip
import HilbertContinuationLinearBounds
open Complex Set Filter
namespace Hilbert18ContinuationLinearStrip
open HilbertContinuationKernel HilbertContinuationIntegralDefinitions HilbertContinuationLinearBounds Hilbert18ContinuationNearStrip
set_option maxHeartbeats 1600000
noncomputable def C1(R:ℝ):ℝ:=2+R^3*Real.exp R+R^2*Real.exp 2
noncomputable def C2(R:ℝ):ℝ:=2*R*Real.exp 2+R^3*Real.exp R
theorem V0_norm (w:ℂ) (R:ℝ)(hR:0≤R)(hw:‖w‖≤R):‖V0 w‖≤1+R^2:=by
  unfold V0
  refine (norm_sub_le _ _).trans ?_
  rw [norm_div,norm_div,norm_pow]
  norm_num
  nlinarith [pow_le_pow_left₀ (norm_nonneg w) hw 2]

theorem V_near_norm (w:ℂ) (t:ℝ) (R:ℝ)(hR:0≤R)(hw:‖w‖≤R) (ht:0<t) (ht1:t≤1):‖V w t‖≤C1 R+(1+R^2):=by
  have H:=near_V w t R hR hw ht ht1
  have H0:=V0_norm w R hR hw
  calc
    _ = ‖(V w t-V0 w)+V0 w‖:=by rw [sub_add_cancel]
    _ ≤ ‖V w t-V0 w‖+‖V0 w‖:=norm_add_le _ _
    _ ≤ _:=by unfold C1;nlinarith [mul_le_mul_of_nonneg_left ht1 (show 0≤2+R^3*Real.exp R+R^2*Real.exp 2 by positivity)]

theorem Vd_near_norm (w:ℂ) (t:ℝ) (R:ℝ)(hR:0≤R)(hw:‖w‖≤R) (ht:0<t) (ht1:t≤1):‖Vd w t‖≤C2 R+R:=by
  have H:=near_Vd w t R hR hw ht ht1
  calc
    _ = ‖(Vd w t+w)-w‖:=by rw [add_sub_cancel_right]
    _ ≤ ‖Vd w t+w‖+‖w‖:=norm_sub_le _ _
    _ ≤ _:=by unfold C2;nlinarith [mul_le_mul_of_nonneg_left ht1 (show 0≤2*R*Real.exp 2+R^3*Real.exp R by positivity)]

theorem L_near (w:ℂ) (t:ℝ) (R:ℝ)(hR:0≤R)(hw:‖w‖≤R) (ht:0<t) (ht1:t<1):‖L w t‖≤C1 R+(1+R^2)*Real.exp 1:=by
  have hg:0<G t:=ht.trans_le (G_lower t ht)
  have H1:‖(V w t-V0 w)/(G t:ℂ)‖≤C1 R:=by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hg]
    apply (div_le_iff₀ hg).mpr
    have HI:=near_V w t R hR hw ht ht1.le
    change ‖V w t-V0 w‖≤C1 R*t at HI
    exact HI.trans (mul_le_mul_of_nonneg_left (G_lower t ht) (by unfold C1;positivity))
  have H2:‖V0 w*((1:ℂ)/(G t:ℂ)-1/(t:ℂ))‖≤(1+R^2)*Real.exp 1:=by
    rw [norm_mul]
    refine (mul_le_mul (V0_norm w R hR hw) (reciprocal_error t ht ht1.le) (norm_nonneg _) (by positivity)).trans ?_
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (Real.exp_nonneg 1) ht1.le) (by positivity)
  unfold L cut
  rw [if_pos ht1,Complex.ofReal_div,Complex.ofReal_one]
  rw [show V w t/(G t:ℂ)-V0 w*(1/(t:ℂ))=(V w t-V0 w)/(G t:ℂ)+V0 w*(1/(G t:ℂ)-1/(t:ℂ)) by field_simp [Complex.ofReal_ne_zero.mpr hg.ne',Complex.ofReal_ne_zero.mpr ht.ne'];ring]
  exact (norm_add_le _ _).trans (add_le_add H1 H2)

theorem Ld_near (w:ℂ) (t:ℝ) (R:ℝ)(hR:0≤R)(hw:‖w‖≤R) (ht:0<t) (ht1:t<1):‖Ld w t‖≤C2 R+R*Real.exp 1:=by
  have hg:0<G t:=ht.trans_le (G_lower t ht)
  have H1:‖(Vd w t+w)/(G t:ℂ)‖≤C2 R:=by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hg]
    apply (div_le_iff₀ hg).mpr
    have HI:=near_Vd w t R hR hw ht ht1.le
    change ‖Vd w t+w‖≤C2 R*t at HI
    exact HI.trans (mul_le_mul_of_nonneg_left (G_lower t ht) (by unfold C2;positivity))
  have H2:‖w*((1:ℂ)/(G t:ℂ)-1/(t:ℂ))‖≤R*Real.exp 1:=by
    rw [norm_mul]
    refine (mul_le_mul hw (reciprocal_error t ht ht1.le) (norm_nonneg _) (by positivity)).trans ?_
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (Real.exp_nonneg 1) ht1.le) (by positivity)
  unfold Ld cut
  rw [if_pos ht1,Complex.ofReal_div,Complex.ofReal_one]
  rw [show Vd w t/(G t:ℂ)+w*(1/(t:ℂ))=(Vd w t+w)/(G t:ℂ)-w*(1/(G t:ℂ)-1/(t:ℂ)) by field_simp [Complex.ofReal_ne_zero.mpr hg.ne',Complex.ofReal_ne_zero.mpr ht.ne'];ring]
  exact (norm_sub_le _ _).trans (add_le_add H1 H2)


#print axioms V0_norm
#print axioms V_near_norm
#print axioms Vd_near_norm
#print axioms L_near
#print axioms Ld_near
end Hilbert18ContinuationLinearStrip
