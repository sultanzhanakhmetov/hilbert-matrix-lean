import HilbertContinuationKernelBounds
import HilbertContinuationIntegralDefinitions
open Complex Set Filter
namespace HilbertContinuationLinearBounds
open HilbertContinuationKernel HilbertContinuationKernelBounds HilbertContinuationIntegralDefinitions HilbertComplexHyperbolicBounds
set_option maxHeartbeats 1600000

noncomputable def G (t:ℝ):ℝ:=2*Real.sinh (t/2)
noncomputable def L (w:ℂ) (t:ℝ):ℂ:=V w t/(G t:ℂ)-V0 w*cut t
noncomputable def Ld (w:ℂ) (t:ℝ):ℂ:=Vd w t/(G t:ℂ)+w*cut t
noncomputable def C1 :ℝ:=2+Real.exp 1+Real.exp 2
noncomputable def C2 :ℝ:=2*Real.exp 2+Real.exp 1

theorem G_lower (t:ℝ) (ht:0<t):t≤G t:=by
  unfold G
  linarith [Real.self_le_sinh_iff.mpr (show 0≤t/2 by linarith)]

theorem G_error (t:ℝ) (ht:0<t) (ht1:t≤1):|G t-t|≤Real.exp 1*t^3:=by
  have H:=sinh_remainder ((t/2:ℝ):ℂ)
  have E:Complex.sinh ((t/2:ℝ):ℂ)-((t/2:ℝ):ℂ)=((Real.sinh (t/2)-t/2:ℝ):ℂ):=by push_cast;rfl
  rw [E,Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith:0≤t/2)] at H
  unfold G
  rw [show 2*Real.sinh (t/2)-t=2*(Real.sinh (t/2)-t/2) by ring,abs_mul,abs_of_nonneg (by norm_num:0≤(2:ℝ))]
  have Hexp:Real.exp (t/2)≤Real.exp 1:=Real.exp_le_exp.mpr (by linarith)
  nlinarith only [H,mul_le_mul_of_nonneg_left Hexp (show 0≤(t/2)^3 by positivity),pow_nonneg ht.le 3,Real.exp_pos 1]

theorem reciprocal_error (t:ℝ) (ht:0<t) (ht1:t≤1):
    ‖(1:ℂ)/(G t:ℂ)-1/(t:ℂ)‖≤Real.exp 1*t:=by
  have hg:0<G t:=ht.trans_le (G_lower t ht)
  have E:(1:ℂ)/(G t:ℂ)-1/(t:ℂ)=((1/G t-1/t:ℝ):ℂ):=by push_cast;rfl
  rw [E,Complex.norm_real,Real.norm_eq_abs,show 1/G t-1/t=(t-G t)/(G t*t) by field_simp [hg.ne',ht.ne'],abs_div,abs_sub_comm t,abs_of_pos (mul_pos hg ht)]
  refine (div_le_div_of_nonneg_right (G_error t ht ht1) (by positivity)).trans ?_
  have HD:t^2≤G t*t:=by nlinarith [mul_le_mul_of_nonneg_right (G_lower t ht) ht.le]
  refine (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos ht) HD).trans_eq ?_
  field_simp [ht.ne']

theorem V0_norm (w:ℂ) (hw:‖w‖≤1):‖V0 w‖≤1:=by
  unfold V0
  refine (norm_sub_le _ _).trans ?_
  rw [norm_div,norm_div,norm_pow]
  norm_num
  nlinarith [norm_nonneg w]

theorem V_near_norm (w:ℂ) (t:ℝ) (hw:‖w‖≤1) (ht:0<t) (ht1:t≤1):‖V w t‖≤C1+1:=by
  have H:=near_V w t hw ht ht1
  have H0:=V0_norm w hw
  calc
    _ = ‖(V w t-V0 w)+V0 w‖:=by rw [sub_add_cancel]
    _ ≤ ‖V w t-V0 w‖+‖V0 w‖:=norm_add_le _ _
    _ ≤ _:=by unfold C1;nlinarith [mul_le_mul_of_nonneg_left ht1 (show 0≤2+Real.exp 1+Real.exp 2 by positivity)]

theorem Vd_near_norm (w:ℂ) (t:ℝ) (hw:‖w‖≤1) (ht:0<t) (ht1:t≤1):‖Vd w t‖≤C2+1:=by
  have H:=near_Vd w t hw ht ht1
  calc
    _ = ‖(Vd w t+w)-w‖:=by rw [add_sub_cancel_right]
    _ ≤ ‖Vd w t+w‖+‖w‖:=norm_sub_le _ _
    _ ≤ _:=by unfold C2;nlinarith [mul_le_mul_of_nonneg_left ht1 (show 0≤2*Real.exp 2+Real.exp 1 by positivity)]

theorem L_near (w:ℂ) (t:ℝ) (hw:‖w‖≤1) (ht:0<t) (ht1:t<1):‖L w t‖≤C1+Real.exp 1:=by
  have hg:0<G t:=ht.trans_le (G_lower t ht)
  have H1:‖(V w t-V0 w)/(G t:ℂ)‖≤C1:=by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hg]
    apply (div_le_iff₀ hg).mpr
    have HI:=near_V w t hw ht ht1.le
    change ‖V w t-V0 w‖≤C1*t at HI
    exact HI.trans (mul_le_mul_of_nonneg_left (G_lower t ht) (by unfold C1;positivity))
  have H2:‖V0 w*((1:ℂ)/(G t:ℂ)-1/(t:ℂ))‖≤Real.exp 1:=by
    rw [norm_mul]
    refine (mul_le_mul (V0_norm w hw) (reciprocal_error t ht ht1.le) (norm_nonneg _) zero_le_one).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left ht1.le (Real.exp_pos 1).le]
  unfold L cut
  rw [if_pos ht1,Complex.ofReal_div,Complex.ofReal_one]
  rw [show V w t/(G t:ℂ)-V0 w*(1/(t:ℂ))=(V w t-V0 w)/(G t:ℂ)+V0 w*(1/(G t:ℂ)-1/(t:ℂ)) by field_simp [Complex.ofReal_ne_zero.mpr hg.ne',Complex.ofReal_ne_zero.mpr ht.ne'];ring]
  exact (norm_add_le _ _).trans (add_le_add H1 H2)

theorem Ld_near (w:ℂ) (t:ℝ) (hw:‖w‖≤1) (ht:0<t) (ht1:t<1):‖Ld w t‖≤C2+Real.exp 1:=by
  have hg:0<G t:=ht.trans_le (G_lower t ht)
  have H1:‖(Vd w t+w)/(G t:ℂ)‖≤C2:=by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hg]
    apply (div_le_iff₀ hg).mpr
    have HI:=near_Vd w t hw ht ht1.le
    change ‖Vd w t+w‖≤C2*t at HI
    exact HI.trans (mul_le_mul_of_nonneg_left (G_lower t ht) (by unfold C2;positivity))
  have H2:‖w*((1:ℂ)/(G t:ℂ)-1/(t:ℂ))‖≤Real.exp 1:=by
    rw [norm_mul]
    refine (mul_le_mul hw (reciprocal_error t ht ht1.le) (norm_nonneg _) zero_le_one).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left ht1.le (Real.exp_pos 1).le]
  unfold Ld cut
  rw [if_pos ht1,Complex.ofReal_div,Complex.ofReal_one]
  rw [show Vd w t/(G t:ℂ)+w*(1/(t:ℂ))=(Vd w t+w)/(G t:ℂ)-w*(1/(G t:ℂ)-1/(t:ℂ)) by field_simp [Complex.ofReal_ne_zero.mpr hg.ne',Complex.ofReal_ne_zero.mpr ht.ne'];ring]
  exact (norm_sub_le _ _).trans (add_le_add H1 H2)

#print axioms G_lower
#print axioms G_error
#print axioms reciprocal_error
#print axioms V0_norm
#print axioms V_near_norm
#print axioms Vd_near_norm
#print axioms L_near
#print axioms Ld_near
end HilbertContinuationLinearBounds
