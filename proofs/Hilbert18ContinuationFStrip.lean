import Hilbert18ContinuationLinearStrip
import HilbertContinuationFBounds
open Complex Set Filter
namespace Hilbert18ContinuationFStrip
open HilbertContinuationKernel HilbertContinuationIntegralDefinitions HilbertContinuationLinearBounds HilbertContinuationFBounds
open Hilbert18ContinuationLinearStrip
set_option maxHeartbeats 1800000
noncomputable def CN (b R:ℝ):ℝ:=2*(b+1)+1+Real.exp R
theorem exp_w_bound_re (r:ℝ)(w:ℂ)(t:ℝ)(hw:|w.re|≤r)(ht:0<t):‖Complex.exp (-w*t)‖≤Real.exp (r*t):=by
  rw [Complex.norm_exp,Complex.mul_re,Complex.neg_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ((neg_le_abs w.re).trans hw) ht.le)
theorem exp_w_bound (r:ℝ) (w:ℂ) (t:ℝ) (hw:‖w‖≤r) (ht:0<t):
    ‖Complex.exp (-w*t)‖≤Real.exp (r*t):=by
  refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr ?_)
  rw [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
  exact mul_le_mul_of_nonneg_right hw ht.le

theorem S_near (b R:ℝ) (w:ℂ) (t:ℝ) (hb:0≤b) (hR:0≤R)(hw:‖w‖≤R) (ht:0<t) (ht1:t≤1):‖S b w t‖≤CN b R:=by
  have Hj:‖(jmul b t:ℂ)‖≤2*(b+1):=by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact HilbertStatement.shift_kernel_bound b t hb ht
  have He:‖(Real.exp (-t/2):ℂ)‖≤1:=by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)];exact Real.exp_le_one_iff.mpr (by linarith)
  have Hw:‖Complex.exp (-w*t)‖≤Real.exp R:=(exp_w_bound R w t hw ht).trans (Real.exp_le_exp.mpr (mul_le_of_le_one_right hR ht1))
  unfold S CN
  exact (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add Hj He)) Hw))

theorem S_tail (b r:ℝ) (w:ℂ) (t:ℝ) (hb:0≤b) (hr:0≤r) (hw:|w.re|≤r) (ht:0<t):
    ‖S b w t‖≤CT b*Real.exp (r*t):=by
  have Hj:‖(jmul b t:ℂ)‖≤2*(b+1):=by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact HilbertStatement.shift_kernel_bound b t hb ht
  have He:‖(Real.exp (-t/2):ℂ)‖≤1:=by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)];exact Real.exp_le_one_iff.mpr (by linarith)
  have Hw:=exp_w_bound_re r w t hw ht
  have HE:1≤Real.exp (r*t):=Real.one_le_exp_iff.mpr (by positivity)
  unfold S CT
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add Hj He)) Hw).trans ?_)
  nlinarith [mul_le_mul_of_nonneg_left HE (show 0≤2*(b+1)+1 by positivity)]

noncomputable def FnearC (b R:ℝ):ℝ:=Hilbert18ContinuationLinearStrip.C1 R+(1+R^2)*Real.exp 1+(Hilbert18ContinuationLinearStrip.C1 R+(1+R^2))*CN b R+ (Hilbert18ContinuationLinearStrip.C1 R+(1+R^2))^2/2
noncomputable def FdnearC (b R:ℝ):ℝ:=Hilbert18ContinuationLinearStrip.C2 R+R*Real.exp 1+(Hilbert18ContinuationLinearStrip.C2 R+R)*CN b R+(Hilbert18ContinuationLinearStrip.C1 R+(1+R^2))*Real.exp R+(Hilbert18ContinuationLinearStrip.C1 R+(1+R^2))*(Hilbert18ContinuationLinearStrip.C2 R+R)

theorem F_near (b R:ℝ) (w:ℂ) (t:ℝ) (hb:0≤b) (hR:0≤R)(hw:‖w‖≤R) (ht:0<t) (ht1:t<1):‖F b w t‖≤FnearC b R:=by
  have H1:=Hilbert18ContinuationLinearStrip.L_near w t R hR hw ht ht1
  have H2:=Hilbert18ContinuationLinearStrip.V_near_norm w t R hR hw ht ht1.le
  have H3:=S_near b R w t hb hR hw ht ht1.le
  have H4:‖V w t*S b w t‖≤(Hilbert18ContinuationLinearStrip.C1 R+(1+R^2))*CN b R:=by
    rw [norm_mul]
    exact mul_le_mul H2 H3 (norm_nonneg _) (by unfold Hilbert18ContinuationLinearStrip.C1;positivity)
  have H5:‖(t:ℂ)/2*(V w t)^2‖≤(Hilbert18ContinuationLinearStrip.C1 R+(1+R^2))^2/2:=by
    rw [norm_mul,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
    norm_num
    have Hsq:=pow_le_pow_left₀ (norm_nonneg _) H2 2
    nlinarith only [mul_le_mul (show t/2≤1/2 by linarith) Hsq (sq_nonneg _) (by norm_num:0≤(1:ℝ)/2)]
  rw [F_split]
  unfold FnearC
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add H1 H4)) H5)

theorem Fd_near (b R:ℝ) (w:ℂ) (t:ℝ) (hb:0≤b) (hR:0≤R)(hw:‖w‖≤R) (ht:0<t) (ht1:t<1):‖Fd b w t‖≤FdnearC b R:=by
  have H1:=Hilbert18ContinuationLinearStrip.Ld_near w t R hR hw ht ht1
  have H2:=Hilbert18ContinuationLinearStrip.Vd_near_norm w t R hR hw ht ht1.le
  have H3:=Hilbert18ContinuationLinearStrip.V_near_norm w t R hR hw ht ht1.le
  have H4:=S_near b R w t hb hR hw ht ht1.le
  have HS:‖Vd w t*S b w t‖≤(Hilbert18ContinuationLinearStrip.C2 R+R)*CN b R:=by
    rw [norm_mul]
    exact mul_le_mul H2 H4 (norm_nonneg _) (by unfold Hilbert18ContinuationLinearStrip.C2;positivity)
  have HE:‖V w t*(t*Complex.exp (-w*t))‖≤(Hilbert18ContinuationLinearStrip.C1 R+(1+R^2))*Real.exp R:=by
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
    have H:‖Complex.exp (-w*t)‖≤Real.exp R:=(exp_w_bound R w t hw ht).trans (Real.exp_le_exp.mpr (mul_le_of_le_one_right hR ht1.le))
    have H':t*‖Complex.exp (-w*t)‖≤Real.exp R:=by
      exact (mul_le_mul ht1.le H (norm_nonneg _) zero_le_one).trans_eq (by ring)
    exact mul_le_mul H3 H' (by positivity) (by unfold Hilbert18ContinuationLinearStrip.C1;positivity)
  have HQ:‖(t:ℂ)*V w t*Vd w t‖≤(Hilbert18ContinuationLinearStrip.C1 R+(1+R^2))*(Hilbert18ContinuationLinearStrip.C2 R+R):=by
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
    exact mul_le_mul ((mul_le_mul ht1.le H3 (norm_nonneg _) zero_le_one).trans_eq (by ring)) H2 (norm_nonneg _) (by unfold Hilbert18ContinuationLinearStrip.C1;positivity)
  rw [Fd_split];unfold FdnearC
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add H1 HS)) HE)) HQ)


#print axioms exp_w_bound_re
#print axioms S_near
#print axioms S_tail
#print axioms F_near
#print axioms Fd_near
end Hilbert18ContinuationFStrip
