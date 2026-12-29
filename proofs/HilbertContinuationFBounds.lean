import HilbertContinuationLinearBounds
import HilbertContinuationTail
open Complex Set Filter
namespace HilbertContinuationFBounds
open HilbertContinuationKernel HilbertContinuationIntegralDefinitions HilbertContinuationLinearBounds HilbertContinuationTail
set_option maxHeartbeats 1800000

noncomputable def S (b:ℝ) (w:ℂ) (t:ℝ):ℂ:=jmul b t+Real.exp (-t/2)-Complex.exp (-w*t)
noncomputable def CN (b:ℝ):ℝ:=2*(b+1)+1+Real.exp 1
noncomputable def CT (b:ℝ):ℝ:=2*(b+1)+2

theorem F_split (b:ℝ) (w:ℂ) (t:ℝ):F b w t=L w t+V w t*S b w t+(t:ℂ)/2*(V w t)^2:=by
  unfold F L S K G
  push_cast
  ring

theorem Fd_split (b:ℝ) (w:ℂ) (t:ℝ):Fd b w t=Ld w t+Vd w t*S b w t+V w t*(t*Complex.exp (-w*t))+(t:ℂ)*V w t*Vd w t:=by
  unfold Fd Ld S K G
  push_cast
  ring

theorem exp_w_bound (r:ℝ) (w:ℂ) (t:ℝ) (hw:‖w‖≤r) (ht:0<t):
    ‖Complex.exp (-w*t)‖≤Real.exp (r*t):=by
  refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr ?_)
  rw [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
  exact mul_le_mul_of_nonneg_right hw ht.le

theorem S_near (b:ℝ) (w:ℂ) (t:ℝ) (hb:0≤b) (hw:‖w‖≤1) (ht:0<t) (ht1:t≤1):‖S b w t‖≤CN b:=by
  have Hj:‖(jmul b t:ℂ)‖≤2*(b+1):=by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact HilbertStatement.shift_kernel_bound b t hb ht
  have He:‖(Real.exp (-t/2):ℂ)‖≤1:=by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)];exact Real.exp_le_one_iff.mpr (by linarith)
  have Hw:‖Complex.exp (-w*t)‖≤Real.exp 1:=(exp_w_bound 1 w t hw ht).trans (Real.exp_le_exp.mpr (by linarith))
  unfold S CN
  exact (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add Hj He)) Hw))

theorem S_tail (b r:ℝ) (w:ℂ) (t:ℝ) (hb:0≤b) (hr:0≤r) (hw:‖w‖≤r) (ht:0<t):
    ‖S b w t‖≤CT b*Real.exp (r*t):=by
  have Hj:‖(jmul b t:ℂ)‖≤2*(b+1):=by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact HilbertStatement.shift_kernel_bound b t hb ht
  have He:‖(Real.exp (-t/2):ℂ)‖≤1:=by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)];exact Real.exp_le_one_iff.mpr (by linarith)
  have Hw:=exp_w_bound r w t hw ht
  have HE:1≤Real.exp (r*t):=Real.one_le_exp_iff.mpr (by positivity)
  unfold S CT
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add Hj He)) Hw).trans ?_)
  nlinarith [mul_le_mul_of_nonneg_left HE (show 0≤2*(b+1)+1 by positivity)]

noncomputable def FnearC (b:ℝ):ℝ:=C1+Real.exp 1+(C1+1)*CN b+ (C1+1)^2/2
noncomputable def FdnearC (b:ℝ):ℝ:=C2+Real.exp 1+(C2+1)*CN b+(C1+1)*Real.exp 1+(C1+1)*(C2+1)

theorem F_near (b:ℝ) (w:ℂ) (t:ℝ) (hb:0≤b) (hw:‖w‖≤1) (ht:0<t) (ht1:t<1):‖F b w t‖≤FnearC b:=by
  have H1:=L_near w t hw ht ht1
  have H2:=V_near_norm w t hw ht ht1.le
  have H3:=S_near b w t hb hw ht ht1.le
  have H4:‖V w t*S b w t‖≤(C1+1)*CN b:=by
    rw [norm_mul]
    exact mul_le_mul H2 H3 (norm_nonneg _) (by unfold C1;positivity)
  have H5:‖(t:ℂ)/2*(V w t)^2‖≤(C1+1)^2/2:=by
    rw [norm_mul,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
    norm_num
    have Hsq:=pow_le_pow_left₀ (norm_nonneg _) H2 2
    nlinarith only [mul_le_mul (show t/2≤1/2 by linarith) Hsq (sq_nonneg _) (by norm_num:0≤(1:ℝ)/2)]
  rw [F_split]
  unfold FnearC
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add H1 H4)) H5)

theorem Fd_near (b:ℝ) (w:ℂ) (t:ℝ) (hb:0≤b) (hw:‖w‖≤1) (ht:0<t) (ht1:t<1):‖Fd b w t‖≤FdnearC b:=by
  have H1:=Ld_near w t hw ht ht1
  have H2:=Vd_near_norm w t hw ht ht1.le
  have H3:=V_near_norm w t hw ht ht1.le
  have H4:=S_near b w t hb hw ht ht1.le
  have HS:‖Vd w t*S b w t‖≤(C2+1)*CN b:=by
    rw [norm_mul]
    exact mul_le_mul H2 H4 (norm_nonneg _) (by unfold C2;positivity)
  have HE:‖V w t*(t*Complex.exp (-w*t))‖≤(C1+1)*Real.exp 1:=by
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
    have H:‖Complex.exp (-w*t)‖≤Real.exp 1:=(exp_w_bound 1 w t hw ht).trans (Real.exp_le_exp.mpr (by linarith))
    have H':t*‖Complex.exp (-w*t)‖≤Real.exp 1:=by
      exact (mul_le_mul ht1.le H (norm_nonneg _) zero_le_one).trans_eq (by ring)
    exact mul_le_mul H3 H' (by positivity) (by unfold C1;positivity)
  have HQ:‖(t:ℂ)*V w t*Vd w t‖≤(C1+1)*(C2+1):=by
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
    exact mul_le_mul ((mul_le_mul ht1.le H3 (norm_nonneg _) zero_le_one).trans_eq (by ring)) H2 (norm_nonneg _) (by unfold C1;positivity)
  rw [Fd_split];unfold FdnearC
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add H1 HS)) HE)) HQ)

#print axioms F_split
#print axioms Fd_split
#print axioms exp_w_bound
#print axioms S_near
#print axioms S_tail
#print axioms F_near
#print axioms Fd_near
end HilbertContinuationFBounds
