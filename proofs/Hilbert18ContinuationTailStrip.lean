import HilbertContinuationKernel
open Complex Set Filter
namespace Hilbert18ContinuationTailStrip
open HilbertContinuationKernel HilbertComplexHyperbolicBounds HilbertStatement
set_option maxHeartbeats 1300000

theorem tail_V (w:ℂ) (t:ℝ) (hw:|w.re|≤1) (ht:1≤t):‖V w t‖≤14*Real.exp (-t):=by
  have hp:0<t:=by linarith
  have hd:0<Real.exp (2*t)-1:=(mul_pos (by norm_num:0<(2:ℝ)) hp).trans_le (denom_lower t hp)
  have Hcosh:‖Complex.cosh (w*t)‖≤Real.exp t:=by
    have H1:‖Complex.exp (w*t)‖≤Real.exp t:=by
      rw [Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
      exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right ((le_abs_self w.re).trans hw) hp.le])
    have H2:‖Complex.exp (-(w*t))‖≤Real.exp t:=by
      rw [Complex.norm_exp,Complex.neg_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
      exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right ((neg_le_abs w.re).trans hw) hp.le])
    rw [Complex.cosh,norm_div]
    norm_num
    exact ((div_le_div_of_nonneg_right ((norm_add_le _ _).trans (add_le_add H1 H2)) (by norm_num:0≤(2:ℝ)))).trans_eq (by ring)
  have Hbase:‖(v 0 t:ℂ)‖≤6*Real.exp (-t):=by
    rw [Complex.norm_real,Real.norm_of_nonneg (v_nonneg 0 t hp)]
    exact v_tail_bound 0 t ht
  have Hnum:‖(2:ℂ)*(1-Complex.cosh (w*t))‖≤4*Real.exp t:=by
    rw [norm_mul];norm_num
    have H:‖(1:ℂ)-Complex.cosh (w*t)‖≤1+Real.exp t:= (norm_sub_le _ _).trans (add_le_add (show ‖(1:ℂ)‖≤(1:ℝ) by simp) Hcosh)
    have HE:1≤Real.exp t:=Real.one_le_exp_iff.mpr hp.le
    norm_num at H
    linarith only [H,HE]
  have Hden:Real.exp (2*t)/2≤t*(Real.exp (2*t)-1):=
    (denom_tail t ht).trans (by nlinarith [mul_nonneg (sub_nonneg.mpr ht) hd.le])
  have Hd:‖(2:ℂ)*(1-Complex.cosh (w*t))/((t:ℂ)*(Real.exp (2*t)-1:ℝ))‖≤8*Real.exp (-t):=by
    rw [norm_div,show ‖(t:ℂ)*(Real.exp (2*t)-1:ℝ)‖=t*(Real.exp (2*t)-1) by rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hp,abs_of_pos hd]]
    refine (div_le_div_of_nonneg_right Hnum (by positivity)).trans ?_
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity : 0<Real.exp (2*t)/2) Hden).trans_eq ?_
    have E:Real.exp (2*t)=Real.exp t*Real.exp t:=by rw [← Real.exp_add];congr 1;ring
    rw [E,Real.exp_neg]
    field_simp [Real.exp_ne_zero]
    <;> ring
  unfold V
  exact (norm_add_le _ _).trans ((add_le_add Hbase Hd).trans_eq (by ring))

theorem tail_Vd (w:ℂ) (t:ℝ) (hw:|w.re|≤1) (ht:1≤t):‖Vd w t‖≤4*Real.exp (-t):=by
  have hp:0<t:=by linarith
  have hd:0<Real.exp (2*t)-1:=(mul_pos (by norm_num:0<(2:ℝ)) hp).trans_le (denom_lower t hp)
  have Hs:‖Complex.sinh (w*t)‖≤Real.exp t:=by
    have H1:‖Complex.exp (w*t)‖≤Real.exp t:=by
      rw [Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
      exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right ((le_abs_self w.re).trans hw) hp.le])
    have H2:‖Complex.exp (-(w*t))‖≤Real.exp t:=by
      rw [Complex.norm_exp,Complex.neg_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
      exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right ((neg_le_abs w.re).trans hw) hp.le])
    rw [Complex.sinh,norm_div]
    norm_num
    exact ((div_le_div_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add H1 H2)) (by norm_num:0≤(2:ℝ)))).trans_eq (by ring)
  unfold Vd
  rw [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd]
  norm_num
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left Hs (by norm_num)) hd.le).trans ?_
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity : 0<Real.exp (2*t)/2) (denom_tail t ht)).trans_eq ?_
  have E:Real.exp (2*t)=Real.exp t*Real.exp t:=by rw [← Real.exp_add];congr 1;ring
  rw [E,Real.exp_neg]
  field_simp [Real.exp_ne_zero]
  <;> ring

#print axioms tail_V
#print axioms tail_Vd
end Hilbert18ContinuationTailStrip
