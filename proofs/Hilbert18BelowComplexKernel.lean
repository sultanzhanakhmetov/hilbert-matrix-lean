import Hilbert18ContinuationNearStrip
import Hilbert18ContinuationTailStrip
import HilbertBelowAbelLimit
import Hilbert18MinusSine
open Complex Set Filter
namespace Hilbert18BelowComplexKernel
open HilbertContinuationKernel Hilbert18ContinuationNearStrip
set_option maxHeartbeats 1800000

-- Coordinate z=1-d. The full subcritical vertical strip is |Re z|<1.
noncomputable def W (z:ℂ)(t:ℝ):ℂ:=(HilbertBelowKernel.w 1 t:ℂ)+(Real.exp t:ℂ)*(V z t-V 0 t)
noncomputable def W0 (z:ℂ):ℂ:=1/8-z^2/2
noncomputable def Wd (z:ℂ)(t:ℝ):ℂ:=(Real.exp t:ℂ)*Vd z t

theorem W_deriv (z:ℂ)(t:ℝ)(ht:0<t):HasDerivAt (fun z=>W z t) (Wd z t) z:=by
  unfold W Wd
  exact (((V_deriv z t ht).sub_const (V 0 t)).const_mul (Real.exp t:ℂ)).const_add _

theorem W_hyperbolic(z:ℂ)(t:ℝ)(ht:0<t):
    (t:ℂ)*W z t=(1/(2*Real.sinh (t/2)):ℝ)-(Complex.cosh (z*t))/(Real.sinh t:ℂ):=by
  have hs:0<Real.sinh t:=Real.sinh_pos_iff.mpr ht
  have he:0<Real.exp (2*t)-1:=sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  unfold W V
  simp only [zero_mul,Complex.cosh_zero,sub_self,zero_div,add_zero,sub_add_cancel_left]
  have HH:=HilbertBelowKernel.w_hyperbolic 1 t ht
  simp only [sub_self,zero_mul,Real.cosh_zero] at HH
  have HHc:=congrArg Complex.ofReal HH
  simp only [Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] at HHc
  rw [mul_add,HHc]
  simp only [Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_one,Complex.ofReal_ofNat,zero_mul,mul_zero,zero_div,add_zero]
  have HE:((Real.exp (2*t)-1):ℂ)=2*(Real.exp t:ℂ)*(Real.sinh t:ℂ):=by
    norm_cast
    rw [Real.sinh_eq,Real.exp_neg,show 2*t=t+t by ring,Real.exp_add]
    field_simp [Real.exp_ne_zero]
    <;> ring
  rw [Complex.ofReal_sub,Complex.ofReal_one,HE]
  field_simp [Complex.ofReal_ne_zero.mpr ht.ne',Complex.ofReal_ne_zero.mpr hs.ne',Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero t)]
  <;> ring

theorem Wd_hyperbolic(z:ℂ)(t:ℝ)(ht:0<t):Wd z t= -Complex.sinh (z*t)/(Real.sinh t:ℂ):=by
  unfold Wd Vd
  have HE:((Real.exp (2*t)-1):ℂ)=2*(Real.exp t:ℂ)*(Real.sinh t:ℂ):=by
    norm_cast
    rw [Real.sinh_eq,Real.exp_neg,show 2*t=t+t by ring,Real.exp_add]
    field_simp [Real.exp_ne_zero]
    <;> ring
  rw [Complex.ofReal_sub,Complex.ofReal_one,HE]
  field_simp [Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero t),Complex.ofReal_ne_zero.mpr (Real.sinh_pos_iff.mpr ht).ne']
  <;> ring

theorem cosh_re_bound(z:ℂ)(t:ℝ)(r:ℝ)(hr:0≤r)(hz:|z.re|≤r)(ht:0<t):
    ‖Complex.cosh (z*t)‖≤Real.exp (r*t) ∧ ‖Complex.sinh (z*t)‖≤Real.exp (r*t):=by
  have H1:‖Complex.exp (z*t)‖≤Real.exp (r*t):=by
    rw [Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ((le_abs_self z.re).trans hz) ht.le)
  have H2:‖Complex.exp (-(z*t))‖≤Real.exp (r*t):=by
    rw [Complex.norm_exp,Complex.neg_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    exact Real.exp_le_exp.mpr (by simpa only [neg_mul] using mul_le_mul_of_nonneg_right ((neg_le_abs z.re).trans hz) ht.le)
  constructor
  · rw [Complex.cosh,norm_div]
    norm_num
    exact (div_le_div_of_nonneg_right ((norm_add_le _ _).trans (add_le_add H1 H2)) (by norm_num:0≤(2:ℝ))).trans_eq (by ring)
  · rw [Complex.sinh,norm_div]
    norm_num
    exact (div_le_div_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add H1 H2)) (by norm_num:0≤(2:ℝ))).trans_eq (by ring)

theorem tail(z:ℂ)(r t:ℝ)(hr:0≤r)(hr1:r<1)(hz:|z.re|≤r)(ht:1≤t):
    ‖W z t‖≤(3/(1-Real.exp (-1)))*Real.exp (-(min (1/2) (1-r))*t) ∧
    ‖Wd z t‖≤(3/(1-Real.exp (-1)))*Real.exp (-(min (1/2) (1-r))*t):=by
  let η:=min (1/2:ℝ) (1-r)
  have hp:0<t:=by linarith
  have hden:0<1-Real.exp (-1):=sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have H1:1-Real.exp (-1)≤1-Real.exp (-t):=by gcongr
  have H2:1-Real.exp (-1)≤1-Real.exp (-2*t):=by gcongr;linarith
  have hs:0<Real.sinh t:=Real.sinh_pos_iff.mpr hp
  have hs2:0<Real.sinh (t/2):=Real.sinh_pos_iff.mpr (by linarith)
  have He1:Real.exp (-t/2)≤Real.exp (-η*t):=Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right (min_le_left (1/2:ℝ) (1-r)) hp.le])
  have He2:Real.exp (r*t)*Real.exp (-t)≤Real.exp (-η*t):=by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right (min_le_right (1/2:ℝ) (1-r)) hp.le])
  have A:1/(2*Real.sinh (t/2))≤Real.exp (-η*t)/(1-Real.exp (-1)):=by
    rw [Hilbert18MinusSine.exp_sinh_half t hp]
    exact (div_le_div_of_nonneg_right He1 (hden.le.trans H1)).trans (div_le_div_of_nonneg_left (Real.exp_nonneg _) hden H1)
  have B:Real.exp (r*t)/Real.sinh t≤2*Real.exp (-η*t)/(1-Real.exp (-1)):=by
    rw [show Real.exp (r*t)/Real.sinh t=Real.exp (r*t)*(1/Real.sinh t) by ring,Hilbert18MinusSine.exp_sinh t hp,show Real.exp (r*t)*(2*Real.exp (-t)/(1-Real.exp (-2*t)))=2*(Real.exp (r*t)*Real.exp (-t))/(1-Real.exp (-2*t)) by ring]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left He2 (by norm_num)) (hden.le.trans H2)).trans (div_le_div_of_nonneg_left (by positivity) hden H2)
  obtain ⟨HC,HS⟩:=cosh_re_bound z t r hr hz hp
  have HW:‖(t:ℂ)*W z t‖≤3/(1-Real.exp (-1))*Real.exp (-η*t):=by
    rw [W_hyperbolic z t hp]
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs]
    exact (add_le_add A ((div_le_div_of_nonneg_right HC hs.le).trans B)).trans_eq (by ring)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp] at HW
  have Hww:‖W z t‖≤t*‖W z t‖:=by nlinarith [mul_nonneg (sub_nonneg.mpr ht) (norm_nonneg (W z t))]
  refine ⟨Hww.trans HW,?_⟩
  rw [Wd_hyperbolic z t hp,norm_div,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs]
  exact ((div_le_div_of_nonneg_right HS hs.le).trans B).trans (by
    change 2*Real.exp (-η*t)/(1-Real.exp (-1))≤3/(1-Real.exp (-1))*Real.exp (-η*t)
    have H:0≤Real.exp (-η*t)/(1-Real.exp (-1)):=div_nonneg (Real.exp_nonneg _) hden.le
    calc
      _=2*(Real.exp (-η*t)/(1-Real.exp (-1))):=by ring
      _≤3*(Real.exp (-η*t)/(1-Real.exp (-1))):=by linarith only [H]
      _=_:=by ring)

#print axioms W_deriv
#print axioms W_hyperbolic
#print axioms Wd_hyperbolic
#print axioms cosh_re_bound
#print axioms tail
end Hilbert18BelowComplexKernel
