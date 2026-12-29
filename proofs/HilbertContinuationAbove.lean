import HilbertContinuationCoefficient
import HilbertContinuationISplit
import HilbertAmplitudeEquality
open Complex Set Filter MeasureTheory
open scoped Topology
namespace HilbertContinuationAbove
open HilbertContinuationCoefficient HilbertContinuationKernel HilbertContinuationLog HilbertContinuationISplit HilbertStatement HilbertAmplitudeMoments HilbertRealFourierConv OneSidedOperators ScalarFourierConvolution PositiveHilbertFactor HilbertRawAmplitude HilbertExplicitEvaluation HilbertNegativeEigen HilbertWaveDensity
set_option maxHeartbeats 2000000

theorem V_above (a t:ℝ) (ht:0<t):V ((a:ℂ)*Complex.I) t=(v a t:ℂ):=by
  unfold V v
  simp only [if_neg ht.ne',abs_of_pos ht,zero_mul,Real.cos_zero]
  rw [show (a:ℂ)*Complex.I*(t:ℂ)=((a*t:ℝ):ℂ)*Complex.I by push_cast;ring,Complex.cosh_mul_I,← Complex.ofReal_cos]
  push_cast
  have hn:Real.exp (2*t)-1≠0:=(sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))).ne'
  field_simp [Complex.ofReal_ne_zero.mpr ht.ne',Complex.ofReal_ne_zero.mpr hn]
  <;> ring

theorem V0_above (a:ℝ):V0 ((a:ℂ)*Complex.I)=(v0 a:ℂ):=by
  unfold V0 v0 exponent
  push_cast
  rw [mul_pow,Complex.I_sq]
  ring

theorem H0_above (a:ℝ) (ha:0<a):H0 ((a:ℂ)*Complex.I)=((Real.cosh (Real.pi*a)-1)/(4*a^2):ℝ):=by
  rw [H0_eq _ (mul_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne') Complex.I_ne_zero)]
  rw [show (Real.pi:ℂ)*((a:ℂ)*Complex.I)=((Real.pi*a:ℝ):ℂ)*Complex.I by push_cast;ring,Complex.cos_mul_I,← Complex.ofReal_cosh]
  push_cast
  rw [mul_pow,Complex.I_sq]
  field_simp [Complex.ofReal_ne_zero.mpr ha.ne']
  <;> ring

theorem hzero_pos (a:ℝ) (ha:0<a):0<(Real.cosh (Real.pi*a)-1)/(4*a^2):=by
  exact div_pos (sub_pos.mpr (Real.one_lt_cosh.mpr (mul_ne_zero Real.pi_ne_zero ha.ne'))) (by positivity)

theorem Fourier_damp (a x:ℝ):
    (∫ t in Ioi (0:ℝ),(v a t:ℂ)*Complex.exp (-(x:ℂ)*Complex.I*t))=transform (vp a) (-x):=by
  unfold transform FT twist
  rw [← integral_Ici_eq_integral_Ioi,← integral_indicator measurableSet_Ici]
  apply integral_congr_ae
  filter_upwards with t
  by_cases ht:0≤t
  · rw [Set.indicator_of_mem (mem_Ici.mpr ht)]
    unfold phase vp
    rw [Set.indicator_of_mem (mem_Ici.mpr ht)]
    rw [mul_comm (v a t:ℂ)]
    congr 2
    push_cast
    ring
  · simp [vp,Set.indicator_of_notMem (show t∉Ici (0:ℝ) from ht)]

theorem I_above (a b:ℝ) (hb:0≤b):
    HilbertContinuationAnalytic.I b ((a:ℂ)*Complex.I)=
      (((∫ t in Ioi (0:ℝ),LIntegrand a t):ℝ):ℂ)+J a b+moment a-transform (vp a) (-a)+Qv a:=by
  have HR:IntegrableOn (RK (v a) (v0 a)) (Ioi 0):=LIntegrand_integrable a
  rw [I_split b hb ((a:ℂ)*Complex.I) (by simp [Complex.mul_re]) (v a) (v0 a) (v_measurable a) (v_integrable a) HR (Qv_integrable a) (V_above a) (V0_above a)]
  have HJ:(fun t=>v a t*HilbertContinuationIntegralDefinitions.jmul b t)=(fun t=>v a t*(Real.exp (-b*t)-1)/(1-Real.exp (-t))):=by funext t;unfold HilbertContinuationIntegralDefinitions.jmul;ring
  rw [HJ,negative_moment,← Fourier_damp]
  unfold J Qv LIntegrand RK
  push_cast
  congr 2
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  congr 2
  ring

theorem E_above (a b:ℝ) (ha:0<a) (hb:0≤b):
    E b ((a:ℂ)*Complex.I)=
      Complex.exp (((Lstar a (Real.cosh (Real.pi*a))+J a b+moment a:ℝ):ℂ)-transform (vp a) (-a)):=by
  unfold E Lstar
  rw [V0_above,H0_above a ha,← Complex.ofReal_log (hzero_pos a ha).le,I_above a b hb]
  push_cast
  congr 1
  unfold LIntegrand
  ring

theorem sum_transform (a:ℝ) (ha:0<a):
    transform (vp a) a+transform (vp a) (-a)=(Real.log (hY a (a^2)):ℂ):=by
  have hy:hY a (a^2)=hX a a:=by unfold hY;rw [Real.sqrt_sq_eq_abs,abs_of_pos ha]
  have sd_even (x:ℝ):sd (-x)=sd x:=by
    by_cases h:x=0
    · simp [h]
    · unfold sd
      simp [h, mul_neg,Real.sinh_neg]
  have hx:hX a (-a)=hX a a:=by
    unfold hX
    rw [neg_sq,mul_neg,Real.cosh_neg,show -a-a=-(a+a) by ring,sd_even]
    simp
    ring
  apply Complex.ext
  · simp only [Complex.add_re,Complex.ofReal_re]
    rw [vp_re a a ha,vp_re a (-a) ha,hx,hy]
    ring
  · simp only [Complex.add_im,Complex.ofReal_im]
    rw [vp_im a a,vp_im a (-a)]
    have H:(fun t:ℝ=>v a t*Real.sin (-a*t))=fun t=>-(v a t*Real.sin (a*t)):=by
      funext t;rw [neg_mul,Real.sin_neg];ring
    rw [H,integral_neg]
    ring

theorem E_ratio (a b:ℝ) (ha:0<a) (hb:0≤b):
    E b ((a:ℂ)*Complex.I)=
      (Real.exp (Lstar a (Real.cosh (Real.pi*a))+J a b):ℂ)*(Real.exp (moment a):ℂ)*
        Complex.exp (transform (vp a) a)/(hY a (a^2):ℂ):=by
  rw [E_above a b ha hb]
  have H:=sum_transform a ha
  have HH:0<hY a (a^2):=hX_pos _ _
  rw [show (((Lstar a (Real.cosh (Real.pi*a))+J a b+moment a:ℝ):ℂ)-transform (vp a) (-a))=
    ((Lstar a (Real.cosh (Real.pi*a))+J a b:ℝ):ℂ)+(moment a:ℂ)+transform (vp a) a-(Real.log (hY a (a^2)):ℂ) by push_cast;linear_combination -H]
  rw [Complex.exp_sub,Complex.exp_add,Complex.exp_add,← Complex.ofReal_exp,← Complex.ofReal_exp,← Complex.ofReal_exp,Real.exp_log HH]

theorem Cext_above (a α:ℝ) (ha:0<a) (hα:1/2≤α):
    Cext α ((a:ℂ)*Complex.I)=complexAmplitude α a (Real.cosh (Real.pi*a))/2:=by
  rw [← HilbertAmplitudeEquality.amplitude_eq a α ha]
  unfold Cext Creg rawAmplitude continuousAmplitude L B
  rw [E_ratio a (α-1/2) ha (by linarith)]
  let w:ℂ:=(a:ℂ)*Complex.I
  have hn:w≠0:=mul_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne') Complex.I_ne_zero
  have H:=Complex.Gamma_add_one (s:=2*w) (mul_ne_zero (by norm_num) hn)
  change Gamma (2*w+1)=2*w*Gamma (2*w) at H
  rw [show 1+2*((a:ℂ)*Complex.I)=2*w+1 by unfold w;ring,H]
  have hhalf:(1/2:ℂ)-w≠0:=by intro h;have hh:=congrArg Complex.re h;norm_num [w,Complex.mul_re] at hh
  have K:(1/2+w)*((1/2:ℂ)-w)=(a^2+1/4:ℝ):=by unfold w;push_cast;linear_combination -(a:ℂ)^2*Complex.I_sq
  have hg1:Gamma (1/2+w)≠0:=by simpa [w] using HilbertWaveDensity.gamma_shift_ne (1/2) a ha.ne'
  have hg2:Gamma (((α-1/2:ℝ):ℂ)+w)≠0:=HilbertWaveDensity.gamma_shift_ne (α-1/2) a ha.ne'
  have hy:(hY a (a^2):ℂ)≠0:=Complex.ofReal_ne_zero.mpr (hX_pos a _).ne'
  change _ = _
  push_cast
  -- normalize the doubled imaginary argument and use the exact scalar cancellation
  simp only [show (2:ℂ)*(a:ℂ)*Complex.I=2*w by unfold w;ring]
  have Q:(a^2+1/4:ℂ)*(1/2-w)⁻¹=1/2+w:=by
    apply (mul_inv_eq_iff_eq_mul₀ hhalf).2
    simpa only [Complex.ofReal_add,Complex.ofReal_pow,Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_one] using K.symm
  change (1/2+w)*(Complex.exp _*Complex.exp _*Complex.exp _/(_ :ℂ))*Gamma (α:ℂ)*
    (2*w*Gamma (2*w))*(Gamma (1/2+w))⁻¹^2*(Gamma ((α:ℂ)-1/2+w))⁻¹/2/w =
      2*((a:ℂ)^2+1/4)*Complex.exp _/(_ :ℂ)*
      (Gamma (α:ℂ)*Gamma (2*w)/(Gamma (1/2+w)^2*Gamma ((α:ℂ)-1/2+w)))*
      (Complex.exp _*Complex.exp _*(1/2-w)⁻¹)/2
  have Q' : (1/2+w)=((a:ℂ)^2+1/4)*(1/2-w)⁻¹:=Q.symm
  nth_rw 1 [Q']
  push_cast at hg2
  field_simp [hn,hhalf,hg1,hg2,hy]
  <;> ring

#print axioms V_above
#print axioms V0_above
#print axioms H0_above
#print axioms hzero_pos
#print axioms Fourier_damp
#print axioms I_above
#print axioms E_above
#print axioms sum_transform
#print axioms E_ratio
#print axioms Cext_above
end HilbertContinuationAbove
