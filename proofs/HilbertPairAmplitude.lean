import HilbertUncenteredCorrection
import ReferenceAbelNormalized
open Set Filter MeasureTheory Complex
open scoped Topology
namespace HilbertPairAmplitude
open HilbertStatement HilbertTheorem11Finish HilbertWaveFrequency
set_option maxHeartbeats 1500000

theorem J_zero (a:ℝ):J a 0=0:=by simp [J]

theorem J_one (a:ℝ) (ha:0<a):J a 1= -(1/2)*Real.log ((Real.cosh (Real.pi*a)-1)/(4*a^2)):=by
  unfold J
  have E:(fun t:ℝ=>v a t*(Real.exp (-1*t)-1)/(1-Real.exp (-t)))=ᵐ[volume.restrict (Ioi 0)]fun t=> -v a t:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hp:0<t:=ht
    have H:0<1-Real.exp (-t):=sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    rw [neg_one_mul]
    field_simp [H.ne'];ring
  rw [integral_congr_ae E,integral_neg]
  have H:=ReferenceAbelConstant.f_zero_half a ha
  rw [ReferenceAbelNormalized.f_zero_exact a ha,integral_mul_const] at H
  linarith

theorem exp_J_one (a:ℝ) (ha:0<a):Real.exp (J a 1)=2*a/Real.sqrt (Real.cosh (Real.pi*a)-1):=by
  have hC:0<Real.cosh (Real.pi*a)-1:=by
    have H:=Real.cosh_lt_cosh.mpr (show |(0:ℝ)| < |Real.pi*a| by rw [abs_zero,abs_of_pos (mul_pos Real.pi_pos ha)];positivity)
    simpa using sub_pos.mpr H
  rw [J_one a ha,show -(1/2:ℝ)*Real.log ((Real.cosh (Real.pi*a)-1)/(4*a^2))=Real.log ((Real.cosh (Real.pi*a)-1)/(4*a^2))*(-(1/2:ℝ)) by ring,
    ← Real.rpow_def_of_pos (by positivity),Real.rpow_neg (by positivity),← Real.sqrt_eq_rpow,Real.sqrt_div hC.le,show Real.sqrt (4*a^2)=2*a by rw [show 4*a^2=(2*a)^2 by ring,Real.sqrt_sq_eq_abs,abs_of_nonneg (by positivity)],inv_div]
  
theorem amplitude_shift (a:ℝ) (ha:0<a):
    let β:=Real.cosh (Real.pi*a)
    complexAmplitude (3/2) a β=complexAmplitude (1/2) a β/((Real.sqrt (β-1):ℂ)*I):=by
  dsimp only
  have hI:((a:ℂ)*I)≠0:=mul_ne_zero (ofReal_ne_zero.mpr ha.ne') I_ne_zero
  have hG:Gamma ((a:ℂ)*I)≠0:=by simpa using HilbertWaveDensity.gamma_shift_ne 0 a ha.ne'
  have HΓ:Gamma (3/2:ℂ)=(1/2:ℂ)*Gamma (1/2:ℂ):=by
    rw [show (3/2:ℂ)=1/2+1 by norm_num,Gamma_add_one _ (by norm_num)]
  have Hγ:Gamma (1+(a:ℂ)*I)=((a:ℂ)*I)*Gamma ((a:ℂ)*I):=by rw [add_comm,Gamma_add_one _ hI]
  have hC:0<Real.cosh (Real.pi*a)-1:=by
    have H:=Real.cosh_lt_cosh.mpr (show |(0:ℝ)| < |Real.pi*a| by rw [abs_zero,abs_of_pos (mul_pos Real.pi_pos ha)];positivity)
    simpa using sub_pos.mpr H
  unfold complexAmplitude
  norm_num
  rw [J_zero,← Complex.ofReal_exp,exp_J_one a ha,Complex.ofReal_zero,Complex.exp_zero,HΓ,Hγ]
  push_cast
  field_simp [ofReal_ne_zero.mpr ha.ne',I_ne_zero,hG,ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hC).ne',ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne']
  <;> ring

#print axioms J_zero
#print axioms J_one
#print axioms exp_J_one
#print axioms amplitude_shift
end HilbertPairAmplitude
