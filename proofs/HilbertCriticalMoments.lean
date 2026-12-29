import HilbertCriticalInverseFourier
import HilbertCriticalConstants
import HilbertCriticalFourier
import HilbertAmplitudeMoments
open Filter Set MeasureTheory Complex
open scoped Topology
namespace HilbertCriticalMoments
open HilbertNegativeEigen HilbertRealFourierConv ScalarFourierConvolution OneSidedOperators OneSidedWeightedKernel HilbertStatement FourierIdentity PositiveHilbertFactor HilbertCriticalFourier HilbertCriticalInverseFourier HilbertCriticalConstants HilbertSpectralInput LogEmbeddingHilbert HilbertReciprocalCoercivity HilbertAmplitudeMoments
set_option maxHeartbeats 1000000
theorem vp_re_crit (x:ℝ) :
    (transform (vp 0) x).re=Real.log (hX 0 x)/2 := by
  unfold transform FT twist
  have H := twist_integrable (-x) _ (Complex.ofRealCLM.integrable_comp (vp_integrable 0))
  have E:=integral_re H
  change (∫ t:ℝ,(phase (-x) t*(vp 0 t:ℂ)).re)=(∫ t:ℝ,phase (-x) t*(vp 0 t:ℂ)).re at E
  rw [← E]
  have Hc : (∫ t:ℝ,(phase (-x) t*(vp 0 t:ℂ)).re)=∫ t in Ioi (0:ℝ),v 0 t*Real.cos (x*t) := by
    rw [← integral_Ici_eq_integral_Ioi,← integral_indicator measurableSet_Ici]
    apply integral_congr_ae
    filter_upwards with t
    by_cases ht:0≤t
    · rw [Set.indicator_of_mem (mem_Ici.mpr ht)]
      unfold vp phase
      rw [Set.indicator_of_mem (mem_Ici.mpr ht),neg_neg,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
      simp only [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
      ring
    · simp [vp,Set.indicator_of_notMem (show t∉Ici (0:ℝ) from ht)]
  rw [Hc]
  have Hf:=fourier_identity_zero x
  unfold FourierPositiveFactor.F FourierIdentity.f at Hf
  linarith


theorem zero_transform (f:ℝ→ℝ) :
    transform f 0=((∫ t:ℝ,f t:ℝ):ℂ) := by
  unfold transform FT twist phase
  simp [integral_complex_ofReal]

theorem Z0_crit (α:ℝ) (hα:1/2≤α) (u:H)
    (hu:⇑u=ᵐ[volume]HilbertHalflineInput.ext spectralU) (q:ℝ→ℝ)
    (hq:HilbertHalflineInput.ext q=ᵐ[volume]⇑(Ring.inverse (Khalf 0 α hα) u)) :
    (∫ t in Ioi (0:ℝ),q t)=2*Real.exp (moment 0)*Real.sqrt (Real.pi^2/8) := by
  obtain ⟨HI,H⟩:=inverse_fourier_crit α hα u hu q hq
  have H0:=H 0
  have Hre:=vp_re_crit 0
  have Him:=vp_im 0 0
  simp only [zero_mul,Real.sin_zero,mul_zero,integral_zero] at Him
  have E: transform (vp 0) 0=(Real.log (Real.pi^2/8)/2:ℝ) := by
    apply Complex.ext
    · rw [Hre,critical_h,Complex.ofReal_re]
    · rw [Him,Complex.ofReal_im]
  rw [zero_transform,E,← Complex.ofReal_exp] at H0
  have Hr:=congrArg Complex.re H0
  simp only [Complex.ofReal_re,ofReal_zero,zero_mul,sub_zero] at Hr
  have Hden:((1/2:ℂ))⁻¹=2:=by norm_num
  rw [Hden] at Hr
  have Hrhs: (((Real.exp (moment 0):ℝ):ℂ)*((Real.exp (Real.log (Real.pi^2/8)/2):ℝ):ℂ)*2).re=2*Real.exp (moment 0)*Real.sqrt (Real.pi^2/8) := by
    rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos (by positivity:0<Real.pi^2/8)]
    simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero]
    norm_num
    ring
  rw [Hrhs] at Hr
  unfold HilbertHalflineInput.ext at Hr
  rw [integral_indicator measurableSet_Ici,integral_Ici_eq_integral_Ioi] at Hr
  exact Hr

#print axioms vp_re_crit
#print axioms zero_transform
#print axioms Z0_crit
end HilbertCriticalMoments
