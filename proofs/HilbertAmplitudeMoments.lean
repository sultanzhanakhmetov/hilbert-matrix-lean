import HilbertRawAmplitude
import FourierPair
open Filter Set MeasureTheory Complex
open scoped Topology
namespace HilbertAmplitudeMoments
open HilbertNegativeEigen HilbertRealFourierConv ScalarFourierConvolution OneSidedOperators
  OneSidedWeightedKernel HilbertStatement FourierIdentity PositiveHilbertFactor
set_option maxHeartbeats 1000000

theorem negative_moment (a:ℝ) :
    moment a=∫ t in Ioi (0:ℝ),v a t*Real.exp (-t/2) := by
  unfold moment vm
  have E : (fun t:ℝ=>(Iio (0:ℝ)).indicator (v a) t*Real.exp (t/2))=(Iio (0:ℝ)).indicator (fun t=>v a t*Real.exp (t/2)) := by
    funext t
    by_cases ht:t<0
    · simp [Set.indicator_of_mem (mem_Iio.mpr ht)]
    · simp [Set.indicator_of_notMem (show t∉Iio (0:ℝ) from ht)]
  rw [E,integral_indicator measurableSet_Iio,← integral_Iic_eq_integral_Iio]
  have H := integral_comp_neg_Ioi (f:=fun t:ℝ=>v a t*Real.exp (t/2)) (c:=0)
  rw [neg_zero] at H
  rw [← H]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  simp [FourierPair.v_even]

theorem vp_re (a x:ℝ) (ha:0<a) :
    (transform (vp a) x).re=Real.log (hX a x)/2 := by
  unfold transform FT twist
  have H := twist_integrable (-x) _ (Complex.ofRealCLM.integrable_comp (vp_integrable a))
  have E:=integral_re H
  change (∫ t:ℝ,(phase (-x) t*(vp a t:ℂ)).re)=(∫ t:ℝ,phase (-x) t*(vp a t:ℂ)).re at E
  rw [← E]
  have Hc : (∫ t:ℝ,(phase (-x) t*(vp a t:ℂ)).re)=∫ t in Ioi (0:ℝ),v a t*Real.cos (x*t) := by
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
  have Hf:=fourier_identity a ha x
  unfold FourierPositiveFactor.F FourierIdentity.f at Hf
  linarith

theorem vp_im (a x:ℝ) :
    (transform (vp a) x).im=∫ t in Ioi (0:ℝ),v a t*Real.sin (x*t) := by
  unfold transform FT twist
  have H := twist_integrable (-x) _ (Complex.ofRealCLM.integrable_comp (vp_integrable a))
  have E:=integral_im H
  change (∫ t:ℝ,(phase (-x) t*(vp a t:ℂ)).im)=(∫ t:ℝ,phase (-x) t*(vp a t:ℂ )).im at E
  rw [← E]
  have Hc : (∫ t:ℝ,(phase (-x) t*(vp a t:ℂ)).im)=∫ t in Ioi (0:ℝ),v a t*Real.sin (x*t) := by
    rw [← integral_Ici_eq_integral_Ioi,← integral_indicator measurableSet_Ici]
    apply integral_congr_ae
    filter_upwards with t
    by_cases ht:0≤t
    · rw [Set.indicator_of_mem (mem_Ici.mpr ht)]
      unfold vp phase
      rw [Set.indicator_of_mem (mem_Ici.mpr ht),neg_neg,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
      simp only [Complex.mul_re,Complex.mul_im,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
      ring
    · simp [vp,Set.indicator_of_notMem (show t∉Ici (0:ℝ) from ht)]
  rw [Hc]

#print axioms vp_im
#print axioms negative_moment
#print axioms vp_re
end HilbertAmplitudeMoments
