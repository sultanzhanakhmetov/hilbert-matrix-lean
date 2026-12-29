import HilbertInverseFourier
import HilbertLeadingSum
open Filter Set MeasureTheory Complex
open scoped Topology
namespace HilbertCosineTransform
open HilbertRealFourierConv ScalarFourierConvolution HilbertWaveFrequency HilbertLeadingSum
set_option maxHeartbeats 1000000

theorem cosine_transform (q:ℝ→ℝ) (hq:Integrable (HilbertHalflineInput.ext q)) (a b:ℝ) :
    (∫ t in Ioi (0:ℝ),q t*Real.cos (a*t+b))=
      (Complex.exp ((b:ℂ)*I)*transform (HilbertHalflineInput.ext q) a).re := by
  unfold transform FT twist
  rw [← integral_const_mul]
  have H : Integrable (fun t:ℝ=>Complex.exp ((b:ℂ)*I)*(ScalarFourierConvolution.phase (-a) t*(HilbertHalflineInput.ext q t:ℂ))) := (twist_integrable (-a) _ (Complex.ofRealCLM.integrable_comp hq)).const_mul (Complex.exp ((b:ℂ)*I))
  have E0 := integral_re H
  change (∫ t:ℝ,(Complex.exp ((b:ℂ)*I)*(ScalarFourierConvolution.phase (-a) t*(HilbertHalflineInput.ext q t:ℂ))).re)=(∫ t:ℝ,Complex.exp ((b:ℂ)*I)*(ScalarFourierConvolution.phase (-a) t*(HilbertHalflineInput.ext q t:ℂ))).re at E0
  rw [← E0]
  rw [← integral_Ici_eq_integral_Ioi,← integral_indicator measurableSet_Ici]
  apply integral_congr_ae
  filter_upwards with t
  by_cases ht:0≤t
  · rw [Set.indicator_of_mem (mem_Ici.mpr ht)]
    unfold ScalarFourierConvolution.phase HilbertHalflineInput.ext
    rw [Set.indicator_of_mem (mem_Ici.mpr ht),← mul_assoc,← Complex.exp_add]
    have E : (b:ℂ)*I+((-(-a)*t:ℝ):ℂ)*I=((a*t+b:ℝ):ℂ)*I:=by push_cast;ring
    rw [E,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
    simp only [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
    ring
  · simp [HilbertHalflineInput.ext,Set.indicator_of_notMem (show t∉Ici (0:ℝ) from ht)]

#print axioms cosine_transform
end HilbertCosineTransform
