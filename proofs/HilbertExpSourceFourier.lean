import HilbertRealFourierConv
import HilbertSpectralInput
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
open Filter Set MeasureTheory Complex
open scoped Topology
namespace HilbertExpSourceFourier
open HilbertRealFourierConv ScalarFourierConvolution HilbertSpectralInput
set_option maxHeartbeats 1000000

theorem source_transform (a:ℝ) :
    transform (HilbertHalflineInput.ext spectralU) a=((1/2:ℂ)-(a:ℂ)*I)⁻¹ := by
  unfold transform FT twist
  have E : (fun t:ℝ=>phase (-a) t*(HilbertHalflineInput.ext spectralU t:ℂ))=
      (Ici (0:ℝ)).indicator (fun t=>Complex.exp ((-(1/2:ℂ)+(a:ℂ)*I)*(t:ℂ))) := by
    funext t
    by_cases ht:0≤t
    · rw [Set.indicator_of_mem (mem_Ici.mpr ht)]
      unfold HilbertHalflineInput.ext spectralU phase
      rw [Set.indicator_of_mem (mem_Ici.mpr ht),Complex.ofReal_exp,← Complex.exp_add]
      congr 1
      push_cast
      ring
    · simp [HilbertHalflineInput.ext,Set.indicator_of_notMem (show t∉Ici (0:ℝ) from ht)]
  rw [E,integral_indicator measurableSet_Ici,integral_Ici_eq_integral_Ioi]
  have H : (-(1/2:ℂ)+(a:ℂ)*I).re<0 := by simp [Complex.add_re,Complex.mul_re]
  rw [integral_exp_mul_complex_Ioi H 0]
  simp
  calc
    _ = (-(((-2:ℂ)⁻¹)+(a:ℂ)*I))⁻¹ := by rw [inv_neg];ring
    _ = _ := by congr 1;rw [inv_neg];ring

#print axioms source_transform
end HilbertExpSourceFourier
