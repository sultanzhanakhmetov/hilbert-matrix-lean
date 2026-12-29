import HilbertFourierFirstMoment
import HilbertCriticalMomentIntegral
open Filter Set MeasureTheory Complex
open scoped Topology
namespace HilbertCriticalFirstMoment
open HilbertCriticalMoments HilbertCriticalMomentIntegral HilbertFourierFirstMoment HilbertCriticalInverseFourier HilbertSpectralInput HilbertNegativeEigen HilbertRealFourierConv ScalarFourierConvolution OneSidedOperators OneSidedWeightedKernel HilbertStatement LogEmbeddingHilbert HilbertReciprocalCoercivity
set_option maxHeartbeats 1500000

theorem vp_first_integrable : Integrable (fun t:ℝ=>t*vp 0 t) := by
  have E:(fun t:ℝ=>t*vp 0 t)=(Ici (0:ℝ)).indicator (fun t=>t*v 0 t) := by
    funext t
    by_cases ht:0≤t
    · simp [vp,Set.indicator_of_mem (mem_Ici.mpr ht)]
    · simp [vp,Set.indicator_of_notMem (show t∉Ici (0:ℝ) from ht)]
  rw [E,integrable_indicator_iff measurableSet_Ici,integrableOn_Ici_iff_integrableOn_Ioi]
  exact FourierPositiveFactor.tv_integrable 0

theorem vp_first_integral : (∫ t:ℝ,t*vp 0 t)=3*Real.log 2-2 := by
  have E:(fun t:ℝ=>t*vp 0 t)=(Ici (0:ℝ)).indicator (fun t=>t*v 0 t) := by
    funext t
    by_cases ht:0≤t
    · simp [vp,Set.indicator_of_mem (mem_Ici.mpr ht)]
    · simp [vp,Set.indicator_of_notMem (show t∉Ici (0:ℝ) from ht)]
  rw [E,integral_indicator measurableSet_Ici,integral_Ici_eq_integral_Ioi,moment_integral]

theorem Z1_ratio (α:ℝ) (hα:1/2≤α) (u:H)
    (hu:⇑u=ᵐ[volume]HilbertHalflineInput.ext spectralU) (q:ℝ→ℝ)
    (hq:HilbertHalflineInput.ext q=ᵐ[volume]⇑(Ring.inverse (Khalf 0 α hα) u))
    (hqm:Integrable (fun t:ℝ=>t*HilbertHalflineInput.ext q t)) :
    (∫ t in Ioi (0:ℝ),t*q t)=(3*Real.log 2)*(∫ t in Ioi (0:ℝ),q t) := by
  obtain ⟨HI,H⟩:=inverse_fourier_crit α hα u hu q hq
  have Hq:=transform_derivative_zero (HilbertHalflineInput.ext q) HI hqm
  have Hv:=transform_derivative_zero (vp 0) (vp_integrable 0) vp_first_integrable
  rw [vp_first_integral] at Hv
  have Hden : HasDerivAt (fun w:ℝ=>((1/2:ℂ)-(w:ℂ)*I)⁻¹) (4*I) 0 := by
    have HA:=((HilbertWaveFrequency.ofReal_hasDeriv 0).mul_const I).const_sub (1/2:ℂ)
    have Hinv := hasDerivAt_inv (show (1/2:ℂ)≠0 by norm_num)
    have H := Hinv.scomp_of_eq 0 HA (by norm_num)
    convert H using 1 <;> norm_num [smul_eq_mul] <;> ring
  have HD:=((Hv.cexp).const_mul (Real.exp (moment 0):ℂ)).mul Hden
  have HF : (transform (HilbertHalflineInput.ext q))=(fun ω:ℝ=>(Real.exp (moment 0):ℂ)*Complex.exp (transform (vp 0) ω)*((1/2:ℂ)-(ω:ℂ)*I)⁻¹) := funext H
  rw [HF] at Hq
  have HE:=Hq.unique HD
  have Hz:=H 0
  rw [zero_transform] at Hz
  simp only [ofReal_zero,zero_mul,sub_zero] at Hz HE
  have Htwo : ((1/2:ℂ))⁻¹=2 := by norm_num
  rw [Htwo] at Hz HE
  have HR : I*((∫ t:ℝ,t*HilbertHalflineInput.ext q t:ℝ):ℂ)=
      I*(3*Real.log 2:ℝ)*((∫ t:ℝ,HilbertHalflineInput.ext q t:ℝ):ℂ) := by
    rw [Hz,HE]
    push_cast
    ring
  have HR' := congrArg Complex.im HR
  simp [Complex.mul_im] at HR'
  have E:(fun t:ℝ=>t*HilbertHalflineInput.ext q t)=(Ici (0:ℝ)).indicator (fun t=>t*q t) := by
    funext t
    by_cases ht:0≤t
    · simp [HilbertHalflineInput.ext,Set.indicator_of_mem (mem_Ici.mpr ht)]
    · simp [HilbertHalflineInput.ext,Set.indicator_of_notMem (show t∉Ici (0:ℝ) from ht)]
  rw [E,integral_indicator measurableSet_Ici,integral_Ici_eq_integral_Ioi] at HR'
  unfold HilbertHalflineInput.ext at HR'
  rw [integral_indicator measurableSet_Ici,integral_Ici_eq_integral_Ioi] at HR'
  simpa [Complex.log_re] using HR'

#print axioms vp_first_integrable
#print axioms vp_first_integral
#print axioms Z1_ratio
end HilbertCriticalFirstMoment
