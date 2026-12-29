import Hilbert18UniformEvaluation
import HilbertExplicitEvaluation
import HilbertCriticalFirstMoment
import HilbertCriticalMoments
open Filter Set MeasureTheory Complex
open scoped Topology ENNReal
namespace Hilbert18LeadingIntegral
open Hilbert18UniformWave HilbertExplicitEvaluation HilbertCosineTransform HilbertInverseFourier HilbertLeadingSum HilbertSpectralInput HilbertTailFinal HilbertActualTailOperator HilbertNegativeEigen HilbertRealFourierConv HilbertWaveDensity HilbertReciprocalCoercivity OneSidedOperators LogEmbeddingHilbert HilbertCriticalMoments HilbertCriticalFirstMoment HilbertCriticalRegularAmplitude HilbertCriticalGeneralWave
set_option maxHeartbeats 1500000

theorem leading_integral_pos (α a L:ℝ) (hα:1/2≤α) (ha:0<a)
    (u:H) (hu:⇑u=ᵐ[volume]HilbertHalflineInput.ext spectralU) (q:ℝ→ℝ)
    (hq:HilbertHalflineInput.ext q=ᵐ[volume]⇑(Ring.inverse (Khalf a α hα) u)) :
    (∫ t in Ioi (0:ℝ),mainWave α a (L+t)*q t)=
      2*‖B α a‖*(Complex.exp (((Complex.arg (B α a)+a*L:ℝ):ℂ)*I)*continuousAmplitude a).re := by
  obtain ⟨hI,hF⟩:=inverse_fourier a α ha hα u hu q hq
  have E (t:ℝ):mainWave α a (L+t)*q t=2*‖B α a‖*(q t*Real.cos (a*t+(Complex.arg (B α a)+a*L))) := by
    rw [mainWave,if_neg ha.ne',phase_eq,← Complex.norm_mul_exp_arg_mul_I (B α a)]
    rw [show 2*((‖B α a‖:ℂ)*Complex.exp ((Complex.arg (B α a):ℂ)*I))*Complex.exp (((a*(L+t):ℝ):ℂ)*I)=
      (2:ℂ)*(‖B α a‖:ℂ)*Complex.exp (((a*t+(Complex.arg (B α a)+a*L):ℝ):ℂ)*I) by rw [← mul_assoc, mul_assoc (2:ℂ), ← mul_assoc (2:ℂ), mul_assoc ((2:ℂ)*↑‖B α a‖), ← Complex.exp_add];congr 2;push_cast;ring]
    rw [Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
    norm_num <;> ring
  simp_rw [E]
  rw [integral_const_mul,cosine_transform q hI,hF a]
  rfl

theorem leading_integral_zero_half (L:ℝ) (u:H)
    (hu:⇑u=ᵐ[volume]HilbertHalflineInput.ext spectralU) (q:ℝ→ℝ)
    (hq:HilbertHalflineInput.ext q=ᵐ[volume]⇑(Ring.inverse (Khalf 0 (1/2) (by norm_num)) u)) :
    (∫ t in Ioi (0:ℝ),mainWave (1/2) 0 (L+t)*q t)=
      (1/Real.sqrt Real.pi)*(2*Real.exp (moment 0)*Real.sqrt (Real.pi^2/8)) := by
  simp only [mainWave,if_true]
  rw [integral_const_mul,Z0_crit (1/2) (by norm_num) u hu q hq]

theorem leading_integral_zero_general (α L:ℝ) (hα:1/2<α) (u:H)
    (hu:⇑u=ᵐ[volume]HilbertHalflineInput.ext spectralU) (q:ℝ→ℝ)
    (hq:HilbertHalflineInput.ext q=ᵐ[volume]⇑(Ring.inverse (Khalf 0 α hα.le) u))
    (hqm:Integrable (fun t:ℝ=>t*HilbertHalflineInput.ext q t)) :
    (∫ t in Ioi (0:ℝ),mainWave α 0 (L+t)*q t)=
      G α*(L+κ α+3*Real.log 2)*(2*Real.exp (moment 0)*Real.sqrt (Real.pi^2/8)) := by
  obtain ⟨hI,_⟩:=HilbertCriticalInverseFourier.inverse_fourier_crit α hα.le u hu q hq
  have H0:IntegrableOn q (Ioi (0:ℝ)) := by
    have H:=hI
    unfold HilbertHalflineInput.ext at H
    rw [integrable_indicator_iff measurableSet_Ici,integrableOn_Ici_iff_integrableOn_Ioi] at H
    exact H
  have H1:IntegrableOn (fun t:ℝ=>t*q t) (Ioi (0:ℝ)) := by
    apply hqm.integrableOn.congr_fun (fun t ht=>by simp [HilbertHalflineInput.ext,Set.indicator_of_mem (show t∈Ici (0:ℝ) from le_of_lt (mem_Ioi.mp ht))]) measurableSet_Ioi
  simp only [mainWave,if_true,if_neg hα.ne']
  have E(t:ℝ):G α*(L+t+κ α)*q t=G α*((L+κ α)*q t+t*q t):=by ring
  simp_rw [E]
  rw [integral_const_mul,integral_add (H0.const_mul _) H1,integral_const_mul,Z1_ratio α hα.le u hu q hq hqm,Z0_crit α hα.le u hu q hq]
  ring

#print axioms leading_integral_pos
#print axioms leading_integral_zero_half
#print axioms leading_integral_zero_general
end Hilbert18LeadingIntegral
