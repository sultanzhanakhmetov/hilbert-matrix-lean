import ScalarFourierConvolution
import FourierC2Integrable
import Mathlib.Analysis.Fourier.Inversion

open Filter Set MeasureTheory Complex
open scoped Topology FourierTransform
namespace ScalarFourierPairing
open ScalarFourierConvolution
set_option maxHeartbeats 1000000

noncomputable def CF (f : ℝ→ℝ) : ℝ→ℂ := fun t => (f t:ℂ)

theorem inverse_point (g : ℝ→ℝ) (hg : Integrable g) (hgc : Continuous g)
    (hFg : Integrable (𝓕 (CF g))) (t : ℝ) :
    (∫ ξ : ℝ, exp (((2*Real.pi*t*ξ:ℝ):ℂ)*I)*(𝓕 (CF g)) ξ)=(g t:ℂ) := by
  have H : Integrable (CF g) := Complex.ofRealCLM.integrable_comp hg
  have HI := H.fourier_inversion hFg (Complex.continuous_ofReal.continuousAt.comp (hgc.continuousAt (x:=t)))
  rw [Real.fourierIntegralInv_eq_fourierIntegral_neg,Real.fourierIntegral_real_eq_integral_exp_smul] at HI
  change _=CF g t
  rw [← HI]
  apply integral_congr_ae
  filter_upwards with ξ
  rw [smul_eq_mul]
  congr 2
  push_cast
  ring

theorem fourier_pair (f g : ℝ→ℝ) (hf : Integrable f) (hg : Integrable g) (hgc : Continuous g)
    (hFg : Integrable (𝓕 (CF g))) :
    ((∫ t : ℝ,f t*g t : ℝ):ℂ)=∫ ξ : ℝ, FT (CF f) (-2*Real.pi*ξ)*(𝓕 (CF g)) ξ := by
  let F := fun p : ℝ×ℝ => (f p.1:ℂ)*exp (((2*Real.pi*p.1*p.2:ℝ):ℂ)*I)*(𝓕 (CF g)) p.2
  have HF : Integrable F (volume.prod volume) := by
    have Hm : Integrable (fun p : ℝ×ℝ => ‖f p.1‖*‖(𝓕 (CF g)) p.2‖) (volume.prod volume) := hf.norm.mul_prod hFg.norm
    apply Integrable.mono' Hm
    · have hphase : Continuous (fun p : ℝ×ℝ => exp (((2*Real.pi*p.1*p.2:ℝ):ℂ)*I)) := by fun_prop
      have hfc : Integrable (CF f) := Complex.ofRealCLM.integrable_comp hf
      exact ((hfc.aestronglyMeasurable.comp_fst).mul hphase.aestronglyMeasurable).mul
        (hFg.aestronglyMeasurable.comp_snd)
    · filter_upwards with p
      unfold F
      rw [norm_mul,norm_mul,norm_exp_ofReal_mul_I,mul_one,Complex.norm_real]
  have H := integral_integral_swap (μ:=volume) (ν:=volume) (f:=fun t ξ => F (t,ξ)) HF
  have H1 : (∫ t : ℝ,∫ ξ : ℝ,F (t,ξ))=((∫ t : ℝ,f t*g t : ℝ):ℂ) := by
    rw [← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards with t
    unfold F
    simp only
    simp_rw [mul_assoc (f t:ℂ)]
    rw [integral_const_mul,inverse_point g hg hgc hFg]
    push_cast
    rfl
  have H2 : (∫ ξ : ℝ,∫ t : ℝ,F (t,ξ))=∫ ξ : ℝ,FT (CF f) (-2*Real.pi*ξ)*(𝓕 (CF g)) ξ := by
    apply integral_congr_ae
    filter_upwards with ξ
    unfold FT twist CF phase F
    rw [← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with t
    rw [show -(-2*Real.pi*ξ)*t=2*Real.pi*t*ξ by ring]
    unfold CF
    ring
  exact H1.symm.trans (H.trans H2)

#print axioms inverse_point
#print axioms fourier_pair
end ScalarFourierPairing
