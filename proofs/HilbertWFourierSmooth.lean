import HilbertAmplitudeDerivatives
import HilbertWContourMoments
import HilbertFourierIBP
import Mathlib.Analysis.Fourier.FourierTransformDeriv
open Filter Set Complex MeasureTheory
open scoped Topology FourierTransform
namespace HilbertWFourierSmooth
open HilbertWContourMoments HilbertReflectedPole HilbertFourierIBP HilbertPolyExpIntegrable
set_option maxHeartbeats 1000000

theorem W_moment_norm_integrable (a : ℝ) (m : ℕ) :
    Integrable (fun x:ℝ=>‖x‖^m*‖Wc a (x:ℂ)‖) := by
  obtain ⟨C,hC,H⟩:=moment_strip_norm a (1/4) (by norm_num) (by norm_num) m
  apply Integrable.mono' ((major_integrable m (Real.pi/2) (by positivity)).const_mul C)
  · exact ((continuous_norm.pow m).mul ((HilbertAmplitudeDerivatives.Wc_smooth a).continuous.norm)).aestronglyMeasurable
  · filter_upwards with x
    have HX := H (x:ℂ) (by norm_num)
    unfold moment at HX
    rw [norm_mul,norm_pow,Complex.norm_real,ofReal_re] at HX
    simpa [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤‖x‖^m*‖Wc a (x:ℂ)‖)] using HX

theorem W_moment_integrable (a : ℝ) (m : ℕ) :
    Integrable (fun x:ℝ=>x^m • Wc a (x:ℂ)) := by
  apply Integrable.mono' (W_moment_norm_integrable a m)
    ((by fun_prop : Continuous (fun x:ℝ=>x^m)).aestronglyMeasurable.smul
      (HilbertAmplitudeDerivatives.Wc_smooth a).continuous.aestronglyMeasurable)
  filter_upwards with x
  rw [norm_smul,norm_pow]

theorem W_osc_smooth (a : ℝ) (m : ℕ) :
    ContDiff ℝ m (oscFT (fun x:ℝ=>Wc a (x:ℂ))) := by
  have H := Real.contDiff_fourierIntegral (f:=fun x:ℝ=>Wc a (x:ℂ))
    (N:=m) (fun n _=>W_moment_norm_integrable a n)
  rw [show oscFT (fun x:ℝ=>Wc a (x:ℂ)) = fun t:ℝ=>𝓕 (fun x:ℝ=>Wc a (x:ℂ)) (-t/(2*Real.pi)) from funext (oscFT_eq _)]
  exact H.comp (by fun_prop)

theorem W_osc_deriv (a : ℝ) (m : ℕ) (T : ℝ) :
    iteratedDeriv m (oscFT (fun x:ℝ=>Wc a (x:ℂ))) T =
      I^m*(∫ x:ℝ,Complex.exp (((x*T:ℝ):ℂ)*I)*(x:ℂ)^m*Wc a (x:ℂ)) := by
  let f : ℝ→ℂ := fun x=>Wc a (x:ℂ)
  have HF := Real.contDiff_fourierIntegral (f:=f) (N:=m) (fun n _=>W_moment_norm_integrable a n)
  have E : oscFT f =fun t:ℝ=>𝓕 f ((-1/(2*Real.pi))*t) := by
    funext t
    rw [oscFT_eq]
    congr 1
    ring
  change iteratedDeriv m (oscFT f) T=_
  rw [E,iteratedDeriv_comp_const_smul HF,Real.iteratedDeriv_fourierIntegral (N:=m)
    (fun n _=>W_moment_integrable a n) (by simp)]
  dsimp only
  rw [Real.fourierIntegral_real_eq_integral_exp_smul,Complex.real_smul,← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  simp only [smul_eq_mul]
  push_cast
  have H : ((-2:ℂ)*Real.pi*I*x)^m*(((-1:ℂ)/(2*Real.pi))^m)=I^m*(x:ℂ)^m := by
    rw [← mul_pow,← mul_pow]
    congr 1
    field_simp [Real.pi_ne_zero] <;> ring
  have HE : -2*Real.pi*x*(-1/(2*Real.pi)*T)=x*T := by field_simp [Real.pi_ne_zero] <;> ring
  rw [show (-2:ℂ)*Real.pi*x*(((-1:ℂ)/(2*Real.pi))*T)=x*T by field_simp [Real.pi_ne_zero] <;> ring]
  try dsimp [f]
  -- isolate common exponent and moment multiplier
  linear_combination (Complex.exp ((x:ℂ)*T*I)*Wc a (x:ℂ))*H

theorem W_osc_deriv_decay (a r : ℝ) (hr : 0<r) (hr' : r<1/2) (m : ℕ) :
    ∃ C>0,∀ T≥0,‖iteratedDeriv m (oscFT (fun x:ℝ=>Wc a (x:ℂ))) T‖≤C*Real.exp (-r*T) := by
  obtain ⟨C,hC,H⟩:=moment_fourier_decay a r hr hr' m
  refine ⟨C,hC,?_⟩
  intro T hT
  rw [W_osc_deriv,norm_mul,norm_pow,norm_I,one_pow,one_mul]
  exact H T hT

#print axioms W_osc_smooth
#print axioms W_osc_deriv_decay
end HilbertWFourierSmooth
