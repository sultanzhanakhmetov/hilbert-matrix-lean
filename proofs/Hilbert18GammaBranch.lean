import Hilbert18GammaPhase
open Complex Set MeasureTheory Filter
open scoped Topology
namespace Hilbert18GammaBranch
open Hilbert18Statement Hilbert18GammaPhase

theorem log_im_eq (u a : ℝ) (hu : 0<u) :
    (continuousLogLine u a).im=gammaPhase u a := by
  unfold continuousLogLine gammaPhase
  rw [Complex.add_im,Complex.ofReal_im,zero_add]
  have HC : Continuous (fun t : ℝ => I*gammaLogDeriv u t) := continuous_const.mul (gamma_log_deriv_continuous u hu)
  have H := Complex.imCLM.intervalIntegral_comp_comm (HC.intervalIntegrable (μ:=volume) 0 a)
  change (∫ t in (0:ℝ)..a, (I*gammaLogDeriv u t).im) =
      (∫ t in (0:ℝ)..a, I*gammaLogDeriv u t).im at H
  rw [← H]
  apply intervalIntegral.integral_congr
  intro t ht
  simp [gammaLogDeriv, Complex.mul_im]

theorem log_exponential (u a : ℝ) (hu : 0<u) :
    Complex.exp (continuousLogLine u a)=Complex.Gamma ((u:ℂ)+(a:ℂ)*I) := by
  let F : ℝ → ℂ := fun t => exp (continuousLogLine u t) / Gamma ((u:ℂ)+(t:ℂ)*I)
  have Hder : ∀ t : ℝ, HasDerivAt F 0 t := by
    intro t
    have Hg := HilbertCriticalRegularAmplitude.line_gamma_deriv u 1 t hu
    simp only [one_mul,ofReal_one] at Hg
    have Hn : Gamma ((u:ℂ)+(t:ℂ)*I)≠0 := Gamma_ne_zero_of_re_pos (by simpa)
    have HE := (log_line_deriv u t hu).cexp.div Hg Hn
    apply HE.congr_deriv
    unfold gammaLogDeriv
    have HH : I * (deriv Gamma ((u:ℂ)+(t:ℂ)*I) / Gamma ((u:ℂ)+(t:ℂ)*I)) * Gamma ((u:ℂ)+(t:ℂ)*I) = deriv Gamma ((u:ℂ)+(t:ℂ)*I)*1*I := by
      rw [mul_assoc,div_mul_cancel₀ _ Hn]
      ring
    rw [mul_assoc,HH,sub_self,zero_div]
  have HF := is_const_of_deriv_eq_zero (show Differentiable ℝ F from fun t => (Hder t).differentiableAt)
    (fun t => (Hder t).deriv) a 0
  have H0 : F 0=1 := by
    unfold F continuousLogLine
    simp only [intervalIntegral.integral_same,add_zero,ofReal_zero,zero_mul,Gamma_ofReal,
      ← ofReal_exp,Real.exp_log (Real.Gamma_pos_of_pos hu)]
    exact div_self (by exact_mod_cast (Real.Gamma_pos_of_pos hu).ne')
  rw [H0] at HF
  exact (div_eq_one_iff_eq (Gamma_ne_zero_of_re_pos (by simpa))).mp HF

#print axioms log_im_eq
#print axioms log_exponential
end Hilbert18GammaBranch
