import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

open MeasureTheory Set Filter Complex
open scoped Topology FourierTransform InnerProductSpace
namespace FourierC2Integrable

theorem fourier_norm_le (f : ℝ → ℂ) (t : ℝ) :
    ‖𝓕 f t‖≤∫ x, ‖f x‖ := by
  rw [Real.fourierIntegral_real_eq_integral_exp_smul]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  apply integral_congr_ae
  filter_upwards with x
  rw [norm_smul,norm_exp_ofReal_mul_I,one_mul]

theorem fourier_continuous (f : ℝ → ℂ) (hf : Integrable f) : Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hf

/-- The Fourier transform is absolutely integrable if the function and
its first two (continuous) derivatives are absolutely integrable. -/
theorem fourier_integrable_of_C2 (f : ℝ → ℂ) (hf : Integrable f)
    (hd : Differentiable ℝ f) (hd' : Differentiable ℝ (deriv f))
    (hf1 : Integrable (deriv f)) (hf2 : Integrable (deriv (deriv f))) :
    Integrable (𝓕 f) := by
  let N := ∫ x, ‖f x‖
  let M := (∫ x, ‖deriv (deriv f) x‖)/(2*Real.pi)^2
  have hN : 0≤N := integral_nonneg (fun _ => norm_nonneg _)
  have hM : 0≤M := div_nonneg (integral_nonneg (fun _ => norm_nonneg _)) (sq_nonneg _)
  have hπ : 0<2*Real.pi := by positivity
  have H0 (t : ℝ) : ‖𝓕 f t‖≤N := fourier_norm_le f t
  have H2 (t : ℝ) : t^2*‖𝓕 f t‖≤M := by
    have H := fourier_norm_le (deriv (deriv f)) t
    rw [Real.fourierIntegral_deriv hf1 hd' hf2] at H
    rw [Real.fourierIntegral_deriv hf hd hf1] at H
    simp only [norm_smul,norm_mul,Complex.norm_real,Complex.norm_I,mul_one,Complex.norm_natCast,
      Nat.cast_ofNat,Real.norm_eq_abs,abs_of_nonneg Real.pi_pos.le] at H
    norm_num at H
    have E : |t| * |t|=t^2 := by rw [← pow_two,sq_abs]
    unfold M
    apply (le_div_iff₀ (sq_pos_of_pos hπ)).mpr
    convert H using 1
    calc
      _ = (2*Real.pi)^2 * ‖𝓕 f t‖ * (t^2) := by ring
      _ = (2*Real.pi)^2 * ‖𝓕 f t‖ * (|t| * |t|) := by rw [E]
      _ = _ := by ring
  have HM := integrable_inv_one_add_sq.const_mul (2*(N+M))
  apply Integrable.mono' HM (fourier_continuous f hf).aestronglyMeasurable
  filter_upwards with t
  change ‖𝓕 f t‖≤2*(N+M)*(1+t^2)⁻¹
  rw [← div_eq_mul_inv]
  apply (le_div_iff₀ (by positivity : 0<1+t^2)).mpr
  by_cases ht : t^2≤1
  · nlinarith [H0 t,mul_nonneg (norm_nonneg (𝓕 f t)) (sub_nonneg.mpr ht)]
  · have Ht : 1≤t^2 := by linarith
    nlinarith [H2 t,mul_nonneg (norm_nonneg (𝓕 f t)) (sub_nonneg.mpr Ht)]

#print axioms fourier_integrable_of_C2
end FourierC2Integrable
