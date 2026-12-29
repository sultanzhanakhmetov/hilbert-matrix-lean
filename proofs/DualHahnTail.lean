import DualHahnOrthogonality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

open MeasureTheory Set Filter Finset
open scoped BigOperators
namespace DualHahnTail
open DualHahnCore DualHahnGamma DualHahnOrthogonality

/-- Monomial moment growth follows entirely from the exact normalized
Newton moments. This provides the exponential-tail route to completeness. -/
theorem monomial_le_basis (α y : ℝ) (hα : 0<α) (hy : 0≤y) (n : ℕ) :
    y^n ≤ denom α n*basis α y n := by
  have h : y^n ≤ ∏ m ∈ range n, (y+((m:ℝ)+1/2)^2) := by
    rw [← show (∏ _m ∈ range n, y)=y^n by simp]
    exact prod_le_prod (fun _ _ => hy) (fun m _ => by nlinarith [sq_nonneg ((m:ℝ)+1/2)])
  rw [basis_product α y hα n]
  change y^n ≤ denom α n*((∏ m ∈ range n, (y+((m:ℝ)+1/2)^2))/denom α n)
  rwa [mul_div_cancel₀ _ (denom_pos α hα n).ne']

theorem monomial_integrable (α : ℝ) (hα : 1/2≤α) (n : ℕ) :
    Integrable (fun y : ℝ => y^n) (spectralY α) := by
  have H := (spectral_basis α hα n).1.const_mul (denom α n)
  apply Integrable.mono' H ((by fun_prop : Continuous (fun y : ℝ => y^n))).aestronglyMeasurable
  filter_upwards [spectral_nonneg α] with y hy
  rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hy _)]
  exact monomial_le_basis α y (by linarith) hy n

theorem monomial_moment_bound (α : ℝ) (hα : 1/2≤α) (n : ℕ) :
    (∫ y, y^n ∂spectralY α) ≤ denom α n := by
  have H := integral_mono_ae (monomial_integrable α hα n)
    ((spectral_basis α hα n).1.const_mul (denom α n))
    ((spectral_nonneg α).mono (fun y hy => monomial_le_basis α y (by linarith) hy n))
  rw [integral_const_mul,(spectral_basis α hα n).2,mul_one] at H
  exact H

theorem factorial_bound (α : ℝ) (hα : 0<α) (A : ℝ) (hA : 1≤A) (haA : α≤A) (n : ℕ) :
    denom α n ≤ A^n*((2*n).factorial:ℝ) := by
  have hp : (∏ m ∈ range n, (α+(m:ℝ))) ≤ A^n*(n.factorial:ℝ) := by
    calc
      _ ≤ ∏ m ∈ range n, A*((m:ℝ)+1) := by
        apply prod_le_prod (fun m _ => by positivity)
        intro m hm
        nlinarith [mul_nonneg (show 0≤A-1 by linarith) (show 0≤(m:ℝ) by positivity)]
      _ = _ := by
        rw [prod_mul_distrib,prod_const,card_range]
        congr 1
        exact_mod_cast Finset.prod_range_add_one_eq_factorial n
  have H : (n.factorial:ℝ)*(n.factorial:ℝ) ≤ ((2*n).factorial:ℝ) := by
    exact_mod_cast (Nat.le_of_dvd (Nat.factorial_pos (2*n)) (by
      simpa [two_mul] using Nat.factorial_mul_factorial_dvd_factorial_add n n))
  unfold denom
  calc
    _ ≤ (n.factorial:ℝ)*(A^n*(n.factorial:ℝ)) := mul_le_mul_of_nonneg_left hp (by positivity)
    _ = A^n*((n.factorial:ℝ)*(n.factorial:ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left H (by positivity)

theorem x_even_integrable (α : ℝ) (hα : 1/2≤α) (n : ℕ) :
    Integrable (fun x : ℝ => x^(2*n)) (spectralX α) := by
  have H := (monomial_integrable α hα n).comp_measurable (by fun_prop : Measurable (fun x : ℝ => x^2))
  simpa [Function.comp_def,pow_mul] using H

theorem x_even_moment_bound (α : ℝ) (hα : 1/2≤α) (n : ℕ) :
    (∫ x, x^(2*n) ∂spectralX α) ≤ denom α n := by
  have H := monomial_moment_bound α hα n
  unfold spectralY at H
  rw [integral_map (by fun_prop : AEMeasurable (fun x : ℝ => x^2) (spectralX α))
    ((by fun_prop : Continuous (fun y : ℝ => y^n))).aestronglyMeasurable] at H
  simpa [pow_mul] using H

theorem exponential_moment (α : ℝ) (hα : 1/2≤α) (s A : ℝ)
    (hs : 0<s) (hA : 1≤A) (haA : α≤A) (hsmall : s^2*A<1) :
    Integrable (fun x : ℝ => Real.exp (s*|x|)) (spectralX α) := by
  let F : ℕ → ℝ → ℝ := fun n x => (s*x)^(2*n)/((2*n).factorial:ℝ)
  have hF (n : ℕ) : Integrable (F n) (spectralX α) := by
    have H := ((x_even_integrable α hα n).const_mul (s^(2*n))).div_const (↑(2*n).factorial:ℝ)
    simpa [F,mul_pow] using H
  have hn (n : ℕ) (x : ℝ) : 0≤F n x := by
    unfold F
    rw [pow_mul]
    positivity
  have hbound (n : ℕ) : (∫ x, F n x ∂spectralX α) ≤ (s^2*A)^n := by
    dsimp [F]
    simp_rw [mul_pow]
    rw [integral_div,integral_const_mul]
    apply (div_le_iff₀ (by positivity)).mpr
    rw [pow_mul]
    calc
      _ ≤ (s^2)^n*denom α n := mul_le_mul_of_nonneg_left (x_even_moment_bound α hα n) (by positivity)
      _ ≤ (s^2)^n*(A^n*((2*n).factorial:ℝ)) :=
        mul_le_mul_of_nonneg_left (factorial_bound α (by linarith) A hA haA n) (by positivity)
      _ = _ := by ring
  have hcosh : Integrable (fun x : ℝ => Real.cosh (s*x)) (spectralX α) := by
    refine ⟨(by fun_prop : Continuous (fun x : ℝ => Real.cosh (s*x))).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    have E : (fun x : ℝ => ‖Real.cosh (s*x)‖ₑ) =
      fun x => ∑' n, ENNReal.ofReal (F n x) := by
      funext x
      rw [Real.enorm_eq_ofReal (Real.cosh_pos _).le,Real.cosh_eq_tsum,ENNReal.ofReal_tsum_of_nonneg (fun n => hn n x)]
      exact (Real.hasSum_cosh (s*x)).summable
    rw [E,lintegral_tsum (fun n => (hF n).aestronglyMeasurable.aemeasurable.ennreal_ofReal)]
    have HH (n : ℕ) : (∫⁻ x, ENNReal.ofReal (F n x) ∂spectralX α) =
      ENNReal.ofReal (∫ x, F n x ∂spectralX α) :=
      (ofReal_integral_eq_lintegral_ofReal (hF n) (ae_of_all _ (hn n))).symm
    simp_rw [HH]
    have hsumm : Summable (fun n => ∫ x, F n x ∂spectralX α) :=
      Summable.of_nonneg_of_le (fun n => integral_nonneg (hn n)) hbound
        (summable_geometric_of_lt_one (by positivity) hsmall)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => integral_nonneg (hn n)) hsumm]
    exact ENNReal.ofReal_lt_top
  apply Integrable.mono' (hcosh.const_mul 2)
    ((by fun_prop : Continuous (fun x : ℝ => Real.exp (s*|x|)))).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  have H : Real.cosh (s*|x|)=Real.cosh (s*x) := by
    by_cases hx : 0≤x
    · rw [abs_of_nonneg hx]
    · rw [abs_of_neg (lt_of_not_ge hx),mul_neg,Real.cosh_neg]
  rw [← H,Real.cosh_eq]
  linarith [Real.exp_pos (-(s*|x|))]

theorem exists_exponential_moment (α : ℝ) (hα : 1/2≤α) :
    ∃ s : ℝ, 0<s ∧ Integrable (fun x : ℝ => Real.exp (s*|x|)) (spectralX α) := by
  let A := max α 1
  have hA : 1≤A := le_max_right _ _
  have haA : α≤A := le_max_left _ _
  have hAp : 0<A := by linarith
  refine ⟨1/(2*A),by positivity,exponential_moment α hα _ A (by positivity) hA haA ?_⟩
  field_simp [hAp.ne']
  nlinarith

#print axioms monomial_le_basis
#print axioms monomial_moment_bound
#print axioms factorial_bound
#print axioms x_even_moment_bound
#print axioms exponential_moment
#print axioms exists_exponential_moment
end DualHahnTail
