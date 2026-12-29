import ExponentialMomentUniqueness
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue

open MeasureTheory Set Filter
open scoped Topology
namespace SignedMomentUniqueness

theorem positive_part_integrable (μ : Measure ℝ) (u v : ℝ → ℝ)
    (hu : Measurable u) (hv : Measurable v)
    (h : Integrable (fun x => |u x| * |v x|) μ) :
    Integrable (fun x => max (u x) 0*v x) μ := by
  apply Integrable.mono' h ((hu.max measurable_const).mul hv).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (le_max_right _ _)]
  exact mul_le_mul_of_nonneg_right (max_le (le_abs_self _) (abs_nonneg _)) (abs_nonneg _)

theorem exp_moment_signed_zero (μ : Measure ℝ) [IsFiniteMeasure μ]
    (u : ℝ → ℝ) (hu : Measurable u) (s : ℝ) (hs : 0<s)
    (hi : Integrable u μ)
    (he : Integrable (fun x => |u x| * Real.exp (s*|x|)) μ)
    (hm_int : ∀ n : ℕ, Integrable (fun x => x^n*u x) μ)
    (hm : ∀ n : ℕ, (∫ x, x^n*u x ∂μ)=0) :
    u =ᵐ[μ] 0 := by
  let p := μ.withDensity (fun x => ENNReal.ofReal (u x))
  let q := μ.withDensity (fun x => ENNReal.ofReal (-u x))
  have hpmeas : Measurable (fun x => ENNReal.ofReal (u x)) := hu.ennreal_ofReal
  have hqmeas : Measurable (fun x => ENNReal.ofReal (-u x)) := hu.neg.ennreal_ofReal
  have hp1 : Integrable (fun x => max (u x) 0) μ := by
    apply Integrable.mono' hi.abs (hu.max measurable_const).aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
    exact max_le (le_abs_self _) (abs_nonneg _)
  have hq1 : Integrable (fun x => max (-u x) 0) μ := by
    apply Integrable.mono' hi.abs (hu.neg.max measurable_const).aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
    exact max_le (neg_le_abs _) (abs_nonneg _)
  letI : IsFiniteMeasure p := by
    apply isFiniteMeasure_withDensity
    have H := ofReal_integral_eq_lintegral_ofReal hp1 (ae_of_all _ (fun x => le_max_right (u x) 0))
    have J : (fun x => ENNReal.ofReal (u x)) = fun x => ENNReal.ofReal (max (u x) 0) := by
      funext x
      simp [ENNReal.ofReal_max]
    rw [J,← H]
    exact ENNReal.ofReal_ne_top
  letI : IsFiniteMeasure q := by
    apply isFiniteMeasure_withDensity
    have H := ofReal_integral_eq_lintegral_ofReal hq1 (ae_of_all _ (fun x => le_max_right (-u x) 0))
    have J : (fun x => ENNReal.ofReal (-u x)) = fun x => ENNReal.ofReal (max (-u x) 0) := by
      funext x
      simp [ENNReal.ofReal_max]
    rw [J,← H]
    exact ENNReal.ofReal_ne_top
  have h_exp_p : Integrable (fun x : ℝ => Real.exp (s*|x|)) p := by
    unfold p
    rw [integrable_withDensity_iff_integrable_smul' hpmeas (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
    simp only [ENNReal.toReal_ofReal',smul_eq_mul]
    exact positive_part_integrable μ u _ hu (by fun_prop)
      (by simpa [abs_of_nonneg (Real.exp_nonneg _)] using he)
  have h_exp_q : Integrable (fun x : ℝ => Real.exp (s*|x|)) q := by
    unfold q
    rw [integrable_withDensity_iff_integrable_smul' hqmeas (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
    simp only [ENNReal.toReal_ofReal',smul_eq_mul]
    exact positive_part_integrable μ (fun x => -u x) _ hu.neg (by fun_prop)
      (by simpa [abs_neg,abs_of_nonneg (Real.exp_nonneg _)] using he)
  have h_moment_p (n : ℕ) : Integrable (fun x => max (u x) 0*x^n) μ := by
    apply positive_part_integrable μ u _ hu (by fun_prop)
    convert (hm_int n).abs using 1
    funext x
    rw [abs_mul,mul_comm]
  have h_moment_q (n : ℕ) : Integrable (fun x => max (-u x) 0*x^n) μ := by
    apply positive_part_integrable μ (fun x => -u x) _ hu.neg (by fun_prop)
    convert (hm_int n).abs using 1
    funext x
    rw [abs_neg,abs_mul,mul_comm]
  have Hmom (n : ℕ) : (∫ x : ℝ, x^n ∂p) = ∫ x : ℝ, x^n ∂q := by
    unfold p q
    rw [integral_withDensity_eq_integral_toReal_smul hpmeas (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)),
        integral_withDensity_eq_integral_toReal_smul hqmeas (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
    simp only [ENNReal.toReal_ofReal',smul_eq_mul]
    have H := integral_sub (h_moment_p n) (h_moment_q n)
    have E : (fun x => max (u x) 0*x^n-max (-u x) 0*x^n) = fun x => x^n*u x := by
      funext x
      by_cases hx : 0≤u x
      · rw [max_eq_left hx,max_eq_right (by linarith : -u x≤0)]
        ring
      · rw [max_eq_right (le_of_not_ge hx),max_eq_left (by linarith : 0≤ -u x)]
        ring
    rw [E,hm n] at H
    linarith
  have Heq : p=q := ExponentialMomentUniqueness.measure_eq_of_moments p q s hs h_exp_p h_exp_q Hmom
  have Hp := Measure.rnDeriv_withDensity μ hpmeas
  have Hq := Measure.rnDeriv_withDensity μ hqmeas
  change p.rnDeriv μ =ᵐ[μ] fun x => ENNReal.ofReal (u x) at Hp
  change q.rnDeriv μ =ᵐ[μ] fun x => ENNReal.ofReal (-u x) at Hq
  rw [Heq] at Hp
  filter_upwards [Hp.symm.trans Hq] with x hx
  have H := congrArg ENNReal.toReal hx
  simp only [ENNReal.toReal_ofReal'] at H
  change u x=0
  by_cases h : 0≤u x
  · rw [max_eq_left h,max_eq_right (by linarith : -u x≤0)] at H
    exact H
  · rw [max_eq_right (le_of_not_ge h),max_eq_left (by linarith : 0≤ -u x)] at H
    linarith

#print axioms exp_moment_signed_zero
end SignedMomentUniqueness
