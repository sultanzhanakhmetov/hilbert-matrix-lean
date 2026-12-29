import Hilbert18PositiveGram
open MeasureTheory Set Filter Finset Matrix
namespace Hilbert18SpectralBounds
open DualHahnCore ProjectedGramFactor DualHahnOrthogonality HilbertMatrixElements GramBasisChange ProjectedHilbertFactor Hilbert18Statement Hilbert18PositiveGram

theorem spectral_pos (α : ℝ) : ∀ᵐ y ∂spectralY α, 0<y := by
  unfold spectralY
  rw [ae_map_iff (by fun_prop : AEMeasurable (fun x : ℝ => x^2) (spectralX α)) measurableSet_Ioi]
  unfold spectralX
  apply (withDensity_absolutelyContinuous MassEvaluation.mu _).ae_le
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact sq_pos_of_pos hx

theorem kappa_positive (y : ℝ) : 0<κ y := by
  unfold κ HilbertWilsonMass.multiplier
  exact div_pos Real.pi_pos (Real.cosh_pos _)

theorem kappa_lt_pi {y : ℝ} (hy : 0<y) : κ y<Real.pi := by
  unfold κ HilbertWilsonMass.multiplier
  have hx : 0<Real.pi*Real.sqrt y := mul_pos Real.pi_pos (Real.sqrt_pos.2 hy)
  have hcos : 1<Real.cosh (Real.pi*Real.sqrt y) := by
    rw [← Real.cosh_zero, Real.cosh_lt_cosh, abs_zero, abs_of_pos hx]
    exact hx
  exact (div_lt_iff₀ (Real.cosh_pos _)).2 (by nlinarith [Real.pi_pos])

theorem gram_kappa_eq_hilbert (α : ℝ) (ha : 1/2≤α) (n : ℕ) :
    Qgram (spectralY α) α κ n = HilbertStatement.hilbert n α := by
  ext i j
  unfold Qgram
  have H := spectral_integral α ha _ (((q_continuous α i).mul (q_continuous α j)).mul κ_continuous)
  rw [H]
  have HH := matrix_elements α ha i j
  convert HH using 1
  · apply integral_congr_ae
    filter_upwards with x
    rw [κ_ae]
    ring
  · simp [HilbertStatement.hilbert]
    ring

theorem hilbert_posDef (α : ℝ) (ha : 1/2≤α) (n : ℕ) :
    (HilbertStatement.hilbert n α).PosDef := by
  rw [← gram_kappa_eq_hilbert α ha n]
  apply positive_gram α ha n κ κ_continuous Real.pi
  · intro y
    rw [abs_of_pos (kappa_positive y)]
    exact (HilbertWilsonMass.multiplier_bound _).2
  · exact ae_of_all _ kappa_positive

theorem complement_posDef (α : ℝ) (ha : 1/2≤α) (n : ℕ) :
    (1-(1/Real.pi) • HilbertStatement.hilbert n α).PosDef := by
  have H := Qgram_hilbert α 1 ha n
  change Qgram (spectralY α) α (fun y => 1-(1/Real.pi)*κ y) n =
      1-(1/Real.pi) • HilbertStatement.hilbert n α at H
  rw [← H]
  apply positive_gram α ha n (fun y => 1-(1/Real.pi)*κ y)
    (continuous_const.sub (continuous_const.mul κ_continuous)) 1
  · intro y
    have hκ : κ y≤Real.pi := (HilbertWilsonMass.multiplier_bound _).2
    have h0 : 0≤κ y := (kappa_positive y).le
    have hp : 0<Real.pi := Real.pi_pos
    rw [one_div, ← div_eq_inv_mul]
    have H₀ : 0≤κ y / Real.pi := div_nonneg h0 hp.le
    have H₁ : κ y / Real.pi≤1 := (div_le_iff₀ hp).2 (by simpa)
    rw [abs_of_nonneg (by linarith)]
    linarith
  · filter_upwards [spectral_pos α] with y hy
    have H := kappa_lt_pi hy
    rw [one_div, ← div_eq_inv_mul]
    have H' : κ y / Real.pi < 1 := (div_lt_iff₀ Real.pi_pos).2 (by simpa)
    linarith

#print axioms spectral_pos
#print axioms kappa_positive
#print axioms kappa_lt_pi
#print axioms gram_kappa_eq_hilbert
#print axioms hilbert_posDef
#print axioms complement_posDef
end Hilbert18SpectralBounds
