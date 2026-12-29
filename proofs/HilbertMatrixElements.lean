import HilbertWilsonMass
import DualHahnOrthogonality

open MeasureTheory Set Filter
namespace HilbertMatrixElements
set_option maxHeartbeats 1000000
open DualHahnCore DualHahnGamma DualHahnGram DualHahnOrthogonality HilbertWilsonMass

noncomputable def hilbertEntry (α : ℝ) (i j : ℕ) : ℝ :=
    1/(α+(i:ℝ)+(j:ℝ))

theorem hilbert_symm (α : ℝ) (i j : ℕ) : hilbertEntry α i j=hilbertEntry α j i := by
  unfold hilbertEntry
  ring

theorem hilbert_jacobi_formula (α : ℝ) (ha : 0<α) (i j : ℕ) :
    J (edge α) (diag α) (fun k => hilbertEntry α k j) i =
      (((i:ℝ)+1)*((i:ℝ)+α))/((α+i+j)*(α+i+j+1)) -
        ((i:ℝ)*((i:ℝ)+α-1))/((α+i+j)*(α+i+j-1)) := by
  by_cases hi : i=0
  · subst i
    simp only [J,edge,diag,hilbertEntry,if_pos rfl,if_true,Nat.cast_zero,Nat.cast_one,zero_add,
      zero_mul,zero_div,sub_zero,sub_neg_eq_add,one_mul,add_zero,neg_zero]
    field_simp [show α+(j:ℝ)≠0 by positivity,show α+1+(j:ℝ)≠0 by positivity, show α+(j:ℝ)+1≠0 by positivity]
    <;> ring
  · have hi1 : 1 ≤ i := by omega
    have hiR : 1≤(i:ℝ) := by exact_mod_cast hi1
    have hj : 0≤(j:ℝ) := by positivity
    simp only [J,edge,diag,hilbertEntry,if_neg hi,Nat.cast_add,Nat.cast_one,Nat.cast_sub hi1]
    field_simp [show α+(i:ℝ)+(j:ℝ)≠0 by positivity,
      show α+((i:ℝ)+1)+(j:ℝ)≠0 by positivity,
      show α+(i:ℝ)+(j:ℝ)+1≠0 by positivity,
      show α+((i:ℝ)-1)+(j:ℝ)≠0 by linarith,
      show α+(i:ℝ)+(j:ℝ)-1≠0 by linarith]
    <;> ring

theorem hilbert_jacobi_commutes (α : ℝ) (ha : 0<α) (i j : ℕ) :
    J (edge α) (diag α) (fun k => hilbertEntry α k j) i =
      J (edge α) (diag α) (fun k => hilbertEntry α i k) j := by
  rw [show (fun k => hilbertEntry α i k)=(fun k => hilbertEntry α k i) by
    funext k; exact hilbert_symm α i k,hilbert_jacobi_formula α ha i j,hilbert_jacobi_formula α ha j i]
  by_cases H : i=0 ∧ j=0
  · simp [H.1,H.2]
  · have hij : 1 ≤ i+j := by omega
    have hR : 1≤(i:ℝ)+(j:ℝ) := by exact_mod_cast hij
    have hi : 0≤(i:ℝ) := by positivity
    have hj : 0≤(j:ℝ) := by positivity
    field_simp [show α+(i:ℝ)+(j:ℝ)≠0 by positivity,
      show α+(j:ℝ)+(i:ℝ)≠0 by positivity,
      show α+(i:ℝ)+(j:ℝ)+1≠0 by positivity,
      show α+(j:ℝ)+(i:ℝ)+1≠0 by positivity,
      show α+(i:ℝ)+(j:ℝ)-1≠0 by linarith,
      show α+(j:ℝ)+(i:ℝ)-1≠0 by linarith]
    <;> ring

noncomputable def κ (y : ℝ) : ℝ := multiplier (Real.sqrt y)

noncomputable def weightedY (α : ℝ) : Measure ℝ :=
  (spectralY α).withDensity (fun y => ENNReal.ofReal (κ y))

theorem κ_nonneg (y : ℝ) : 0≤κ y := (multiplier_bound _).1

theorem κ_continuous : Continuous κ := multiplier_continuous.comp Real.continuous_sqrt

theorem κ_ae (x : ℝ) : κ (x^2)=multiplier x := by
  unfold κ multiplier
  rw [Real.sqrt_sq_eq_abs]
  by_cases hx : 0≤x
  · rw [abs_of_nonneg hx]
  · rw [abs_of_neg (lt_of_not_ge hx),mul_neg,Real.cosh_neg]

theorem weighted_q_product_integrable (α : ℝ) (ha : 1/2≤α) (i j : ℕ) :
    Integrable (fun y => q α y i*q α y j) (weightedY α) := by
  unfold weightedY
  rw [integrable_withDensity_iff_integrable_smul' κ_continuous.measurable.ennreal_ofReal (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  simp_rw [ENNReal.toReal_ofReal (κ_nonneg _),smul_eq_mul]
  have H := (spectral_q_product_integrable α ha i j).abs.const_mul Real.pi
  apply Integrable.mono' H (κ_continuous.mul ((q_continuous α i).mul (q_continuous α j))).aestronglyMeasurable
  filter_upwards with y
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (κ_nonneg y)]
  exact mul_le_mul_of_nonneg_right (multiplier_bound _).2 (abs_nonneg _)

theorem weighted_spectral_integral (α : ℝ) (ha : 1/2≤α) (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ y, f y ∂weightedY α) = ∫ x in Ioi (0:ℝ), f (x^2)*density α x*multiplier x := by
  unfold weightedY
  rw [integral_withDensity_eq_integral_toReal_smul κ_continuous.measurable.ennreal_ofReal (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  simp_rw [ENNReal.toReal_ofReal (κ_nonneg _),smul_eq_mul]
  rw [spectral_integral α ha _ (κ_continuous.mul hf)]
  apply integral_congr_ae
  filter_upwards with x
  rw [κ_ae]
  ring

theorem gram_hilbert_eq (α : ℝ) (ha : 1/2≤α) (i j : ℕ) :
    gram (weightedY α) α i j=hilbertEntry α i j := by
  have hα : 0<α := by linarith
  have hd : ∀ i, edge α i≠0 := by
    intro i; unfold edge; exact neg_ne_zero.mpr (mul_ne_zero (by positivity) (by positivity))
  apply gram_unique (edge α) (diag α) hd _ _ (gram_jacobi_commutes (weightedY α) α hα (weighted_q_product_integrable α ha)) (hilbert_jacobi_commutes α hα) _ i j
  intro n
  unfold gram hilbertEntry
  have H : ∀ y, q α y 0=1 := by intro y; simp [q,coeff,basis]
  simp_rw [H,one_mul]
  rw [weighted_spectral_integral α ha _ (q_continuous α n),first_row α ha n]
  simp

theorem matrix_elements (α : ℝ) (ha : 1/2≤α) (i j : ℕ) :
    (∫ x in Ioi (0:ℝ), q α (x^2) i*q α (x^2) j*density α x*multiplier x) =
      1/(α+(i:ℝ)+(j:ℝ)) := by
  rw [← weighted_spectral_integral α ha (fun y => q α y i*q α y j) ((q_continuous α i).mul (q_continuous α j))]
  exact gram_hilbert_eq α ha i j

#print axioms hilbert_jacobi_commutes
#print axioms weighted_spectral_integral
#print axioms gram_hilbert_eq
#print axioms matrix_elements
end HilbertMatrixElements
