import ProjectedHilbertFactor
import Hilbert18Statement
open MeasureTheory Set Filter Finset Matrix
namespace Hilbert18PositiveGram
open DualHahnCore ProjectedGramFactor DualHahnOrthogonality HilbertMatrixElements GramBasisChange ProjectedHilbertFactor

theorem positive_gram (α : ℝ) (ha : 1/2≤α) (n : ℕ) (h : ℝ → ℝ)
    (hh : Continuous h) (M:ℝ) (hM : ∀ y, |h y| ≤ M)
    (hpos : ∀ᵐ y ∂spectralY α, 0 < h y) :
    (Qgram (spectralY α) α h n).PosDef := by
  have hi : ∀ i j : Fin n, Integrable (fun y => q α y i*q α y j*h y) (spectralY α) := by
    intro i j
    have H := (spectral_q_product_integrable α ha i j).abs.const_mul M
    apply Integrable.mono' H (((q_continuous α i).mul (q_continuous α j)).mul hh).aestronglyMeasurable
    filter_upwards with y
    rw [Real.norm_eq_abs,abs_mul,abs_mul]
    rw [mul_comm M]
    exact mul_le_mul_of_nonneg_left (hM y) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  constructor
  · ext i j
    simp only [Matrix.conjTranspose_apply,star_trivial,Qgram]
    apply integral_congr_ae
    filter_upwards with y
    ring
  · intro v hv
    change 0 < v ⬝ᵥ (Qgram (spectralY α) α h n *ᵥ v)
    rw [quadratic_gram _ _ _ _ hi]
    have hP := P_sq_integrable α ha n v
    have hPc : Continuous (P α v) := by
      unfold P
      exact continuous_finset_sum _ (fun i _ => continuous_const.mul (q_continuous α i))
    have hboth : Integrable (fun y => (P α v y)^2*h y) (spectralY α) := by
      apply Integrable.mono' (hP.abs.const_mul M) ((hPc.pow 2).mul hh).aestronglyMeasurable
      filter_upwards with y
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg _)]
      rw [mul_comm M]
      exact mul_le_mul_of_nonneg_left (hM y) (sq_nonneg _)
    have hnn : 0 ≤ᵐ[spectralY α] fun y => (P α v y)^2*h y := by
      filter_upwards [hpos] with y hy
      exact mul_nonneg (sq_nonneg _) hy.le
    have Hnonneg := integral_nonneg_of_ae hnn
    by_contra! H
    have hz : (∫ y, (P α v y)^2*h y ∂spectralY α)=0 := le_antisymm H Hnonneg
    have Hz := (integral_eq_zero_iff_of_nonneg_ae hnn hboth).mp hz
    have HP0 : (fun y => (P α v y)^2) =ᵐ[spectralY α] 0 := by
      filter_upwards [Hz,hpos] with y hy hposy
      have Hy : (P α v y)^2*h y = 0 := hy
      exact (mul_eq_zero.mp Hy).resolve_right hposy.ne'
    have HP := integral_congr_ae HP0
    rw [P_sq_mass α ha n v] at HP
    simp only [Pi.zero_apply, integral_zero] at HP
    have hsum : ∀ i : Fin n, (v i)^2=0 := by
      have H := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (v i))).mp HP
      exact fun i => H i (mem_univ _)
    apply hv
    funext i
    have := hsum i
    exact sq_eq_zero_iff.mp this

#print axioms positive_gram
end Hilbert18PositiveGram
