import Hilbert18EigenBounds
import Hilbert18DetProduct
import Hilbert18RelativeThreshold
open Matrix Finset
namespace Hilbert18SortedSpectrum
open Hilbert18Statement Hilbert18EigenBounds Hilbert18RelativeThreshold

noncomputable def specEquiv (n : ℕ) : Fin (Fintype.card (Fin n)) ≃ Fin n :=
  Fintype.equivOfCardEq (Fintype.card_fin _)

theorem lambda_eq (n : ℕ) (α : ℝ) (i : Fin (Fintype.card (Fin n))) :
    lambda n α i=(hilbert_hermitian n α).eigenvalues (specEquiv n i) := by
  simp [lambda, Matrix.IsHermitian.eigenvalues, specEquiv]

theorem sorted_bounds (n : ℕ) (α : ℝ) (ha : 1/2≤α)
    (i : Fin (Fintype.card (Fin n))) : 0<lambda n α i ∧ lambda n α i<Real.pi := by
  rw [lambda_eq]
  exact eigenvalue_bounds n α ha _

theorem freq_antitone (x y : ℝ) (hx : 0<x) (hy : 0<y)
    (hxπ : x<Real.pi) (hyπ : y<Real.pi) (hxy : x≤y) : freq y≤freq x := by
  have hfx := freq_pos x hx hxπ
  have hfy := freq_pos y hy hyπ
  have H : Real.cosh (Real.pi*freq y) ≤ Real.cosh (Real.pi*freq x) := by
    rw [cosh_freq x hx hxπ, cosh_freq y hy hyπ]
    exact div_le_div_of_nonneg_left Real.pi_pos.le hx hxy
  rw [Real.cosh_le_cosh,abs_of_nonneg (by positivity : 0≤Real.pi*freq y),
    abs_of_nonneg (by positivity : 0≤Real.pi*freq x)] at H
  exact (mul_le_mul_left Real.pi_pos).mp H

theorem frequencies_monotone (n : ℕ) (α : ℝ) (ha : 1/2≤α) :
    Monotone (fun i => freq (lambda n α i)) := by
  intro i j hij
  have Hi := sorted_bounds n α ha i
  have Hj := sorted_bounds n α ha j
  exact freq_antitone _ _ Hj.1 Hi.1 Hj.2 Hi.2 (lambda_antitone n α hij)

theorem sorted_det_product (n : ℕ) (α β : ℝ) :
    HilbertStatement.detHilbert n α β =
      ∏ i : Fin (Fintype.card (Fin n)), (1-(β/Real.pi)*lambda n α i) := by
  rw [Hilbert18DetProduct.hilbert_det_product]
  symm
  apply Fintype.prod_equiv (specEquiv n)
  intro i
  rw [lambda_eq]

#print axioms lambda_eq
#print axioms sorted_bounds
#print axioms freq_antitone
#print axioms frequencies_monotone
#print axioms sorted_det_product
end Hilbert18SortedSpectrum
