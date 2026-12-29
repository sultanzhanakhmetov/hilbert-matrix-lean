import ProjectedGramFactor

open MeasureTheory Set Filter Finset Matrix
open scoped BigOperators
namespace GramBasisChange
open DualHahnCore ProjectedGramFactor

noncomputable def A (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := fun i j => coeff j i

theorem q_sum (α y : ℝ) (n : ℕ) (j : Fin n) :
    q α y j = ∑ k : Fin n, A n k j*basis α y k := by
  unfold q A
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => coeff (j:ℕ) k*basis α y k)]
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro k hk hnot
  have h' : (j:ℕ)<k := by simp only [Finset.mem_range] at hnot; omega
  rw [coeff_vanish h',zero_mul]

theorem A_det_sq (n : ℕ) : (A n).det*(A n).det=1 := by
  have htri : (A n).BlockTriangular id := by
    intro i j hij
    unfold A
    exact coeff_vanish hij
  rw [Matrix.det_of_upperTriangular htri,← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro i hi
  simp [A,coeff,← mul_pow]

noncomputable def Qgram (μ : Measure ℝ) (α : ℝ) (h : ℝ → ℝ) (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ := fun i j => ∫ y, q α y i*q α y j*h y ∂μ

theorem Qgram_eq (μ : Measure ℝ) (α : ℝ) (h : ℝ → ℝ) (n : ℕ)
    (hi : ∀ i j : Fin n, Integrable (fun y => basis α y i*basis α y j*h y) μ) :
    Qgram μ α h n = (A n)ᵀ*Hgram μ α h n*A n := by
  ext i j
  unfold Qgram
  have E : (fun y => q α y i*q α y j*h y) = fun y =>
      ∑ k : Fin n, ∑ l : Fin n, (A n l i*A n k j)*(basis α y l*basis α y k*h y) := by
    funext y
    rw [q_sum α y n i,q_sum α y n j]
    simp_rw [Finset.sum_mul,Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k hk
    apply Finset.sum_congr rfl
    intro l hl
    ring
  rw [E,integral_finset_sum]
  · simp_rw [integral_finset_sum _ (fun l hl => (hi l _).const_mul _),integral_const_mul]
    simp only [Matrix.mul_apply,Matrix.transpose_apply,Hgram,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k hk
    apply Finset.sum_congr rfl
    intro l hl
    ring
  · intro k hk
    exact integrable_finset_sum _ (fun l _ => (hi l k).const_mul _)

theorem Qgram_det (μ : Measure ℝ) (α : ℝ) (h : ℝ → ℝ) (n : ℕ)
    (hi : ∀ i j : Fin n, Integrable (fun y => basis α y i*basis α y j*h y) μ) :
    (Qgram μ α h n).det=(Hgram μ α h n).det := by
  rw [Qgram_eq μ α h n hi,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose]
  rw [show (A n).det*(Hgram μ α h n).det*(A n).det=(Hgram μ α h n).det*((A n).det*(A n).det) by ring,A_det_sq n,mul_one]

#print axioms q_sum
#print axioms A_det_sq
#print axioms Qgram_det
end GramBasisChange
