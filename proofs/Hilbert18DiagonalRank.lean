import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic
open Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace Hilbert18DiagonalRank

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem diagonal_norm_le (d : ι → ℝ) (r : ℝ) (hr : 0≤r) (hd : ∀ i, |d i|≤r) :
    ‖diagonal d‖≤r := by
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ hr
  intro x
  change ‖Matrix.toEuclideanLin (diagonal d) x‖ ≤ r*‖x‖
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hr (norm_nonneg _))).mp
  rw [mul_pow,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have H : ‖(Matrix.toEuclideanLin (diagonal d) x) i‖^2 = (d i)^2*‖x i‖^2 := by
    rw [Matrix.toEuclideanLin_apply]
    change ‖(diagonal d *ᵥ (⇑x)) i‖^2=_
    rw [Matrix.mulVec_diagonal]
    change ‖d i*x i‖^2=_
    rw [norm_mul,mul_pow,Real.norm_eq_abs,sq_abs]
  rw [H]
  have hdi : (d i)^2≤r^2 := by nlinarith [abs_le.mp (hd i),sq_abs (d i)]
  exact mul_le_mul_of_nonneg_right hdi (sq_nonneg _)

noncomputable def retained (d : ι → ℝ) (r : ℝ) (i : ι) : ℝ :=
  if d i>r then d i else 0

theorem retained_rank (d : ι → ℝ) (r : ℝ) (hr : 0≤r) :
    (diagonal (retained d r)).rank = Fintype.card {i // d i>r} := by
  classical
  rw [Matrix.rank_diagonal]
  have H : ∀ i, retained d r i≠0 ↔ d i>r := by
    intro i
    unfold retained
    split_ifs with hh
    · simp [hh,(lt_of_le_of_lt hr hh).ne']
    · simp [hh]
  exact Fintype.card_congr (Equiv.subtypeEquivRight H)

theorem retained_error (d : ι → ℝ) (r : ℝ) (hr : 0≤r) (hd : ∀ i, 0≤d i) :
    ‖diagonal d-diagonal (retained d r)‖≤r := by
  rw [Matrix.diagonal_sub]
  apply diagonal_norm_le _ _ hr
  intro i
  change |d i-retained d r i|≤r
  unfold retained
  split_ifs with hh
  · simpa using hr
  · simpa [abs_of_nonneg (hd i)] using le_of_not_gt hh

#print axioms diagonal_norm_le
#print axioms retained_rank
#print axioms retained_error
end Hilbert18DiagonalRank
