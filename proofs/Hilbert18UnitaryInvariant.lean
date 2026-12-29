import Hilbert18DiagonalRank
open Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace Hilbert18UnitaryInvariant
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
open Hilbert18DiagonalRank

theorem unitary_norm_le_one (U : Matrix.unitaryGroup ι ℝ) :
    ‖(U : Matrix ι ι ℝ)‖≤1 := by
  have H := Matrix.l2_opNorm_conjTranspose_mul_self (U : Matrix ι ι ℝ)
  change ‖star (U : Matrix ι ι ℝ)*(U : Matrix ι ι ℝ)‖ =
    ‖(U : Matrix ι ι ℝ)‖*‖(U : Matrix ι ι ℝ)‖ at H
  rw [unitary.coe_star_mul_self U] at H
  have H1 : ‖(1 : Matrix ι ι ℝ)‖≤1 := by
    rw [← Matrix.diagonal_one]
    exact diagonal_norm_le _ _ zero_le_one (fun _=>by norm_num)
  nlinarith [norm_nonneg (U : Matrix ι ι ℝ)]

theorem star_unitary_norm_le_one (U : Matrix.unitaryGroup ι ℝ) :
    ‖star (U : Matrix ι ι ℝ)‖≤1 := by
  change ‖(U : Matrix ι ι ℝ)ᴴ‖≤1
  rw [Matrix.l2_opNorm_conjTranspose]
  exact unitary_norm_le_one U

theorem conjugate_norm_le (U : Matrix.unitaryGroup ι ℝ) (A : Matrix ι ι ℝ) :
    ‖(U : Matrix ι ι ℝ)*A*star (U : Matrix ι ι ℝ)‖≤‖A‖ := by
  have H1 := unitary_norm_le_one U
  have H2 := star_unitary_norm_le_one U
  calc
    _ ≤ ‖(U : Matrix ι ι ℝ)*A‖*‖star (U : Matrix ι ι ℝ)‖ := norm_mul_le _ _
    _ ≤ ‖(U : Matrix ι ι ℝ)*A‖*1 := mul_le_mul_of_nonneg_left H2 (norm_nonneg _)
    _ ≤ ‖(U : Matrix ι ι ℝ)‖*‖A‖ := by rw [mul_one]; exact norm_mul_le _ _
    _ ≤ 1*‖A‖ := mul_le_mul_of_nonneg_right H1 (norm_nonneg _)
    _ = _ := one_mul _

theorem conjugate_back (U : Matrix.unitaryGroup ι ℝ) (A : Matrix ι ι ℝ) :
    star (U : Matrix ι ι ℝ)*((U : Matrix ι ι ℝ)*A*star (U : Matrix ι ι ℝ))*(U : Matrix ι ι ℝ)=A := by
  rw [← mul_assoc,← mul_assoc,unitary.coe_star_mul_self,one_mul,mul_assoc,unitary.coe_star_mul_self,mul_one]

theorem conjugate_norm (U : Matrix.unitaryGroup ι ℝ) (A : Matrix ι ι ℝ) :
    ‖(U : Matrix ι ι ℝ)*A*star (U : Matrix ι ι ℝ)‖=‖A‖ := by
  apply le_antisymm (conjugate_norm_le U A)
  have H := conjugate_norm_le (star U) ((U : Matrix ι ι ℝ)*A*star (U : Matrix ι ι ℝ))
  change ‖star (U : Matrix ι ι ℝ)*((U : Matrix ι ι ℝ)*A*star (U : Matrix ι ι ℝ))*star (star (U : Matrix ι ι ℝ))‖≤_ at H
  rw [star_star,conjugate_back] at H
  exact H

theorem conjugate_rank_le (U : Matrix.unitaryGroup ι ℝ) (A : Matrix ι ι ℝ) :
    ((U : Matrix ι ι ℝ)*A*star (U : Matrix ι ι ℝ)).rank≤A.rank :=
  (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

theorem conjugate_rank (U : Matrix.unitaryGroup ι ℝ) (A : Matrix ι ι ℝ) :
    ((U : Matrix ι ι ℝ)*A*star (U : Matrix ι ι ℝ)).rank=A.rank := by
  apply le_antisymm (conjugate_rank_le U A)
  have H := conjugate_rank_le (star U) ((U : Matrix ι ι ℝ)*A*star (U : Matrix ι ι ℝ))
  change (star (U : Matrix ι ι ℝ)*((U : Matrix ι ι ℝ)*A*star (U : Matrix ι ι ℝ))*star (star (U : Matrix ι ι ℝ))).rank≤_ at H
  rw [star_star,conjugate_back] at H
  exact H

#print axioms unitary_norm_le_one
#print axioms star_unitary_norm_le_one
#print axioms conjugate_norm_le
#print axioms conjugate_back
#print axioms conjugate_norm
#print axioms conjugate_rank_le
#print axioms conjugate_rank
end Hilbert18UnitaryInvariant
