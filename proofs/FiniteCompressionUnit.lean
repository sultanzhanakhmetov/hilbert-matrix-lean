import FiniteCrossDerivative
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.InnerProductSpace.Orthonormal

open Matrix Finset
open scoped InnerProductSpace BigOperators
namespace FiniteCompressionUnit
open FiniteExpDerivative
set_option maxHeartbeats 1000000
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [Nontrivial V]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def lincomb (b : ι→V) (x : ι→ℝ) : V := ∑ i, x i • b i

theorem compression_mulVec (b : ι→V) (T : V→L[ℝ] V) (x : ι→ℝ) (i : ι) :
    (compression b T).mulVec x i=⟪b i,T (lincomb b x)⟫_ℝ := by
  simp only [Matrix.mulVec, dotProduct,compression,lincomb,map_sum,map_smul,inner_sum,real_inner_smul_right]
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem compression_unit (b : ι→V) (hb : Orthonormal ℝ b) (T : V→L[ℝ] V)
    (m : ℝ) (hm : 0<m) (hT : ∀ x,m*‖x‖^2≤⟪T x,x⟫_ℝ) :
    IsUnit (compression b T) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y hxy
  let z := x-y
  have H0 : (compression b T).mulVec z=0 := by
    simp [z,Matrix.mulVec_sub,hxy]
  have H1 (i : ι) : ⟪b i,T (lincomb b z)⟫_ℝ=0 := by rw [← compression_mulVec,H0]; rfl
  have H2 : ⟪T (lincomb b z),lincomb b z⟫_ℝ=0 := by
    rw [real_inner_comm]
    change ⟪∑ i, z i • b i,T (lincomb b z)⟫_ℝ=0
    rw [sum_inner]
    simp_rw [real_inner_smul_left,H1,mul_zero,Finset.sum_const_zero]
  have H3 : lincomb b z=0 := by
    have H := hT (lincomb b z)
    rw [H2] at H
    by_contra hz
    exact (not_lt_of_ge H) (mul_pos hm (sq_pos_of_pos (norm_pos_iff.mpr hz)))
  funext i
  have Hi : ⟪lincomb b z,b i⟫_ℝ=z i := by
    unfold lincomb
    simpa using hb.inner_left_fintype z i
  rw [H3,inner_zero_left] at Hi
  exact sub_eq_zero.mp Hi.symm

#print axioms compression_unit
end FiniteCompressionUnit
