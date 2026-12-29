import FiniteCompressionUnit
import Mathlib.LinearAlgebra.Matrix.PosDef

open Matrix Finset
open scoped InnerProductSpace
namespace FiniteCompressionPositive
open FiniteExpDerivative FiniteCompressionUnit
set_option maxHeartbeats 1000000
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [Nontrivial V]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem compression_posDef (b : ι→V) (hb : Orthonormal ℝ b) (T : V→L[ℝ] V)
    (hTadj : T.adjoint=T) (m : ℝ) (hm : 0<m)
    (hT : ∀ x,m*‖x‖^2≤⟪T x,x⟫_ℝ) : (compression b T).PosDef := by
  constructor
  · ext i j
    simp only [Matrix.conjTranspose_apply,star_trivial,compression]
    rw [← ContinuousLinearMap.adjoint_inner_left,hTadj,real_inner_comm (T (b j))]
  · intro x hx
    have H : star x ⬝ᵥ (compression b T *ᵥ x)=⟪T (lincomb b x),lincomb b x⟫_ℝ := by
      rw [real_inner_comm]
      unfold dotProduct
      change (∑ i, (star x) i*(compression b T *ᵥ x) i)=_
      simp_rw [Pi.star_apply,star_trivial,compression_mulVec]
      change (∑ i,x i*⟪b i,T (lincomb b x)⟫_ℝ)=⟪∑ i,x i • b i,T (lincomb b x)⟫_ℝ
      rw [sum_inner]
      simp only [real_inner_smul_left]
    rw [H]
    have Hn : lincomb b x≠0 := by
      intro h
      apply hx
      funext i
      have Hi : ⟪lincomb b x,b i⟫_ℝ=x i := by
        unfold lincomb
        simpa using hb.inner_left_fintype x i
      rw [h,inner_zero_left] at Hi
      exact Hi.symm
    exact (mul_pos hm (sq_pos_of_pos (norm_pos_iff.mpr Hn))).trans_le (hT _)

#print axioms compression_posDef
end FiniteCompressionPositive
