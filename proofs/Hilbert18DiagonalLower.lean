import Hilbert18DiagonalRank
open Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace Hilbert18DiagonalLower
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem diagonal_norm_strict (d : ι → ℝ) (r : ℝ) (hr : 0≤r)
    (x : EuclideanSpace ℝ ι) (hx : x≠0)
    (hs : ∀ i, ¬d i>r → x i=0) :
    r*‖x‖ < ‖Matrix.toEuclideanLin (diagonal d) x‖ := by
  apply (sq_lt_sq₀ (mul_nonneg hr (norm_nonneg _)) (norm_nonneg _)).mp
  rw [mul_pow,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,Finset.mul_sum]
  have H (i : ι) : ‖(Matrix.toEuclideanLin (diagonal d) x) i‖^2 = (d i)^2*‖x i‖^2 := by
    rw [Matrix.toEuclideanLin_apply]
    change ‖(diagonal d *ᵥ (⇑x)) i‖^2=_
    rw [Matrix.mulVec_diagonal, norm_mul,mul_pow,Real.norm_eq_abs,sq_abs]
    rfl
  simp_rw [H]
  have hn : ∃ i, x i≠0 := by
    by_contra! h
    apply hx
    apply PiLp.ext
    intro i
    exact h i
  obtain ⟨i,hi⟩:=hn
  apply Finset.sum_lt_sum
  · intro j hj
    by_cases H : d j>r
    · have hd : r^2≤(d j)^2 := by nlinarith [sq_nonneg (d j-r)]
      exact mul_le_mul_of_nonneg_right hd (sq_nonneg _)
    · simp [hs j H]
  · refine ⟨i,mem_univ _,?_⟩
    have H : d i>r := by by_contra! h; exact hi (hs i (not_lt_of_ge h))
    have hdi : r^2<(d i)^2 := by nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr (ne_of_gt H))]
    exact mul_lt_mul_of_pos_right hdi (sq_pos_of_pos (norm_pos_iff.mpr hi))

theorem supported_kernel_trivial (d : ι → ℝ) (R : Matrix ι ι ℝ) (r : ℝ)
    (hr : 0≤r) (herr : ‖diagonal d-R‖≤r)
    (x : EuclideanSpace ℝ ι) (hx : ∀ i, ¬d i>r → x i=0) (hR : R *ᵥ (⇑x)=0) :
    x=0 := by
  by_contra H
  have Hlt := diagonal_norm_strict d r hr x H hx
  have Hle := (diagonal d-R).l2_opNorm_mulVec x
  change R *ᵥ x = 0 at hR
  rw [Matrix.sub_mulVec,hR,sub_zero] at Hle
  change ‖Matrix.toEuclideanLin (diagonal d) x‖ ≤ ‖diagonal d-R‖*‖x‖ at Hle
  exact (not_lt_of_ge (Hle.trans (mul_le_mul_of_nonneg_right herr (norm_nonneg _)))) Hlt

#print axioms diagonal_norm_strict
#print axioms supported_kernel_trivial
end Hilbert18DiagonalLower
