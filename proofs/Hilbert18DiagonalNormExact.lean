import Hilbert18DiagonalRank
open Matrix
open scoped Matrix.Norms.L2Operator
namespace Hilbert18DiagonalNormExact
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem entry_le_norm (d : ι → ℝ) (i : ι) :
    |d i|≤‖diagonal d‖ := by
  let x := EuclideanSpace.single i (1:ℝ)
  have H := (diagonal d).l2_opNorm_mulVec x
  have Hx : ‖x‖=1 := by simp [x,EuclideanSpace.norm_single]
  have E : (EuclideanSpace.equiv ι ℝ).symm (diagonal d *ᵥ x) = EuclideanSpace.single i (d i) := by
    apply PiLp.ext
    intro j
    change (diagonal d *ᵥ (⇑x)) j = _
    rw [Matrix.mulVec_diagonal]
    change d j*x j = _
    by_cases hh : i=j
    · subst j; simp [x,EuclideanSpace.single_apply]
    · simp [x,EuclideanSpace.single_apply,Pi.single_apply,Ne.symm hh]
  rw [E,EuclideanSpace.norm_single,Hx,mul_one,Real.norm_eq_abs] at H
  exact H

theorem norm_eq_at_max (d : ι → ℝ) (i : ι) (hi : ∀ j, |d j|≤|d i|) :
    ‖diagonal d‖=|d i| :=
  le_antisymm (Hilbert18DiagonalRank.diagonal_norm_le d _ (abs_nonneg _) hi) (entry_le_norm d i)

#print axioms entry_le_norm
#print axioms norm_eq_at_max
end Hilbert18DiagonalNormExact
