import ChebyshevCommutator
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Tactic
open Filter Set Finset
open scoped Topology
namespace HilbertChebOperatorBound
open ChebyshevDifference ChebyshevCommutator
set_option maxHeartbeats 1000000

variable {A : Type*} [NormedRing A] [NormOneClass A]

theorem d_T_norm (x p : A) (hT : ∀ n,‖T x n‖≤1) (hU : ∀ n,‖U x n‖≤(n:ℝ)+1)
    (n : ℕ) : ‖d p (T x (n+1))‖≤((n:ℝ)+1)^2*‖d p x‖ := by
  let z := d p x
  have Hmix : ‖mix x z n‖≤((n:ℝ)*((n:ℝ)+1)/2)*‖z‖ := by
    unfold mix
    calc
      _ ≤ ∑ j∈range n,‖U x (n-1-j)*z*T x (j+1)‖ := norm_sum_le _ _
      _ ≤ ∑ j∈range n,((n:ℝ)-(j:ℝ))*‖z‖ := by
        apply sum_le_sum
        intro j hj
        have hj' := mem_range.mp hj
        have H1 := hU (n-1-j)
        have H2 := hT (j+1)
        have h1 : ‖U x (n-1-j)‖≤(n:ℝ)-(j:ℝ) := by
          have E : ((n-1-j:ℕ):ℝ)+1=(n:ℝ)-(j:ℝ) := by
            rw [show n-1-j=n-(j+1) by omega,Nat.cast_sub (by omega : j+1≤n),Nat.cast_add,Nat.cast_one]
            ring
          linarith
        calc
          _ ≤ ‖U x (n-1-j)*z‖*‖T x (j+1)‖ := norm_mul_le _ _
          _ ≤ ‖U x (n-1-j)*z‖*1 := mul_le_mul_of_nonneg_left H2 (norm_nonneg _)
          _ = ‖U x (n-1-j)*z‖ := by ring
          _ ≤ ‖U x (n-1-j)‖*‖z‖ := norm_mul_le _ _
          _ ≤ _ := mul_le_mul_of_nonneg_right h1 (norm_nonneg z)
      _ = _ := by
        rw [← sum_mul, sum_sub_distrib, sum_const,card_range,nsmul_eq_mul]
        have Hsum : (∑ j∈range n,(j:ℝ))=(n:ℝ)*((n:ℝ)-1)/2 := by
          induction n with
          | zero => simp
          | succ n ih => rw [sum_range_succ,ih,Nat.cast_succ];ring
        rw [Hsum]
        ring
  rw [d_T]
  change ‖U x n*z+2*mix x z n‖≤_
  calc
    _ ≤ ‖U x n*z‖+‖2*mix x z n‖ := norm_add_le _ _
    _ ≤ ‖U x n‖*‖z‖+‖(2:A)‖*‖mix x z n‖ :=
      add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ ≤ ((n:ℝ)+1)*‖z‖+2*(((n:ℝ)*((n:ℝ)+1)/2)*‖z‖) := by
      have htwo : ‖(2:A)‖≤2 := by
        rw [show (2:A)=1+1 by norm_num]
        exact (norm_add_le (1:A) 1).trans (by rw [norm_one]; norm_num)
      exact add_le_add (mul_le_mul_of_nonneg_right (hU n) (norm_nonneg _))
        (mul_le_mul htwo Hmix (norm_nonneg _) (by norm_num))
    _ = _ := by dsimp [z];ring

#print axioms d_T_norm
end HilbertChebOperatorBound
