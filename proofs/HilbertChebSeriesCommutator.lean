import HilbertChebOperatorBound
import Mathlib.Analysis.Normed.Operator.Mul
open Filter Set Finset
open scoped Topology
namespace HilbertChebSeriesCommutator
open ChebyshevDifference ChebyshevCommutator HilbertChebOperatorBound
set_option maxHeartbeats 1000000
variable {A : Type*} [NormedRing A] [NormOneClass A] [NormedAlgebra ℝ A] [CompleteSpace A]

theorem weighted_coeff_summable (a : ℕ→ℝ) (h : Summable (fun n=> |a n| *((n:ℝ)+1)^2)) :
    Summable (fun n=>|a n|) := by
  apply Summable.of_nonneg_of_le (fun _=>abs_nonneg _) _ h
  intro n
  have H : (1:ℝ)≤(n:ℝ)+1 := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  have HH : (1:ℝ)≤((n:ℝ)+1)^2 := by nlinarith
  exact le_mul_of_one_le_right (abs_nonneg _) HH

theorem commutation_bound (x p : A) (hT : ∀ n, ‖T x n‖≤1)
    (hU : ∀ n,‖U x n‖≤(n:ℝ)+1)
    (a0 : ℝ) (a : ℕ→ℝ) (hs : Summable (fun n=>|a n| *((n:ℝ)+1)^2))
    (M : ℝ) (hM : 0≤M) (hbound : ‖d p x‖≤M) :
    ‖d p (a0 • (1:A)+∑' n,a n • T x (n+1))‖≤M*(∑' n, |a n| *((n:ℝ)+1)^2) := by
  have Habs := weighted_coeff_summable a hs
  have Hterms : Summable (fun n => a n • T x (n+1)) := by
    apply Summable.of_norm_bounded Habs
    intro n
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (hT _)
  have Hd (n : ℕ) : ‖a n • d p (T x (n+1))‖≤M*(|a n| *((n:ℝ)+1)^2) := by
    rw [norm_smul,Real.norm_eq_abs]
    calc
      _ ≤ |a n| *(((n:ℝ)+1)^2*‖d p x‖) := mul_le_mul_of_nonneg_left (d_T_norm x p hT hU n) (abs_nonneg _)
      _ ≤ |a n| *(((n:ℝ)+1)^2*M) := by gcongr
      _ = _ := by ring
  have Hdn : Summable (fun n=>‖a n • d p (T x (n+1))‖) :=
    Summable.of_nonneg_of_le (fun _=>norm_nonneg _) Hd (hs.mul_left _)
  have E : d p (a0 • (1:A)+∑' n,a n • T x (n+1))=∑' n,a n • d p (T x (n+1)) := by
    rw [d_add]
    have E0 : d p (a0 • (1:A))=0 := by unfold d; simp [mul_smul_comm,smul_mul_assoc]
    rw [E0,zero_add]
    unfold d
    rw [← Hterms.tsum_mul_left,← Hterms.tsum_mul_right]
    rw [← Summable.tsum_sub (Hterms.mul_left _) (Hterms.mul_right _)]
    apply tsum_congr
    intro n
    rw [mul_smul_comm,smul_mul_assoc,smul_sub]
  rw [E]
  calc
    _ ≤ ∑' n,‖a n • d p (T x (n+1))‖ := norm_tsum_le_tsum_norm Hdn
    _ ≤ ∑' n,M*(|a n| *((n:ℝ)+1)^2) := Hdn.tsum_le_tsum Hd (hs.mul_left _)
    _ = _ := by rw [tsum_mul_left]

#print axioms weighted_coeff_summable
#print axioms commutation_bound
end HilbertChebSeriesCommutator
