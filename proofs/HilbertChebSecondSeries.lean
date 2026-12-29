import HilbertChebSecondNorm
import HilbertChebSeriesCommutator
open Filter Set
open scoped Topology
namespace HilbertChebSecondSeries
open ChebyshevDifference ChebyshevCommutator HilbertChebSecondNorm
set_option maxHeartbeats 1500000
variable {A : Type*} [NormedRing A] [NormOneClass A] [NormedAlgebra ℝ A] [CompleteSpace A]

theorem weighted2_of_weighted4 (a:ℕ→ℝ) (hs:Summable (fun n=>|a n| *((n:ℝ)+1)^4)) :
    Summable (fun n=>|a n| *((n:ℝ)+1)^2) := by
  apply Summable.of_nonneg_of_le (fun n=>by positivity) _ hs
  intro n
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have H:1≤(n:ℝ)+1:=by linarith [Nat.cast_nonneg (α:=ℝ) n]
  nlinarith [mul_nonneg (sq_nonneg ((n:ℝ)+1)) (show 0≤((n:ℝ)+1)^2-1 by nlinarith)]

theorem d_series (p : A) (f : ℕ→A) (hs:Summable f) :
    d p (∑' n,f n)=∑' n,d p (f n) := by
  unfold d
  rw [← hs.tsum_mul_left,← hs.tsum_mul_right,← Summable.tsum_sub (hs.mul_left _) (hs.mul_right _)]

theorem d_summable (p:A) (f:ℕ→A) (hs:Summable f) : Summable (fun n=>d p (f n)) :=
  (hs.mul_left p).sub (hs.mul_right p)

theorem d2_series (x p : A) (hT : ∀ n, ‖T x n‖≤1) (hU:∀ n,‖U x n‖≤(n:ℝ)+1)
    (a0:ℝ) (a:ℕ→ℝ) (hs:Summable (fun n=>|a n| *((n:ℝ)+1)^4))
    (M:ℝ) (hM:0≤M) (H1:‖d p x‖≤M) (H2:‖d p (d p x)‖≤M) :
    ‖d p (d p (a0 • (1:A)+∑' n,a n • T x (n+1)))‖≤(4*M^2+3*M)*(∑' n,|a n| *((n:ℝ)+1)^4) := by
  have Habs := HilbertChebSeriesCommutator.weighted_coeff_summable a (weighted2_of_weighted4 a hs)
  have Hterms : Summable (fun n=>a n • T x (n+1)) := by
    apply Summable.of_norm_bounded Habs
    intro n
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (hT _)
  have E0 : d p (a0 • (1:A))=0 := by unfold d; simp [mul_smul_comm,smul_mul_assoc]
  have E : d p (d p (a0 • (1:A)+∑' n,a n • T x (n+1))) =
      ∑' n,a n • d p (d p (T x (n+1))) := by
    rw [d_add,E0,zero_add,d_series p _ Hterms,d_series p _ (d_summable p _ Hterms)]
    apply tsum_congr
    intro n
    have Hsm (c:ℝ) (t:A):d p (c • t)=c • d p t := by
      unfold d
      rw [mul_smul_comm,smul_mul_assoc,smul_sub]
    rw [Hsm,Hsm]
  have Hb (n:ℕ):‖a n • d p (d p (T x (n+1)))‖≤(4*M^2+3*M)*(|a n| *((n:ℝ)+1)^4) := by
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (d2_T_norm x p hT hU M hM H1 H2 n) (abs_nonneg _)).trans_eq (by ring)
  have Hs : Summable (fun n=>‖a n • d p (d p (T x (n+1)))‖) :=
    Summable.of_nonneg_of_le (fun n=>norm_nonneg _) Hb (hs.mul_left _)
  rw [E]
  exact (norm_tsum_le_tsum_norm Hs).trans ((Hs.tsum_le_tsum Hb (hs.mul_left _)).trans_eq (by rw [tsum_mul_left]))

#print axioms weighted2_of_weighted4
#print axioms d_series
#print axioms d_summable
#print axioms d2_series
end HilbertChebSecondSeries
