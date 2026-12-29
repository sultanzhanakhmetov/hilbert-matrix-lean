import LogEmbeddingHS
import NuclearStrong

open Filter Set
open scoped Topology InnerProductSpace
namespace HilbertSchmidtCore
set_option maxHeartbeats 1000000

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
variable {ι : Type*}

def IsHS (b : ι→V) (A : V→L[ℝ] V) : Prop := Summable (fun i => ‖A (b i)‖^2)
noncomputable def hsSq (b : ι→V) (A : V→L[ℝ] V) : ℝ := ∑' i, ‖A (b i)‖^2

theorem hsSq_nonneg (b : ι→V) (A : V→L[ℝ] V) : 0≤hsSq b A :=
  tsum_nonneg (fun _ => sq_nonneg _)

theorem left_bound (b : ι→V) (A C : V→L[ℝ] V) (i : ι) :
    ‖(C*A) (b i)‖^2≤‖C‖^2*‖A (b i)‖^2 := by
  change ‖C (A (b i))‖^2≤_
  exact (pow_le_pow_left₀ (norm_nonneg _) (C.le_opNorm _) 2).trans_eq (mul_pow _ _ _)

theorem hs_left (b : ι→V) (A C : V→L[ℝ] V) (hA : IsHS b A) : IsHS b (C*A) := by
  unfold IsHS at *
  exact Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (left_bound b A C) (hA.mul_left _)

theorem hsSq_left (b : ι→V) (A C : V→L[ℝ] V) (hA : IsHS b A) :
    hsSq b (C*A)≤‖C‖^2*hsSq b A := by
  unfold hsSq
  rw [← tsum_mul_left]
  exact (hs_left b A C hA).tsum_le_tsum (left_bound b A C) (hA.mul_left _)

theorem add_bound (b : ι→V) (A C : V→L[ℝ] V) (i : ι) :
    ‖(A+C) (b i)‖^2≤2*(‖A (b i)‖^2+‖C (b i)‖^2) := by
  rw [ContinuousLinearMap.add_apply]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  nlinarith [sq_nonneg (‖A (b i)‖-‖C (b i)‖)]

theorem hs_add (b : ι→V) (A C : V→L[ℝ] V) (hA : IsHS b A) (hC : IsHS b C) : IsHS b (A+C) := by
  unfold IsHS at *
  exact Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (add_bound b A C) ((hA.add hC).mul_left _)

theorem hsSq_add (b : ι→V) (A C : V→L[ℝ] V) (hA : IsHS b A) (hC : IsHS b C) :
    hsSq b (A+C)≤2*(hsSq b A+hsSq b C) := by
  unfold hsSq
  rw [← hA.tsum_add hC,← tsum_mul_left]
  exact (hs_add b A C hA hC).tsum_le_tsum (add_bound b A C) ((hA.add hC).mul_left _)

theorem hs_strong_left (b : ι→V) (A : V→L[ℝ] V) (hA : IsHS b A)
    (C : ℕ→V→L[ℝ] V) (K : ℝ) (hK : 0≤K)
    (hC : ∀ n, ‖C n‖≤K) (hstrong : ∀ x, Tendsto (fun n => C n x) atTop (𝓝 0)) :
    Tendsto (fun n => hsSq b (C n*A)) atTop (𝓝 0) := by
  unfold hsSq
  have H := tendsto_tsum_of_dominated_convergence (𝓕:=atTop) (g:=fun _ : ι => (0:ℝ))
    (f:=fun n i => ‖(C n*A) (b i)‖^2) (hA.mul_left (K^2)) ?_ ?_
  · simpa using H
  · intro i
    have H' := (hstrong (A (b i))).norm.pow 2
    simpa using H'
  · filter_upwards with n i
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact (left_bound b A (C n) i).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (hC n) 2) (sq_nonneg _))

#print axioms hs_left
#print axioms hsSq_left
#print axioms hsSq_add
#print axioms hs_strong_left
end HilbertSchmidtCore
