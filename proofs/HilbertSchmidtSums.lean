import HilbertSchmidtConvergence

open Filter Set Finset
open scoped Topology InnerProductSpace ENNReal
namespace HilbertSchmidtSums
open HilbertSchmidtCore HilbertSchmidtAdjoint HilbertSchmidtNorm HilbertSchmidtConvergence
set_option maxHeartbeats 1000000

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
variable {ι κ : Type*}

theorem hs_finset_sum (b : ι→V) (s : Finset κ) (A : κ→V→L[ℝ] V)
    (hA : ∀ k∈s, IsHS b (A k)) : IsHS b (∑ k∈s, A k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hs_zero b
  | insert k s hk ih =>
    rw [sum_insert hk]
    exact hs_add b _ _ (hA k (mem_insert_self _ _)) (ih (fun j hj => hA j (mem_insert_of_mem hj)))

theorem hsNorm_finset_sum (b : ι→V) (s : Finset κ) (A : κ→V→L[ℝ] V)
    (hA : ∀ k∈s, IsHS b (A k)) : hsNorm b (∑ k∈s, A k)≤∑ k∈s,hsNorm b (A k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hsNorm_zero]
  | insert k s hk ih =>
    rw [sum_insert hk,sum_insert hk]
    have HS : ∀ j∈s, IsHS b (A j) := fun j hj => hA j (mem_insert_of_mem hj)
    exact (hsNorm_add b _ _ (hA k (mem_insert_self _ _)) (hs_finset_sum b s A HS)).trans
      (add_le_add_left (ih HS) _)

theorem HSConv.finset_sum (b : ι→V) (s : Finset κ) (A : κ→ℕ→V→L[ℝ] V) (a : κ→V→L[ℝ] V)
    (hA : ∀ k∈s, HSConv b (A k) (a k)) :
    HSConv b (fun n => ∑ k∈s, A k n) (∑ k∈s,a k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using HSConv.const b (0:V→L[ℝ] V) (hs_zero b)
  | insert k s hk ih =>
    simp only [sum_insert hk]
    exact (hA k (mem_insert_self _ _)).add (ih (fun j hj => hA j (mem_insert_of_mem hj)))

theorem HSConv.uniform_bound {b : ι→V} {A : ℕ→V→L[ℝ] V} {a : V→L[ℝ] V} (hA : HSConv b A a) :
    ∃ M≥0, ∀ n, hsNorm b (A n)≤M := by
  obtain ⟨M,hM⟩ := (Metric.isBounded_range_of_tendsto _ hA.conv).exists_norm_le
  refine ⟨max M 0+hsNorm b a,add_nonneg (le_max_right _ _) (hsNorm_nonneg _ _),fun n => ?_⟩
  have H := hM (hsNorm b (A n-a)) (mem_range_self n)
  rw [Real.norm_eq_abs,abs_of_nonneg (hsNorm_nonneg _ _)] at H
  have E : A n=(A n-a)+a := by abel
  calc
    _ = hsNorm b ((A n-a)+a) := congrArg (hsNorm b) E
    _ ≤ _ := (hsNorm_add b _ _ (hs_sub b _ _ (hA.term n) hA.limit) hA.limit).trans
      (add_le_add_right (H.trans (le_max_left _ _)) _)

#print axioms hs_finset_sum
#print axioms hsNorm_finset_sum
#print axioms HSConv.finset_sum
#print axioms HSConv.uniform_bound
end HilbertSchmidtSums
