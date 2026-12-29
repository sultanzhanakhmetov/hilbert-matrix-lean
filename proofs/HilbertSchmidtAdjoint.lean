import HilbertSchmidtCore

open Filter Set
open scoped Topology InnerProductSpace
namespace HilbertSchmidtAdjoint
open HilbertSchmidtCore
set_option maxHeartbeats 1000000

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
variable {ι : Type*}

theorem parseval_sq (b : HilbertBasis ι ℝ V) (x : V) :
    HasSum (fun i => ‖⟪b i,x⟫_ℝ‖^2) (‖x‖^2) := by
  have H := b.hasSum_inner_mul_inner x x
  rw [real_inner_self_eq_norm_sq] at H
  convert H using 1
  funext i
  rw [real_inner_comm x (b i),Real.norm_eq_abs,sq_abs,pow_two]

theorem finite_adjoint_bound (b : HilbertBasis ι ℝ V) (A : V→L[ℝ] V) (hA : IsHS b A) (s : Finset ι) :
    (∑ i∈s, ‖A.adjoint (b i)‖^2)≤hsSq b A := by
  classical
  let f := fun i j => ‖⟪b i,A (b j)⟫_ℝ‖^2
  have E (i j : ι) : ‖⟪b j,A.adjoint (b i)⟫_ℝ‖^2=f i j := by
    rw [ContinuousLinearMap.adjoint_inner_right,real_inner_comm]
  have HS (i : ι) : HasSum (f i) (‖A.adjoint (b i)‖^2) := by
    simpa only [E] using parseval_sq b (A.adjoint (b i))
  have HSm (i : ι) (hi : i∈s) : Summable (f i) := (HS i).summable
  have Hb (j : ι) : (∑ i∈s, f i j)≤‖A (b j)‖^2 := b.orthonormal.sum_inner_products_le _
  have HSm2 : Summable (fun j => ∑ i∈s, f i j) := Summable.of_nonneg_of_le
    (fun j => Finset.sum_nonneg (fun i _ => sq_nonneg _)) Hb hA
  calc
    _ = ∑ i∈s, ∑' j, f i j := Finset.sum_congr rfl (fun i _ => (HS i).tsum_eq.symm)
    _ = ∑' j, ∑ i∈s, f i j := (Summable.tsum_finsetSum HSm).symm
    _ ≤ _ := HSm2.tsum_le_tsum Hb hA

theorem hs_adjoint (b : HilbertBasis ι ℝ V) (A : V→L[ℝ] V) (hA : IsHS b A) : IsHS b A.adjoint :=
  summable_of_sum_le (fun i => sq_nonneg _) (finite_adjoint_bound b A hA)

theorem hsSq_adjoint_le (b : HilbertBasis ι ℝ V) (A : V→L[ℝ] V) (hA : IsHS b A) :
    hsSq b A.adjoint≤hsSq b A :=
  tsum_le_of_sum_le' (hsSq_nonneg b A) (finite_adjoint_bound b A hA)

theorem hsSq_adjoint (b : HilbertBasis ι ℝ V) (A : V→L[ℝ] V) (hA : IsHS b A) :
    hsSq b A.adjoint=hsSq b A := by
  apply le_antisymm (hsSq_adjoint_le b A hA)
  simpa only [ContinuousLinearMap.adjoint_adjoint] using hsSq_adjoint_le b A.adjoint (hs_adjoint b A hA)

theorem hs_right (b : HilbertBasis ι ℝ V) (A C : V→L[ℝ] V) (hA : IsHS b A) : IsHS b (A*C) := by
  have H := hs_adjoint b A hA
  have H' := hs_left (b:ι→V) A.adjoint C.adjoint H
  have H'' := hs_adjoint b (C.adjoint*A.adjoint) H'
  simpa [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.mul_def] using H''

theorem hsSq_right (b : HilbertBasis ι ℝ V) (A C : V→L[ℝ] V) (hA : IsHS b A) :
    hsSq b (A*C)≤‖C‖^2*hsSq b A := by
  rw [← hsSq_adjoint b _ (hs_right b A C hA)]
  change hsSq b (A.comp C).adjoint≤_
  rw [ContinuousLinearMap.adjoint_comp,← ContinuousLinearMap.mul_def]
  have H := hsSq_left (b:ι→V) A.adjoint C.adjoint (hs_adjoint b A hA)
  rwa [ContinuousLinearMap.adjoint.norm_map,hsSq_adjoint b A hA] at H

#print axioms hs_adjoint
#print axioms hsSq_adjoint
#print axioms hsSq_right
end HilbertSchmidtAdjoint
