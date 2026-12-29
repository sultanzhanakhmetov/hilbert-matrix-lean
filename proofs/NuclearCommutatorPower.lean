import NuclearPowers
import NuclearTraceGeneral

open Filter Finset NuclearTrace
open scoped InnerProductSpace BigOperators
namespace NuclearCommutatorPower
open NuclearTrace.NuclearSeries
set_option maxHeartbeats 1000000
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [Nontrivial V]
variable {ι : Type}

theorem comm_pow {R : Type*} [Ring R] (A D : R) (n : ℕ) :
    A^n*D-D*A^n=∑ j∈range n, A^j*(A*D-D*A)*A^(n-1-j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have H : A^(n+1)*D-D*A^(n+1)=(A^n*D-D*A^n)*A+A^n*(A*D-D*A) := by
      rw [pow_succ]
      noncomm_ring
    rw [H,ih,Finset.sum_mul,Finset.sum_range_succ]
    have E : (∑ j∈range n, A^j*(A*D-D*A)*A^(n-1-j)*A)=
        ∑ j∈range n, A^j*(A*D-D*A)*A^(n+1-1-j) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [mul_assoc,← pow_succ]
      congr 2
      have := mem_range.mp hj
      omega
    rw [E]
    simp

theorem comm_power_op (S : NuclearSeries V ι) (A D : V→L[ℝ] V)
    (hS : S.op=A*D-D*A) (n : ℕ) :
    (S.powerDifference A A n).op=A^n*D-D*A^n := by
  rw [powerDifference,combine_op,tsum_eq_sum (s:=range n)]
  · rw [comm_pow]
    apply Finset.sum_congr rfl
    intro j hj
    rw [powerPiece,if_pos (mem_range.mp hj),right_op,left_op,hS]
    rfl
  · intro j hj
    have H : ¬j<n := fun h => hj (mem_range.mpr h)
    rw [powerPiece,if_neg H,scale_op,zero_smul]

theorem trace_right_combine {κ η : Type} (F : κ→NuclearSeries V η)
    (hF : Summable (fun n => (F n).bound)) (E : V→L[ℝ] V) :
    ((combine F hF).right E).trace=∑' j,( (F j).right E).trace := by
  unfold trace right combine
  exact (((combine F hF).right E).summable_trace_norm.of_norm).tsum_prod

theorem trace_lr (S : NuclearSeries V ι) (L R : V→L[ℝ] V) :
    ((S.left L).right R).trace=(S.right (R*L)).trace := by
  unfold trace left right
  apply tsum_congr
  intro k
  change ⟪R.adjoint (S.v k),L (S.u k)⟫_ℝ=⟪(R*L).adjoint (S.v k),S.u k⟫_ℝ
  simp only [ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.mul_apply]

theorem trace_rr (S : NuclearSeries V ι) (R E : V→L[ℝ] V) :
    ((S.right R).right E).trace=(S.right (R*E)).trace := by
  unfold trace right
  simp only [ContinuousLinearMap.mul_def,ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.comp_apply]

theorem comm_power_trace (S : NuclearSeries V ι) (A E : V→L[ℝ] V) (hAE : Commute A E)
    (n : ℕ) :
    ((S.powerDifference A A (n+1)).right E).trace =
      ((n:ℝ)+1)*(S.right (A^n*E)).trace := by
  rw [powerDifference,trace_right_combine,tsum_eq_sum (s:=range (n+1))]
  · have H (j : ℕ) (hj : j∈range (n+1)) : ((S.powerPiece A A (n+1) j).right E).trace =
        (S.right (A^n*E)).trace := by
      rw [powerPiece,if_pos (mem_range.mp hj),trace_rr,trace_lr]
      congr 2
      rw [mul_assoc,(hAE.pow_left j).eq.symm,← mul_assoc,← pow_add]
      congr 2
      have := mem_range.mp hj
      omega
    rw [Finset.sum_congr rfl H]
    simp
  · intro j hj
    have H : ¬j<n+1 := fun h => hj (mem_range.mpr h)
    rw [powerPiece,if_neg H]
    unfold trace right scale
    simp

#print axioms comm_power_op
#print axioms comm_power_trace
end NuclearCommutatorPower
