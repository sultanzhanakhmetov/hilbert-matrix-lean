import FiniteExpDerivative
import NuclearTrace

open Matrix Finset NuclearTrace
open scoped InnerProductSpace BigOperators
namespace FiniteCrossDerivative
open FiniteExpDerivative
set_option maxHeartbeats 1000000
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [Nontrivial V]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def projection (b : ι→V) : V→L[ℝ] V := ∑ i, rankOne (b i) (b i)

theorem compression_mul (b : ι→V) (A B : V→L[ℝ] V) :
    compression b A*compression b B=compression b (A*projection b*B) := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [compression,ContinuousLinearMap.mul_apply,projection,ContinuousLinearMap.sum_apply,
    rankOne_apply,map_sum,map_smul,inner_sum,real_inner_smul_right]
  apply Finset.sum_congr rfl
  intro k hk
  ring

theorem compression_add (b : ι→V) (A B : V→L[ℝ] V) :
    compression b (A+B)=compression b A+compression b B := by
  ext i j
  simp [compression,inner_add_right]

theorem compression_split (b : ι→V) (A B : V→L[ℝ] V) :
    compression b (A*B)=compression b A*compression b B+
      compression b (A*(1-projection b)*B) := by
  rw [compression_mul,← compression_add]
  congr 1
  noncomm_ring

theorem cross_deriv (b : ι→V) (B : V→L[ℝ] V) (s : ℝ) (C : Matrix ι ι ℝ)
    (hC : expCompression b B s*C=1) (hC' : C*expCompression b B s=1) :
    HasDerivAt (fun t => Real.log ((expCompression b B t).det)-t*(compression b B).trace)
      ((C*compression b (B*(1-projection b)*NormedSpace.exp ℝ (s • B))).trace) s := by
  apply jacobi_cross_deriv b B s C _ hC hC'
  exact compression_split b B (NormedSpace.exp ℝ (s • B))

#print axioms compression_mul
#print axioms compression_split
#print axioms cross_deriv
end FiniteCrossDerivative
