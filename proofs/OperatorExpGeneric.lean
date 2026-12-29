import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Group.Tannery
import NuclearStrong

open Filter
open scoped Topology
namespace OperatorExpGeneric
open NormedSpace
set_option maxHeartbeats 1000000

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [Nontrivial V]

theorem exp_apply_hasSum (A : V→L[ℝ] V) (x : V) :
    HasSum (fun m : ℕ => ((m.factorial:ℝ)⁻¹) • (A^m) x) (NormedSpace.exp ℝ A x) := by
  have H := ((ContinuousLinearMap.apply ℝ V x).hasSum (NormedSpace.expSeries_summable' (𝕂:=ℝ) A).hasSum)
  have E : NormedSpace.exp ℝ A=∑' m : ℕ, ((m.factorial:ℝ)⁻¹) • A^m := congrFun (NormedSpace.exp_eq_tsum (𝕂:=ℝ) (𝔸:=V→L[ℝ] V)) A
  rw [E]
  simpa only [ContinuousLinearMap.apply_apply,ContinuousLinearMap.smul_apply] using H

theorem exp_apply_summable (A : V→L[ℝ] V) (x : V) :
    Summable (fun m : ℕ => ((m.factorial:ℝ)⁻¹) • (A^m) x) := (exp_apply_hasSum A x).summable

#print axioms exp_apply_hasSum
end OperatorExpGeneric
