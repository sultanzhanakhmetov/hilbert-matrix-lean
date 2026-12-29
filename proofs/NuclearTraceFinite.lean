import NuclearTraceGeneral
import FiniteCrossDerivative

open Finset Filter NuclearTrace
open scoped InnerProductSpace
namespace NuclearTraceFinite
open NuclearTrace.NuclearSeries FiniteCrossDerivative
set_option maxHeartbeats 1000000
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
variable {ι κ η : Type} [Fintype η]

noncomputable def finSeries (c : η→V) (T : V→L[ℝ] V) : NuclearSeries V η :=
  ⟨fun i => T (c i),c,(hasSum_fintype _).summable⟩

theorem finSeries_op (c : η→V) (T : V→L[ℝ] V) :
    (finSeries c T).op=T*projection c := by
  ext x
  rw [NuclearSeries.op_apply,tsum_fintype]
  simp only [finSeries,rankOne_apply,ContinuousLinearMap.mul_apply,projection,ContinuousLinearMap.sum_apply,map_sum,map_smul]

theorem finSeries_trace (c : η→V) (T : V→L[ℝ] V) :
    (finSeries c T).trace=∑ i, ⟪c i,T (c i)⟫_ℝ := by rw [NuclearSeries.trace,tsum_fintype]; rfl

theorem trace_eq_finite (S : NuclearSeries V ι) (b : HilbertBasis κ ℝ V) (c : η→V)
    (h : S.op*projection c=S.op) : S.trace=∑ i, ⟪c i,S.op (c i)⟫_ℝ := by
  have E := finSeries_op c S.op
  rw [h] at E
  rw [← finSeries_trace c S.op,S.trace_eq_diagonal_general b,(finSeries c S.op).trace_eq_diagonal_general b,E]

#print axioms trace_eq_finite
end NuclearTraceFinite
