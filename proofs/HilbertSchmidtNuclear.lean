import HilbertSchmidtConvergence
import NuclearTrace

open Filter Set
open scoped Topology InnerProductSpace ENNReal
namespace HilbertSchmidtNuclear
open HilbertSchmidtCore HilbertSchmidtAdjoint HilbertSchmidtNorm HilbertSchmidtConvergence NuclearTrace
set_option maxHeartbeats 1000000

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
variable {ι : Type}

theorem hs_product_summable (b : ι→V) (A B : V→L[ℝ] V) (hA : IsHS b A) (hB : IsHS b B) :
    Summable (fun i => ‖A (b i)‖*‖B (b i)‖) := by
  have H := lp.tsum_mul_le_mul_norm
    (by simpa using Real.HolderConjugate.two_two : (2:ℝ≥0∞).toReal.HolderConjugate (2:ℝ≥0∞).toReal)
    (columns b A hA) (columns b B hB)
  exact H.1

/-- Product of two Hilbert–Schmidt operators has an absolutely summable
rank-one expansion, with the Cauchy–Schwarz bound. -/
noncomputable def product (b : HilbertBasis ι ℝ V) (A B : V→L[ℝ] V)
    (hA : IsHS b A) (hB : IsHS b B) : NuclearSeries V ι :=
  ⟨fun i => A (b i),fun i => B.adjoint (b i),hs_product_summable b A B.adjoint hA (hs_adjoint b B hB)⟩

theorem product_op (b : HilbertBasis ι ℝ V) (A B : V→L[ℝ] V) (hA : IsHS b A) (hB : IsHS b B) :
    (product b A B hA hB).op=A*B := by
  ext x
  rw [NuclearSeries.op_apply]
  change _=A (B x)
  have H := A.hasSum (b.hasSum_repr (B x))
  change HasSum (fun i => A (b.repr (B x) i • b i)) (A (B x)) at H
  rw [← H.tsum_eq]
  apply tsum_congr
  intro i
  rw [rankOne_apply,b.repr_apply_apply,map_smul]
  change ⟪B.adjoint (b i),x⟫_ℝ • A (b i)=_
  rw [ContinuousLinearMap.adjoint_inner_left]

theorem product_bound (b : HilbertBasis ι ℝ V) (A B : V→L[ℝ] V) (hA : IsHS b A) (hB : IsHS b B) :
    (product b A B hA hB).bound≤hsNorm b A*hsNorm b B := by
  have H := lp.tsum_mul_le_mul_norm
    (by simpa using Real.HolderConjugate.two_two : (2:ℝ≥0∞).toReal.HolderConjugate (2:ℝ≥0∞).toReal)
    (columns b A hA) (columns b B.adjoint (hs_adjoint b B hB))
  rw [columns_norm,columns_norm,hsNorm_adjoint b B hB] at H
  exact H.2

theorem product_trace_columns (b : HilbertBasis ι ℝ V) (A B : V→L[ℝ] V)
    (hA : IsHS b A) (hB : IsHS b B) :
    (product b A B hA hB).trace=⟪columns b B.adjoint (hs_adjoint b B hB),columns b A hA⟫_ℝ := by
  rw [lp.inner_eq_tsum]
  rfl

theorem columns_tendsto {b : ι→V} {A : ℕ→V→L[ℝ] V} {a : V→L[ℝ] V} (hA : HSConv b A a) :
    Tendsto (fun n => columns b (A n) (hA.term n)) atTop (𝓝 (columns b a hA.limit)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply hA.conv.congr
  intro n
  rw [← columns_norm b _ (hs_sub b _ _ (hA.term n) hA.limit)]
  rfl

theorem product_trace_tendsto (b : HilbertBasis ι ℝ V) {A B : ℕ→V→L[ℝ] V} {a c : V→L[ℝ] V}
    (hA : HSConv b A a) (hB : HSConv b B c) :
    Tendsto (fun n => (product b (A n) (B n) (hA.term n) (hB.term n)).trace)
      atTop (𝓝 ((product b a c hA.limit hB.limit).trace)) := by
  simp_rw [product_trace_columns]
  exact (columns_tendsto hB.adjoint).inner (columns_tendsto hA)

#print axioms product_op
#print axioms product_bound
#print axioms product_trace_columns
#print axioms product_trace_tendsto
end HilbertSchmidtNuclear
