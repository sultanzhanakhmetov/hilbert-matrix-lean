import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Tactic

open Filter
open scoped Topology InnerProductSpace ENNReal
namespace NuclearTrace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Rank-one operator u⊗v, in the real Hilbert model. -/
noncomputable def rankOne (u v : H) : H →L[ℝ] H :=
  (innerSL ℝ v).smulRight u

theorem rankOne_apply (u v x : H) : rankOne u v x = ⟪v,x⟫_ℝ • u := rfl

theorem rankOne_norm (u v : H) : ‖rankOne u v‖=‖u‖*‖v‖ := by
  rw [rankOne,ContinuousLinearMap.norm_smulRight_apply,innerSL_apply_norm,mul_comm]

/-- An absolutely summable representation by rank-one operators. The
representation carries the product-of-norms summability certificate. -/
structure NuclearSeries (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] (ι : Type := ℕ) where
  u : ι → H
  v : ι → H
  summable_norm : Summable (fun k => ‖u k‖*‖v k‖)

namespace NuclearSeries

variable {ι : Type} (S : NuclearSeries H ι)

noncomputable def op : H →L[ℝ] H := ∑' k, rankOne (S.u k) (S.v k)

noncomputable def bound : ℝ := ∑' k, ‖S.u k‖*‖S.v k‖

theorem summable_op_norm : Summable (fun k => ‖rankOne (S.u k) (S.v k)‖) := by
  simpa only [rankOne_norm] using S.summable_norm

theorem summable_op : Summable (fun k => rankOne (S.u k) (S.v k)) :=
  S.summable_op_norm.of_norm

theorem op_norm_le : ‖S.op‖≤S.bound := by
  unfold op bound
  simpa only [rankOne_norm] using norm_tsum_le_tsum_norm S.summable_op_norm

theorem op_apply (x : H) : S.op x = ∑' k, rankOne (S.u k) (S.v k) x := by
  exact ((ContinuousLinearMap.apply ℝ H x).hasSum S.summable_op.hasSum).tsum_eq.symm

theorem summable_trace_norm : Summable (fun k => ‖⟪S.v k,S.u k⟫_ℝ‖) := by
  apply Summable.of_nonneg_of_le (fun k => norm_nonneg _) _ S.summable_norm
  intro k
  simpa [mul_comm] using norm_inner_le_norm (𝕜:=ℝ) (S.v k) (S.u k)

noncomputable def trace : ℝ := ∑' k, ⟪S.v k,S.u k⟫_ℝ

theorem trace_bound : |S.trace|≤S.bound := by
  rw [← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm S.summable_trace_norm).trans
    (S.summable_trace_norm.tsum_le_tsum (fun k => by simpa [mul_comm] using norm_inner_le_norm (𝕜:=ℝ) (S.v k) (S.u k)) S.summable_norm)

/-- The diagonal coefficient is the sum of diagonal coefficients of each
rank-one term, with no exchange of conditionally convergent sums. -/
theorem diag_series (b : HilbertBasis ℕ ℝ H) (i : ℕ) :
    ⟪b i,S.op (b i)⟫_ℝ = ∑' k, b.repr (S.u k) i*b.repr (S.v k) i := by
  have h := ((innerSL ℝ (b i)).comp (ContinuousLinearMap.apply ℝ H (b i))).hasSum S.summable_op.hasSum
  have E (k : ι) : ⟪b i,rankOne (S.u k) (S.v k) (b i)⟫_ℝ =
      b.repr (S.u k) i*b.repr (S.v k) i := by
    rw [rankOne_apply,real_inner_smul_right, b.repr_apply_apply,b.repr_apply_apply]
    rw [real_inner_comm (S.v k)]
    ring
  change HasSum (fun k => ⟪b i,rankOne (S.u k) (S.v k) (b i)⟫_ℝ) ⟪b i,S.op (b i)⟫_ℝ at h
  simp_rw [E] at h
  exact h.tsum_eq.symm

theorem summable_double_diag_norm (b : HilbertBasis ℕ ℝ H) :
    Summable (fun z : ι × ℕ => |b.repr (S.u z.1) z.2*b.repr (S.v z.1) z.2|) := by
  apply (summable_prod_of_nonneg (fun z => abs_nonneg _)).mpr
  have hb (k : ι) := lp.tsum_mul_le_mul_norm
    (by simpa using Real.HolderConjugate.two_two : (2:ℝ≥0∞).toReal.HolderConjugate (2:ℝ≥0∞).toReal)
    (b.repr (S.u k)) (b.repr (S.v k))
  constructor
  · intro k
    simpa only [Real.norm_eq_abs,abs_mul] using (hb k).1
  · apply Summable.of_nonneg_of_le (fun k => tsum_nonneg (fun _ => abs_nonneg _)) _ S.summable_norm
    intro k
    simpa only [Real.norm_eq_abs,abs_mul,b.repr.norm_map] using (hb k).2

theorem diag_abs_summable (b : HilbertBasis ℕ ℝ H) :
    Summable (fun i => |⟪b i,S.op (b i)⟫_ℝ|) := by
  have H := (S.summable_double_diag_norm b).prod_symm
  have H' := H.prod
  apply Summable.of_nonneg_of_le (fun i => abs_nonneg _) _ H'
  intro i
  rw [S.diag_series b i,← Real.norm_eq_abs]
  exact norm_tsum_le_tsum_norm (by simpa only [Real.norm_eq_abs] using H.prod_factor i)

/-- Basis-independent trace of a certified nuclear representation:
the trace is the absolutely convergent sum of diagonal coefficients in
any countable Hilbert basis. -/
theorem trace_eq_diagonal (b : HilbertBasis ℕ ℝ H) :
    S.trace = ∑' i, ⟪b i,S.op (b i)⟫_ℝ := by
  have Hnorm := S.summable_double_diag_norm b
  have H : Summable (Function.uncurry (fun k i => b.repr (S.u k) i*b.repr (S.v k) i)) := by
    apply Summable.of_norm
    simpa only [Function.uncurry_apply_pair,Real.norm_eq_abs] using Hnorm
  have hrow (k : ι) :
      (∑' i, b.repr (S.u k) i*b.repr (S.v k) i)=⟪S.v k,S.u k⟫_ℝ := by
    rw [← b.repr.inner_map_map,lp.inner_eq_tsum]
    apply tsum_congr
    intro i
    rfl
  unfold trace
  simp_rw [S.diag_series b,← hrow]
  exact H.tsum_comm.symm

theorem left_summable (A : H →L[ℝ] H) :
    Summable (fun k => ‖A (S.u k)‖*‖S.v k‖) := by
  apply Summable.of_nonneg_of_le (fun k => mul_nonneg (norm_nonneg _) (norm_nonneg _)) _
    (S.summable_norm.mul_left ‖A‖)
  intro k
  exact (mul_le_mul_of_nonneg_right (A.le_opNorm (S.u k)) (norm_nonneg _)).trans_eq (by ring)

noncomputable def left (A : H →L[ℝ] H) : NuclearSeries H ι :=
  ⟨fun k => A (S.u k),S.v,S.left_summable A⟩

noncomputable def right (A : H →L[ℝ] H) : NuclearSeries H ι :=
  ⟨S.u,fun k => A.adjoint (S.v k),by
    apply Summable.of_nonneg_of_le (fun k => mul_nonneg (norm_nonneg _) (norm_nonneg _)) _
      (S.summable_norm.mul_left ‖A‖)
    intro k
    have H := mul_le_mul_of_nonneg_left (A.adjoint.le_opNorm (S.v k)) (norm_nonneg (S.u k))
    rw [LinearIsometryEquiv.norm_map] at H
    exact H.trans_eq (by ring)⟩

theorem left_op (A : H →L[ℝ] H) : (S.left A).op=A.comp S.op := by
  ext x
  rw [ContinuousLinearMap.comp_apply,S.op_apply,(S.left A).op_apply]
  have h := A.hasSum ((ContinuousLinearMap.apply ℝ H x).hasSum S.summable_op.hasSum)
  change HasSum (fun k => A (rankOne (S.u k) (S.v k) x)) (A (S.op x)) at h
  rw [S.op_apply] at h
  rw [← h.tsum_eq]
  apply tsum_congr
  intro k
  simp [left,rankOne_apply,map_smul]

theorem right_op (A : H →L[ℝ] H) : (S.right A).op=S.op.comp A := by
  ext x
  rw [ContinuousLinearMap.comp_apply,S.op_apply,(S.right A).op_apply]
  apply tsum_congr
  intro k
  simp [right,rankOne_apply,A.adjoint_inner_left]

theorem trace_cyclic (A : H →L[ℝ] H) : (S.left A).trace=(S.right A).trace := by
  unfold trace left right
  apply tsum_congr
  intro k
  exact (A.adjoint_inner_left _ _).symm

end NuclearSeries

#print axioms rankOne_norm
#print axioms NuclearSeries.op_norm_le
#print axioms NuclearSeries.trace_bound
#print axioms NuclearSeries.diag_abs_summable
#print axioms NuclearSeries.trace_eq_diagonal
#print axioms NuclearSeries.left_op
#print axioms NuclearSeries.right_op
#print axioms NuclearSeries.trace_cyclic
end NuclearTrace
