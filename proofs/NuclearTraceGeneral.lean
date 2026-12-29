import NuclearTrace

open Filter
open scoped Topology InnerProductSpace ENNReal
namespace NuclearTrace
namespace NuclearSeries
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {ι κ : Type} (S : NuclearSeries H ι)
/-- The diagonal coefficient is the sum of diagonal coefficients of each
rank-one term, with no exchange of conditionally convergent sums. -/
theorem diag_series_general (b : HilbertBasis κ ℝ H) (i : κ) :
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

theorem summable_double_diag_norm_general (b : HilbertBasis κ ℝ H) :
    Summable (fun z : ι × κ => |b.repr (S.u z.1) z.2*b.repr (S.v z.1) z.2|) := by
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

theorem diag_abs_summable_general (b : HilbertBasis κ ℝ H) :
    Summable (fun i => |⟪b i,S.op (b i)⟫_ℝ|) := by
  have H := (S.summable_double_diag_norm_general b).prod_symm
  have H' := H.prod
  apply Summable.of_nonneg_of_le (fun i => abs_nonneg _) _ H'
  intro i
  rw [S.diag_series_general b i,← Real.norm_eq_abs]
  exact norm_tsum_le_tsum_norm (by simpa only [Real.norm_eq_abs] using H.prod_factor i)

/-- Basis-independent trace of a certified nuclear representation:
the trace is the absolutely convergent sum of diagonal coefficients in
any countable Hilbert basis. -/
theorem trace_eq_diagonal_general (b : HilbertBasis κ ℝ H) :
    S.trace = ∑' i, ⟪b i,S.op (b i)⟫_ℝ := by
  have Hnorm := S.summable_double_diag_norm_general b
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
  simp_rw [S.diag_series_general b,← hrow]
  exact H.tsum_comm.symm


#print axioms trace_eq_diagonal_general
#print axioms diag_abs_summable_general
end NuclearSeries
end NuclearTrace
