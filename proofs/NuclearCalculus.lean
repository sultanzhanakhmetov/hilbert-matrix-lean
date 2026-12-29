import NuclearTrace

open Filter
open scoped Topology InnerProductSpace ENNReal
namespace NuclearTrace
namespace NuclearSeries

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {ι κ : Type} (S : NuclearSeries H ι)

theorem left_bound (A : H →L[ℝ] H) : (S.left A).bound≤‖A‖*S.bound := by
  unfold bound left
  rw [← tsum_mul_left]
  apply Summable.tsum_le_tsum _ (S.left_summable A) (S.summable_norm.mul_left ‖A‖)
  intro k
  exact (mul_le_mul_of_nonneg_right (A.le_opNorm (S.u k)) (norm_nonneg _)).trans_eq (by ring)

theorem right_bound (A : H →L[ℝ] H) : (S.right A).bound≤‖A‖*S.bound := by
  unfold bound
  rw [← tsum_mul_left]
  apply Summable.tsum_le_tsum _ (S.right A).summable_norm (S.summable_norm.mul_left ‖A‖)
  intro k
  have H := mul_le_mul_of_nonneg_left (A.adjoint.le_opNorm (S.v k)) (norm_nonneg (S.u k))
  rw [LinearIsometryEquiv.norm_map] at H
  exact H.trans_eq (by ring)

noncomputable def scale (r : ℝ) : NuclearSeries H ι :=
  ⟨fun k => r • S.u k,S.v,by
    have H := S.summable_norm.mul_left |r|
    simpa [norm_smul,Real.norm_eq_abs,mul_assoc] using H⟩

theorem scale_bound (r : ℝ) : (S.scale r).bound=|r| *S.bound := by
  unfold bound scale
  simp_rw [norm_smul,Real.norm_eq_abs,mul_assoc,tsum_mul_left]

theorem scale_op (r : ℝ) : (S.scale r).op=r • S.op := by
  unfold op
  rw [← S.summable_op.tsum_const_smul r]
  apply tsum_congr
  intro k
  ext x
  simp [scale,rankOne_apply,smul_smul,mul_comm]

theorem scale_trace (r : ℝ) : (S.scale r).trace=r*S.trace := by
  unfold trace scale
  simp_rw [real_inner_smul_right,tsum_mul_left]

/-- Combining a family of nuclear representations with summable total
costs. This is the constructive series version of completeness in
trace norm; the index may be a product rather than just ℕ. -/
noncomputable def combine (F : ι → NuclearSeries H κ)
    (hF : Summable (fun n => (F n).bound)) : NuclearSeries H (ι × κ) :=
  ⟨fun z => (F z.1).u z.2,fun z => (F z.1).v z.2,by
    apply (summable_prod_of_nonneg (fun z => mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
    exact ⟨fun n => (F n).summable_norm,hF⟩⟩

theorem combine_bound (F : ι → NuclearSeries H κ) (hF : Summable (fun n => (F n).bound)) :
    (combine F hF).bound=∑' n, (F n).bound := by
  unfold bound
  exact (combine F hF).summable_norm.tsum_prod

theorem combine_op (F : ι → NuclearSeries H κ) (hF : Summable (fun n => (F n).bound)) :
    (combine F hF).op=∑' n, (F n).op := by
  unfold op
  exact (combine F hF).summable_op.tsum_prod

theorem combine_trace (F : ι → NuclearSeries H κ) (hF : Summable (fun n => (F n).bound)) :
    (combine F hF).trace=∑' n, (F n).trace := by
  unfold trace
  exact (combine F hF).summable_trace_norm.of_norm.tsum_prod

theorem bound_nonneg : 0≤S.bound := tsum_nonneg (fun k => mul_nonneg (norm_nonneg _) (norm_nonneg _))

theorem trace_congr {κ : Type} (T : NuclearSeries H κ) (b : HilbertBasis ℕ ℝ H)
    (h : S.op=T.op) : S.trace=T.trace := by
  rw [S.trace_eq_diagonal b,T.trace_eq_diagonal b,h]

end NuclearSeries
#print axioms NuclearSeries.scale_op
#print axioms NuclearSeries.combine_op
#print axioms NuclearSeries.combine_trace
#print axioms NuclearSeries.trace_congr
end NuclearTrace
