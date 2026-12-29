import LogEmbeddingCompressionInverse
import HilbertSchmidtNuclear

open Filter Set MeasureTheory
open scoped Topology InnerProductSpace ENNReal
namespace LogEmbeddingCorrectionTrace
open LogEmbeddingHilbert LogEmbeddingProjection LogEmbeddingHalfline LogEmbeddingAdjoint
open LogEmbeddingFunctional LogEmbeddingCompressionProj GreenSpectralCoercive CoerciveCompression
open GreenTraceShift GreenSmoothFunctional LogEmbeddingPowerInverse NuclearTrace
open LogEmbeddingCompressionInverse LogEmbeddingSmoothHS HilbertSchmidtConvergence HilbertSchmidtNuclear
set_option maxHeartbeats 1200000

theorem extended_adjoint (P T : H→L[ℝ] H) (hP : P.adjoint=P) (hT : T.adjoint=T) :
    (extended P T).adjoint=extended P T := by
  unfold extended
  change star (P*T*P+1-P)=P*T*P+1-P
  rw [star_sub,star_add,star_one,star_mul,star_mul]
  simp only [ContinuousLinearMap.star_eq_adjoint,hP,hT,mul_assoc]

theorem inverse_adjoint (A : H→L[ℝ] H) (hA : A.adjoint=A) :
    (Ring.inverse A).adjoint=Ring.inverse A := by
  change star (Ring.inverse A)=Ring.inverse A
  rw [← Ring.inverse_star]
  exact congrArg Ring.inverse hA

theorem inverseN_adjoint (α : ℝ) (ha : 1/2≤α) (U : ℝ→ℝ) (hU : ContDiffOn ℝ 3 U (Icc 0 4)) (n : ℕ) :
    (Ring.inverse (extendedN α ha U n)).adjoint=Ring.inverse (extendedN α ha U n) := by
  apply inverse_adjoint
  unfold extendedN
  exact extended_adjoint _ _ (embedded_adjoint n) (by rw [lift_adjoint,smooth_adjoint α ha U hU])

theorem inverseLim_adjoint (α : ℝ) (ha : 1/2≤α) (U : ℝ→ℝ) (hU : ContDiffOn ℝ 3 U (Icc 0 4)) :
    (Ring.inverse (extendedLim α ha U)).adjoint=Ring.inverse (extendedLim α ha U) := by
  apply inverse_adjoint
  exact extended_adjoint _ _ negProj_adjoint (slim_adjoint α ha U hU)

noncomputable def offN (α : ℝ) (ha : 1/2≤α) (U : ℝ→ℝ) (n : ℕ) : H→L[ℝ] H :=
  negProj*(lift n (smoothOp α ha U)*posProj)
noncomputable def offLim (α : ℝ) (ha : 1/2≤α) (U : ℝ→ℝ) : H→L[ℝ] H :=
  negProj*(slim α ha U*posProj)

theorem offN_adjoint (α : ℝ) (ha : 1/2≤α) (U : ℝ→ℝ) (hU : ContDiffOn ℝ 3 U (Icc 0 4)) (n : ℕ) :
    (offN α ha U n).adjoint=posProj*(lift n (smoothOp α ha U)*negProj) := by
  unfold offN
  simp only [ContinuousLinearMap.mul_def,ContinuousLinearMap.adjoint_comp,
    negProj_adjoint,posProj_adjoint,lift_adjoint,smooth_adjoint α ha U hU,ContinuousLinearMap.comp_assoc]

theorem offLim_adjoint (α : ℝ) (ha : 1/2≤α) (U : ℝ→ℝ) (hU : ContDiffOn ℝ 3 U (Icc 0 4)) :
    (offLim α ha U).adjoint=posProj*(slim α ha U*negProj) := by
  unfold offLim
  simp only [ContinuousLinearMap.mul_def,ContinuousLinearMap.adjoint_comp,
    negProj_adjoint,posProj_adjoint,slim_adjoint α ha U hU,ContinuousLinearMap.comp_assoc]

noncomputable def offNInv (α : ℝ) (ha : 1/2≤α) (W : ℝ→ℝ) (n : ℕ) : H→L[ℝ] H :=
  (offN α ha W n).adjoint*(Ring.inverse (extendedN α ha W n))
noncomputable def offLimInv (α : ℝ) (ha : 1/2≤α) (W : ℝ→ℝ) : H→L[ℝ] H :=
  (offLim α ha W).adjoint*(Ring.inverse (extendedLim α ha W))

theorem offInv_HSConv (α : ℝ) (ha : 1/2≤α) (W : ℝ→ℝ) (hW : ContDiffOn ℝ 3 W (Icc 0 4))
    (m : ℝ) (hm : ∀ y∈Icc 0 4,m≤W y) (hm0 : 0<m) (hm1 : m≤1) {ι : Type}
    (b : HilbertBasis ι ℝ H) :
    HSConv b (offNInv α ha W) (offLimInv α ha W) := by
  have H : HSConv b (offN α ha W) (offLim α ha W) := offdiag_smooth_HSConv α ha W hW b
  apply H.adjoint.mul_right m⁻¹ (inv_nonneg.mpr hm0.le)
    (inverseN_bound α ha W hW m hm hm0 hm1)
  intro x
  simp_rw [inverseN_adjoint α ha W hW,inverseLim_adjoint α ha W hW]
  exact inverseN_strong α ha W hW m hm hm0 hm1 x

noncomputable def crossTrace {ι : Type} (b : HilbertBasis ι ℝ H) (A B : H→L[ℝ] H) : ℝ :=
  ∑' i, ⟪B.adjoint (b i),A (b i)⟫_ℝ

theorem crossTrace_eq {ι : Type} (b : HilbertBasis ι ℝ H) (A B : H→L[ℝ] H)
    (hA : HilbertSchmidtCore.IsHS b A) (hB : HilbertSchmidtCore.IsHS b B) :
    crossTrace b A B=(product b A B hA hB).trace := rfl

theorem corrTrace_tendsto (α : ℝ) (ha : 1/2≤α) (U W : ℝ→ℝ)
    (hU : ContDiffOn ℝ 3 U (Icc 0 4)) (hW : ContDiffOn ℝ 3 W (Icc 0 4))
    (m : ℝ) (hm : ∀ y∈Icc 0 4,m≤W y) (hm0 : 0<m) (hm1 : m≤1) {ι : Type}
    (b : HilbertBasis ι ℝ H) :
    Tendsto (fun n => crossTrace b (offN α ha U n) (offNInv α ha W n)) atTop
      (𝓝 (crossTrace b (offLim α ha U) (offLimInv α ha W))) := by
  have hA : HSConv b (offN α ha U) (offLim α ha U) := offdiag_smooth_HSConv α ha U hU b
  have hB := offInv_HSConv α ha W hW m hm hm0 hm1 b
  exact product_trace_tendsto b hA hB

#print axioms inverseN_adjoint
#print axioms offN_adjoint
#print axioms offInv_HSConv
#print axioms corrTrace_tendsto
end LogEmbeddingCorrectionTrace
