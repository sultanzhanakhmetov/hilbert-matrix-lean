import HilbertCriticalCoercivity
import HilbertCriticalGramPos
import HilbertPositivePivot
open Filter Set Complex MeasureTheory
open scoped Topology ENNReal ComplexConjugate InnerProductSpace
namespace HilbertCriticalPivotBase
open HilbertTailPivot HilbertTailCompression HilbertActualTailOperator HilbertOperatorRow HilbertReciprocalCoercivity HilbertTailInverseWeight CoerciveCompression GreenSpectralCoercive HilbertActualTailPivot HilbertSpectralInverse GreenTraceShift GreenSmoothFunctional DualHahnHilbertBasis InfiniteGreenSpectral DualHahnOrthogonality ReferenceSymbolAnalytic ReferenceSymbolSmooth HilbertJacobiTail HilbertFinitePivot PositiveDeterminantAsymptotic LogEmbeddingFiniteDerivative FiniteExpDerivative LogEmbeddingHilbert GreenSpectralExp ReferenceLinearTrace HilbertPositivePivot HilbertCriticalCoercivity HilbertCriticalSymbol HilbertCriticalPositiveLimit HilbertCriticalGramPos
set_option maxHeartbeats 1500000
theorem Ktail_adjoint_crit (α : ℝ)  (hα : 1/2≤α) (n : ℕ) :
    (Ktail 0 α hα n).adjoint=Ktail 0 α hα n := by
  unfold Ktail HilbertTailCompression.tail
  change (((shift n).adjoint.comp (full 0 α hα)).comp (shift n)).adjoint= ((shift n).adjoint.comp (full 0 α hα)).comp (shift n)
  rw [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_adjoint,
    full_smooth_crit α hα,smooth_adjoint α hα (m 0) (m_smooth_crit)]
  rfl


theorem actual_pivot_crit (α : ℝ)  (hα : 1/2≤α) (n : ℕ) :
    let z:=(shift 1).adjoint (Ktail 0 α hα n e0)
    let d:=Ktail 0 α hα n e0 0-⟪z,Ring.inverse (Ktail 0 α hα (n+1)) z⟫_ℝ
    0<d ∧ Ring.inverse (Ktail 0 α hα n) e0 0=d⁻¹ := by
  obtain ⟨c,hc,hc1,Htail,Hhalf⟩:=common_coercivity_crit α hα
  have H:=pivot (Ktail 0 α hα n) c hc (Htail n) (Ktail_adjoint_crit α hα n)
  dsimp only at H ⊢
  rw [tail_next] at H
  exact H


theorem spectral_inverse_crit (α : ℝ)  (hα:1/2≤α) :
    h 0 α hα * full 0 α hα=1 := by
  rw [full_smooth_crit α hα]
  apply ContinuousLinearMap.ext
  intro x
  let E:=(hilbertBasis α hα).repr.symm
  apply E.injective
  apply Lp.ext
  change ⇑(E (h 0 α hα (smoothOp α hα (m 0) x)))=ᵐ[spectralY α] ⇑(E x)
  have hU : ContDiffOn ℝ 3 (fun u=>Real.exp (U 0 u)) (Icc 0 4) :=
    Real.contDiff_exp.comp_contDiffOn (U_smooth_zero)
  filter_upwards [smoothOp_spectral α hα _ hU (smoothOp α hα (m 0) x),
    smoothOp_spectral α hα (m 0) (m_smooth_crit) x] with y h1 h2
  change E (smoothOp α hα (fun u=>Real.exp (U 0 u)) (smoothOp α hα (m 0) x)) y=E x y
  rw [h1,h2]
  unfold m
  rw [← mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul]


theorem actual_det_tail_crit (α : ℝ)  (hα:1/2≤α) (n:ℕ) :
    (prefixMat (h 0 α hα) (n+1)).det=(prefixMat (h 0 α hα) n).det*
      (Ring.inverse (Ktail 0 α hα n) e0) 0 := by
  obtain ⟨c,hc,_,Hc,_⟩:=common_coercivity_crit α hα
  exact det_tail _ _ (spectral_inverse_crit α hα) n (coercive_unit _ c hc (Hc n))


theorem prefix_gram_crit (α : ℝ)  (hα:1/2≤α) (n:ℕ) :
    prefixMat (h 0 α hα) n=positiveGram 0 α n := by
  rw [← exp_compression_gram_crit α hα]
  unfold expCompression B
  rw [one_smul,← one_smul ℝ (smoothOp α hα (U 0)),smooth_exp_scaled α hα (U 0) (U_smooth_zero) 1]
  ext i j
  change h 0 α hα (lp.single 2 j.val 1) i.val =
    ⟪lp.single 2 i.val (1:ℝ),smoothOp α hα (fun u=>Real.exp (1*U 0 u)) (lp.single 2 j.val 1)⟫_ℝ
  simp [h,lp.inner_single_left]


theorem positive_gram_step_crit (α : ℝ)  (hα:1/2≤α) (n:ℕ) :
    (positiveGram 0 α (n+1)).det=(positiveGram 0 α n).det*
      (Ring.inverse (Ktail 0 α hα n) e0) 0 := by
  simpa only [prefix_gram_crit α hα] using actual_det_tail_crit α hα n


theorem positive_ratio_crit (α : ℝ)  (hα:1/2≤α) (n:ℕ) :
    (positiveGram 0 α (n+1)).det/(positiveGram 0 α n).det =
      (Ring.inverse (Ktail 0 α hα n) e0) 0 := by
  rw [positive_gram_step_crit α hα n]
  field_simp [(positiveGram_det_pos_crit α hα n).ne']

#print axioms Ktail_adjoint_crit
#print axioms actual_pivot_crit
#print axioms spectral_inverse_crit
#print axioms actual_det_tail_crit
#print axioms prefix_gram_crit
#print axioms positive_gram_step_crit
#print axioms positive_ratio_crit
end HilbertCriticalPivotBase
