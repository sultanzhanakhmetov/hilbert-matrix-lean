import HilbertReciprocalCoercivity
import LogEmbeddingExpCorrection
open Filter Set MeasureTheory
open scoped Topology ENNReal InnerProductSpace
namespace HilbertSpectralInverse
open HilbertActualTailOperator HilbertReciprocalCoercivity GreenTraceShift GreenSmoothFunctional
  DualHahnHilbertBasis InfiniteGreenSpectral DualHahnOrthogonality
  ReferenceSymbolAnalytic ReferenceSymbolSmooth
set_option maxHeartbeats 1000000
noncomputable def h (a α : ℝ) (hα : 1/2≤α) : Seq→L[ℝ] Seq :=
  smoothOp α hα (fun u=>Real.exp (U a u))

theorem spectral_inverse (a α:ℝ) (ha:0<a) (hα:1/2≤α) :
    h a α hα * full a α hα=1 := by
  rw [full_smooth a α ha hα]
  apply ContinuousLinearMap.ext
  intro x
  let E:=(hilbertBasis α hα).repr.symm
  apply E.injective
  apply Lp.ext
  change ⇑(E (h a α hα (smoothOp α hα (m a) x)))=ᵐ[spectralY α] ⇑(E x)
  have hU : ContDiffOn ℝ 3 (fun u=>Real.exp (U a u)) (Icc 0 4) :=
    Real.contDiff_exp.comp_contDiffOn (U_smooth a ha)
  filter_upwards [smoothOp_spectral α hα _ hU (smoothOp α hα (m a) x),
    smoothOp_spectral α hα (m a) (m_smooth a ha) x] with y h1 h2
  change E (smoothOp α hα (fun u=>Real.exp (U a u)) (smoothOp α hα (m a) x)) y=E x y
  rw [h1,h2]
  unfold m
  rw [← mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul]

#print axioms spectral_inverse
end HilbertSpectralInverse
