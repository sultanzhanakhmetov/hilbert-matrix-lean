import HilbertBasisExpansion
import HilbertSpectralAE
import HilbertResidualSpectral
import HilbertWeightedEvaluationSeries
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
open Filter Set MeasureTheory Finset
open scoped Topology ENNReal InnerProductSpace
namespace HilbertNormalizedSeries
open HilbertSpectralAE HilbertResidualSpectral HilbertWeightedEvaluationSeries HilbertWaveDensity
  HilbertTailCompression HilbertTailFinal HilbertSpectralInput HilbertActualTailOperator
  HilbertOperatorRow DualHahnHilbertBasis DualHahnOrthogonality DualHahnCore
open HilbertBasisExpansion
set_option maxHeartbeats 800000

theorem normalized_shift (a α:ℝ) (ha:0<a) (hα:1/2≤α) (n:ℕ) :
    shift n (Ring.inverse (Ktail a α hα n) (source α hα n)) =
      Real.sqrt (anchor α n) • residualSeq a α hα n := by
  unfold source
  rw [map_smul,map_smul,actual_residual_tail a α ha hα n]

theorem normalized_basis (a α:ℝ) (ha:0<a) (hα:1/2≤α) (n:ℕ) :
    (hilbertBasis α hα).repr.symm (shift n (Ring.inverse (Ktail a α hα n) (source α hα n))) =
      Real.sqrt (anchor α n) • residualH a α hα n := by
  rw [normalized_shift a α ha hα n,map_smul]
  simp [residualSeq]

theorem normalized_ae (a α:ℝ) (ha:0<a) (hα:1/2≤α) (n:ℕ) :
    ⇑((hilbertBasis α hα).repr.symm (shift n (Ring.inverse (Ktail a α hα n) (source α hα n)))) =ᵐ[spectralY α]
    (fun y=>Real.sqrt (anchor α n)*residual a α n y) := by
  rw [normalized_basis a α ha hα n]
  filter_upwards [Lp.coeFn_smul (Real.sqrt (anchor α n)) (residualH a α hα n),(residual_mem a α hα n).coeFn_toLp] with y h1 h2
  rw [h1,Pi.smul_apply,smul_eq_mul]
  exact congrArg (fun r:ℝ=>Real.sqrt (anchor α n)*r) h2


#print axioms normalized_shift
#print axioms normalized_basis
#print axioms normalized_ae
end HilbertNormalizedSeries
