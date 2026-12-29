import HilbertResidualSpectral
import HilbertWeightedEvaluationSeries
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
open Filter Set MeasureTheory Finset
open scoped Topology ENNReal InnerProductSpace
namespace HilbertSpectralAE
open HilbertResidualSpectral HilbertWeightedEvaluationSeries HilbertWaveDensity
  HilbertTailCompression HilbertTailFinal HilbertSpectralInput HilbertActualTailOperator
  HilbertOperatorRow DualHahnHilbertBasis DualHahnOrthogonality DualHahnCore
set_option maxHeartbeats 2000000

theorem spectral_ae_to_x (α:ℝ) (hα:1/2≤α) (p:ℝ→Prop)
    (H:∀ᵐ y ∂spectralY α,p y) :
    ∀ᵐ x ∂volume.restrict (Ioi (0:ℝ)),p (x^2) := by
  have hmap : Measure.QuasiMeasurePreserving (fun x:ℝ=>x^2) (spectralX α) (spectralY α) := by
    unfold spectralY
    exact (by fun_prop : Measurable (fun x:ℝ=>x^2)).quasiMeasurePreserving (spectralX α)
  have Hx := hmap.ae H
  unfold spectralX at Hx
  rw [ae_withDensity_iff' (density_aeMeasurable α hα)] at Hx
  filter_upwards [Hx,ae_restrict_mem measurableSet_Ioi] with x hx hpos
  apply hx
  rw [density_B α x (by linarith) (ne_of_gt hpos)]
  have hB:0<‖B α x‖:=norm_pos_iff.mpr (B_ne_zero α x (by linarith) (ne_of_gt hpos))
  exact ne_of_gt (ENNReal.ofReal_pos.mpr (inv_pos.mpr (by positivity)))

#print axioms spectral_ae_to_x
end HilbertSpectralAE
