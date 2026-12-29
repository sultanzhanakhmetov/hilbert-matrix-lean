import HilbertNormalizedSeries
import HilbertBasisExpansion
import HilbertSpectralAE
import HilbertResidualSpectral
import HilbertWeightedEvaluationSeries
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
open Filter Set MeasureTheory Finset
open scoped Topology ENNReal InnerProductSpace
namespace HilbertPointwiseSeries
open HilbertSpectralAE HilbertResidualSpectral HilbertWeightedEvaluationSeries HilbertWaveDensity
  HilbertTailCompression HilbertTailFinal HilbertSpectralInput HilbertActualTailOperator
  HilbertOperatorRow DualHahnHilbertBasis DualHahnOrthogonality DualHahnCore
open HilbertBasisExpansion HilbertNormalizedSeries
set_option maxHeartbeats 800000

theorem basis_subsequence (α:ℝ) (hα:1/2≤α) (n:ℕ) (x:lp (fun _:ℕ=>ℝ) 2) :
    ∃ ns:ℕ→ℕ, StrictMono ns ∧ ∀ᵐ y ∂spectralY α,
      Tendsto (fun k:ℕ=>∑ j∈range (ns k),x j*q α y (n+j)) atTop
        (𝓝 (((hilbertBasis α hα).repr.symm (shift n x)) y)) := by
  let P:=fun k:ℕ=>∑ j∈range k,x j • qVec α hα (n+j)
  have HP:Tendsto P atTop (𝓝 ((hilbertBasis α hα).repr.symm (shift n x))):=(basis_hasSum α hα n x).tendsto_sum_nat
  obtain ⟨ns,hns,Hsub⟩:=(tendstoInMeasure_of_tendsto_Lp HP).exists_seq_tendsto_ae
  refine ⟨ns,hns,?_⟩
  filter_upwards [Hsub,eventually_countable_forall.mpr (partial_ae α hα n x)] with y hsub hc
  exact hsub.congr (fun k=>hc (ns k))

theorem tail_series_ae (a α:ℝ) (ha:0<a) (hα:1/2≤α) (n:ℕ) (hN:1≤anchor α n) :
    let x:=Ring.inverse (Ktail a α hα n) (source α hα n)
    ∃ ns:ℕ→ℕ,StrictMono ns ∧
      ∀ᵐ z ∂volume.restrict (Ioi (0:ℝ)),
        Tendsto (fun k:ℕ=>∑ j∈range (ns k),x j*DualHahnCore.q α (z^2) (n+j)) atTop
          (𝓝 (Real.sqrt (anchor α n)*residual a α n (z^2))) := by
  dsimp only
  let x:=Ring.inverse (Ktail a α hα n) (source α hα n)
  obtain ⟨ns,hns,Hsub⟩:=basis_subsequence α hα n x
  have Hrep := normalized_ae a α ha hα n
  change ∀ᵐ y ∂spectralY α, ((hilbertBasis α hα).repr.symm (shift n x)) y =
    Real.sqrt (anchor α n)*residual a α n y at Hrep
  have HB : ∀ᵐ y ∂spectralY α, Tendsto (fun k:ℕ=>∑ j∈range (ns k),x j*q α y (n+j)) atTop
      (𝓝 (Real.sqrt (anchor α n)*residual a α n y)) := by
    filter_upwards [Hsub,Hrep] with y hsub hrep
    rw [← hrep]
    exact hsub
  exact ⟨ns,hns,spectral_ae_to_x α hα _ HB⟩

#print axioms basis_subsequence
#print axioms tail_series_ae
end HilbertPointwiseSeries
