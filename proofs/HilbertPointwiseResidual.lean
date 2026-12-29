import HilbertPointwiseSeries
open Filter Set MeasureTheory Finset
open scoped Topology ENNReal InnerProductSpace
namespace HilbertPointwiseResidual
open HilbertPointwiseSeries HilbertResidualSpectral HilbertWeightedEvaluationSeries
 HilbertSpectralInput HilbertActualTailOperator HilbertTailFinal HilbertOperatorRow
 PositiveHilbertFactor ProjectedTailEquation ProjectedHilbertFactor ProjectedGramFactor
set_option maxHeartbeats 1500000

theorem pointwise_residual (a α:ℝ) (ha:0<a) (hα:1/2≤α) :
    ∀ᶠ n:ℕ in atTop,1≤anchor α n →
      let x:=Ring.inverse (Ktail a α hα n) (source α hα n)
      (∑' j:ℕ,x j*DualHahnCore.q α (a^2) (n+j))=
        Real.sqrt (anchor α n)*residual a α n (a^2) := by
  let l:=a/2
  let r:=2*a
  have hl:0<l:=by dsimp [l];linarith
  have hlr:l≤r:=by dsimp [l,r];linarith
  filter_upwards [weighted_coeffs a α ha hα,uniform_series α l r hα hl hlr] with n HW HU hN
  let x:=Ring.inverse (Ktail a α hα n) (source α hα n)
  obtain ⟨y,hy⟩:=HW hN
  obtain ⟨HC,HT⟩:=HU hN x y hy
  let F:=fun z:ℝ=>∑' j:ℕ,x j*DualHahnCore.q α (z^2) (n+j)
  let G:=fun z:ℝ=>Real.sqrt (anchor α n)*residual a α n (z^2)
  obtain ⟨ns,hns,Hsub⟩:=tail_series_ae a α ha hα n hN
  have AE : F=ᵐ[volume.restrict (Ioo l r)] G := by
    have Hsub' := ae_restrict_of_ae_restrict_of_subset (show Ioo l r⊆Ioi (0:ℝ) from fun z hz=>hl.trans hz.1) Hsub
    filter_upwards [Hsub',ae_restrict_mem measurableSet_Ioo] with z hz hm
    have Ht := HT.tendsto_at (show z∈Icc l r from ⟨hm.1.le,hm.2.le⟩)
    exact tendsto_nhds_unique (Ht.comp hns.tendsto_atTop) hz
  have HC' : ContinuousOn F (Ioo l r):=HC.mono Ioo_subset_Icc_self
  have HG : ContinuousOn G (Ioo l r) := by
    unfold G HilbertResidualSpectral.residual
    apply continuousOn_const.mul
    apply ((hY_continuous a).comp (by fun_prop : Continuous (fun z:ℝ=>z^2))).continuousOn.mul
    apply ContinuousOn.sub
    · unfold E
      apply continuousOn_const.div (by fun_prop)
      intro z hz
      positivity
    · exact ((polyB_continuous α (projectionCoeffs α a n)).comp (by fun_prop : Continuous (fun z:ℝ=>z^2))).continuousOn
  have hmem:a∈Ioo l r:=by dsimp [l,r];constructor<;>linarith
  exact Measure.eqOn_open_of_ae_eq AE isOpen_Ioo HC' HG hmem

#print axioms pointwise_residual
end HilbertPointwiseResidual
