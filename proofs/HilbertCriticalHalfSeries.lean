import HilbertCriticalLocalHalf
import HilbertCriticalWeightedCoeffs
import HilbertCriticalResidual
import HilbertPointwiseResidual
open Filter Set MeasureTheory Finset
open scoped Topology ENNReal InnerProductSpace
namespace HilbertCriticalHalfSeries
open HilbertCriticalLocalHalf HilbertWeightedEvaluationSeries HilbertSpectralInput HilbertActualQuadrature HilbertActualTailOperator HilbertTailFinal HilbertLogCellPartition HilbertOperatorRow HilbertTailSchurEstimate HilbertCriticalWeightedCoeffs HilbertCriticalResidual HilbertResidualSpectral PositiveHilbertFactor ProjectedTailEquation ProjectedHilbertFactor ProjectedGramFactor
set_option maxHeartbeats 1500000
theorem uniform_half_series (r:ℝ) (hr:0<r) :
    ∀ᶠ n:ℕ in atTop, ∀ hN:1≤anchor (1/2) n, ∀ x y:Seq,
      (∀ j,y j=(1+t (anchor (1/2) n) j)*x j) →
      let f:=fun j:ℕ=>fun z:ℝ=>x j*DualHahnCore.q (1/2) (z^2) (n+j)
      let F:=fun z:ℝ=>∑' j:ℕ,f j z
      ContinuousOn F (Icc 0 r) ∧
      TendstoUniformlyOn (fun k:ℕ=>fun z=>∑ j∈Finset.range k,f j z) F atTop (Icc 0 r) := by
  obtain ⟨C,hC,HC⟩:=local_half_bound r hr
  obtain ⟨n0,H0⟩:=eventually_atTop.mp HC
  filter_upwards [eventually_ge_atTop n0] with n hn hN x y hy
  let N:=anchor (1/2) n
  obtain ⟨v,hv⟩:=exists_eval_weight N hN
  let f:=fun j:ℕ=>fun z:ℝ=>x j*DualHahnCore.q (1/2) (z^2) (n+j)
  let B:=fun j:ℕ=>C*|v j*y j|
  have HB:Summable B:=by
    have H0:=lp.summable_inner (𝕜:=ℝ) v y
    have H1:Summable (fun j:ℕ=>v j*y j):=by simpa [RCLike.inner_apply',mul_comm] using H0
    exact H1.abs.mul_left C
  have Hbound (j:ℕ) (z:ℝ) (hz:z∈Icc 0 r):‖f j z‖≤B j := by
    have ht:=node_nonneg N (by linarith) j
    have htp:0<1+t N j:=by linarith
    have H := H0 (n+j) (by omega) z hz
    have EX:HilbertWaveLemma.X (1/2) (n+j)=X N j:=by rw [anchor_X];unfold HilbertWaveLemma.X HilbertActualWaveError.X;push_cast;ring
    rw [EX] at H
    unfold f B
    rw [Real.norm_eq_abs,abs_mul,hv,hy,show Real.sqrt (1/X N j)/(1+t N j)*((1+t N j)*x j)=Real.sqrt (1/X N j)*x j by field_simp,
      abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_mul_of_nonneg_left H (abs_nonneg _)).trans_eq (by ring)
  exact ⟨continuousOn_tsum (fun j=>(continuous_const.mul ((DualHahnOrthogonality.q_continuous (1/2) (n+j)).comp (by fun_prop : Continuous (fun z:ℝ=>z^2)))).continuousOn) HB Hbound,
    tendstoUniformlyOn_tsum_nat HB Hbound⟩


theorem pointwise_half_residual :
    ∀ᶠ n:ℕ in atTop,1≤anchor (1/2) n →
      let x:=Ring.inverse (Ktail 0 (1/2) (by norm_num) n) (source (1/2) (by norm_num) n)
      (∑' j:ℕ,x j*DualHahnCore.q (1/2) 0 (n+j))=
        Real.sqrt (anchor (1/2) n)*HilbertResidualSpectral.residual 0 (1/2) n 0 := by
  let r : ℝ := 1
  filter_upwards [weighted_coeffs_crit (1/2) (by norm_num),uniform_half_series r (by norm_num : 0<r)] with n HW HU hN
  let x:=Ring.inverse (Ktail 0 (1/2) (by norm_num) n) (source (1/2) (by norm_num) n)
  obtain ⟨y,hy⟩:=HW hN
  obtain ⟨HC,HT⟩:=HU hN x y hy
  let F:=fun z:ℝ=>∑' j:ℕ,x j*DualHahnCore.q (1/2) (z^2) (n+j)
  let G:=fun z:ℝ=>Real.sqrt (anchor (1/2) n)*HilbertResidualSpectral.residual 0 (1/2) n (z^2)
  obtain ⟨ns,hns,Hsub⟩:=tail_series_ae_crit (1/2) (by norm_num) n hN
  have AE : F=ᵐ[volume.restrict (Ioo 0 r)] G := by
    have Hsub' := ae_restrict_of_ae_restrict_of_subset (show Ioo 0 r⊆Ioi (0:ℝ) from fun z hz=>hz.1) Hsub
    filter_upwards [Hsub',ae_restrict_mem measurableSet_Ioo] with z hz hm
    have Ht := HT.tendsto_at (show z∈Icc 0 r from ⟨hm.1.le,hm.2.le⟩)
    exact tendsto_nhds_unique (Ht.comp hns.tendsto_atTop) hz
  have HC' : ContinuousOn F (Ioo 0 r):=HC.mono Ioo_subset_Icc_self
  have HG : ContinuousOn G (Icc 0 r) := by
    unfold G HilbertResidualSpectral.residual
    apply continuousOn_const.mul
    apply ((hY_continuous 0).comp (by fun_prop : Continuous (fun z:ℝ=>z^2))).continuousOn.mul
    apply ContinuousOn.sub
    · unfold E
      apply continuousOn_const.div (by fun_prop)
      intro z hz
      positivity
    · exact ((polyB_continuous (1/2) (projectionCoeffs (1/2) 0 n)).comp (by fun_prop : Continuous (fun z:ℝ=>z^2))).continuousOn
  have Heq:=Measure.eqOn_open_of_ae_eq AE isOpen_Ioo HC' (HG.mono Ioo_subset_Icc_self)
  have Hclosed := isClosed_Icc.isClosed_eq HC HG
  have Hcl : closure (Ioo 0 r) ⊆ {z∈Icc 0 r | F z=G z} := by
    apply Hclosed.closure_subset_iff.mpr
    intro z hz
    exact ⟨Ioo_subset_Icc_self hz,Heq hz⟩
  rw [closure_Ioo (by norm_num : (0:ℝ)≠r)] at Hcl
  have H0 := (Hcl (show (0:ℝ)∈Icc 0 r from by norm_num)).2
  simpa [F,G,x] using H0

#print axioms uniform_half_series
#print axioms pointwise_half_residual
end HilbertCriticalHalfSeries
