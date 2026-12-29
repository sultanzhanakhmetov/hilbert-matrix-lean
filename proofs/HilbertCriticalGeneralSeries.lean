import HilbertCriticalLocalGeneral
import HilbertCriticalSquareCoeffs
import HilbertCriticalResidual
import HilbertPointwiseResidual
open Filter Set MeasureTheory Finset
open scoped Topology ENNReal InnerProductSpace
namespace HilbertCriticalGeneralSeries
open HilbertCriticalLocalGeneral HilbertWeightedEvaluationSeries HilbertSpectralInput HilbertActualQuadrature HilbertActualTailOperator HilbertTailFinal HilbertLogCellPartition HilbertOperatorRow HilbertTailSchurEstimate HilbertCriticalSquareCoeffs HilbertCriticalResidual HilbertResidualSpectral PositiveHilbertFactor ProjectedTailEquation ProjectedHilbertFactor ProjectedGramFactor
set_option maxHeartbeats 1500000
theorem uniform_general_series (α:ℝ) (hα:1/2<α) :
    ∃ r>0,
    ∀ᶠ n:ℕ in atTop, ∀ hN:1≤anchor α n, ∀ x y:Seq,
      (∀ j,y j=(1+t (anchor α n) j)^2*x j) →
      let f:=fun j:ℕ=>fun z:ℝ=>x j*DualHahnCore.q α (z^2) (n+j)
      let F:=fun z:ℝ=>∑' j:ℕ,f j z
      ContinuousOn F (Icc 0 r) ∧
      TendstoUniformlyOn (fun k:ℕ=>fun z=>∑ j∈Finset.range k,f j z) F atTop (Icc 0 r) := by
  obtain ⟨r,C,hr,hC,HC⟩:=local_general_bound α hα
  refine ⟨r,hr,?_⟩
  obtain ⟨n0,H0⟩:=eventually_atTop.mp HC
  filter_upwards [eventually_ge_atTop n0] with n hn hN x y hy
  let N:=anchor α n
  obtain ⟨v,hv⟩:=exists_eval_weight N hN
  let f:=fun j:ℕ=>fun z:ℝ=>x j*DualHahnCore.q α (z^2) (n+j)
  let B:=fun j:ℕ=>C*(1+Real.log N)*|v j*y j|
  have HB:Summable B:=by
    have H0:=lp.summable_inner (𝕜:=ℝ) v y
    have H1:Summable (fun j:ℕ=>v j*y j):=by simpa [RCLike.inner_apply',mul_comm] using H0
    exact H1.abs.mul_left _
  have Hbound (j:ℕ) (z:ℝ) (hz:z∈Icc 0 r):‖f j z‖≤B j := by
    have ht:=node_nonneg N (by linarith) j
    have htp:0<1+t N j:=by linarith
    have H := H0 (n+j) (by omega) z hz
    have EX:HilbertWaveLemma.X α (n+j)=X N j:=by rw [anchor_X];unfold HilbertWaveLemma.X HilbertActualWaveError.X;push_cast;ring
    rw [EX] at H
    have Hlog:1+Real.log (X N j)≤(1+Real.log N)*(1+t N j) := by
      have Et:=sample_t α n j hN
      unfold HilbertLogRowSum.left at Et
      rw [← anchor_X α n] at Et
      change t N j=Real.log (X N j)-Real.log N at Et
      nlinarith [mul_nonneg (Real.log_nonneg hN) ht]
    have H' : |DualHahnCore.q α (z^2) (n+j)|≤C*(1+Real.log N)*(1+t N j)*Real.sqrt (1/X N j) := by
      exact H.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left Hlog hC.le) (Real.sqrt_nonneg _)).trans_eq (by ring))
    unfold f B
    rw [Real.norm_eq_abs,abs_mul,hv,hy,show Real.sqrt (1/X N j)/(1+t N j)*((1+t N j)^2*x j)=Real.sqrt (1/X N j)*(1+t N j)*x j by field_simp [htp.ne'] <;> ring,
      abs_mul,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),abs_of_pos htp]
    exact (mul_le_mul_of_nonneg_left H' (abs_nonneg _)).trans_eq (by ring)
  exact ⟨continuousOn_tsum (fun j=>(continuous_const.mul ((DualHahnOrthogonality.q_continuous α (n+j)).comp (by fun_prop : Continuous (fun z:ℝ=>z^2)))).continuousOn) HB Hbound,
    tendstoUniformlyOn_tsum_nat HB Hbound⟩


theorem pointwise_general_residual (α:ℝ) (hα:1/2<α) :
    ∀ᶠ n:ℕ in atTop,1≤anchor α n →
      let x:=Ring.inverse (Ktail 0 α hα.le n) (source α hα.le n)
      (∑' j:ℕ,x j*DualHahnCore.q α 0 (n+j))=
        Real.sqrt (anchor α n)*HilbertResidualSpectral.residual 0 α n 0 := by
  obtain ⟨r,hr,HU⟩:=uniform_general_series α hα
  filter_upwards [square_coeffs_crit α hα.le,HU] with n HW HU hN
  let x:=Ring.inverse (Ktail 0 α hα.le n) (source α hα.le n)
  obtain ⟨y,hy⟩:=HW hN
  obtain ⟨HC,HT⟩:=HU hN x y hy
  let F:=fun z:ℝ=>∑' j:ℕ,x j*DualHahnCore.q α (z^2) (n+j)
  let G:=fun z:ℝ=>Real.sqrt (anchor α n)*HilbertResidualSpectral.residual 0 α n (z^2)
  obtain ⟨ns,hns,Hsub⟩:=tail_series_ae_crit α hα.le n hN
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
    · exact ((polyB_continuous α (projectionCoeffs α 0 n)).comp (by fun_prop : Continuous (fun z:ℝ=>z^2))).continuousOn
  have Heq:=Measure.eqOn_open_of_ae_eq AE isOpen_Ioo HC' (HG.mono Ioo_subset_Icc_self)
  have Hclosed := isClosed_Icc.isClosed_eq HC HG
  have Hcl : closure (Ioo 0 r) ⊆ {z∈Icc 0 r | F z=G z} := by
    apply Hclosed.closure_subset_iff.mpr
    intro z hz
    exact ⟨Ioo_subset_Icc_self hz,Heq hz⟩
  rw [closure_Ioo hr.ne] at Hcl
  have H0 := (Hcl (show (0:ℝ)∈Icc 0 r from ⟨le_rfl,hr.le⟩)).2
  simpa [F,G,x] using H0

#print axioms uniform_general_series
#print axioms pointwise_general_residual
end HilbertCriticalGeneralSeries
