import Hilbert18UniformEvalBound
import Hilbert18UniformSpectralInput
import HilbertSquareSampling
import HilbertCriticalLocalGeneral
import HilbertCriticalSquareCoeffs
import HilbertCriticalResidual
import HilbertPointwiseResidual
open Filter Set MeasureTheory Finset
open scoped Topology ENNReal InnerProductSpace
namespace Hilbert18UniformResidual
open HilbertCriticalLocalGeneral HilbertWeightedEvaluationSeries HilbertSpectralInput HilbertActualQuadrature HilbertActualTailOperator HilbertTailFinal HilbertLogCellPartition HilbertOperatorRow HilbertTailSchurEstimate HilbertCriticalSquareCoeffs HilbertCriticalResidual HilbertResidualSpectral PositiveHilbertFactor ProjectedTailEquation ProjectedHilbertFactor ProjectedGramFactor
set_option maxHeartbeats 1500000
open Hilbert18UniformEvalBound Hilbert18UniformWave Hilbert18UniformSpectralInput HilbertSquareSampling
theorem uniform_general_series (α r:ℝ) (hα:1/2≤α) (hr:0<r) :
    ∀ᶠ n:ℕ in atTop, ∀ hN:1≤anchor α n, ∀ x y:Seq,
      (∀ j,y j=(1+t (anchor α n) j)^2*x j) →
      let f:=fun j:ℕ=>fun z:ℝ=>x j*DualHahnCore.q α (z^2) (n+j)
      let F:=fun z:ℝ=>∑' j:ℕ,f j z
      ContinuousOn F (Icc 0 r) ∧
      TendstoUniformlyOn (fun k:ℕ=>fun z=>∑ j∈Finset.range k,f j z) F atTop (Icc 0 r) := by
  obtain ⟨C,hC,HC⟩:=q_bound_uniform α r hα hr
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
    have Hscale : waveScale α z (Real.log (X N j))≤1+Real.log (X N j) := by
      have hlog:0≤Real.log (X N j):=by unfold X;apply Real.log_nonneg;linarith
      unfold waveScale;split_ifs <;> first | linarith | exact add_le_add_left (min_le_left _ _) _
    have H' : |DualHahnCore.q α (z^2) (n+j)|≤C*(1+Real.log N)*(1+t N j)*Real.sqrt (1/X N j) := by
      exact H.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Hscale.trans Hlog) hC.le) (Real.sqrt_nonneg _)).trans_eq (by ring))
    unfold f B
    rw [Real.norm_eq_abs,abs_mul,hv,hy,show Real.sqrt (1/X N j)/(1+t N j)*((1+t N j)^2*x j)=Real.sqrt (1/X N j)*(1+t N j)*x j by field_simp [htp.ne'] <;> ring,
      abs_mul,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),abs_of_pos htp]
    exact (mul_le_mul_of_nonneg_left H' (abs_nonneg _)).trans_eq (by ring)
  exact ⟨continuousOn_tsum (fun j=>(continuous_const.mul ((DualHahnOrthogonality.q_continuous α (n+j)).comp (by fun_prop : Continuous (fun z:ℝ=>z^2)))).continuousOn) HB Hbound,
    tendstoUniformlyOn_tsum_nat HB Hbound⟩


theorem square_coeffs_uniform (α r:ℝ) (hα:1/2≤α) (hr:0<r) :
    ∀ᶠ n:ℕ in atTop,∀ a∈Icc 0 r,1≤anchor α n →
      let N:=anchor α n
      let x:=Ring.inverse (Ktail a α hα n) (source α hα n)
      ∃ y:Seq,∀ j,y j=(1+t N j)^2*x j := by
  obtain ⟨δ,D,C,n0,hδ,hD,hC,H⟩:=spectral_square_inverse_input_uniform r α hr.le hα
  filter_upwards [eventually_ge_atTop n0] with n hn a ha hN
  obtain ⟨uH,q,q1,q2,Hu,Hq,Hpt,Hq1,Hq2,Hqb,Hn⟩:=H a ha
  obtain ⟨e,he,hen⟩:=Hn n hn hN
  obtain ⟨x,y,hx,hy,_⟩:=square_actual_sampling δ D hδ hD.le q (fun t ht=>(Hqb t ht).1) (anchor α n) hN
  refine ⟨e+y,?_⟩
  intro j
  rw [lp.coeFn_add,Pi.add_apply,he,hy,hx]
  ring

theorem pointwise_residual_uniform (α r:ℝ) (hα:1/2≤α) (hr:0<r) :
    ∀ᶠ n:ℕ in atTop,∀ a∈Icc 0 r,1≤anchor α n →
      let x:=Ring.inverse (Ktail a α hα n) (source α hα n)
      (∑' j:ℕ,x j*DualHahnCore.q α (a^2) (n+j))=
        Real.sqrt (anchor α n)*HilbertResidualSpectral.residual a α n (a^2) := by
  filter_upwards [square_coeffs_uniform α r hα hr,uniform_general_series α r hα hr] with n HW HU a ha hN
  let x:=Ring.inverse (Ktail a α hα n) (source α hα n)
  obtain ⟨y,hy⟩:=HW a ha hN
  obtain ⟨HC,HT⟩:=HU hN x y hy
  let F:=fun z:ℝ=>∑' j:ℕ,x j*DualHahnCore.q α (z^2) (n+j)
  let G:=fun z:ℝ=>Real.sqrt (anchor α n)*HilbertResidualSpectral.residual a α n (z^2)
  have Hsub0 : ∃ ns:ℕ→ℕ, StrictMono ns ∧ ∀ᵐ z ∂volume.restrict (Ioi (0:ℝ)),
      Tendsto (fun k:ℕ=>∑ j∈Finset.range (ns k),x j*DualHahnCore.q α (z^2) (n+j)) atTop (𝓝 (G z)) := by
    rcases eq_or_lt_of_le ha.1 with h|h
    · subst a
      exact tail_series_ae_crit α hα n hN
    · exact HilbertPointwiseSeries.tail_series_ae a α h hα n hN
  obtain ⟨ns,hns,Hsub⟩:=Hsub0
  have AE : F=ᵐ[volume.restrict (Ioo 0 r)] G := by
    have Hsub' := ae_restrict_of_ae_restrict_of_subset (show Ioo 0 r⊆Ioi (0:ℝ) from fun z hz=>hz.1) Hsub
    filter_upwards [Hsub',ae_restrict_mem measurableSet_Ioo] with z hz hm
    have Ht := HT.tendsto_at (show z∈Icc 0 r from ⟨hm.1.le,hm.2.le⟩)
    exact tendsto_nhds_unique (Ht.comp hns.tendsto_atTop) hz
  have HC' : ContinuousOn F (Ioo 0 r):=HC.mono Ioo_subset_Icc_self
  have HG : ContinuousOn G (Icc 0 r) := by
    unfold G HilbertResidualSpectral.residual
    apply continuousOn_const.mul
    apply ((hY_continuous a).comp (by fun_prop : Continuous (fun z:ℝ=>z^2))).continuousOn.mul
    apply ContinuousOn.sub
    · unfold E
      apply continuousOn_const.div (by fun_prop)
      intro z hz
      positivity
    · exact ((polyB_continuous α (projectionCoeffs α a n)).comp (by fun_prop : Continuous (fun z:ℝ=>z^2))).continuousOn
  have Heq:=Measure.eqOn_open_of_ae_eq AE isOpen_Ioo HC' (HG.mono Ioo_subset_Icc_self)
  have Hclosed := isClosed_Icc.isClosed_eq HC HG
  have Hcl : closure (Ioo 0 r) ⊆ {z∈Icc 0 r | F z=G z} := by
    apply Hclosed.closure_subset_iff.mpr
    intro z hz
    exact ⟨Ioo_subset_Icc_self hz,Heq hz⟩
  rw [closure_Ioo hr.ne] at Hcl
  have H0 := (Hcl ha).2
  simpa [F,G,x] using H0

#print axioms uniform_general_series
#print axioms square_coeffs_uniform
#print axioms pointwise_residual_uniform
end Hilbert18UniformResidual
