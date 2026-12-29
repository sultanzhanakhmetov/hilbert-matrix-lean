import HilbertLocalWaveBound
import HilbertSpectralInverseInput
import HilbertEvaluationBound
import Mathlib.Analysis.Normed.Group.FunctionSeries
open Filter Set MeasureTheory
open scoped Topology ENNReal InnerProductSpace
namespace HilbertWeightedEvaluationSeries
open HilbertLocalWaveBound HilbertSpectralInverseInput HilbertSpectralInput HilbertActualQuadrature
  HilbertActualTailOperator HilbertTailFinal HilbertLogCellPartition HilbertOperatorRow HilbertTailSchurEstimate
set_option maxHeartbeats 1500000

theorem weighted_coeffs (a α:ℝ) (ha:0<a) (hα:1/2≤α) :
    ∀ᶠ n:ℕ in atTop,1≤anchor α n →
      let N:=anchor α n
      let x:=Ring.inverse (Ktail a α hα n) (source α hα n)
      ∃ y:Seq,∀ j,y j=(1+t N j)*x j := by
  obtain ⟨uH,q,q1,q2,δ,D,C,hδ,hD,hC,Hu,Hq,Hpt,Hq1,Hq2,Hqb,H⟩:=spectral_inverse_input a α ha hα
  filter_upwards [H] with n Hn hN
  obtain ⟨e,he,hen⟩:=Hn hN
  obtain ⟨x,y,hx,hy,_⟩:=actual_sampling δ D hδ hD.le q (fun t ht=>(Hqb t ht).1) (anchor α n) hN
  refine ⟨e+y,?_⟩
  intro j
  rw [lp.coeFn_add,Pi.add_apply,he,hy,hx]
  ring

theorem exists_eval_weight (N:ℝ) (hN:1≤N) :
    ∃ v:Seq,∀ j,v j=Real.sqrt (1/X N j)/(1+t N j) := by
  have hp:0<N:=by linarith
  let f:=fun j:ℕ=>Real.sqrt (1/X N j)/(1+t N j)
  have H := HilbertLogRowSum.row_sum (N+1/2) (by linarith) (Real.log N) 2 (by norm_num)
  have E (j:ℕ):f j^2=HilbertLogRowSum.term (N+1/2) (Real.log N) 2 j := by
    unfold f HilbertLogRowSum.term HilbertLogRowSum.left
    have hX:0<X N j:=by unfold X;positivity
    have ht:=node_nonneg N hp j
    have Ht:t N j=Real.log (X N j)-Real.log N:=by unfold t HilbertMidpointGeometry.node;rw [Real.log_div hX.ne' hp.ne']
    rw [← show X N j=N+1/2+j from rfl,← Ht,abs_of_nonneg ht,div_pow,Real.sq_sqrt (by positivity)]
    ring
  have HS:Summable (fun j:ℕ=>f j^2):=by simpa only [E] using H.1
  exact ⟨⟨f,HilbertBoundedDiagonal.mem_square HS⟩,fun _=>rfl⟩

theorem uniform_series (α l r:ℝ) (hα:1/2≤α) (hl:0<l) (hlr:l≤r) :
    ∀ᶠ n:ℕ in atTop, ∀ hN:1≤anchor α n, ∀ x y:Seq,
      (∀ j,y j=(1+t (anchor α n) j)*x j) →
      let f:=fun j:ℕ=>fun z:ℝ=>x j*DualHahnCore.q α (z^2) (n+j)
      let F:=fun z:ℝ=>∑' j:ℕ,f j z
      ContinuousOn F (Icc l r) ∧
      TendstoUniformlyOn (fun k:ℕ=>fun z=>∑ j∈Finset.range k,f j z) F atTop (Icc l r) := by
  obtain ⟨C,hC,HC⟩:=local_wave_bound α l r hα hl hlr
  obtain ⟨n0,H0⟩:=eventually_atTop.mp HC
  filter_upwards [eventually_ge_atTop n0] with n hn hN x y hy
  let N:=anchor α n
  obtain ⟨v,hv⟩:=exists_eval_weight N hN
  let f:=fun j:ℕ=>fun z:ℝ=>x j*DualHahnCore.q α (z^2) (n+j)
  let B:=fun j:ℕ=>C*|v j*y j|
  have HB:Summable B:=by
    have H0:=lp.summable_inner (𝕜:=ℝ) v y
    have H1:Summable (fun j:ℕ=>v j*y j):=by simpa [RCLike.inner_apply',mul_comm] using H0
    exact H1.abs.mul_left C
  have Hbound (j:ℕ) (z:ℝ) (hz:z∈Icc l r):‖f j z‖≤B j := by
    have ht:=node_nonneg N (by linarith) j
    have htp:0<1+t N j:=by linarith
    have H := H0 (n+j) (by omega) z hz
    have EX:HilbertWaveLemma.X α (n+j)=X N j:=by rw [anchor_X];unfold HilbertWaveLemma.X HilbertActualWaveError.X;push_cast;ring
    rw [EX] at H
    unfold f B
    rw [Real.norm_eq_abs,abs_mul,hv,hy,show Real.sqrt (1/X N j)/(1+t N j)*((1+t N j)*x j)=Real.sqrt (1/X N j)*x j by field_simp,
      abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_mul_of_nonneg_left H (abs_nonneg _)).trans_eq (by ring)
  exact ⟨continuousOn_tsum (fun j=>(continuous_const.mul ((DualHahnOrthogonality.q_continuous α (n+j)).comp (by fun_prop : Continuous (fun z:ℝ=>z^2)))).continuousOn) HB Hbound,
    tendstoUniformlyOn_tsum_nat HB Hbound⟩

#print axioms weighted_coeffs
#print axioms uniform_series
end HilbertWeightedEvaluationSeries
