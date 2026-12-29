import HilbertCriticalLocalGeneral
import HilbertWeightedEvaluationSeries
open Filter Set MeasureTheory
open scoped Topology ENNReal InnerProductSpace
namespace HilbertCriticalGeneralEvalNorm
open HilbertCriticalLocalGeneral HilbertWeightedEvaluationSeries HilbertTailFinal HilbertLogCellPartition HilbertActualTailOperator HilbertActualQuadrature HilbertOperatorRow
set_option maxHeartbeats 1500000

theorem eval_weight_norm (N:ℝ) (hN:1≤N) :
    ∃ v:Seq,(∀ j,v j=Real.sqrt (1/X N j)/(1+t N j)) ∧ ‖v‖≤Real.sqrt (10*Real.pi) := by
  obtain ⟨v,hv⟩:=exists_eval_weight N hN
  refine ⟨v,hv,?_⟩
  have hp:0<N:=by linarith
  have H:=HilbertLogRowSum.row_sum (N+1/2) (by linarith) (Real.log N) 2 (by norm_num)
  have E (j:ℕ):v j^2=HilbertLogRowSum.term (N+1/2) (Real.log N) 2 j := by
    rw [hv]
    unfold HilbertLogRowSum.term HilbertLogRowSum.left
    have hX:0<X N j:=by unfold X;positivity
    have ht:=node_nonneg N hp j
    have Ht:t N j=Real.log (X N j)-Real.log N:=by unfold t HilbertMidpointGeometry.node;rw [Real.log_div hX.ne' hp.ne']
    rw [← show X N j=N+1/2+j from rfl,← Ht,abs_of_nonneg ht,div_pow,Real.sq_sqrt (by positivity)]
    ring
  have HN : ‖v‖^2=∑' j:ℕ,v j^2:=by
    have HH:=lp.hasSum_norm (by norm_num:0<(2:ℝ≥0∞).toReal) v
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_eq_abs,sq_abs] using HH.tsum_eq.symm
  apply le_of_pow_le_pow_left₀ (n:=2) (by norm_num) (by positivity)
  rw [HN,Real.sq_sqrt (by positivity)]
  simpa only [E] using H.2

theorem eval_general_weighted (α:ℝ) (hα:1/2<α) :
    ∃ C>0,∀ᶠ n:ℕ in atTop,1≤anchor α n →
      ∃ v:Seq,(∀ j,v j=DualHahnCore.q α 0 (n+j)/(1+t (anchor α n) j)^2) ∧
      ‖v‖≤C*(1+Real.log (anchor α n)) := by
  obtain ⟨r,A,hr,hA,HA⟩:=local_general_bound α hα
  obtain ⟨n0,H0⟩:=eventually_atTop.mp HA
  refine ⟨A*Real.sqrt (10*Real.pi),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop n0] with n hn hN
  let N:=anchor α n
  have hp:0<N:=by linarith
  have hlog:0≤Real.log N:=Real.log_nonneg hN
  obtain ⟨u,hu,hub⟩:=eval_weight_norm N hN
  let f:=fun j:ℕ=>DualHahnCore.q α 0 (n+j)/(1+t N j)^2
  let c:=A*(1+Real.log N)
  have hc:0≤c:=by dsimp [c];positivity
  have Hbound (j:ℕ):|f j|≤c*|u j| := by
    have ht:=node_nonneg N hp j
    have htp:0<1+t N j:=by linarith
    have H:=H0 (n+j) (by omega) 0 (show (0:ℝ)∈Icc 0 r from ⟨le_rfl,hr.le⟩)
    have EX:HilbertWaveLemma.X α (n+j)=X N j:=by rw [anchor_X];unfold HilbertWaveLemma.X HilbertActualWaveError.X;push_cast;ring
    rw [EX,zero_pow (by norm_num:2≠0)] at H
    have Ht:t N j=Real.log (X N j)-Real.log N:=by unfold t HilbertMidpointGeometry.node;rw [Real.log_div (by unfold X;positivity) hp.ne']
    have Hlog:1+Real.log (X N j)≤(1+Real.log N)*(1+t N j):=by nlinarith [mul_nonneg hlog ht]
    have H':|DualHahnCore.q α 0 (n+j)|≤c*(1+t N j)*Real.sqrt (1/X N j):=
      H.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left Hlog hA.le) (Real.sqrt_nonneg _)).trans_eq (by dsimp [c];ring))
    unfold f
    rw [abs_div,abs_of_pos (sq_pos_of_pos htp),hu,abs_div,abs_of_nonneg (Real.sqrt_nonneg _),abs_of_pos htp]
    exact (div_le_div_of_nonneg_right H' (sq_nonneg _)).trans_eq (by field_simp [htp.ne'] <;> ring)
  have Hsq(j:ℕ):f j^2≤c^2*(u j)^2:=by
    have H:=pow_le_pow_left₀ (abs_nonneg _) (Hbound j) 2
    simpa only [sq_abs,mul_pow] using H
  have HS0:Summable (fun j:ℕ=>(u j)^2):=by simpa only [ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_eq_abs,sq_abs] using (lp.hasSum_norm (by norm_num:0<(2:ℝ≥0∞).toReal) u).summable
  have HS:Summable (fun j:ℕ=>f j^2):=Summable.of_nonneg_of_le (fun _=>sq_nonneg _) Hsq (HS0.mul_left _)
  let v:Seq:=⟨f,HilbertBoundedDiagonal.mem_square HS⟩
  have HN:‖v‖^2=∑' j:ℕ,f j^2:=by simpa only [ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_eq_abs,sq_abs] using (lp.hasSum_norm (by norm_num:0<(2:ℝ≥0∞).toReal) v).tsum_eq.symm
  have HU:‖u‖^2=∑' j:ℕ,(u j)^2:=by simpa only [ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_eq_abs,sq_abs] using (lp.hasSum_norm (by norm_num:0<(2:ℝ≥0∞).toReal) u).tsum_eq.symm
  have Hnorm:‖v‖≤c*‖u‖:=by
    apply le_of_pow_le_pow_left₀ (n:=2) (by norm_num) (by positivity)
    rw [HN,mul_pow,HU]
    exact (HS.tsum_le_tsum Hsq (HS0.mul_left _)).trans_eq (by rw [tsum_mul_left])
  exact ⟨v,fun _=>rfl,Hnorm.trans ((mul_le_mul_of_nonneg_left hub hc).trans_eq (by dsimp [c];ring))⟩

#print axioms eval_weight_norm
#print axioms eval_general_weighted
end HilbertCriticalGeneralEvalNorm
