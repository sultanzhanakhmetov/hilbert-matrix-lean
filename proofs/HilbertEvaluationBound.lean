import HilbertFixedWave
import HilbertSpectralInput
import HilbertSchurTest
open Filter Set
open scoped Topology ENNReal InnerProductSpace
namespace HilbertEvaluationBound
open HilbertFixedWave HilbertTailFinal HilbertLogCellPartition HilbertActualTailOperator
  HilbertActualQuadrature HilbertOperatorRow
set_option maxHeartbeats 1500000

theorem eval_weighted (a α:ℝ) (ha:0<a) (hα:1/2≤α) :
    ∃ C>0,∀ᶠ n:ℕ in atTop,1≤anchor α n →
      ∃ v:Seq,(∀ j,v j=DualHahnCore.q α (a^2) (n+j)/(1+t (anchor α n) j)) ∧ ‖v‖≤C := by
  obtain ⟨A,hA,HA⟩:=fixed_bound a α ha hα
  obtain ⟨n0,H0⟩:=eventually_atTop.mp HA
  refine ⟨A*Real.sqrt (10*Real.pi),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop n0] with n hn hN
  let N:=anchor α n
  let X0:=HilbertActualWaveError.X α n
  have hN':1≤N:=hN
  have hp:0<N:=by linarith
  have hX:1≤X0:=by dsimp [N,anchor] at hN';dsimp [X0];linarith
  let f:=fun j:ℕ=>DualHahnCore.q α (a^2) (n+j)/(1+t N j)
  let g:=HilbertLogRowSum.term X0 (Real.log N) 2
  have HG:=HilbertLogRowSum.row_sum X0 hX (Real.log N) 2 (by norm_num)
  have HC (j:ℕ):f j^2≤A^2*g j:=by
    have ht:=node_nonneg N hp j
    have htp:0<1+t N j:=by linarith
    have H:=H0 (n+j) (by omega)
    have EX:HilbertWaveLemma.X α (n+j)=X N j:=by rw [anchor_X];unfold HilbertWaveLemma.X HilbertActualWaveError.X;push_cast;ring
    rw [EX] at H
    have Hsq:=pow_le_pow_left₀ (abs_nonneg _) H 2
    rw [sq_abs,mul_pow,Real.sq_sqrt (by unfold X;positivity)] at Hsq
    have Ht := sample_t α n j hN
    change t N j=HilbertLogRowSum.left X0 j-Real.log N at Ht
    unfold f g HilbertLogRowSum.term
    rw [div_pow,abs_of_nonneg (by rw [← Ht];exact ht),← Ht,← anchor_X]
    exact (div_le_div_of_nonneg_right Hsq (sq_nonneg _)).trans_eq (by ring)
  have HS:Summable (fun j:ℕ=>f j^2):=Summable.of_nonneg_of_le (fun _=>sq_nonneg _) HC (HG.1.mul_left _)
  let v:Seq:=⟨f,HilbertBoundedDiagonal.mem_square HS⟩
  have Hnorm:‖v‖^2=∑' j:ℕ,f j^2:=by
    have HH:=lp.hasSum_norm (by norm_num:0<(2:ℝ≥0∞).toReal) v
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_eq_abs,sq_abs] using HH.tsum_eq.symm
  have HB:‖v‖^2≤A^2*(10*Real.pi):=by
    rw [Hnorm]
    exact (HS.tsum_le_tsum HC (HG.1.mul_left _)).trans (by rw [tsum_mul_left];gcongr;exact HG.2)
  refine ⟨v,fun j=>rfl,?_⟩
  apply le_of_pow_le_pow_left₀ (n:=2) (by norm_num) (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  exact HB

#print axioms eval_weighted
end HilbertEvaluationBound
