import Hilbert18UniformWaveAll
import Hilbert18WaveScale
import HilbertCriticalGeneralEvalNorm
open Filter Set MeasureTheory
open scoped Topology ENNReal InnerProductSpace
namespace Hilbert18UniformEvalBound
open Hilbert18UniformWave Hilbert18UniformWaveAll Hilbert18WaveScale
open HilbertCriticalGeneralEvalNorm HilbertWeightedEvaluationSeries HilbertTailFinal HilbertLogCellPartition HilbertActualTailOperator HilbertActualQuadrature HilbertOperatorRow
set_option maxHeartbeats 1500000

theorem q_bound_uniform (α A:ℝ) (hα:1/2≤α) (hA:0<A) :
    ∃ C>0,∀ᶠ j:ℕ in atTop,∀ a∈Icc 0 A,
      |DualHahnCore.q α (a^2) j|≤C*waveScale α a (Real.log (HilbertWaveLemma.X α j))*Real.sqrt (1/HilbertWaveLemma.X α j) := by
  obtain ⟨C,hC,HC⟩:=wave_error_uniform α A hα hA
  obtain ⟨D,hD,HD⟩:=mainWave_bound α A hα
  have HX:Tendsto (HilbertWaveLemma.X α) atTop atTop:=by unfold HilbertWaveLemma.X;exact tendsto_atTop_add_const_right atTop (α/2) tendsto_natCast_atTop_atTop
  refine ⟨C+D,by positivity,?_⟩
  filter_upwards [HC,HX.eventually_ge_atTop 1] with j Hn hN a ha
  let N:=HilbertWaveLemma.X α j
  let L:=Real.log N
  let S:=waveScale α a L
  have hL:0≤L:=Real.log_nonneg hN
  have hS:1≤S:=waveScale_ge_one α a L ha.1 hL
  have hp:0<N:=by linarith
  have H1:|Real.sqrt N*DualHahnCore.q α (a^2) j-mainWave α a L|≤C*S:= (Hn a ha).trans (div_le_self (by positivity) (by nlinarith))
  have H2:=HD a ha L hL
  have H3:|Real.sqrt N*DualHahnCore.q α (a^2) j|≤(C+D)*S:=by
    rw [show Real.sqrt N*DualHahnCore.q α (a^2) j=(Real.sqrt N*DualHahnCore.q α (a^2) j-mainWave α a L)+mainWave α a L by ring]
    exact (abs_add_le _ _).trans ((add_le_add H1 H2).trans_eq (by ring))
  rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)] at H3
  rw [Real.sqrt_div (by norm_num:0≤(1:ℝ)),Real.sqrt_one]
  change |DualHahnCore.q α (a^2) j|≤(C+D)*S*(1/Real.sqrt N)
  rw [mul_one_div]
  exact (le_div_iff₀ (Real.sqrt_pos.2 hp)).2 (by simpa only [mul_comm (Real.sqrt N)] using H3)

theorem eval_weighted_uniform (α Amax:ℝ) (hα:1/2≤α) (hmax:0<Amax) :
    ∃ C>0,∀ᶠ n:ℕ in atTop,∀ a∈Icc 0 Amax,1≤anchor α n →
      ∃ v:Seq,(∀ j,v j=DualHahnCore.q α (a^2) (n+j)/(1+t (anchor α n) j)^2) ∧
      ‖v‖≤C*waveScale α a (Real.log (anchor α n)) := by
  obtain ⟨A,hA,HA⟩:=q_bound_uniform α Amax hα hmax
  obtain ⟨n0,H0⟩:=eventually_atTop.mp HA
  refine ⟨A*Real.sqrt (10*Real.pi),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop n0] with n hn a ha hN
  let N:=anchor α n
  have hp:0<N:=by linarith
  have hlog:0≤Real.log N:=Real.log_nonneg hN
  obtain ⟨u,hu,hub⟩:=eval_weight_norm N hN
  let f:=fun j:ℕ=>DualHahnCore.q α (a^2) (n+j)/(1+t N j)^2
  let c:=A*waveScale α a (Real.log N)
  have hS:1≤waveScale α a (Real.log N):=waveScale_ge_one α a _ ha.1 hlog
  have hc:0≤c:=by dsimp [c];linarith [mul_nonneg hA.le (sub_nonneg.mpr hS)]
  have Hbound (j:ℕ):|f j|≤c*|u j| := by
    have ht:=node_nonneg N hp j
    have htp:0<1+t N j:=by linarith
    have H:=H0 (n+j) (by omega) a ha
    have EX:HilbertWaveLemma.X α (n+j)=X N j:=by rw [anchor_X];unfold HilbertWaveLemma.X HilbertActualWaveError.X;push_cast;ring
    rw [EX] at H
    have Ht:t N j=Real.log (X N j)-Real.log N:=by unfold t HilbertMidpointGeometry.node;rw [Real.log_div (by unfold X;positivity) hp.ne']
    have Hlog:waveScale α a (Real.log (X N j))≤waveScale α a (Real.log N)*(1+t N j):=by rw [show Real.log (X N j)=Real.log N+t N j by linarith];exact waveScale_product α a _ _ ha.1 hlog ht
    have H':|DualHahnCore.q α (a^2) (n+j)|≤c*(1+t N j)*Real.sqrt (1/X N j):=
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


#print axioms q_bound_uniform
#print axioms eval_weighted_uniform
end Hilbert18UniformEvalBound
