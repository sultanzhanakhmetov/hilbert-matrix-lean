import HilbertCriticalHalfEvaluation
import HilbertCriticalHalfSeries
import HilbertCriticalPositiveRate
import HilbertCriticalMoments
import HilbertRawMain
open Filter Set Complex MeasureTheory
open scoped Topology
namespace HilbertCriticalHalfMain
open HilbertCriticalHalfEvaluation HilbertCriticalHalfSeries HilbertCriticalPositiveRate HilbertCriticalMoments HilbertCriticalConstants HilbertAmplitudeMoments HilbertNegativeEigen
  HilbertTailFinal HilbertPivotLogBounds HilbertResidualSpectral HilbertSpectralInput HilbertActualTailOperator
  HilbertStatement HilbertWaveDensity PositiveDeterminantAsymptotic PositiveHilbertFactor ProjectedHilbertFactor
  ProjectedGramFactor ProjectedTailEquation HilbertWaveFrequency HilbertOscillations
set_option maxHeartbeats 1500000

theorem half_critical :
    ∃ C>0,∀ᶠ n:ℕ in atTop,
    let N:=anchor (1/2) n
    |N^(3/8:ℝ)*detHilbert n (1/2) 1-
      Tcrit 0/Real.sqrt Real.pi|≤C/N^2 := by
  obtain ⟨C1,hC1,H1⟩:=positive_rate_crit (1/2) (by norm_num)
  obtain ⟨u,q,C2,hC2,Hu,Hq,H2⟩:=spectral_evaluation_half
  let L0:=Real.exp (Lcrit+J 0 0)
  let Y:= (1/Real.sqrt Real.pi)*(2*Real.exp (moment 0)*Real.sqrt (Real.pi^2/8))
  let M:=Y
  let K:ℝ:=1/4
  let h0:=hY 0 0
  have hh:0<h0:=hX_pos _ _
  have hL:0<L0:=Real.exp_pos _
  have hM:0≤M:=by dsimp [M,Y];positivity
  have hK:0≤K:=by dsimp [K];positivity
  let C:=1+K*(L0*(C2/h0)+(M/h0)*(L0*C1)+(L0*C1)*(C2/h0))
  refine ⟨C,by positivity,?_⟩
  filter_upwards [H1,H2,pointwise_half_residual,(anchor_tendsto (1/2)).eventually_ge_atTop 1] with n HF HE HP hN
  let N:=anchor (1/2) n
  let F:=(positiveGram 0 (1/2) n).det
  let r0:=E 0-polyB (1/2) (projectionCoeffs (1/2) 0 n) 0
  let z:=Ring.inverse (Ktail 0 (1/2) (by norm_num) n) (source (1/2) (by norm_num) n)
  have hp:0<N:=by dsimp [N];linarith
  have Hdet : detHilbert n (1/2) 1=K*F*r0 := by
    have H:=factorization_first (1/2) 0 (by norm_num) n
    have HF0 : (GramBasisChange.Qgram (DualHahnOrthogonality.spectralY (1/2)) (1/2) (hY 0) n).det=F := rfl
    have Hr0 : E 0-dotProduct (ProjectedGramFactor.eval (1/2) 0 n) (projectionCoeffs (1/2) 0 n)=r0 := by
      unfold r0 polyB ProjectedGramFactor.eval dotProduct
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      ring
    norm_num at H
    rw [HF0,Hr0] at H
    exact H
  have HFP:|N^(-v0 0)*F-L0|≤L0*C1/N^2 := by
    norm_num at HF
    change |F/(N^(v0 0)*L0)-1|≤C1/N^2 at HF
    have hP := Real.rpow_pos_of_pos hp (v0 0)
    have E : N^(-v0 0)*F-L0=L0*(F/(N^(v0 0)*L0)-1) := by
      rw [Real.rpow_neg hp.le];field_simp [hP.ne',hL.ne']
    rw [E,abs_mul,abs_of_pos hL]
    exact (mul_le_mul_of_nonneg_left HF hL.le).trans_eq (by ring)
  have HP':(∑' j:ℕ,DualHahnCore.q (1/2) 0 (n+j)*z j)=Real.sqrt N*(h0*r0) := by
    simpa only [mul_comm,HilbertResidualSpectral.residual] using HP hN
  have HEP:= (HE hN).2
  rw [Z0_crit (1/2) (by norm_num) u Hu q Hq] at HEP
  change |(∑' j:ℕ,DualHahnCore.q (1/2) 0 (n+j)*z j)-Y|≤C2/N^2 at HEP
  rw [HP'] at HEP
  have Hr:|N^(1/2:ℝ)*r0-Y/h0|≤(C2/h0)/N^2 := by
    rw [← Real.sqrt_eq_rpow,show Real.sqrt N*r0-Y/h0=(Real.sqrt N*(h0*r0)-Y)/h0 by field_simp [hh.ne'],
      abs_div,abs_of_pos hh]
    exact (div_le_div_of_nonneg_right HEP hh.le).trans_eq (by ring)
  have HY:|Y|≤M:=by rw [abs_of_nonneg hM]
  have HY' : |Y/h0|≤M/h0 := by rw [abs_div,abs_of_pos hh];exact div_le_div_of_nonneg_right HY hh.le
  have Hδ:0≤(1/N^2):=by positivity
  have Hδ1:1/N^2≤1 := by apply (div_le_one (sq_pos_of_pos hp)).2;nlinarith [show 1≤N from hN]
  have Hprod:=multiply_errors (N^(-v0 0)*F) (N^(1/2:ℝ)*r0) L0 (Y/h0) (L0*C1) (C2/h0) (1/N^2) L0 (M/h0)
    (HFP.trans_eq (by ring)) (Hr.trans_eq (by ring)) (by rw [abs_of_pos hL]) HY'
    (by positivity) (by positivity) Hδ Hδ1 hL.le (by positivity)
  have Eprod : (N^(-v0 0)*F)*(N^(1/2:ℝ)*r0)=N^(3/8:ℝ)*F*r0 := by
    rw [show (N^(-v0 0)*F)*(N^(1/2:ℝ)*r0)=(N^(-v0 0)*N^(1/2:ℝ))*F*r0 by ring,← Real.rpow_add hp]
    congr 2
    norm_num [v0,exponent]
  rw [Eprod] at Hprod
  change |N^(3/8:ℝ)*detHilbert n (1/2) 1-Tcrit 0/Real.sqrt Real.pi|≤C/N^2
  have HC : K*L0*Y/h0=Tcrit 0/Real.sqrt Real.pi := by
    dsimp [K,L0,Y,h0,Tcrit]
    rw [critical_hY,negative_moment,Real.exp_add]
    have Hs : Real.sqrt (Real.pi^2/8)^2=Real.pi^2/8:=Real.sq_sqrt (by positivity)
    have Hp:0<Real.sqrt (Real.pi^2/8):=Real.sqrt_pos.mpr (by positivity)
    field_simp [Real.pi_ne_zero,Hp.ne',Real.sqrt_ne_zero'.mpr Real.pi_pos]
    ring_nf
    rw [Real.sq_sqrt (by positivity : 0≤Real.pi^2*(1/8))]
    simp only [Real.exp_add]
    ring
  rw [Hdet,← HC]
  change |N^(3/8:ℝ)*(K*F*r0)-K*L0*Y/h0|≤_
  rw [show N^(3/8:ℝ)*(K*F*r0)-K*L0*Y/h0=K*(N^(3/8:ℝ)*F*r0-L0*(Y/h0)) by ring,abs_mul,abs_of_nonneg hK]
  apply (mul_le_mul_of_nonneg_left Hprod hK).trans
  calc
    _ = (K*(L0*(C2/h0)+(M/h0)*(L0*C1)+(L0*C1)*(C2/h0)))/N^2 := by ring
    _ ≤ C/N^2 := div_le_div_of_nonneg_right (by dsimp only [C];linarith) (sq_nonneg N)

#print axioms half_critical
end HilbertCriticalHalfMain
