import HilbertCriticalGeneralEvaluation
import HilbertCriticalGeneralSeries
import HilbertCriticalPositiveRate
import HilbertCriticalMoments
import HilbertRawMain
open Filter Set Complex MeasureTheory
open scoped Topology
namespace HilbertCriticalGeneralMain
open HilbertCriticalGeneralEvaluation HilbertCriticalGeneralSeries HilbertCriticalRegularAmplitude HilbertCriticalGeneralWave HilbertCriticalPositiveRate HilbertCriticalMoments HilbertCriticalConstants HilbertAmplitudeMoments HilbertNegativeEigen
  HilbertTailFinal HilbertPivotLogBounds HilbertResidualSpectral HilbertSpectralInput HilbertActualTailOperator
  HilbertStatement HilbertWaveDensity PositiveDeterminantAsymptotic PositiveHilbertFactor ProjectedHilbertFactor
  ProjectedGramFactor ProjectedTailEquation HilbertWaveFrequency HilbertOscillations
set_option maxHeartbeats 1500000

theorem general_critical (α:ℝ) (hα:1/2<α) :
    ∃ C>0,∀ᶠ n:ℕ in atTop,
    let N:=anchor α n
    |N^(3/8:ℝ)*detHilbert n α 1-
      Tcrit (α-1/2)*G α*(Real.log N+κ α+3*Real.log 2)|≤C*(1+Real.log N)/N^2 := by
  obtain ⟨C1,hC1,H1⟩:=positive_rate_crit α hα.le
  obtain ⟨u,q,C2,hC2,Hu,Hq,H2⟩:=spectral_evaluation_general α hα
  let L0:=Real.exp (Lcrit+J 0 (α-1/2))
  let B:=G α*(2*Real.exp (moment 0)*Real.sqrt (Real.pi^2/8))
  let M:=|B| *(1+|κ α+3*Real.log 2|)
  let K:ℝ:=1/4
  let h0:=hY 0 0
  have hh:0<h0:=hX_pos _ _
  have hL:0<L0:=Real.exp_pos _
  have hM:0≤M:=by dsimp [M];positivity
  have hK:0≤K:=by dsimp [K];positivity
  let C:=1+K*(L0*(C2/h0)+(M/h0)*(L0*C1)+(L0*C1)*(C2/h0))
  refine ⟨C,by positivity,?_⟩
  filter_upwards [H1,H2,pointwise_general_residual α hα,(anchor_tendsto α).eventually_ge_atTop 1] with n HF HE HP hN
  let N:=anchor α n
  let F:=(positiveGram 0 α n).det
  let r0:=E 0-polyB α (projectionCoeffs α 0 n) 0
  let z:=Ring.inverse (Ktail 0 α hα.le n) (source α hα.le n)
  let L:=1+Real.log N
  let Y:=B*(Real.log N+κ α+3*Real.log 2)
  have hlog:=Real.log_nonneg hN
  have hLpos:0<L:=by dsimp [L];linarith
  have hp:0<N:=by dsimp [N];linarith
  have Hdet : detHilbert n α 1=K*F*r0 := by
    have H:=factorization_first α 0 hα.le n
    have HF0 : (GramBasisChange.Qgram (DualHahnOrthogonality.spectralY α) α (hY 0) n).det=F := rfl
    have Hr0 : E 0-dotProduct (ProjectedGramFactor.eval α 0 n) (projectionCoeffs α 0 n)=r0 := by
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
  have HP':(∑' j:ℕ,DualHahnCore.q α 0 (n+j)*z j)=Real.sqrt N*(h0*r0) := by
    simpa only [mul_comm,HilbertResidualSpectral.residual] using HP hN
  have HEP:= (HE hN).2
  rw [Z0_crit α hα.le u Hu q Hq] at HEP
  rw [show G α*((Real.log N+κ α+3*Real.log 2)*(2*Real.exp (moment 0)*Real.sqrt (Real.pi^2/8)))=Y by dsimp [Y,B];ring] at HEP
  change |(∑' j:ℕ,DualHahnCore.q α 0 (n+j)*z j)-Y|≤C2*L/N^2 at HEP
  rw [HP'] at HEP
  have Hr:|N^(1/2:ℝ)*r0-Y/h0|≤(C2/h0)*L/N^2 := by
    rw [← Real.sqrt_eq_rpow,show Real.sqrt N*r0-Y/h0=(Real.sqrt N*(h0*r0)-Y)/h0 by field_simp [hh.ne'],
      abs_div,abs_of_pos hh]
    exact (div_le_div_of_nonneg_right HEP hh.le).trans_eq (by ring)
  have HY:|Y|≤M*L:=by
    dsimp [Y,M,L]
    rw [abs_mul,show Real.log N+κ α+3*Real.log 2=Real.log N+(κ α+3*Real.log 2) by ring]
    refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _)).trans ?_
    rw [abs_of_nonneg hlog]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg (abs_nonneg (κ α+3*Real.log 2)) hlog]) (abs_nonneg _)
  have HY' : |(Y/h0)/L|≤M/h0 := by
    rw [abs_div,abs_div,abs_of_pos hh,abs_of_pos hLpos]
    apply (div_le_iff₀ hLpos).mpr
    apply (div_le_iff₀ hh).mpr
    exact HY.trans_eq (by field_simp [hh.ne'] <;> ring)
  have Hr' : |(N^(1/2:ℝ)*r0)/L-(Y/h0)/L|≤(C2/h0)/N^2 := by
    rw [← sub_div,abs_div,abs_of_pos hLpos]
    apply (div_le_iff₀ hLpos).mpr
    exact Hr.trans_eq (by ring)
  have Hδ:0≤(1/N^2):=by positivity
  have Hδ1:1/N^2≤1 := by apply (div_le_one (sq_pos_of_pos hp)).2;nlinarith [show 1≤N from hN]
  have Hprod:=multiply_errors (N^(-v0 0)*F) ((N^(1/2:ℝ)*r0)/L) L0 ((Y/h0)/L) (L0*C1) (C2/h0) (1/N^2) L0 (M/h0)
    (HFP.trans_eq (by ring)) (Hr'.trans_eq (by ring)) (by rw [abs_of_pos hL]) HY'
    (by positivity) (by positivity) Hδ Hδ1 hL.le (by positivity)
  rw [show (N^(-v0 0)*F)*((N^(1/2:ℝ)*r0)/L)-L0*((Y/h0)/L)=((N^(-v0 0)*F)*(N^(1/2:ℝ)*r0)-L0*(Y/h0))/L by ring,abs_div,abs_of_pos hLpos] at Hprod
  have Hprod:|(N^(-v0 0)*F)*(N^(1/2:ℝ)*r0)-L0*(Y/h0)|≤
      (L0*(C2/h0)+(M/h0)*(L0*C1)+(L0*C1)*(C2/h0))* (1/N^2)*L := (div_le_iff₀ hLpos).mp Hprod
  have Eprod : (N^(-v0 0)*F)*(N^(1/2:ℝ)*r0)=N^(3/8:ℝ)*F*r0 := by
    rw [show (N^(-v0 0)*F)*(N^(1/2:ℝ)*r0)=(N^(-v0 0)*N^(1/2:ℝ))*F*r0 by ring,← Real.rpow_add hp]
    congr 2
    norm_num [v0,exponent]
  rw [Eprod] at Hprod
  change |N^(3/8:ℝ)*detHilbert n α 1-Tcrit (α-1/2)*G α*(Real.log N+κ α+3*Real.log 2)|≤C*(1+Real.log N)/N^2
  have HC : K*L0*Y/h0=Tcrit (α-1/2)*G α*(Real.log N+κ α+3*Real.log 2) := by
    dsimp [K,L0,Y,B,h0,Tcrit]
    rw [critical_hY,negative_moment,Real.exp_add]
    have Hs : Real.sqrt (Real.pi^2/8)^2=Real.pi^2/8:=Real.sq_sqrt (by positivity)
    have Hp:0<Real.sqrt (Real.pi^2/8):=Real.sqrt_pos.mpr (by positivity)
    field_simp [Real.pi_ne_zero,Hp.ne']
    ring_nf
    rw [Real.sq_sqrt (by positivity : 0≤Real.pi^2*(1/8))]
    simp only [Real.exp_add]
    ring
  rw [Hdet,← HC]
  change |N^(3/8:ℝ)*(K*F*r0)-K*L0*Y/h0|≤_
  rw [show N^(3/8:ℝ)*(K*F*r0)-K*L0*Y/h0=K*(N^(3/8:ℝ)*F*r0-L0*(Y/h0)) by ring,abs_mul,abs_of_nonneg hK]
  apply (mul_le_mul_of_nonneg_left Hprod hK).trans
  calc
    _ = (K*(L0*(C2/h0)+(M/h0)*(L0*C1)+(L0*C1)*(C2/h0)))*L/N^2 := by ring
    _ ≤ C*(1+Real.log N)/N^2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg N)
      exact mul_le_mul_of_nonneg_right (by dsimp [C];linarith) hLpos.le

#print axioms general_critical
end HilbertCriticalGeneralMain
