import HilbertRawAmplitude
import HilbertPointwiseResidual
import HilbertPositiveRate
open Filter Set Complex MeasureTheory
open scoped Topology
namespace HilbertRawMain
open HilbertRawAmplitude HilbertPointwiseResidual HilbertPositiveRate HilbertExplicitEvaluation
  HilbertTailFinal HilbertPivotLogBounds HilbertResidualSpectral HilbertSpectralInput HilbertActualTailOperator
  HilbertStatement HilbertWaveDensity PositiveDeterminantAsymptotic PositiveHilbertFactor ProjectedHilbertFactor
  ProjectedGramFactor ProjectedTailEquation HilbertWaveFrequency HilbertOscillations
set_option maxHeartbeats 1500000

theorem raw_main (a α:ℝ) (ha:0<a) (hα:1/2≤α) :
    ∃ C>0,∀ᶠ n:ℕ in atTop,
    let N:=anchor α n
    |N^(-exponent a)*detHilbert n α (Real.cosh (Real.pi*a))-
      (rawAmplitude a α*phase (Real.log N) a).re|≤C/N^2 := by
  obtain ⟨C1,hC1,H1⟩:=positive_rate a α ha hα
  obtain ⟨C2,hC2,H2⟩:=explicit_evaluation a α ha hα
  let L0:=HilbertRawAmplitude.L a α
  let M:=2*‖B α a‖*‖continuousAmplitude a‖
  let K:=a^2+1/4
  let h0:=hY a (a^2)
  have hh:0<h0:=hX_pos _ _
  have hL:0<L0:=Real.exp_pos _
  have hM:0≤M:=by dsimp [M];positivity
  have hK:0≤K:=by dsimp [K];positivity
  let C:=1+K*(L0*(C2/h0)+(M/h0)*(L0*C1)+(L0*C1)*(C2/h0))
  refine ⟨C,by positivity,?_⟩
  filter_upwards [H1,H2,pointwise_residual a α ha hα,(anchor_tendsto α).eventually_ge_atTop 1] with n HF HE HP hN
  let N:=anchor α n
  let F:=(positiveGram a α n).det
  let r0:=E (a^2)-polyB α (projectionCoeffs α a n) (a^2)
  let z:=Ring.inverse (Ktail a α hα n) (source α hα n)
  let Y:=2*‖B α a‖*(Complex.exp ((HilbertLeadingSum.angle a α N:ℂ)*I)*continuousAmplitude a).re
  have hp:0<N:=by dsimp [N];linarith
  have Hdet : detHilbert n α (Real.cosh (Real.pi*a))=K*F*r0 := by
    have H:=factorization_first α a hα n
    have HF0 : (GramBasisChange.Qgram (DualHahnOrthogonality.spectralY α) α (hY a) n).det=F := rfl
    have Hr0 : E (a^2)-dotProduct (ProjectedGramFactor.eval α a n) (projectionCoeffs α a n)=r0 := by
      unfold r0 polyB ProjectedGramFactor.eval dotProduct
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      ring
    rw [HF0,Hr0] at H
    exact H
  have HFP:|N^(-v0 a)*F-L0|≤L0*C1/N^2 := by
    change |F/(N^(v0 a)*L0)-1|≤C1/N^2 at HF
    have hP := Real.rpow_pos_of_pos hp (v0 a)
    have E : N^(-v0 a)*F-L0=L0*(F/(N^(v0 a)*L0)-1) := by
      rw [Real.rpow_neg hp.le];field_simp [hP.ne',hL.ne']
    rw [E,abs_mul,abs_of_pos hL]
    exact (mul_le_mul_of_nonneg_left HF hL.le).trans_eq (by ring)
  have HP':(∑' j:ℕ,DualHahnCore.q α (a^2) (n+j)*z j)=Real.sqrt N*(h0*r0) := by
    simpa only [mul_comm,HilbertResidualSpectral.residual] using HP hN
  have HEP:= (HE hN).2
  change |(∑' j:ℕ,DualHahnCore.q α (a^2) (n+j)*z j)-Y|≤C2/N^2 at HEP
  rw [HP'] at HEP
  have Hr:|N^(1/2:ℝ)*r0-Y/h0|≤(C2/h0)/N^2 := by
    rw [← Real.sqrt_eq_rpow,show Real.sqrt N*r0-Y/h0=(Real.sqrt N*(h0*r0)-Y)/h0 by field_simp [hh.ne'],
      abs_div,abs_of_pos hh]
    exact (div_le_div_of_nonneg_right HEP hh.le).trans_eq (by ring)
  have HY:|Y|≤M:=by
    unfold Y M
    rw [abs_mul,abs_of_nonneg (by positivity : 0≤2*‖B α a‖)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine (Complex.abs_re_le_norm _).trans_eq ?_
    rw [norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]
  have HY' : |Y/h0|≤M/h0 := by rw [abs_div,abs_of_pos hh];exact div_le_div_of_nonneg_right HY hh.le
  have Hδ:0≤(1/N^2):=by positivity
  have Hδ1:1/N^2≤1 := by apply (div_le_one (sq_pos_of_pos hp)).2;nlinarith [show 1≤N from hN]
  have Hprod:=multiply_errors (N^(-v0 a)*F) (N^(1/2:ℝ)*r0) L0 (Y/h0) (L0*C1) (C2/h0) (1/N^2) L0 (M/h0)
    (HFP.trans_eq (by ring)) (Hr.trans_eq (by ring)) (by rw [abs_of_pos hL]) HY'
    (by positivity) (by positivity) Hδ Hδ1 hL.le (by positivity)
  have Eprod : (N^(-v0 a)*F)*(N^(1/2:ℝ)*r0)=N^(-exponent a)*F*r0 := by
    rw [show (N^(-v0 a)*F)*(N^(1/2:ℝ)*r0)=(N^(-v0 a)*N^(1/2:ℝ))*F*r0 by ring,← Real.rpow_add hp]
    unfold v0
    congr 2
    ring
  rw [Eprod] at Hprod
  change |N^(-exponent a)*detHilbert n α (Real.cosh (Real.pi*a))-(rawAmplitude a α*phase (Real.log N) a).re|≤C/N^2
  rw [Hdet,← raw_phase a α N]
  change |N^(-exponent a)*(K*F*r0)-K*L0*Y/h0|≤_
  rw [show N^(-exponent a)*(K*F*r0)-K*L0*Y/h0=K*(N^(-exponent a)*F*r0-L0*(Y/h0)) by ring,abs_mul,abs_of_nonneg hK]
  apply (mul_le_mul_of_nonneg_left Hprod hK).trans
  calc
    _ = (K*(L0*(C2/h0)+(M/h0)*(L0*C1)+(L0*C1)*(C2/h0)))/N^2 := by ring
    _ ≤ C/N^2 := div_le_div_of_nonneg_right (by dsimp only [C];linarith) (sq_nonneg N)

#print axioms raw_main
end HilbertRawMain
