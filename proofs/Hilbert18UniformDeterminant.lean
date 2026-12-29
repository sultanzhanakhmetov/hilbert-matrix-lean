import Hilbert18LeadingBound
import Hilbert18LeadingIntegral
import Hilbert18UniformPositiveRate
import Hilbert18UniformResidual
import HilbertRawMain
open Filter Set Complex MeasureTheory
open scoped Topology ENNReal
namespace Hilbert18UniformDeterminant
open Hilbert18UniformWave Hilbert18WaveScale Hilbert18UniformEvaluationStrong Hilbert18LeadingBound Hilbert18LeadingIntegral Hilbert18UniformPositiveRate Hilbert18UniformResidual Hilbert18UniformSymbol
open HilbertNegativeEigen HilbertReciprocalCoercivity OneSidedOperators HilbertRawAmplitude HilbertPointwiseResidual HilbertPositiveRate HilbertExplicitEvaluation HilbertTailFinal HilbertPivotLogBounds HilbertResidualSpectral HilbertSpectralInput HilbertActualTailOperator HilbertStatement HilbertWaveDensity PositiveDeterminantAsymptotic PositiveHilbertFactor ProjectedHilbertFactor ProjectedGramFactor ProjectedTailEquation HilbertWaveFrequency HilbertOscillations HilbertCriticalRegularAmplitude HilbertCriticalGeneralWave HilbertAmplitudeMoments
set_option maxHeartbeats 1500000

noncomputable def leading (α a L:ℝ) : ℝ :=
  if a=0 then
    if α=1/2 then (1/Real.sqrt Real.pi)*(2*Real.exp (moment 0)*Real.sqrt (Real.pi^2/8))
    else G α*(L+κ α+3*Real.log 2)*(2*Real.exp (moment 0)*Real.sqrt (Real.pi^2/8))
  else 2*‖B α a‖*(Complex.exp (((Complex.arg (B α a)+a*L:ℝ):ℂ)*I)*continuousAmplitude a).re

theorem leading_eq (α a L:ℝ) (hα:1/2≤α) (ha:0≤a)
    (u:LogEmbeddingHilbert.H) (hu:⇑u=ᵐ[volume]HilbertHalflineInput.ext spectralU) (q:ℝ→ℝ)
    (hq:HilbertHalflineInput.ext q=ᵐ[volume]⇑(Ring.inverse (Khalf a α hα) u))
    (hqm:Integrable (fun t:ℝ=>t*HilbertHalflineInput.ext q t)) :
    (∫ t in Ioi (0:ℝ),mainWave α a (L+t)*q t)=leading α a L := by
  rcases eq_or_lt_of_le ha with h|h
  · subst a
    rcases eq_or_lt_of_le hα with h|h
    · subst α
      simpa [leading] using leading_integral_zero_half L u hu q hq
    · rw [leading,if_pos rfl,if_neg h.ne']
      exact leading_integral_zero_general α L h u hu q hq hqm
  · simpa [leading,h.ne'] using leading_integral_pos α a L hα h u hu q hq

theorem det_exact (α a:ℝ) (hα:1/2≤α) (n:ℕ) :
    detHilbert n α (Real.cosh (Real.pi*a))=(a^2+1/4)*(positiveGram a α n).det*(E (a^2)-polyB α (projectionCoeffs α a n) (a^2)) := by
  have H:=factorization_first α a hα n
  have HF0 : (GramBasisChange.Qgram (DualHahnOrthogonality.spectralY α) α (hY a) n).det=(positiveGram a α n).det := rfl
  have Hr0 : E (a^2)-dotProduct (ProjectedGramFactor.eval α a n) (projectionCoeffs α a n)=E (a^2)-polyB α (projectionCoeffs α a n) (a^2) := by
    unfold polyB ProjectedGramFactor.eval dotProduct
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [HF0,Hr0] at H
  exact H

theorem det_uniform_normalized (α A:ℝ) (hα:1/2≤α) (hA:0<A) :
    ∃ C>0,∀ᶠ n:ℕ in atTop,∀ a∈Icc 0 A,
    let N:=anchor α n
    |N^(-exponent a)*detHilbert n α (Real.cosh (Real.pi*a))/Real.exp (logConstant a α) -
      (a^2+1/4)/hY a (a^2)*leading α a (Real.log N)|≤C*waveScale α a (Real.log N)/N^2 := by
  obtain ⟨C1,hC1,H1⟩:=positive_rate_uniform A α hA.le hα
  obtain ⟨C2,δ,D,n0,hC2,hδ,hD,H2⟩:=spectral_evaluation_uniform_strong α A hα hA
  obtain ⟨B0,hB,HB⟩:=integral_bound α A δ D hα hA hδ hD.le
  obtain ⟨l,u,hl,Hh⟩:=hY_uniform_bounds A hA.le
  let Kmax:ℝ:=A^2+1/4
  let C:=Kmax/l*(C2+C1*B0+C1*C2)
  refine ⟨C,by dsimp [C,Kmax];positivity,?_⟩
  filter_upwards [H1,pointwise_residual_uniform α A hα hA,eventually_ge_atTop n0,(anchor_tendsto α).eventually_ge_atTop 1] with n HF HP hn hN a ha
  let N:=anchor α n
  let F:=(positiveGram a α n).det
  let P:=F/(N^(v0 a)*Real.exp (logConstant a α))
  let K:=a^2+1/4
  let h0:=hY a (a^2)
  let r0:=E (a^2)-polyB α (projectionCoeffs α a n) (a^2)
  let W:=Real.sqrt N*(h0*r0)
  let Y:=leading α a (Real.log N)
  let M:=waveScale α a (Real.log N)
  have hp:0<N:=by dsimp [N];linarith
  have hM:0<M:=lt_of_lt_of_le zero_lt_one (waveScale_ge_one α a _ ha.1 (Real.log_nonneg hN))
  have hh:0<h0:=hl.trans_le (Hh a ha _).1
  have hk:0≤K:=by dsimp [K];positivity
  have hkmax:K≤Kmax:=by dsimp [K,Kmax];nlinarith [mul_nonneg ha.1 (sub_nonneg.mpr ha.2),mul_nonneg (sub_nonneg.mpr ha.2) hA.le]
  obtain ⟨uH,q,Hu,Hq,Hqm,Hqb,Hn⟩:=H2 a ha
  have HI:=leading_eq α a (Real.log N) hα ha.1 uH Hu q Hq Hqm
  have HY:|Y|≤B0*M:=by dsimp [Y];rw [← HI];exact HB a ha _ (Real.log_nonneg hN) q Hqb
  have HW:= (Hn n hn hN).2
  rw [HI] at HW
  have HP':(∑' j:ℕ,DualHahnCore.q α (a^2) (n+j)*(Ring.inverse (Ktail a α hα n) (source α hα n)) j)=W:=by
    calc
      _ = ∑' j:ℕ,(Ring.inverse (Ktail a α hα n) (source α hα n)) j*DualHahnCore.q α (a^2) (n+j) := tsum_congr (fun _=>mul_comm _ _)
      _ = W := HP a ha hN
  rw [HP'] at HW
  have HF':|P-1|≤C1/N^2:=HF a ha
  have HW':|W/M-Y/M|≤C2/N^2:=by
    rw [← sub_div,abs_div,abs_of_pos hM]
    apply (div_le_iff₀ hM).mpr
    exact HW.trans_eq (by ring)
  have HY':|Y/M|≤B0:=by
    rw [abs_div,abs_of_pos hM]
    exact (div_le_iff₀ hM).mpr HY
  have hδ0:0≤1/N^2:=by positivity
  have hδ1:1/N^2≤1 := (div_le_one (sq_pos_of_pos hp)).mpr (by nlinarith [show 1≤N from hN])
  have Hprod:=multiply_errors P (W/M) 1 (Y/M) C1 C2 (1/N^2) 1 B0
    (HF'.trans_eq (by ring)) (HW'.trans_eq (by ring)) (by norm_num) HY'
    hC1.le hC2.le hδ0 hδ1 (by norm_num) hB.le
  rw [show P*(W/M)-1*(Y/M)=(P*W-Y)/M by ring,abs_div,abs_of_pos hM] at Hprod
  have Hprod':|P*W-Y|≤(C2+C1*B0+C1*C2)*M/N^2:=((div_le_iff₀ hM).mp Hprod).trans_eq (by ring)
  have HE: N^(-exponent a)*detHilbert n α (Real.cosh (Real.pi*a))/Real.exp (logConstant a α)=K/h0*(P*W) := by
    rw [det_exact α a hα n]
    change N^(-exponent a)*(K*F*r0)/_ = _
    unfold P W
    rw [Real.sqrt_eq_rpow,Real.rpow_neg hp.le]
    have Hv:N^(v0 a)=N^(exponent a)*N^(1/2:ℝ):=by rw [v0,Real.rpow_add hp]
    rw [Hv]
    field_simp [hh.ne', (Real.rpow_pos_of_pos hp _).ne',Real.exp_ne_zero]
  change |N^(-exponent a)*detHilbert n α (Real.cosh (Real.pi*a))/_-K/h0*Y|≤_
  rw [HE,← mul_sub,abs_mul,abs_of_nonneg (div_nonneg hk hh.le)]
  refine (mul_le_mul_of_nonneg_left Hprod' (div_nonneg hk hh.le)).trans ?_
  have Hk:K/h0≤Kmax/l:=(div_le_div_of_nonneg_right hkmax hh.le).trans (div_le_div_of_nonneg_left (by dsimp [Kmax];positivity) hl (Hh a ha _).1)
  exact (mul_le_mul_of_nonneg_right Hk (by positivity)).trans_eq (by dsimp [C];ring)

#print axioms leading_eq
#print axioms det_exact
#print axioms det_uniform_normalized
end Hilbert18UniformDeterminant
