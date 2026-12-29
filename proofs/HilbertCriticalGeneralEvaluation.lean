import HilbertCriticalGeneralEvalError
import HilbertCriticalSquareSpectralInput
import HilbertCriticalSquareEvalError
import HilbertCriticalLeadingPairing
import HilbertCriticalMomentIntegrable
open Filter Set MeasureTheory
open scoped Topology ENNReal InnerProductSpace
namespace HilbertCriticalGeneralEvaluation
open HilbertCriticalGeneralEvalError HilbertCriticalGeneralEvalNorm HilbertCriticalSquareSpectralInput HilbertCriticalLeadingPairing HilbertCriticalMomentIntegrable HilbertCriticalRegularAmplitude HilbertCriticalGeneralWave HilbertCriticalFirstMoment HilbertOscillatoryPairing HilbertSpectralInput
  HilbertCriticalSquareEvalError HilbertEvaluationBound HilbertActualQuadrature HilbertActualTailOperator
  HilbertTailFinal HilbertLogCellPartition HilbertOperatorRow HilbertReciprocalCoercivity LogEmbeddingHilbert
set_option maxHeartbeats 1500000

theorem spectral_evaluation_general (α:ℝ) (hα:1/2<α) :
    ∃ (uH:H) (q:ℝ→ℝ) (C:ℝ),0<C ∧ ⇑uH=ᵐ[volume]HilbertHalflineInput.ext spectralU ∧
      HilbertHalflineInput.ext q=ᵐ[volume]⇑(Ring.inverse (Khalf 0 α hα.le) uH) ∧
      ∀ᶠ n:ℕ in atTop,1≤anchor α n →
      let N:=anchor α n
      let x:=Ring.inverse (Ktail 0 α hα.le n) (source α hα.le n)
      let f:=fun j:ℕ=>DualHahnCore.q α 0 (n+j)*x j
      Summable f ∧
      |(∑' j:ℕ,f j)-G α*((Real.log N+κ α+3*Real.log 2)*(∫ t in Ioi (0:ℝ),q t))|≤C*(1+Real.log N)/N^2 := by
  obtain ⟨uH,q,q1,q2,δ,D,C0,hδ,hD,hC0,HU,Hq,Hpt,Hq1,Hq2,Hqb,HS⟩:=spectral_square_inverse_input_crit α hα.le
  obtain ⟨A,hA,HA⟩:=eval_general_weighted α hα
  obtain ⟨C1,hC1,HC1⟩:=wave_general_error α D hα hD.le
  obtain ⟨C2,hC2,HC2⟩:=leading_pairing α δ D hδ hD.le q q1 q2 Hqb Hq1 Hq2
  let C:=A*C0+C1+C2
  refine ⟨uH,q,C,by dsimp [C];positivity,HU,Hq,?_⟩
  filter_upwards [HS,HA,HC1] with n Hn HAn HCn hN
  dsimp only
  let N:=anchor α n
  let x:=Ring.inverse (Ktail 0 α hα.le n) (source α hα.le n)
  let f:=fun j:ℕ=>DualHahnCore.q α 0 (n+j)*x j
  let s:=fun j:ℕ=>DualHahnCore.q α 0 (n+j)*sample N q j
  let l:=fun j:ℕ=>G α*(Real.log (X N j)+κ α)*q (t N j)/X N j
  let I:=G α*((Real.log N+κ α+3*Real.log 2)*(∫ t in Ioi (0:ℝ),q t))
  obtain ⟨e,he,hen⟩:=Hn hN
  obtain ⟨v,hv,hvn⟩:=HAn hN
  have ⟨HE,HEb⟩:=eval_square_residual 0 α n q x e v hN he (by simpa using hv)
  simp only [zero_pow (by norm_num : 2 ≠ 0)] at HE HEb
  have hlog:=Real.log_nonneg hN
  have Hres : Summable (f-s):=by
    apply HE.congr
    intro j
    dsimp [f,s]
    ring
  have Hresb : |∑' j:ℕ,(f-s) j|≤A*C0*(1+Real.log N)/N^2:=by
    have E : (fun j=>DualHahnCore.q α 0 (n+j)*(x j-sample N q j))=f-s := by funext j;dsimp [f,s];ring
    rw [← E]
    exact HEb.trans ((mul_le_mul hvn hen (norm_nonneg _) (by positivity)).trans_eq (by ring))
  have Hqb' (t:ℝ) (ht:0≤t):|q t|≤D:=(Hqb t ht).1.trans (mul_le_of_le_one_right hD.le (Real.exp_le_one_iff.mpr (by nlinarith)))
  obtain ⟨HW,HWb⟩:=HCn hN q Hqb'
  have HW' : Summable (s-l):=HW
  have HWb' : |∑' j:ℕ,(s-l) j|≤C1*(1+Real.log N)/N^2:=HWb
  obtain ⟨HL',HLb⟩:=HC2 N hN
  have HS':Summable s:=by
    apply (HW'.add HL').congr
    intro j;dsimp [s,l];ring
  have HF:Summable f:=by
    apply (Hres.add HS').congr
    intro j;dsimp [f,s];ring
  refine ⟨HF,?_⟩
  change |(∑' j:ℕ,f j)-I|≤C*(1+Real.log N)/N^2
  have Hmoment:=first_moment_integrable δ D hδ hD.le q (fun t ht=>(Hqb t ht).1)
    (fun t ht=>(Hq1 t ht).continuousWithinAt)
  have Hratio:=Z1_ratio α hα.le uH HU q Hq Hmoment
  have HLb' : |(∑' j:ℕ,l j)-I|≤C2*(1+Real.log N)/N^2 := by
    have E : I=G α*((Real.log N+κ α)*(∫ t in Ioi (0:ℝ),q t)+(∫ t in Ioi (0:ℝ),t*q t)):=by
      rw [Hratio];dsimp [I];ring
    rw [E]
    exact HLb
  simp only [Pi.sub_apply] at Hresb HWb'
  rw [HF.tsum_sub HS'] at Hresb
  rw [HS'.tsum_sub HL'] at HWb'
  have E : (∑' j:ℕ,f j)-I=((∑' j:ℕ,f j)-(∑' j:ℕ,s j))+((∑' j:ℕ,s j)-(∑' j:ℕ,l j))+((∑' j:ℕ,l j)-I):=by ring
  rw [E]
  calc
    _ ≤ |((∑' j:ℕ,f j)-(∑' j:ℕ,s j))+((∑' j:ℕ,s j)-(∑' j:ℕ,l j))|+|(∑' j:ℕ,l j)-I|:=abs_add_le _ _
    _ ≤ (|(∑' j:ℕ,f j)-(∑' j:ℕ,s j)|+|(∑' j:ℕ,s j)-(∑' j:ℕ,l j)|)+|(∑' j:ℕ,l j)-I|:=by gcongr;exact abs_add_le _ _
    _ ≤ _ := (add_le_add (add_le_add Hresb HWb') HLb').trans_eq (by dsimp [C];ring)

#print axioms spectral_evaluation_general
end HilbertCriticalGeneralEvaluation
