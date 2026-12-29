import HilbertLeadingSum
import HilbertEvaluationError
open Filter Set MeasureTheory
open scoped Topology ENNReal InnerProductSpace
namespace HilbertSpectralEvaluation
open HilbertLeadingSum HilbertWaveSumError HilbertWaveDensity HilbertSpectralInverseInput HilbertSpectralInput
  HilbertEvaluationError HilbertEvaluationBound HilbertActualQuadrature HilbertActualTailOperator
  HilbertTailFinal HilbertLogCellPartition HilbertOperatorRow HilbertReciprocalCoercivity LogEmbeddingHilbert
set_option maxHeartbeats 1500000

theorem spectral_evaluation (a α:ℝ) (ha:0<a) (hα:1/2≤α) :
    ∃ (uH:H) (q:ℝ→ℝ) (C:ℝ),0<C ∧ ⇑uH=ᵐ[volume]HilbertHalflineInput.ext spectralU ∧
      HilbertHalflineInput.ext q=ᵐ[volume]⇑(Ring.inverse (Khalf a α hα) uH) ∧
      ∀ᶠ n:ℕ in atTop,1≤anchor α n →
      let N:=anchor α n
      let x:=Ring.inverse (Ktail a α hα n) (source α hα n)
      let f:=fun j:ℕ=>DualHahnCore.q α (a^2) (n+j)*x j
      Summable f ∧
      |(∑' j:ℕ,f j)-2*‖B α a‖*(∫ t in Ioi (0:ℝ),q t*Real.cos (a*t+angle a α N))|≤C/N^2 := by
  obtain ⟨uH,q,q1,q2,δ,D,C0,hδ,hD,hC0,HU,Hq,Hpt,Hq1,Hq2,Hqb,HS⟩:=spectral_inverse_input a α ha hα
  obtain ⟨A,hA,HA⟩:=eval_weighted a α ha hα
  obtain ⟨C1,hC1,HC1⟩:=wave_sample_error a α D ha hα hD.le
  let C:=A*C0+C1+104*‖B α a‖*D*(1+|a|+a^2)
  refine ⟨uH,q,C,by dsimp [C];positivity,HU,Hq,?_⟩
  filter_upwards [HS,HA,HC1] with n Hn HAn HCn hN
  dsimp only
  let N:=anchor α n
  let x:=Ring.inverse (Ktail a α hα n) (source α hα n)
  let f:=fun j:ℕ=>DualHahnCore.q α (a^2) (n+j)*x j
  let s:=fun j:ℕ=>DualHahnCore.q α (a^2) (n+j)*sample N q j
  let l:=fun j:ℕ=>leadReal α a (n+j)*q (t N j)/X N j
  let I:=2*‖B α a‖*(∫ t in Ioi (0:ℝ),q t*Real.cos (a*t+angle a α N))
  obtain ⟨e,he,hen⟩:=Hn hN
  obtain ⟨v,hv,hvn⟩:=HAn hN
  have ⟨HE,HEb⟩:=eval_residual a α n q x e v hN he hv
  have Hres : Summable (f-s):=by
    apply HE.congr
    intro j
    dsimp [f,s]
    ring
  have Hresb : |∑' j:ℕ,(f-s) j|≤A*C0/N^2:=by
    have E : (fun j=>DualHahnCore.q α (a^2) (n+j)*(x j-sample N q j))=f-s := by funext j;dsimp [f,s];ring
    rw [← E]
    exact HEb.trans ((mul_le_mul hvn hen (norm_nonneg _) hA.le).trans_eq (by ring))
  have Hqb' (t:ℝ) (ht:0≤t):|q t|≤D:=(Hqb t ht).1.trans (mul_le_of_le_one_right hD.le (Real.exp_le_one_iff.mpr (by nlinarith)))
  obtain ⟨HW,HWb⟩:=HCn hN q Hqb'
  have HW' : Summable (s-l):=HW
  have HWb' : |∑' j:ℕ,(s-l) j|≤C1/N^2:=HWb
  obtain ⟨HL,HLb⟩:=leading_pair a α δ D hδ hD.le q q1 q2 Hqb Hq1 Hq2 n hN
  have HL':Summable l:=HL
  have HS':Summable s:=by
    apply (HW'.add HL').congr
    intro j;dsimp [s,l];ring
  have HF:Summable f:=by
    apply (Hres.add HS').congr
    intro j;dsimp [f,s];ring
  refine ⟨HF,?_⟩
  change |(∑' j:ℕ,f j)-I|≤C/N^2
  have HLb' : |(∑' j:ℕ,l j)-I|≤104*‖B α a‖*D*(1+|a|+a^2)/N^2 :=HLb
  simp only [Pi.sub_apply] at Hresb HWb'
  rw [HF.tsum_sub HS'] at Hresb
  rw [HS'.tsum_sub HL'] at HWb'
  have E : (∑' j:ℕ,f j)-I=((∑' j:ℕ,f j)-(∑' j:ℕ,s j))+((∑' j:ℕ,s j)-(∑' j:ℕ,l j))+((∑' j:ℕ,l j)-I):=by ring
  rw [E]
  calc
    _ ≤ |((∑' j:ℕ,f j)-(∑' j:ℕ,s j))+((∑' j:ℕ,s j)-(∑' j:ℕ,l j))|+|(∑' j:ℕ,l j)-I|:=abs_add_le _ _
    _ ≤ (|(∑' j:ℕ,f j)-(∑' j:ℕ,s j)|+|(∑' j:ℕ,s j)-(∑' j:ℕ,l j)|)+|(∑' j:ℕ,l j)-I|:=by gcongr;exact abs_add_le _ _
    _ ≤ _ := (add_le_add (add_le_add Hresb HWb') HLb').trans_eq (by dsimp [C];ring)

#print axioms spectral_evaluation
end HilbertSpectralEvaluation
