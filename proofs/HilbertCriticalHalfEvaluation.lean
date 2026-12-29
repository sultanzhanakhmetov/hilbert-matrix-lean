import HilbertCriticalHalfEval
import HilbertCriticalSpectralInput
import HilbertEvaluationError
open Filter Set MeasureTheory
open scoped Topology ENNReal InnerProductSpace
namespace HilbertCriticalHalfEvaluation
open HilbertCriticalHalfEval HilbertCriticalSpectralInput HilbertOscillatoryPairing HilbertSpectralInput
  HilbertEvaluationError HilbertEvaluationBound HilbertActualQuadrature HilbertActualTailOperator
  HilbertTailFinal HilbertLogCellPartition HilbertOperatorRow HilbertReciprocalCoercivity LogEmbeddingHilbert
set_option maxHeartbeats 1500000

theorem spectral_evaluation_half :
    ∃ (uH:H) (q:ℝ→ℝ) (C:ℝ),0<C ∧ ⇑uH=ᵐ[volume]HilbertHalflineInput.ext spectralU ∧
      HilbertHalflineInput.ext q=ᵐ[volume]⇑(Ring.inverse (Khalf 0 (1/2) (by norm_num)) uH) ∧
      ∀ᶠ n:ℕ in atTop,1≤anchor (1/2) n →
      let N:=anchor (1/2) n
      let x:=Ring.inverse (Ktail 0 (1/2) (by norm_num) n) (source (1/2) (by norm_num) n)
      let f:=fun j:ℕ=>DualHahnCore.q (1/2) 0 (n+j)*x j
      Summable f ∧
      |(∑' j:ℕ,f j)-(1/Real.sqrt Real.pi)*(∫ t in Ioi (0:ℝ),q t)|≤C/N^2 := by
  obtain ⟨uH,q,q1,q2,δ,D,C0,hδ,hD,hC0,HU,Hq,Hpt,Hq1,Hq2,Hqb,HS⟩:=spectral_inverse_input_crit (1/2) (by norm_num)
  obtain ⟨A,hA,HA⟩:=eval_half_weighted
  obtain ⟨C1,hC1,HC1⟩:=wave_half_error D hD.le
  let C:=A*C0+C1+(1/Real.sqrt Real.pi)* (52*D)
  refine ⟨uH,q,C,by dsimp [C];positivity,HU,Hq,?_⟩
  filter_upwards [HS,HA,HC1] with n Hn HAn HCn hN
  dsimp only
  let N:=anchor (1/2) n
  let x:=Ring.inverse (Ktail 0 (1/2) (by norm_num) n) (source (1/2) (by norm_num) n)
  let f:=fun j:ℕ=>DualHahnCore.q (1/2) 0 (n+j)*x j
  let s:=fun j:ℕ=>DualHahnCore.q (1/2) 0 (n+j)*sample N q j
  let l:=fun j:ℕ=>(1/Real.sqrt Real.pi)*q (t N j)/X N j
  let I:=(1/Real.sqrt Real.pi)*(∫ t in Ioi (0:ℝ),q t)
  obtain ⟨e,he,hen⟩:=Hn hN
  obtain ⟨v,hv,hvn⟩:=HAn hN
  have ⟨HE,HEb⟩:=eval_residual 0 (1/2) n q x e v hN he (by simpa using hv)
  simp only [zero_pow (by norm_num : 2 ≠ 0)] at HE HEb
  have Hres : Summable (f-s):=by
    apply HE.congr
    intro j
    dsimp [f,s]
    ring
  have Hresb : |∑' j:ℕ,(f-s) j|≤A*C0/N^2:=by
    have E : (fun j=>DualHahnCore.q (1/2) 0 (n+j)*(x j-sample N q j))=f-s := by funext j;dsimp [f,s];ring
    rw [← E]
    exact HEb.trans ((mul_le_mul hvn hen (norm_nonneg _) hA.le).trans_eq (by ring))
  have Hqb' (t:ℝ) (ht:0≤t):|q t|≤D:=(Hqb t ht).1.trans (mul_le_of_le_one_right hD.le (Real.exp_le_one_iff.mpr (by nlinarith)))
  obtain ⟨HW,HWb⟩:=HCn hN q Hqb'
  have HW' : Summable (s-l):=HW
  have HWb' : |∑' j:ℕ,(s-l) j|≤C1/N^2:=HWb
  obtain ⟨HL,HLb⟩:=cos_pairing 0 0 δ D hδ hD.le q q1 q2 Hqb Hq1 Hq2 N hN
  simp only [zero_mul,add_zero,Real.cos_zero,mul_one,abs_zero,zero_pow (by norm_num : 2 ≠ 0)] at HL HLb
  have HL':Summable l:=by
    simpa [l,mul_div_assoc] using HL.mul_left (1/Real.sqrt Real.pi)
  have HS':Summable s:=by
    apply (HW'.add HL').congr
    intro j;dsimp [s,l];ring
  have HF:Summable f:=by
    apply (Hres.add HS').congr
    intro j;dsimp [f,s];ring
  refine ⟨HF,?_⟩
  change |(∑' j:ℕ,f j)-I|≤C/N^2
  have HLb' : |(∑' j:ℕ,l j)-I|≤(1/Real.sqrt Real.pi)* (52*D)/N^2  := by
    have E : (∑' j:ℕ,l j)=(1/Real.sqrt Real.pi)*(∑' j:ℕ,q (t N j)/X N j) := by
      simp [l,mul_div_assoc,tsum_mul_left]
    rw [E,show I=(1/Real.sqrt Real.pi)*(∫ t in Ioi (0:ℝ),q t) from rfl,←mul_sub,abs_mul,abs_of_nonneg (by positivity),abs_sub_comm]
    exact (mul_le_mul_of_nonneg_left HLb (by positivity)).trans_eq (by ring)
  simp only [Pi.sub_apply] at Hresb HWb'
  rw [HF.tsum_sub HS'] at Hresb
  rw [HS'.tsum_sub HL'] at HWb'
  have E : (∑' j:ℕ,f j)-I=((∑' j:ℕ,f j)-(∑' j:ℕ,s j))+((∑' j:ℕ,s j)-(∑' j:ℕ,l j))+((∑' j:ℕ,l j)-I):=by ring
  rw [E]
  calc
    _ ≤ |((∑' j:ℕ,f j)-(∑' j:ℕ,s j))+((∑' j:ℕ,s j)-(∑' j:ℕ,l j))|+|(∑' j:ℕ,l j)-I|:=abs_add_le _ _
    _ ≤ (|(∑' j:ℕ,f j)-(∑' j:ℕ,s j)|+|(∑' j:ℕ,s j)-(∑' j:ℕ,l j)|)+|(∑' j:ℕ,l j)-I|:=by gcongr;exact abs_add_le _ _
    _ ≤ _ := (add_le_add (add_le_add Hresb HWb') HLb').trans_eq (by dsimp [C];ring)

#print axioms spectral_evaluation_half
end HilbertCriticalHalfEvaluation
