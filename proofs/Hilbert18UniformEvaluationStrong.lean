import Hilbert18UniformEvalBound
import HilbertCriticalMomentIntegrable
import Hilbert18UniformEvalError
import Hilbert18MainPairing
import Hilbert18UniformSpectralInput
import HilbertCriticalSquareEvalError
open Filter Set MeasureTheory
open scoped Topology ENNReal InnerProductSpace
namespace Hilbert18UniformEvaluationStrong
open Hilbert18UniformWave Hilbert18UniformEvalBound Hilbert18UniformEvalError Hilbert18MainPairing Hilbert18UniformSpectralInput
open HilbertCriticalMomentIntegrable HilbertCriticalSquareEvalError HilbertSpectralInput HilbertActualQuadrature HilbertActualTailOperator HilbertTailFinal HilbertLogCellPartition HilbertOperatorRow HilbertReciprocalCoercivity LogEmbeddingHilbert
set_option maxHeartbeats 1500000

theorem spectral_evaluation_uniform_strong (α A:ℝ) (hα:1/2≤α) (hA:0<A) :
    ∃ (C δ D:ℝ) (n0:ℕ),0<C ∧ 0<δ ∧ 0<D ∧ ∀ a∈Icc 0 A,∃ (uH:H) (q:ℝ→ℝ),
      ⇑uH=ᵐ[volume]HilbertHalflineInput.ext spectralU ∧
      HilbertHalflineInput.ext q=ᵐ[volume]⇑(Ring.inverse (Khalf a α hα) uH) ∧
      Integrable (fun t:ℝ=>t*HilbertHalflineInput.ext q t) ∧
      (∀ t≥0, |q t|≤D*Real.exp (-δ*t)) ∧
      ∀ n≥n0,1≤anchor α n →
      let N:=anchor α n
      let x:=Ring.inverse (Ktail a α hα n) (source α hα n)
      let f:=fun j:ℕ=>DualHahnCore.q α (a^2) (n+j)*x j
      Summable f ∧ |(∑' j:ℕ,f j)-(∫ t in Ioi (0:ℝ),mainWave α a (Real.log N+t)*q t)|≤
        C*waveScale α a (Real.log N)/N^2 := by
  obtain ⟨δ,D,C0,n0,hδ,hD,hC0,H⟩:=spectral_square_inverse_input_uniform A α hA.le hα
  obtain ⟨B,hB,HB⟩:=eval_weighted_uniform α A hα hA
  obtain ⟨C1,hC1,HC1⟩:=wave_sample_error_uniform α A D hα hA hD.le
  obtain ⟨C2,hC2,HC2⟩:=main_pairing_uniform α A δ D hα hA hδ hD.le
  obtain ⟨n1,Hn1⟩:=eventually_atTop.mp HB
  obtain ⟨n2,Hn2⟩:=eventually_atTop.mp HC1
  let C:=B*C0+C1+C2
  refine ⟨C,δ,D,max n0 (max n1 n2),by dsimp [C];positivity,hδ,hD,?_⟩
  intro a ha
  obtain ⟨uH,q,q1,q2,HU,Hq,Hpt,Hq1,Hq2,Hqb,HS⟩:=H a ha
  have Hcont : ContinuousOn q (Ici 0) := fun t ht=>(Hq1 t ht).continuousWithinAt
  have Hqm := first_moment_integrable δ D hδ hD.le q (fun t ht=>(Hqb t ht).1) Hcont
  refine ⟨uH,q,HU,Hq,Hqm,fun t ht=>(Hqb t ht).1,?_⟩
  intro n hn hN
  dsimp only
  let N:=anchor α n
  let x:=Ring.inverse (Ktail a α hα n) (source α hα n)
  let f:=fun j:ℕ=>DualHahnCore.q α (a^2) (n+j)*x j
  let s:=fun j:ℕ=>DualHahnCore.q α (a^2) (n+j)*sample N q j
  let l:=fun j:ℕ=>mainWave α a (Real.log (X N j))*q (t N j)/X N j
  let I:=∫ t in Ioi (0:ℝ),mainWave α a (Real.log N+t)*q t
  obtain ⟨e,he,hen⟩:=HS n ((le_max_left _ _).trans hn) hN
  obtain ⟨v,hv,hvn⟩:=Hn1 n ((le_max_left _ _).trans ((le_max_right _ _).trans hn)) a ha hN
  have ⟨HE,HEb⟩:=eval_square_residual a α n q x e v hN he hv
  have Hres:Summable (f-s):=by apply HE.congr;intro j;dsimp [f,s];ring
  have Hscale:0≤waveScale α a (Real.log N):=(by norm_num : (0:ℝ)≤1).trans (Hilbert18WaveScale.waveScale_ge_one α a _ ha.1 (Real.log_nonneg hN))
  have Hresb: |∑' j:ℕ,(f-s) j|≤B*C0*waveScale α a (Real.log N)/N^2 := by
    have E:(fun j=>DualHahnCore.q α (a^2) (n+j)*(x j-sample N q j))=f-s:=by funext j;dsimp [f,s];ring
    rw [← E]
    exact HEb.trans ((mul_le_mul hvn hen (norm_nonneg _) (mul_nonneg hB.le Hscale)).trans_eq (by ring))
  have Hqb' (t:ℝ) (ht:0≤t):|q t|≤D:=(Hqb t ht).1.trans (mul_le_of_le_one_right hD.le (Real.exp_le_one_iff.mpr (by nlinarith)))
  obtain ⟨HW,HWb⟩:=Hn2 n ((le_max_right _ _).trans ((le_max_right _ _).trans hn)) a ha hN q Hqb'
  have HW':Summable (s-l):=HW
  have HWb': |∑' j:ℕ,(s-l) j|≤C1*waveScale α a (Real.log N)/N^2:=HWb
  obtain ⟨HL,HLb⟩:=HC2 a ha q q1 q2 Hqb Hq1 Hq2 N hN
  have EL (j:ℕ):Real.log (X N j)=Real.log N+t N j:=by
    unfold t HilbertMidpointGeometry.node
    rw [Real.log_div (by unfold X;positivity) (by linarith : (N:ℝ)≠0)]
    ring
  have HL':Summable l:=HL.congr (fun j=>by unfold l;rw [EL])
  have HLb':|(∑' j:ℕ,l j)-I|≤C2*waveScale α a (Real.log N)/N^2:=by
    simpa only [l,I,EL] using HLb
  have HS':Summable s:=by apply (HW'.add HL').congr;intro j;dsimp [s,l];ring
  have HF:Summable f:=by apply (Hres.add HS').congr;intro j;dsimp [f,s];ring
  refine ⟨HF,?_⟩
  change |(∑' j:ℕ,f j)-I|≤_
  simp only [Pi.sub_apply] at Hresb HWb'
  rw [HF.tsum_sub HS'] at Hresb
  rw [HS'.tsum_sub HL'] at HWb'
  have E:(∑' j:ℕ,f j)-I=((∑' j:ℕ,f j)-(∑' j:ℕ,s j))+((∑' j:ℕ,s j)-(∑' j:ℕ,l j))+((∑' j:ℕ,l j)-I):=by ring
  rw [E]
  exact ((abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _)).trans ((add_le_add (add_le_add Hresb HWb') HLb').trans_eq (by dsimp [C];ring))
#print axioms spectral_evaluation_uniform_strong
end Hilbert18UniformEvaluationStrong
