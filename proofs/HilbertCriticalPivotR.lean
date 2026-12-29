import HilbertCriticalPivotDerivative
import HilbertCriticalLemma51
import HilbertPivotR
open Filter Set Complex MeasureTheory
open scoped Topology ENNReal ComplexConjugate InnerProductSpace
namespace HilbertCriticalPivotR
open HilbertPivotDerivativePair HilbertShiftTaylor HilbertHalflineVector HilbertHalflinePair HilbertPivotInput HilbertLemma51Threshold HilbertActualQuadrature HilbertReciprocalCoercivity HilbertKernelRegularity HilbertHalflineInput LogEmbeddingHilbert HilbertPivotR HilbertCriticalPivotDerivative HilbertCriticalLemma51 HilbertCriticalKernel
set_option maxHeartbeats 1500000
theorem actual_r_crit (α : ℝ)  (hα:1/2≤α) :
    let u:=shifted 0 0 (by norm_num)
    let T:=Ring.inverse (Khalf 0 α hα)
    let r:=kernel 0 0-⟪u,T u⟫_ℝ
    ⟪derivativeVec 0,T u⟫_ℝ= -r^2/2 := by
  dsimp only
  let u:=shifted 0 0 (by norm_num)
  let T:=Ring.inverse (Khalf 0 α hα)
  obtain ⟨D,hD,HD⟩:=shifted_family 0 (1/4) (by norm_num) (by norm_num)
  obtain ⟨δ,Dq,C,n0,hδ,hδη,hDq,hC,Hinv⟩:=inverse_lemma_threshold_crit α (1/4) D hα (by norm_num) hD.le
  have ⟨HU,Hu,Hu1⟩:=HD 0 (by norm_num)
  simp only [add_zero] at HU Hu Hu1
  obtain ⟨uH,q,q1,q2,HuH,Hq,Hpt,Hqd,Hq1d,Hqb,Hsample⟩:=
    Hinv (plus 0) (deriv (plus 0)) (deriv (deriv (plus 0))) HU Hu Hu1
  have HAE : ⇑u=ᵐ[volume]HilbertHalflineInput.ext (plus 0) := by
    simpa only [add_zero] using shifted_ae 0 0 (by norm_num)
  have EU:uH=u:=Lp.ext (HuH.trans HAE.symm)
  rw [EU] at Hq
  let p:=fun t=>q (max 0 t)
  have hpq (t:ℝ) (ht:0≤t):p t=q t:=by simp [p,max_eq_right ht]
  have hcq : ContinuousOn q (Ici 0):=fun t ht=>(Hqd t ht).continuousWithinAt
  have hcp : Continuous p:=continuous_ext q hcq
  have hp1 : ContinuousOn q1 (Ici 0):=fun t ht=>(Hq1d t ht).continuousWithinAt
  have hpd (t:ℝ) (ht:0≤t):HasDerivWithinAt p (q1 t) (Ici 0) t :=
    (Hqd t ht).congr (fun s hs=>hpq s hs) (hpq t ht)
  have hpB (t:ℝ) (ht:0≤t):|p t|≤Dq*Real.exp (-δ*t) ∧ |q1 t|≤Dq*Real.exp (-δ*t) := by
    rw [hpq t ht];exact ⟨(Hqb t ht).1,(Hqb t ht).2.1⟩
  have hpi:IntegrableOn p (Ici 0):=by
    have H := (integrableOn_exp_mul_Ioi (show -δ<0 by linarith) 0).const_mul Dq
    have H' : IntegrableOn (fun t:ℝ=>Dq*Real.exp (-δ*t)) (Ici 0) := Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi H
    apply H'.mono' hcp.aestronglyMeasurable
    apply ae_restrict_of_forall_mem measurableSet_Ici
    intro t ht
    exact (hpB t ht).1
  have HE (t:ℝ) (ht:0≤t):p t+(∫ v in Ici (0:ℝ),kernel 0 (t-v)*p v)=plus 0 t := by
    rw [hpq t ht,integral_Ici_eq_integral_Ioi]
    have H:=Hpt t ht
    unfold KuPoint at H
    rw [← H]
    congr 1
    apply setIntegral_congr_fun measurableSet_Ioi
    intro v hv
    change kernel 0 (t-v)*p v=kernel 0 (t-v)*q v
    rw [hpq v hv.le]
  have HA : HilbertHalflineInput.ext p=ᵐ[volume]⇑(T u) := by
    have E : HilbertHalflineInput.ext p=ᵐ[volume]HilbertHalflineInput.ext q := by
      apply ae_of_all
      intro t
      by_cases ht:0≤t
      · simp [HilbertHalflineInput.ext,Set.indicator_of_mem (mem_Ici.mpr ht),hpq t ht]
      · simp [HilbertHalflineInput.ext,Set.indicator_of_notMem (show t∉Ici (0:ℝ) from ht)]
    exact E.trans Hq
  have Hderiv := derivative_identity_crit p q1 hcp hpi δ Dq hδ hDq.le hpB hpd hp1 HE
  have HI := halfline_inner (derivativeVec 0) (T u) (deriv (plus 0)) p (derivative_ae 0) HA.symm
  rw [← integral_Ici_eq_integral_Ioi, Hderiv] at HI
  have H0 := HE 0 le_rfl
  have Hk : (∫ v in Ici (0:ℝ),kernel 0 (0-v)*p v)=⟪u,T u⟫_ℝ := by
    rw [halfline_inner u (T u) (plus 0) p HAE HA.symm,integral_Ici_eq_integral_Ioi]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    change kernel 0 (0-t)*p t=plus 0 t*p t
    rw [zero_sub,kernel_even_crit t,kernel_plus 0 t ht.le]
  rw [Hk,← kernel_plus 0 0 le_rfl] at H0
  change ⟪derivativeVec 0,T u⟫_ℝ= - (kernel 0 0-⟪u,T u⟫_ℝ)^2/2
  rw [HI,show kernel 0 0-⟪u,T u⟫_ℝ=p 0 by linarith]

#print axioms actual_r_crit
end HilbertCriticalPivotR
