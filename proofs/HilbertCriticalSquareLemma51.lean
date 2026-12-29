import HilbertCriticalRegularity
import HilbertCriticalSquareForwardInverse
import HilbertCriticalExpUniform
import HilbertCriticalRepresentative
import HilbertCriticalForwardInverse
import HilbertLemma51Threshold
open Filter Set Complex MeasureTheory
open scoped Topology ENNReal ComplexConjugate InnerProductSpace
namespace HilbertCriticalSquareLemma51
open HilbertInverseRegularityUniform HilbertHalflineRepresentative HilbertExpInverseUniform HilbertHalflineInput HilbertExpInputL1 HilbertActualQuadrature HilbertInverseThreshold HilbertReciprocalCoercivity HilbertActualTailOperator HilbertTailFinal HilbertLogCellPartition HilbertExpClipMultiplication CoerciveCompression HilbertCriticalRegularity HilbertCriticalExpUniform HilbertCriticalRepresentative HilbertCriticalForwardInverse HilbertCriticalCoercivity
open HilbertCriticalSquareForwardInverse
set_option maxHeartbeats 1500000
theorem inverse_square_lemma_threshold_crit (α η D : ℝ)  (hα : 1/2≤α) (hη : 0<η) (hD : 0≤D) :
    ∃ (δ Dq C : ℝ) (n0:ℕ),0<δ ∧ δ<η ∧ 0<Dq ∧ 0<C ∧ ∀ (u u1 u2 : ℝ→ℝ)
    (U : ∀ t≥0,|u t|≤D*Real.exp (-η*t) ∧ |u1 t|≤D*Real.exp (-η*t) ∧ |u2 t|≤D*Real.exp (-η*t))
    (Hu : ∀ t≥0,HasDerivWithinAt u (u1 t) (Ici 0) t)
    (Hu1 : ∀ t≥0,HasDerivWithinAt u1 (u2 t) (Ici 0) t),
      ∃ (uH : H) (q q1 q2 : ℝ→ℝ),
      ⇑uH=ᵐ[volume]HilbertHalflineInput.ext u ∧
      HilbertHalflineInput.ext q=ᵐ[volume]⇑(Ring.inverse (Khalf 0 α hα) uH) ∧
      (∀ t≥0,KuPoint 0 q t=u t) ∧
      (∀ t≥0,HasDerivWithinAt q (q1 t) (Ici 0) t) ∧
      (∀ t≥0,HasDerivWithinAt q1 (q2 t) (Ici 0) t) ∧
      (∀ t≥0,|q t|≤Dq*Real.exp (-δ*t) ∧ |q1 t|≤Dq*Real.exp (-δ*t) ∧ |q2 t|≤Dq*Real.exp (-δ*t)) ∧
      ∀ n≥n0,∃ x y e : HilbertSchurTest.Seq,
        (∀ i,x i=sample (anchor α n) q i) ∧ (∀ i,y i=sample (anchor α n) u i) ∧
        (∀ i,e i=(1+t (anchor α n) i)^2*(Ring.inverse (Ktail 0 α hα n) y i-x i)) ∧
        ‖e‖≤C/(anchor α n)^2 := by
  obtain ⟨δ,hδ,hδη,hδ1,B,hB,HI⟩:=exp_inverse_bound_crit α η hα hη
  have hr : 0<η-δ := by linarith
  let ref : ℝ→ℝ := fun t=>Real.exp (-(η-δ)*|t|)
  have Href : MemLp ref 2 volume := exp_abs_memLp (η-δ) hr
  let R0:=D*‖Href.toLp ref‖
  have hR0 : 0≤R0 := by dsimp [R0];positivity
  let R:=B*R0
  have hR : 0≤R := by dsimp [R];positivity
  obtain ⟨Dq,hDq,HReg⟩:=regularity_uniform_crit δ η D hδ hδ1 hδη hD R hR
  have hδ2 : δ<1/2 := by linarith
  obtain ⟨C,hC,HC⟩:=inverse_square_threshold_crit α δ Dq D hα hδ hδ2 hDq.le hD
  obtain ⟨n0,Hn0⟩ := eventually_atTop.mp HC
  refine ⟨δ,Dq,C,n0,hδ,hδη,hDq,hC,?_⟩
  intro u u1 u2 U Hu Hu1
  have hu : ContinuousOn u (Ici 0) := fun t ht=>(Hu t ht).continuousWithinAt
  obtain ⟨HU,HUW⟩:=ext_weighted u η δ D hη hδ.le hδη hD hu (fun t ht=>(U t ht).1)
  let uH:=HU.toLp (HilbertHalflineInput.ext u)
  have HuH : ⇑uH=ᵐ[volume]HilbertHalflineInput.ext u := HU.coeFn_toLp
  have HuHW : MemLp (fun t=>Real.exp (δ*max 0 t)*uH t) 2 volume :=
    (memLp_congr_ae (by filter_upwards [HuH] with t ht;rw [ht] :
      (fun t=>Real.exp (δ*max 0 t)*uH t)=ᵐ[volume](fun t=>Real.exp (δ*max 0 t)*HilbertHalflineInput.ext u t))).mpr HUW
  have HuNorm : ‖HuHW.toLp (fun t=>Real.exp (δ*max 0 t)*uH t)‖≤R0 := by
    let y:=D • Href.toLp ref
    have HH : ‖HuHW.toLp (fun t=>Real.exp (δ*max 0 t)*uH t)‖≤‖y‖ := by
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [HuHW.coeFn_toLp,HuH,Lp.coeFn_smul D (Href.toLp ref),Href.coeFn_toLp] with t h1 h2 h3 h4
      rw [h1,h2]
      change ‖Real.exp (δ*max 0 t)*HilbertHalflineInput.ext u t‖≤‖(D • Href.toLp ref : H) t‖
      rw [h3,Pi.smul_apply,smul_eq_mul,h4]
      dsimp [ref]
      simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg hD,abs_of_pos (Real.exp_pos _)]
      by_cases ht:0≤t
      · rw [max_eq_right ht,abs_of_nonneg ht]
        have H := ext_decay u η D hD (fun t ht=>(U t ht).1) t
        rw [abs_of_nonneg ht] at H
        refine (mul_le_mul_of_nonneg_left H (Real.exp_nonneg _)).trans_eq ?_
        rw [show -(η-δ)*t=δ*t+(-η*t) by ring,Real.exp_add];ring
      · simp [HilbertHalflineInput.ext,Set.indicator_of_notMem (show t∉Ici (0:ℝ) from ht)]
        positivity
    refine HH.trans_eq ?_
    dsimp [y,R0]
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hD]
  let K:=Khalf 0 α hα
  let z:=Ring.inverse K uH
  obtain ⟨c,hc,hc1,Htail,Hhalf⟩:=common_coercivity_crit α hα
  have HK : IsUnit K := coercive_unit _ c hc Hhalf
  have Hz : K z=uH := by
    have HE:=congrArg (fun T:H→L[ℝ] H=>T uH) (Ring.mul_inverse_cancel K HK)
    exact HE
  have HZN : eLpNorm (fun t=>Real.exp (δ*max 0 t)*z t) 2 volume≤ENNReal.ofReal R :=
    (HI uH HuHW).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left HuNorm hB.le))
  have HZW : MemLp (fun t=>Real.exp (δ*max 0 t)*z t) 2 volume :=
    ⟨(by fun_prop : Continuous (fun t:ℝ=>Real.exp (δ*max 0 t))).aestronglyMeasurable.mul (Lp.aestronglyMeasurable z),HZN.trans_lt ENNReal.ofReal_lt_top⟩
  obtain ⟨Hcont,Hrep,Hpt,Hweighted⟩:=sol_rep_crit α hα u hu uH HuH z Hz δ hδ HZW
  let q:=sol 0 u z
  have Hq : MemLp (HilbertHalflineInput.ext q) 2 volume := (memLp_congr_ae Hrep).mpr (Lp.memLp z)
  have HqN : eLpNorm (fun t=>Real.exp (δ*max 0 t)*HilbertHalflineInput.ext q t) 2 volume≤ENNReal.ofReal R := by
    rw [eLpNorm_congr_ae (by filter_upwards [Hrep] with t ht;rw [ht] :
      (fun t=>Real.exp (δ*max 0 t)*HilbertHalflineInput.ext q t)=ᵐ[volume](fun t=>Real.exp (δ*max 0 t)*z t))]
    exact HZN
  obtain ⟨q1,q2,Hq1,Hq2,Hqbound⟩:=HReg u u1 u2 q Hcont U Hu Hu1 Hq Hweighted HqN Hpt
  have HUp (t:ℝ) (ht:0≤t) : |u t|≤D*Real.exp (-δ*t) :=
    (U t ht).1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hD)
  have Hpt' (t:ℝ) (ht:0≤t) : KuPoint 0 q t=u t := by
    unfold KuPoint
    rw [← integral_Ici_eq_integral_Ioi]
    exact Hpt t ht
  exact ⟨uH,q,q1,q2,HuH,Hrep,Hpt',Hq1,Hq2,Hqbound,fun n hn=>Hn0 n hn u q q1 q2 HUp Hqbound Hq1 Hq2 Hpt'⟩

#print axioms inverse_square_lemma_threshold_crit
end HilbertCriticalSquareLemma51
