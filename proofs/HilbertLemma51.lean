import HilbertInverseRegularity
import HilbertHalflineExpInverse
import HilbertInverseQuadAssembly
open Filter Set MeasureTheory
open scoped Topology ENNReal
namespace HilbertLemma51
open HilbertInverseRegularity HilbertHalflineRepresentative HilbertHalflineExpInverse HilbertHalflineInput
  HilbertActualQuadrature HilbertInverseQuadAssembly HilbertReciprocalCoercivity HilbertActualTailOperator
  HilbertTailFinal HilbertLogCellPartition HilbertExpClipMultiplication CoerciveCompression
set_option maxHeartbeats 1500000

/-- Both inverse-side sampling and its actual continuous inverse
representative, with no assumed regularity of that inverse. -/
theorem inverse_lemma (a α η D : ℝ) (ha : 0<a) (hα : 1/2≤α) (hη : 0<η) (hD : 0≤D)
    (u u1 u2 : ℝ→ℝ)
    (U : ∀ t≥0,|u t|≤D*Real.exp (-η*t) ∧ |u1 t|≤D*Real.exp (-η*t) ∧ |u2 t|≤D*Real.exp (-η*t))
    (Hu : ∀ t≥0,HasDerivWithinAt u (u1 t) (Ici 0) t)
    (Hu1 : ∀ t≥0,HasDerivWithinAt u1 (u2 t) (Ici 0) t) :
    ∃ (uH : H) (q q1 q2 : ℝ→ℝ) (δ Dq C : ℝ),
      0<δ ∧ δ<η ∧ 0<Dq ∧ 0<C ∧
      ⇑uH=ᵐ[volume]HilbertHalflineInput.ext u ∧
      HilbertHalflineInput.ext q=ᵐ[volume]⇑(Ring.inverse (Khalf a α hα) uH) ∧
      (∀ t≥0,KuPoint a q t=u t) ∧
      (∀ t≥0,HasDerivWithinAt q (q1 t) (Ici 0) t) ∧
      (∀ t≥0,HasDerivWithinAt q1 (q2 t) (Ici 0) t) ∧
      (∀ t≥0,|q t|≤Dq*Real.exp (-δ*t) ∧ |q1 t|≤Dq*Real.exp (-δ*t) ∧ |q2 t|≤Dq*Real.exp (-δ*t)) ∧
      ∀ᶠ n:ℕ in atTop,∃ x y e : HilbertSchurTest.Seq,
        (∀ i,x i=sample (anchor α n) q i) ∧ (∀ i,y i=sample (anchor α n) u i) ∧
        (∀ i,e i=(1+t (anchor α n) i)*(Ring.inverse (Ktail a α hα n) y i-x i)) ∧
        ‖e‖≤C/(anchor α n)^2 := by
  obtain ⟨δ,hδ,hδη,hδ1,HI⟩:=exp_inverse a α η ha hα hη
  have hu : ContinuousOn u (Ici 0) := fun t ht=>(Hu t ht).continuousWithinAt
  obtain ⟨HU,HUW⟩:=ext_weighted u η δ D hη hδ.le hδη hD hu (fun t ht=>(U t ht).1)
  let uH:=HU.toLp (HilbertHalflineInput.ext u)
  have HuH : ⇑uH=ᵐ[volume]HilbertHalflineInput.ext u := HU.coeFn_toLp
  have HuHW : MemLp (fun t=>Real.exp (δ*max 0 t)*uH t) 2 volume := by
    apply (memLp_congr_ae (f:=fun t=>Real.exp (δ*max 0 t)*uH t)
      (g:=fun t=>Real.exp (δ*max 0 t)*HilbertHalflineInput.ext u t) ?_).mpr HUW
    filter_upwards [HuH] with t ht
    rw [ht]
  let K:=Khalf a α hα
  let z:=Ring.inverse K uH
  obtain ⟨c,hc,hc1,Htail,Hhalf⟩:=common_coercivity a α ha hα
  have HK : IsUnit K := coercive_unit _ c hc Hhalf
  have Hz : K z=uH := by
    have HE:=congrArg (fun T:H→L[ℝ] H=>T uH) (Ring.mul_inverse_cancel K HK)
    exact HE
  have HZW := HI uH HuHW
  obtain ⟨Hcont,Hrep,Hpt,Hweighted⟩:=sol_rep a α ha hα u hu uH HuH z Hz δ hδ HZW
  let q:=sol a u z
  have Hq : MemLp (HilbertHalflineInput.ext q) 2 volume := (memLp_congr_ae Hrep).mpr (Lp.memLp z)
  obtain ⟨q1,q2,Dq,hDq,Hq1,Hq2,Hqbound⟩:=regularity a δ η D ha hδ hδ1 hδη hD u u1 u2 q Hcont U Hu Hu1 Hq Hweighted Hpt
  have hδ2 : δ<1/2 := by linarith
  have HUp (t:ℝ) (ht:0≤t) : |u t|≤D*Real.exp (-δ*t) :=
    (U t ht).1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hD)
  have Hpt' (t:ℝ) (ht:0≤t) : KuPoint a q t=u t := by
    unfold KuPoint
    rw [← integral_Ici_eq_integral_Ioi]
    exact Hpt t ht
  obtain ⟨C,hC,HC⟩:=inverse_quad a α δ Dq D ha hα hδ hδ2 hDq.le hD u q q1 q2 HUp Hqbound Hq1 Hq2 Hpt'
  exact ⟨uH,q,q1,q2,δ,Dq,C,hδ,hδη,hDq,hC,HuH,Hrep,Hpt',Hq1,Hq2,Hqbound,HC⟩

#print axioms inverse_lemma
end HilbertLemma51
