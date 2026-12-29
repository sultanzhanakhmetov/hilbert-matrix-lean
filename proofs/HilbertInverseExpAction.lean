import HilbertNegativeExp
import HilbertWienerHopfInverse
open Filter Set MeasureTheory
open scoped Topology ENNReal InnerProductSpace
namespace HilbertInverseExpAction
open HilbertNegativeExp HilbertNegativeEigen HilbertSpectralInput HilbertWienerHopfInverse
  HilbertReciprocalCoercivity OneSidedExpFactor LogEmbeddingHilbert LogEmbeddingHalfline
set_option maxHeartbeats 1500000

theorem inverse_action (a α:ℝ) (ha:0<a) (hα:1/2≤α) (u:H)
    (hu:⇑u=ᵐ[volume]HilbertHalflineInput.ext spectralU) :
    Ring.inverse (Khalf a α hα) u=Real.exp (moment a) • Ap a α ha hα 1 u := by
  let A:=Ap a α ha hα 1
  let M:=Am a α ha hα 1
  obtain ⟨HP,HQ⟩:=source_projections u hu
  have Hm : posProj (M u)=Real.exp (moment a) • u := negative_exp a α ha hα u hu
  have Hzero : negProj (A u)=0 := by
    have H:=congrArg (fun T:H→L[ℝ] H=>T u) (Ap_triangular a α ha hα 1)
    change negProj (A (posProj u))=0 at H
    rwa [HP] at H
  have HA : posProj (A u)=A u := by
    have H:=congrArg (fun T:H→L[ℝ] H=>T (A u)) proj_add
    change negProj (A u)+posProj (A u)=A u at H
    simpa only [Hzero,zero_add] using H
  rw [halfline_inverse a α ha hα]
  change (posProj*A*posProj+negProj) ((posProj*M*posProj+negProj) u)=_
  have HI:(posProj*M*posProj+negProj) u=Real.exp (moment a) • u := by
    rw [ContinuousLinearMap.add_apply,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,HP,HQ,add_zero,Hm]
  rw [HI,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,HP,HQ,add_zero,HA]

#print axioms inverse_action
end HilbertInverseExpAction
