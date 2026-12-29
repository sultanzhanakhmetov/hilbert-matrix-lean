import HilbertCriticalHalfline
import HilbertExpInverseUniform
open Filter Set Complex MeasureTheory
open scoped Topology ENNReal ComplexConjugate InnerProductSpace
namespace HilbertCriticalExpUniform
open HilbertHalflineExpInverse HilbertExpUnclipNorm HilbertHalflineExpChange HilbertClippedExpInverse HilbertExpClipMultiplication HilbertReciprocalCoercivity CoerciveCompression HilbertCriticalHalfline HilbertCriticalCoercivity
set_option maxHeartbeats 1500000
theorem exp_inverse_bound_crit (α η : ℝ)  (hα : 1/2≤α) (hη : 0<η) :
    ∃ δ>0,δ<η ∧ δ≤1/8 ∧ ∃ B>0,∀ (u:H)
      (hu : MemLp (fun t=>Real.exp (δ*max 0 t)*u t) 2 volume),
      eLpNorm (fun t=>Real.exp (δ*max 0 t)*(Ring.inverse (Khalf 0 α hα) u) t) 2 volume ≤
      ENNReal.ofReal (B*‖hu.toLp (fun t=>Real.exp (δ*max 0 t)*u t)‖) := by
  obtain ⟨c,hc,hc1,Htail,Hhalf⟩:=common_coercivity_crit α hα
  obtain ⟨M,hM,HM⟩:=change_norm_crit α hα
  let δ:=min (η/2) (min (1/8) (c/(2*M)))
  have hd : 0<δ := by dsimp [δ];positivity
  have hη' : δ<η := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hd1 : δ≤1/8 := (min_le_right _ _).trans (min_le_left _ _)
  have hd2 : δ≤c/(2*M) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ,hd,hη',hd1,2*c⁻¹,by positivity,?_⟩
  intro u hu
  let K:=Khalf 0 α hα
  let V:=Ring.inverse K
  let z:=V u
  have hK : IsUnit K := coercive_unit K c hc Hhalf
  have hV : ‖V‖≤c⁻¹ := inverse_bound K c hc Hhalf
  have hz : K z=u := by
    have H := congrArg (fun T:H→L[ℝ] H=>T u) (Ring.mul_inverse_cancel K hK)
    exact H
  apply unclip_norm δ hd.le z (2*c⁻¹*‖hu.toLp (fun t=>Real.exp (δ*max 0 t)*u t)‖) (by positivity)
  intro L hL
  have Hsmall : ‖W δ L hd.le hL*K*J δ L hd.le hL-K‖≤1/(2*c⁻¹) := by
    have H := HM δ ⟨hd.le,hd1⟩ L hL
    change ‖W δ L hd.le hL*K*J δ L hd.le hL-K‖≤M*δ at H
    refine H.trans ?_
    have h := (mul_le_mul_of_nonneg_left hd2 hM.le)
    have E : M*(c/(2*M))=1/(2*c⁻¹) := by field_simp [hM.ne',hc.ne']
    exact h.trans_eq E
  have H := clipped_solution K V (W δ L hd.le hL) (J δ L hd.le hL) c⁻¹ (by positivity)
    (Ring.inverse_mul_cancel K hK) (JW δ L hd.le hL) hV Hsmall z u hz
  exact H.trans (mul_le_mul_of_nonneg_left (W_norm_le δ L hd.le hL u hu) (by positivity))


#print axioms exp_inverse_bound_crit
end HilbertCriticalExpUniform
