import HilbertPivotDerivativeEquation
import HilbertHalflineFTC
import HilbertOddPairIntegrable
open Filter Set MeasureTheory
open scoped Topology ENNReal
namespace HilbertPivotDerivativePair
open HilbertWFlat HilbertKernelRegularity HilbertRetainedTail HilbertGreenOdd HilbertKWDerivativeOdd
  HilbertOddKernel HilbertOddPairIntegrable HilbertHalflineFTC HilbertPivotDerivativeEquation
set_option maxHeartbeats 1500000

theorem derivative_identity (a:ℝ) (ha:0<a) (p p1:ℝ→ℝ) (hp:Continuous p)
    (hpi:IntegrableOn p (Ici 0)) (δ D:ℝ) (hδ:0<δ) (hD:0≤D)
    (hP:∀ t≥0,|p t|≤D*Real.exp (-δ*t) ∧ |p1 t|≤D*Real.exp (-δ*t))
    (Hp:∀ t≥0,HasDerivWithinAt p (p1 t) (Ici 0) t)
    (hc1:ContinuousOn p1 (Ici 0))
    (HE:∀ t≥0,p t+(∫ u in Ici (0:ℝ),kernel a (t-u)*p u)=plus a t) :
    (∫ t in Ici (0:ℝ),deriv (plus a) t*p t)= -(p 0)^2/2 := by
  let f:=fun t=>p1 t*p t
  let W:=fun t=>(∫ u in Ici (0:ℝ),deriv (kW a) (t-u)*p u)*p t
  let G:=fun t=>(∫ u in Ici (0:ℝ),g1 (t-u)*p u)*p t
  have Hi : IntegrableOn f (Ici 0) := by
    have H := (integrableOn_exp_mul_Ioi (show -(2*δ)<0 by linarith) 0).const_mul (D^2)
    have H' : IntegrableOn (fun x:ℝ=>D^2*Real.exp (-(2*δ)*x)) (Ici 0) := Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi H
    apply H'.mono' ((hc1.mul hp.continuousOn).aestronglyMeasurable measurableSet_Ici)
    apply ae_restrict_of_forall_mem measurableSet_Ici
    intro t ht
    dsimp [f]
    rw [abs_mul]
    refine (mul_le_mul (hP t ht).2 (hP t ht).1 (abs_nonneg _) (by positivity)).trans_eq ?_
    rw [show -(2*δ)*t=(-δ*t)+(-δ*t) by ring,Real.exp_add]
    ring
  obtain ⟨C,hC,HC⟩:=derivative_bound a ha
  have hw : Continuous (deriv (kW a)) := (kW_smooth a 2).differentiable_deriv_two.continuous
  have HW : IntegrableOn W (Ici 0) := pair_integrable _ p C hC.le hw.measurable HC hp.measurable hpi
  have HG : IntegrableOn G (Ici 0) := pair_integrable _ p (1/2) (by norm_num) g1_meas g1_bound hp.measurable hpi
  have E : (∫ t in Ici (0:ℝ),deriv (plus a) t*p t)=∫ t in Ici (0:ℝ),f t+W t-C0 a*G t := by
    apply setIntegral_congr_fun measurableSet_Ici
    intro t ht
    change deriv (plus a) t*p t=f t+W t-C0 a*G t
    rw [derivative_equation a ha p p1 hp hpi Hp HE t ht]
    dsimp [f,W,G]
    ring
  rw [E]
  change (∫ t in Ici (0:ℝ),(f+W) t-C0 a*G t)=_
  rw [integral_sub (Hi.add HW) (HG.const_mul _)]
  change (∫ t in Ici (0:ℝ),f t+W t)-(∫ t in Ici (0:ℝ),C0 a*G t)=_
  rw [integral_add Hi HW,integral_const_mul]
  have W0 : (∫ t in Ici (0:ℝ), W t)=0 := kw_derivative_pair a ha p hp hpi
  have G0 : (∫ t in Ici (0:ℝ), G t)=0 := odd_pair _ p (1/2) (by norm_num) g1_meas g1_odd g1_bound hp.measurable hpi
  rw [W0,G0,add_zero,mul_zero,sub_zero]
  exact derivative_pair p p1 δ D hδ hD hP Hp hc1

#print axioms derivative_identity
end HilbertPivotDerivativePair
