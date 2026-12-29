import HilbertCriticalRegularity
import HilbertPivotDerivativePair
open Filter Set Complex MeasureTheory
open scoped Topology ENNReal ComplexConjugate InnerProductSpace
namespace HilbertCriticalPivotDerivative
open HilbertWFlat HilbertKernelRegularity HilbertRetainedTail HilbertGreenOdd HilbertKWDerivativeOdd HilbertOddKernel HilbertOddPairIntegrable HilbertHalflineFTC HilbertPivotDerivativeEquation HilbertPivotDerivativePair HilbertKWSymmetricBounds HilbertInverseRegularity HilbertGreenConvolutionDeriv HilbertGreenDerivativeBound HilbertGreenSplitIdentity HilbertSmoothConvolutionDerivative HilbertCriticalKernel HilbertCriticalRegularity
set_option maxHeartbeats 1500000
theorem derivative_odd_crit  (t:ℝ) : deriv (HilbertRetainedTail.kW 0) (-t)= -deriv (HilbertRetainedTail.kW 0) t := by
  have E : (fun x:ℝ=>HilbertRetainedTail.kW 0 (-x))=HilbertRetainedTail.kW 0 := funext (fun x=>kW_even_crit x)
  have D := congrArg (fun f:ℝ→ℝ=>iteratedDeriv 1 f t) E
  change iteratedDeriv 1 (fun x=>HilbertRetainedTail.kW 0 (-x)) t=iteratedDeriv 1 (HilbertRetainedTail.kW 0) t at D
  rw [iteratedDeriv_comp_neg] at D
  simp only [pow_one,smul_eq_mul,iteratedDeriv_succ,iteratedDeriv_zero] at D
  linarith


theorem derivative_bound_crit  : ∃ C>0,∀ t,|deriv (HilbertRetainedTail.kW 0) t|≤C := by
  obtain ⟨C,hC,H⟩:=kW_deriv_abs_decay_crit (1/4) (by norm_num) (by norm_num) 1
  refine ⟨C,hC,?_⟩
  intro t
  have Ht:=H t
  simp only [iteratedDeriv_succ,iteratedDeriv_zero] at Ht
  exact Ht.trans (mul_le_of_le_one_right hC.le (Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg t])))


theorem kw_derivative_pair_crit  (p:ℝ→ℝ) (hp:Continuous p)
    (hpi:IntegrableOn p (Ici 0)) :
    (∫ t in Ici (0:ℝ),(∫ u in Ici (0:ℝ),deriv (HilbertRetainedTail.kW 0) (t-u)*p u)*p t)=0 := by
  obtain ⟨C,hC,HC⟩:=derivative_bound_crit
  have hK : Continuous (deriv (HilbertRetainedTail.kW 0)) := (kW_smooth 0 2).differentiable_deriv_two.continuous
  exact HilbertOddKernel.odd_pair _ p C hC.le hK.measurable (derivative_odd_crit) HC hp.measurable hpi


theorem derivative_equation_crit  (p p1:ℝ→ℝ) (hp:Continuous p)
    (hpi:IntegrableOn p (Ici 0)) (Hp:∀ t≥0,HasDerivWithinAt p (p1 t) (Ici 0) t)
    (HE:∀ t≥0,p t+(∫ u in Ici (0:ℝ),kernel 0 (t-u)*p u)=plus 0 t)
    (t:ℝ) (ht:0≤t) :
    deriv (plus 0) t=p1 t+(∫ u in Ici (0:ℝ),deriv (kW 0) (t-u)*p u)-C0 0*(∫ u in Ici (0:ℝ),g1 (t-u)*p u) := by
  let z:=HilbertHalflineInput.ext p
  have HZi:Integrable z := (integrable_indicator_iff measurableSet_Ici).mpr hpi
  let W:=fun m:ℕ=>conv (iteratedDeriv m (kW 0)) z
  let g:=G p (b p)
  have Hform (s:ℝ) (hs:0≤s) : p s=plus 0 s-W 0 s+C0 0*g s := by
    have H := HE s hs
    have HI : (∫ v in Ici (0:ℝ),kernel 0 (s-v)*p v)=W 0 s-C0 0*g s := by
      unfold kernel
      have H1 : IntegrableOn (fun v:ℝ=>kW 0 (s-v)*p v) (Ici 0) := by
        obtain ⟨C,hC,HC⟩:=kW_deriv_abs_decay_crit (1/4) (by norm_num) (by norm_num) 0
        apply (hpi.norm.const_mul C).mono' (((kW_smooth 0 0).continuous.comp (by fun_prop : Continuous (fun v:ℝ=>s-v))).mul hp).aestronglyMeasurable
        filter_upwards with v
        rw [Real.norm_eq_abs,abs_mul,Real.norm_eq_abs]
        have HH : |kW 0 (s-v)|≤C*Real.exp (-(1/4:ℝ)*|s-v|) := by simpa only [iteratedDeriv_zero] using HC (s-v)
        exact mul_le_mul_of_nonneg_right (HH.trans (mul_le_of_le_one_right hC.le (Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg (s-v)])))) (abs_nonneg _)
      have H2 : IntegrableOn (fun v:ℝ=>Real.exp (-|s-v|/2)*p v) (Ici 0) := by
        apply hpi.norm.mono' ((by fun_prop : Continuous (fun v:ℝ=>Real.exp (-|s-v|/2)*p v)).aestronglyMeasurable)
        filter_upwards with v
        rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg (s-v)]))
      have E : (fun v:ℝ=>(kW 0 (s-v)-C0 0*Real.exp (-|s-v|/2))*p v)=
          fun v=>kW 0 (s-v)*p v-C0 0*(Real.exp (-|s-v|/2)*p v) := by funext v;ring
      rw [E,integral_sub H1 (H2.const_mul _),integral_const_mul]
      dsimp [W,g,b]
      rw [iteratedDeriv_zero,conv_ext_eq,← green_split p hp hpi s hs]
      rfl
    rw [HI] at H
    linarith
  have HW0 := (conv_kW_derivative_crit z HZi 0 t).hasDerivWithinAt (s:=Ici (0:ℝ))
  have HG := (G_deriv p hp (b p) t).hasDerivWithinAt (s:=Ici (0:ℝ))
  have Hplus := ((plus_smooth 0 1).differentiable (by norm_num) t).hasDerivAt.hasDerivWithinAt (s:=Ici (0:ℝ))
  have H := (Hplus.sub HW0).add (HG.const_mul (C0 0))
  have HH : HasDerivWithinAt p (deriv (plus 0) t-W 1 t+C0 0*G1 p (b p) t) (Ici 0) t :=
    H.congr (fun s hs=>Hform s hs) (Hform t ht)
  have E := ((Hp t ht).derivWithin (uniqueDiffOn_Ici _ t ht)).symm.trans (HH.derivWithin (uniqueDiffOn_Ici _ t ht))
  dsimp [W,z] at E
  rw [iteratedDeriv_succ,iteratedDeriv_zero,conv_ext_eq,green_odd_identity p hp hpi t ht] at E
  linarith


theorem derivative_identity_crit  (p p1:ℝ→ℝ) (hp:Continuous p)
    (hpi:IntegrableOn p (Ici 0)) (δ D:ℝ) (hδ:0<δ) (hD:0≤D)
    (hP:∀ t≥0,|p t|≤D*Real.exp (-δ*t) ∧ |p1 t|≤D*Real.exp (-δ*t))
    (Hp:∀ t≥0,HasDerivWithinAt p (p1 t) (Ici 0) t)
    (hc1:ContinuousOn p1 (Ici 0))
    (HE:∀ t≥0,p t+(∫ u in Ici (0:ℝ),kernel 0 (t-u)*p u)=plus 0 t) :
    (∫ t in Ici (0:ℝ),deriv (plus 0) t*p t)= -(p 0)^2/2 := by
  let f:=fun t=>p1 t*p t
  let W:=fun t=>(∫ u in Ici (0:ℝ),deriv (kW 0) (t-u)*p u)*p t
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
  obtain ⟨C,hC,HC⟩:=derivative_bound_crit
  have hw : Continuous (deriv (kW 0)) := (kW_smooth 0 2).differentiable_deriv_two.continuous
  have HW : IntegrableOn W (Ici 0) := pair_integrable _ p C hC.le hw.measurable HC hp.measurable hpi
  have HG : IntegrableOn G (Ici 0) := pair_integrable _ p (1/2) (by norm_num) g1_meas g1_bound hp.measurable hpi
  have E : (∫ t in Ici (0:ℝ),deriv (plus 0) t*p t)=∫ t in Ici (0:ℝ),f t+W t-C0 0*G t := by
    apply setIntegral_congr_fun measurableSet_Ici
    intro t ht
    change deriv (plus 0) t*p t=f t+W t-C0 0*G t
    rw [derivative_equation_crit p p1 hp hpi Hp HE t ht]
    dsimp [f,W,G]
    ring
  rw [E]
  change (∫ t in Ici (0:ℝ),(f+W) t-C0 0*G t)=_
  rw [integral_sub (Hi.add HW) (HG.const_mul _)]
  change (∫ t in Ici (0:ℝ),f t+W t)-(∫ t in Ici (0:ℝ),C0 0*G t)=_
  rw [integral_add Hi HW,integral_const_mul]
  have W0 : (∫ t in Ici (0:ℝ), W t)=0 := kw_derivative_pair_crit p hp hpi
  have G0 : (∫ t in Ici (0:ℝ), G t)=0 := odd_pair _ p (1/2) (by norm_num) g1_meas g1_odd g1_bound hp.measurable hpi
  rw [W0,G0,add_zero,mul_zero,sub_zero]
  exact derivative_pair p p1 δ D hδ hD hP Hp hc1

#print axioms derivative_odd_crit
#print axioms derivative_bound_crit
#print axioms kw_derivative_pair_crit
#print axioms derivative_equation_crit
#print axioms derivative_identity_crit
end HilbertCriticalPivotDerivative
