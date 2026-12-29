import HilbertInverseRegularity
import HilbertGreenOdd
import HilbertKWDerivativeOdd
open Filter Set MeasureTheory
open scoped Topology ENNReal
namespace HilbertPivotDerivativeEquation
open HilbertWFlat HilbertKernelRegularity HilbertKWSymmetricBounds HilbertInverseRegularity
  HilbertGreenConvolutionDeriv HilbertGreenDerivativeBound HilbertGreenSplitIdentity
  HilbertSmoothConvolutionDerivative HilbertRetainedTail HilbertGreenOdd
set_option maxHeartbeats 1500000

theorem derivative_equation (a:ℝ) (ha:0<a) (p p1:ℝ→ℝ) (hp:Continuous p)
    (hpi:IntegrableOn p (Ici 0)) (Hp:∀ t≥0,HasDerivWithinAt p (p1 t) (Ici 0) t)
    (HE:∀ t≥0,p t+(∫ u in Ici (0:ℝ),kernel a (t-u)*p u)=plus a t)
    (t:ℝ) (ht:0≤t) :
    deriv (plus a) t=p1 t+(∫ u in Ici (0:ℝ),deriv (kW a) (t-u)*p u)-C0 a*(∫ u in Ici (0:ℝ),g1 (t-u)*p u) := by
  let z:=HilbertHalflineInput.ext p
  have HZi:Integrable z := (integrable_indicator_iff measurableSet_Ici).mpr hpi
  let W:=fun m:ℕ=>conv (iteratedDeriv m (kW a)) z
  let g:=G p (b p)
  have Hform (s:ℝ) (hs:0≤s) : p s=plus a s-W 0 s+C0 a*g s := by
    have H := HE s hs
    have HI : (∫ v in Ici (0:ℝ),kernel a (s-v)*p v)=W 0 s-C0 a*g s := by
      unfold kernel
      have H1 : IntegrableOn (fun v:ℝ=>kW a (s-v)*p v) (Ici 0) := by
        obtain ⟨C,hC,HC⟩:=kW_deriv_abs_decay a (1/4) ha (by norm_num) (by norm_num) 0
        apply (hpi.norm.const_mul C).mono' (((kW_smooth a 0).continuous.comp (by fun_prop : Continuous (fun v:ℝ=>s-v))).mul hp).aestronglyMeasurable
        filter_upwards with v
        rw [Real.norm_eq_abs,abs_mul,Real.norm_eq_abs]
        have HH : |kW a (s-v)|≤C*Real.exp (-(1/4:ℝ)*|s-v|) := by simpa only [iteratedDeriv_zero] using HC (s-v)
        exact mul_le_mul_of_nonneg_right (HH.trans (mul_le_of_le_one_right hC.le (Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg (s-v)])))) (abs_nonneg _)
      have H2 : IntegrableOn (fun v:ℝ=>Real.exp (-|s-v|/2)*p v) (Ici 0) := by
        apply hpi.norm.mono' ((by fun_prop : Continuous (fun v:ℝ=>Real.exp (-|s-v|/2)*p v)).aestronglyMeasurable)
        filter_upwards with v
        rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg (s-v)]))
      have E : (fun v:ℝ=>(kW a (s-v)-C0 a*Real.exp (-|s-v|/2))*p v)=
          fun v=>kW a (s-v)*p v-C0 a*(Real.exp (-|s-v|/2)*p v) := by funext v;ring
      rw [E,integral_sub H1 (H2.const_mul _),integral_const_mul]
      dsimp [W,g,b]
      rw [iteratedDeriv_zero,conv_ext_eq,← green_split p hp hpi s hs]
      rfl
    rw [HI] at H
    linarith
  have HW0 := (conv_kW_derivative a ha z HZi 0 t).hasDerivWithinAt (s:=Ici (0:ℝ))
  have HG := (G_deriv p hp (b p) t).hasDerivWithinAt (s:=Ici (0:ℝ))
  have Hplus := ((plus_smooth a 1).differentiable (by norm_num) t).hasDerivAt.hasDerivWithinAt (s:=Ici (0:ℝ))
  have H := (Hplus.sub HW0).add (HG.const_mul (C0 a))
  have HH : HasDerivWithinAt p (deriv (plus a) t-W 1 t+C0 a*G1 p (b p) t) (Ici 0) t :=
    H.congr (fun s hs=>Hform s hs) (Hform t ht)
  have E := ((Hp t ht).derivWithin (uniqueDiffOn_Ici _ t ht)).symm.trans (HH.derivWithin (uniqueDiffOn_Ici _ t ht))
  dsimp [W,z] at E
  rw [iteratedDeriv_succ,iteratedDeriv_zero,conv_ext_eq,green_odd_identity p hp hpi t ht] at E
  linarith

#print axioms derivative_equation
end HilbertPivotDerivativeEquation
