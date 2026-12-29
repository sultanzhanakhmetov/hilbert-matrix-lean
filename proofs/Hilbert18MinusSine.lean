import Hilbert18MinusIntegrable
import HilbertBelowSymbolDerivative
open Set Filter MeasureTheory
namespace Hilbert18MinusSine
open Hilbert18MinusKernel HilbertBelowSymbolDerivative
set_option maxHeartbeats 1000000

theorem exp_sinh_half(t:ℝ)(ht:0<t):1/(2*Real.sinh (t/2))=Real.exp (-t/2)/(1-Real.exp (-t)):=by
  rw [Real.sinh_eq,show -t/2= -(t/2) by ring,Real.exp_neg,show -t= -(t/2+t/2) by ring,Real.exp_neg,Real.exp_add]
  field_simp [Real.exp_ne_zero,(sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith : -(t/2+t/2)<0))).ne']
  <;> ring
theorem exp_sinh(t:ℝ)(ht:0<t):1/Real.sinh t=2*Real.exp (-t)/(1-Real.exp (-2*t)):=by
  rw [Real.sinh_eq,show -2*t= -(t+t) by ring,Real.exp_neg,Real.exp_neg,Real.exp_add]
  field_simp [Real.exp_ne_zero,(Real.sinh_pos_iff.mpr ht).ne']
  <;> ring

theorem sine_w_series (u x:ℝ):
    (∫ t in Ioi (0:ℝ),t*w u t*Real.sin (x*t))=
      FourierPositiveFactor.S (1/2) 1 x-(FourierPositiveFactor.S 1 2 (x+u)+FourierPositiveFactor.S 1 2 (x-u)):=by
  let K : ℝ → ℝ → ℝ → ℝ → ℝ := fun r s y t =>Real.exp (-r*t)/(1-Real.exp (-s*t))*Real.sin (y*t)
  have HE:(fun t=>t*w u t*Real.sin (x*t))=ᵐ[volume.restrict (Ioi (0:ℝ))]fun t=>K (1/2) 1 x t-(K 1 2 (x+u) t+K 1 2 (x-u) t):=by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hp:0<t:=ht
    rw [w_hyperbolic u t hp,show Real.cos (u*t)/Real.sinh t=Real.cos (u*t)*(1/Real.sinh t) by ring,exp_sinh_half t hp,exp_sinh t hp]
    dsimp [K]
    rw [show -(1/2:ℝ)*t= -t/2 by ring,neg_one_mul,show (x+u)*t=x*t+u*t by ring,show (x-u)*t=x*t-u*t by ring,Real.sin_add,Real.sin_sub]
    ring
  have h1:IntegrableOn (K (1/2) 1 x) (Ioi 0):=HilbertGeometricSineGeneral.geometric_sine_integrable_general _ _ _ (by norm_num) (by norm_num)
  have h2:IntegrableOn (K 1 2 (x+u)) (Ioi 0):=HilbertGeometricSineGeneral.geometric_sine_integrable_general _ _ _ (by norm_num) (by norm_num)
  have h3:IntegrableOn (K 1 2 (x-u)) (Ioi 0):=HilbertGeometricSineGeneral.geometric_sine_integrable_general _ _ _ (by norm_num) (by norm_num)
  rw [integral_congr_ae HE]
  change (∫ t in Ioi (0:ℝ),K (1/2) 1 x t-(K 1 2 (x+u)+K 1 2 (x-u)) t)=_
  rw [integral_sub h1 (h2.add h3)]
  simp only [Pi.add_apply]
  rw [integral_add h2 h3]
  unfold K FourierPositiveFactor.S
  rw [HilbertGeometricSineGeneral.geometric_sine_general _ _ _ (by norm_num) (by norm_num),HilbertGeometricSineGeneral.geometric_sine_general _ _ _ (by norm_num) (by norm_num),HilbertGeometricSineGeneral.geometric_sine_general _ _ _ (by norm_num) (by norm_num)]

theorem tanh_series_all(x:ℝ):2*FourierPositiveFactor.S (1/2) 1 x=Real.pi*(Real.sinh (Real.pi*x)/Real.cosh (Real.pi*x)):=by
  rcases lt_trichotomy x 0 with h|rfl|h
  · have E:FourierPositiveFactor.S (1/2) 1 (-x)= -FourierPositiveFactor.S (1/2) 1 x:=by unfold FourierPositiveFactor.S;rw [← tsum_neg];apply tsum_congr;intro n;rw [neg_sq,neg_div]
    have H:=tanh_series (-x) (by linarith)
    rw [E,mul_neg,mul_neg,Real.sinh_neg,Real.cosh_neg,neg_div] at H
    linarith
  · simp [FourierPositiveFactor.S]
  · exact tanh_series x h

theorem S_scaled(x:ℝ):2*FourierPositiveFactor.S 1 2 x=FourierPositiveFactor.S (1/2) 1 (x/2):=by
  unfold FourierPositiveFactor.S
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  have H:0<(1+2*(n:ℝ))^2+x^2:=by positivity
  have H2:0<(1/2+1*(n:ℝ))^2+(x/2)^2:=by positivity
  field_simp [H.ne',H2.ne']
  <;> ring

theorem shift_series(x:ℝ):2*FourierPositiveFactor.S 1 2 x=Real.pi/2*(Real.sinh (Real.pi*x/2)/Real.cosh (Real.pi*x/2)):=by
  rw [S_scaled]
  have H:=tanh_series_all (x/2)
  rw [show Real.pi*(x/2)=Real.pi*x/2 by ring] at H
  linarith

#print axioms exp_sinh_half
#print axioms exp_sinh
#print axioms sine_w_series
#print axioms tanh_series_all
#print axioms S_scaled
#print axioms shift_series
end Hilbert18MinusSine
