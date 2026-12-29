import HilbertBelowFourierIdentity
open Set Filter MeasureTheory Complex
open scoped Topology FourierTransform
namespace HilbertBelowFourierPair
open HilbertBelowSymbol HilbertBelowSymbolDerivative HilbertBelowKernel HilbertBelowKernelDecay HilbertBelowIntegrable HilbertBelowFourierDerivative HilbertBelowFourierIdentity GreenSmoothSymbol
set_option maxHeartbeats 1500000
theorem fourier_w (d ω : ℝ) (hd:0<d) (hd1:d<1) :
    𝓕 (fun t : ℝ => (w d t:ℂ)) ω=(f (Real.cos (Real.pi*d)) (2*Real.pi*ω):ℂ) := by
  let V : ℝ → ℂ := fun t => (w d t:ℂ)
  have hV : Integrable V := Complex.ofRealCLM.integrable_comp (w_integrable d hd hd1)
  rw [show (fun t : ℝ => (w d t:ℂ))=V by rfl,Real.fourierIntegral_real_eq_integral_exp_smul]
  let G : ℝ → ℂ := fun t => exp (((-2*Real.pi*t*ω:ℝ):ℂ)*I) * V t
  change (∫ t : ℝ, G t) = _
  have hg : Integrable G := by
    have hc : Continuous (fun t : ℝ => exp (((-2*Real.pi*t*ω:ℝ):ℂ)*I)) := by fun_prop
    apply Integrable.mono' hV.norm (hc.aestronglyMeasurable.mul hV.aestronglyMeasurable)
    filter_upwards with t
    dsimp [G]
    rw [norm_mul,norm_exp_ofReal_mul_I,one_mul]
  have hgneg : Integrable (fun t : ℝ => G (-t)) := by
    have HG := hg
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)] at HG
    exact HG.comp_measurable (by fun_prop : Measurable (fun t : ℝ => -t))
  have Hsplit : (∫ t : ℝ, G t) =
      ∫ t in Ioi (0:ℝ), G t+G (-t) := by
    rw [integral_add hg.integrableOn hgneg.integrableOn,integral_comp_neg_Ioi,neg_zero]
    have H := integral_add_compl (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ))) hg
    rw [compl_Ioi] at H
    exact H.symm
  rw [Hsplit]
  have E (t : ℝ) : G t+G (-t)=((2*w d t*Real.cos ((2*Real.pi*ω)*t):ℝ):ℂ) := by
    dsimp [G,V]
    rw [w_even,show -2*Real.pi*t*ω= -(2*Real.pi*ω*t) by ring,
      show -2*Real.pi*(-t)*ω=2*Real.pi*ω*t by ring]
    push_cast
    rw [exp_mul_I,exp_mul_I,cos_neg,sin_neg]
    ring
  simp_rw [E,integral_complex_ofReal]
  norm_cast
  rw [← fourier_identity d _ hd hd1]
  unfold F
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  ring

theorem inverse_fourier_w (d t : ℝ) (hd:0<d) (hd1:d<1) :
    (w d t:ℂ) =
       (2*Real.pi)⁻¹ • ∫ x : ℝ, exp (((x*t:ℝ):ℂ)*I)*(f (Real.cos (Real.pi*d)) x:ℂ) := by
  let V : ℝ → ℂ := fun t => (w d t:ℂ)
  have hV : Integrable V := Complex.ofRealCLM.integrable_comp (w_integrable d hd hd1)
  have HV : (𝓕 V)=fun w : ℝ => (f (Real.cos (Real.pi*d)) (2*Real.pi*w):ℂ) := funext (fun x=>fourier_w d x hd hd1)
  have hF : Integrable (𝓕 V) := by
    rw [HV]
    have H := (sym_integrable_derivatives (U (Real.cos (Real.pi*d))) (U_smooth _ (cos_pi_lt_one d hd hd1)) (U_zero _)).1
    have E:sym (U (Real.cos (Real.pi*d)))=fun x => (f (Real.cos (Real.pi*d)) x:ℂ):=by funext x;unfold sym;rw [U_res]
    rw [E] at H
    exact (integrable_comp_mul_left_iff _ (show 2*Real.pi≠0 by positivity)).mpr H
  have H := hV.fourier_inversion hF (Complex.continuous_ofReal.continuousAt.comp ((w_contDiff d).continuous.continuousAt (x:=t)))
  rw [Real.fourierIntegralInv_eq_fourierIntegral_neg,Real.fourierIntegral_real_eq_integral_exp_smul,HV] at H
  change _ = (V t) at H
  change V t = _
  rw [← H]
  let G : ℝ → ℂ := fun x => exp (((x*t:ℝ):ℂ)*I)*(f (Real.cos (Real.pi*d)) x:ℂ)
  have HE : (∫ w : ℝ, exp (((-2*Real.pi*w*(-t):ℝ):ℂ)*I) • (f (Real.cos (Real.pi*d)) (2*Real.pi*w):ℂ)) =
      ∫ w : ℝ, G (2*Real.pi*w) := by
    apply integral_congr_ae
    filter_upwards with w
    dsimp [G]
    congr 2 <;> push_cast <;> ring
  rw [HE,Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr (by positivity : 0<2*Real.pi))]



#print axioms fourier_w
#print axioms inverse_fourier_w
end HilbertBelowFourierPair
