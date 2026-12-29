import FourierPair
open MeasureTheory Set Filter Complex
open scoped Topology FourierTransform
namespace HilbertCriticalFourier
open FourierIdentity FourierPair FourierPositiveFactor PositiveHilbertFactor
set_option maxHeartbeats 1000000

theorem derivatives_agree_zero (x:ℝ) (hx:0<x) :
    deriv (F 0) x=deriv (f 0) x := by
  rw [(F_deriv 0 x).deriv,(f_deriv 0 x (by linarith) (by linarith)).deriv]
  rw [sine_v_series]
  have H1:=tanh_tail x hx
  have H2:=coth_tail (x+0) (by positivity : x+0≠0)
  have H3:=coth_tail (x-0) (by linarith : x-0≠0)
  unfold c
  rw [show Real.pi/2*(x+0)=Real.pi*(x+0)/2 by ring,show Real.pi/2*(x-0)=Real.pi*(x-0)/2 by ring]
  linear_combination -H1+H2+H3

theorem fourier_identity_zero (x:ℝ) : F 0 x=f 0 x := by
  have hdF : Differentiable ℝ (F 0) := fun x => (F_deriv 0 x).differentiableAt
  have h_outer : DifferentiableOn ℝ (f 0) (Ioi 0) := by
    intro x hx
    have hx' : 0<x := hx
    exact (f_deriv 0 x (by linarith : x+0≠0) (by linarith : x-0≠0)).differentiableAt.differentiableWithinAt
  have h_eq : EqOn (deriv (F 0)) (deriv (f 0)) (Ioi 0) := by
    intro x hx
    exact derivatives_agree_zero x hx
  obtain ⟨k,hk⟩ := isOpen_Ioi.exists_eq_add_of_deriv_eq isPreconnected_Ioi hdF.differentiableOn h_outer h_eq
  have hk0 : k=0 := by
    have H : Tendsto (fun x => f 0 x+k) atTop (𝓝 k) := by
      simpa using (f_limit 0).add_const k
    have HH : Tendsto (F 0) atTop (𝓝 k) := H.congr' (by
      filter_upwards [eventually_gt_atTop (0:ℝ)] with y hy
      exact (hk hy).symm)
    exact (tendsto_nhds_unique (F_limit 0) HH).symm
  have h_outer_eq : EqOn (F 0) (f 0) (Ioi 0) := by simpa [hk0] using hk
  have h_outer_closed : EqOn (F 0) (f 0) (Ici 0) := by
    have Hclosed := isClosed_eq (F_continuous 0) (f_continuous 0)
    have H := Hclosed.closure_subset_iff.mpr h_outer_eq
    rw [closure_Ioi] at H
    exact H
  by_cases hx:0≤x
  · exact h_outer_closed hx
  · rw [← F_even 0 x,← f_even 0 x]
    exact h_outer_closed (show -x∈Ici (0:ℝ) from by change 0≤-x;linarith)

theorem fourier_v_zero (w : ℝ) :
    𝓕 (fun t : ℝ => (HilbertStatement.v 0 t:ℂ)) w=(f 0 (2*Real.pi*w):ℂ) := by
  let V : ℝ → ℂ := fun t => (HilbertStatement.v 0 t:ℂ)
  have hV : Integrable V := Complex.ofRealCLM.integrable_comp (v_integrable 0)
  rw [show (fun t : ℝ => (HilbertStatement.v 0 t:ℂ))=V by rfl,Real.fourierIntegral_real_eq_integral_exp_smul]
  let G : ℝ → ℂ := fun t => exp (((-2*Real.pi*t*w:ℝ):ℂ)*I) * V t
  change (∫ t : ℝ, G t) = _
  have hg : Integrable G := by
    have hc : Continuous (fun t : ℝ => exp (((-2*Real.pi*t*w:ℝ):ℂ)*I)) := by fun_prop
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
  have E (t : ℝ) : G t+G (-t)=((2*HilbertStatement.v 0 t*Real.cos ((2*Real.pi*w)*t):ℝ):ℂ) := by
    dsimp [G,V]
    rw [v_even,show -2*Real.pi*t*w= -(2*Real.pi*w*t) by ring,
      show -2*Real.pi*(-t)*w=2*Real.pi*w*t by ring]
    push_cast
    rw [exp_mul_I,exp_mul_I,cos_neg,sin_neg]
    ring
  simp_rw [E,integral_complex_ofReal]
  norm_cast
  rw [← fourier_identity_zero]
  unfold F
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  ring

theorem inverse_fourier_v_zero (t : ℝ) :
    (HilbertStatement.v 0 t:ℂ) =
       (2*Real.pi)⁻¹ • ∫ x : ℝ, exp (((x*t:ℝ):ℂ)*I)*(f 0 x:ℂ) := by
  let V : ℝ → ℂ := fun t => (HilbertStatement.v 0 t:ℂ)
  have hV : Integrable V := Complex.ofRealCLM.integrable_comp (v_integrable 0)
  have HV : (𝓕 V)=fun w : ℝ => (f 0 (2*Real.pi*w):ℂ) := funext (fourier_v_zero)
  have hF : Integrable (𝓕 V) := by
    rw [HV]
    exact Complex.ofRealCLM.integrable_comp ((integrable_comp_mul_left_iff (f 0)
      (show 2*Real.pi≠0 by positivity)).mpr (f_integrable 0))
  have H := hV.fourier_inversion hF (Complex.continuous_ofReal.continuousAt.comp ((v_continuous 0).continuousAt (x:=t)))
  rw [Real.fourierIntegralInv_eq_fourierIntegral_neg,Real.fourierIntegral_real_eq_integral_exp_smul,HV] at H
  change _ = (V t) at H
  change V t = _
  rw [← H]
  let G : ℝ → ℂ := fun x => exp (((x*t:ℝ):ℂ)*I)*(f 0 x:ℂ)
  have HE : (∫ w : ℝ, exp (((-2*Real.pi*w*(-t):ℝ):ℂ)*I) • (f 0 (2*Real.pi*w):ℂ)) =
      ∫ w : ℝ, G (2*Real.pi*w) := by
    apply integral_congr_ae
    filter_upwards with w
    dsimp [G]
    congr 2 <;> push_cast <;> ring
  rw [HE,Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr (by positivity : 0<2*Real.pi))]


#print axioms derivatives_agree_zero
#print axioms fourier_identity_zero
#print axioms fourier_v_zero
#print axioms inverse_fourier_v_zero
end HilbertCriticalFourier
