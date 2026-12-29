import LogFourierKernel
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
open Filter Set MeasureTheory Complex
open scoped Topology FourierTransform
namespace HilbertRationalFourier

set_option maxHeartbeats 1000000

noncomputable def phase (ω t : ℝ) : ℂ := exp (((-ω*t:ℝ):ℂ)*I)
noncomputable def twist (ω : ℝ) (f : ℝ→ℂ) (t : ℝ) : ℂ := phase ω t*f t
noncomputable def FT (f : ℝ→ℂ) (ω : ℝ) : ℂ := ∫ t : ℝ,twist ω f t

theorem phase_norm (ω t : ℝ) : ‖phase ω t‖=1 := norm_exp_ofReal_mul_I _
theorem twist_integrable (ω : ℝ) (f : ℝ→ℂ) (hf : Integrable f) : Integrable (twist ω f) := by
  apply Integrable.mono' hf.norm
  · exact (by unfold phase; fun_prop : Continuous (phase ω)).aestronglyMeasurable.mul hf.aestronglyMeasurable
  · filter_upwards with t
    rw [twist,norm_mul,phase_norm,one_mul]

theorem FT_fourier (f : ℝ→ℂ) (ω : ℝ) : FT f ω=𝓕 f (ω/(2*Real.pi)) := by
  rw [Real.fourierIntegral_real_eq_integral_exp_smul]
  unfold FT twist phase
  apply integral_congr_ae
  filter_upwards with t
  rw [smul_eq_mul]
  congr 2
  push_cast
  field_simp [Real.pi_ne_zero]
  <;> ring

noncomputable def g1 (t : ℝ) : ℝ := Real.exp (-|t|)
theorem g1_integrable : Integrable g1 := by
  simpa [g1] using LogFourierKernel.exp_abs_integrable 1 (by norm_num)
theorem FT_g1 (ω : ℝ) :
    FT (fun t => (g1 t:ℂ)) ω=((2/(1+ω^2):ℝ):ℂ) := by
  let h := twist ω (fun t => (g1 t:ℂ))
  have Hh : Integrable h := twist_integrable ω _ (Complex.ofRealCLM.integrable_comp g1_integrable)
  have Hhn : Integrable (fun t => h (-t)) := by
    have HH := Hh
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)] at HH
    exact HH.comp_measurable (by fun_prop : Measurable (fun t : ℝ => -t))
  have Hsplit : (∫ t : ℝ,h t)=∫ t in Ioi (0:ℝ),h t+h (-t) := by
    rw [integral_add Hh.integrableOn Hhn.integrableOn,integral_comp_neg_Ioi,neg_zero]
    have H := integral_add_compl (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ))) Hh
    rw [compl_Ioi] at H
    exact H.symm
  change (∫ t,h t)=_
  rw [Hsplit]
  have HE (t : ℝ) (ht : t∈Ioi (0:ℝ)) : h t+h (-t) = ((2*Real.exp (-(1:ℝ)*t)*Real.cos (ω*t):ℝ):ℂ) := by
    have ht' : 0<t := ht
    dsimp [h,twist,phase,g1]
    rw [abs_neg,abs_of_pos ht',
      show -ω*t= -(ω*t) by ring,show -ω*(-t)=ω*t by ring]
    push_cast
    rw [exp_mul_I,exp_mul_I,cos_neg,sin_neg]
    ring
  have HH := setIntegral_congr_fun (μ:=volume) measurableSet_Ioi (f:=fun t => h t+h (-t))
    (g:=fun t => ((2*Real.exp (-(1:ℝ)*t)*Real.cos (ω*t):ℝ):ℂ)) HE
  rw [HH,integral_complex_ofReal]
  norm_cast
  simp_rw [mul_assoc]
  rw [integral_const_mul]
  have J := LogFourierKernel.cosine_laplace 1 ω (by norm_num)
  norm_num at J ⊢
  rw [J]
  field_simp
  <;> ring


theorem rational_fourier (t : ℝ) :
    (∫ x : ℝ, Complex.exp (((x*t:ℝ):ℂ)*I)/((x:ℂ)^2+1))= ((Real.pi*Real.exp (-|t|):ℝ):ℂ) := by
  let V : ℝ→ℂ := fun t => (g1 t:ℂ)
  let F : ℝ→ℝ := fun x => 2/(1+x^2)
  have hV : Integrable V := Complex.ofRealCLM.integrable_comp g1_integrable
  have HF : ∀ w : ℝ, 𝓕 V w=(F (2*Real.pi*w):ℂ) := by
    intro w
    have H := FT_g1 (2*Real.pi*w)
    rw [FT_fourier] at H
    have E : 2*Real.pi*w/(2*Real.pi)=w := by field_simp [Real.pi_ne_zero]
    simpa [E,V,F] using H
  have HFF : 𝓕 V=fun w : ℝ => (F (2*Real.pi*w):ℂ) := funext HF
  have hF0 : Integrable F := by
    simpa [F,div_eq_mul_inv] using integrable_inv_one_add_sq.const_mul 2
  have hF : Integrable (𝓕 V) := by
    rw [HFF]
    exact Complex.ofRealCLM.integrable_comp ((integrable_comp_mul_left_iff F
      (show 2*Real.pi≠0 by positivity)).mpr hF0)
  have H := hV.fourier_inversion hF (Complex.continuous_ofReal.continuousAt.comp
    ((by unfold g1;fun_prop : Continuous g1).continuousAt (x:=t)))
  rw [Real.fourierIntegralInv_eq_fourierIntegral_neg,Real.fourierIntegral_real_eq_integral_exp_smul,HFF] at H
  let G : ℝ→ℂ := fun x => Complex.exp (((x*t:ℝ):ℂ)*I)*(F x:ℂ)
  have HE : (∫ w : ℝ, exp (((-2*Real.pi*w*(-t):ℝ):ℂ)*I) • (F (2*Real.pi*w):ℂ)) =
      ∫ w : ℝ, G (2*Real.pi*w) := by
    apply integral_congr_ae
    filter_upwards with w
    dsimp [G]
    congr 2 <;> push_cast <;> ring
  rw [HE,Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr (by positivity : 0<2*Real.pi))] at H
  have HG : ∫ x : ℝ,G x = 2*(∫ x : ℝ, Complex.exp (((x*t:ℝ):ℂ)*I)/((x:ℂ)^2+1)) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    dsimp [G,F]
    push_cast
    ring
  rw [HG,Complex.real_smul] at H
  dsimp [V,g1] at H
  push_cast at H ⊢
  apply (mul_left_cancel₀ (show (2*(Real.pi:ℂ))⁻¹*2≠0 by exact mul_ne_zero (inv_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero))) (by norm_num)))
  rw [mul_assoc,H]
  field_simp [Real.pi_ne_zero]
  <;> ring

#print axioms FT_g1
#print axioms rational_fourier
end HilbertRationalFourier
