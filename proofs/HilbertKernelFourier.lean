import HilbertKernelRegularity
import ScalarFourierConvolution
open Filter Set MeasureTheory Complex
open scoped Topology FourierTransform ComplexConjugate
namespace HilbertKernelFourier
open HilbertKernelRegularity HilbertRetainedTail HilbertWReal HilbertWFourierSmooth HilbertFourierIBP
  HilbertReflectedPole HilbertWFlat ScalarFourierConvolution GreenSmoothSymbol
set_option maxHeartbeats 1000000

theorem osc_real (a t : ℝ) (ha : 0<a) :
    conj (oscFT (fun x:ℝ=>Wc a (x:ℂ)) t)=oscFT (fun x:ℝ=>Wc a (x:ℂ)) t := by
  unfold oscFT
  rw [← integral_conj]
  have H : (∫ x:ℝ,conj (Complex.exp (((x*t:ℝ):ℂ)*I)*Wc a (x:ℂ))) =
      ∫ x:ℝ,Complex.exp (((x*(-t):ℝ):ℂ)*I)*Wc a (x:ℂ) := by
    apply integral_congr_ae
    filter_upwards with x
    rw [map_mul,← Complex.exp_conj,Wc_conj a x ha, map_mul, Complex.conj_ofReal,Complex.conj_I]
    congr 2
    push_cast
    ring
  rw [H]
  exact osc_even a t ha

theorem kW_complex (a t : ℝ) (ha : 0<a) :
    (kW a t:ℂ)=oscFT (fun x:ℝ=>Wc a (x:ℂ)) t/(2*(Real.pi:ℂ)) := by
  unfold kW
  let z:=oscFT (fun x:ℝ=>Wc a (x:ℂ)) t/(2*(Real.pi:ℂ))
  have H : conj z=z := by unfold z;rw [map_div₀,osc_real a t ha,map_mul,map_ofNat,Complex.conj_ofReal]
  have hi : z.im=0 := by
    have HH:=congrArg Complex.im H
    simp only [Complex.conj_im] at HH
    linarith
  apply Complex.ext
  · simp
  · change 0=z.im
    exact hi.symm

theorem W_integrable (a : ℝ) : Integrable (fun x:ℝ=>Wc a (x:ℂ)) := by
  simpa using W_moment_integrable a 0

theorem W_fourier_integrable (a : ℝ) (ha : 0<a) :
    Integrable (𝓕 (fun x:ℝ=>Wc a (x:ℂ))) := by
  obtain ⟨C,hC,H⟩:=W_osc_deriv_decay a (1/4) (by norm_num) (by norm_num) 0
  have HE (t:ℝ) : ‖oscFT (fun x:ℝ=>Wc a (x:ℂ)) t‖≤C*Real.exp (-(1/4:ℝ)*|t|) := by
    rcases le_total 0 t with h|h
    · rw [abs_of_nonneg h];simpa using H t h
    · rw [abs_of_nonpos h,← osc_even a t ha];simpa using H (-t) (by linarith)
  have HS : Integrable (oscFT (fun x:ℝ=>Wc a (x:ℂ))) :=
    ((LogFourierKernel.exp_abs_integrable (1/4) (by norm_num)).const_mul C).mono'
      (W_osc_smooth a 0).continuous.aestronglyMeasurable (ae_of_all _ HE)
  have E : oscFT (fun x:ℝ=>Wc a (x:ℂ)) = fun t:ℝ=>𝓕 (fun x:ℝ=>Wc a (x:ℂ)) ((-1/(2*Real.pi))*t) := by
    funext t
    rw [oscFT_eq]
    congr 1
    ring
  rw [E] at HS
  exact (integrable_comp_mul_left_iff _ (by positivity : -1/(2*Real.pi)≠0)).mp HS

theorem FT_kW (a ω : ℝ) (ha : 0<a) :
    FT (fun t:ℝ=>(kW a t:ℂ)) ω=Wc a (ω:ℂ) := by
  let W : ℝ→ℂ := fun x=>Wc a (x:ℂ)
  have H := (W_integrable a).fourier_inversion (W_fourier_integrable a ha)
    ((HilbertAmplitudeDerivatives.Wc_smooth a).continuous.continuousAt (x:=ω))
  rw [Real.fourierIntegralInv_eq_fourierIntegral_neg,Real.fourierIntegral_real_eq_integral_exp_smul] at H
  let G := fun ξ:ℝ=>Complex.exp (((2*Real.pi*ξ*ω:ℝ):ℂ)*I)*(𝓕 W) ξ
  have HG : (∫ ξ:ℝ,G ξ)=Wc a (ω:ℂ) := by
    refine Eq.trans ?_ H
    apply integral_congr_ae
    filter_upwards with ξ
    dsimp [G,W]
    congr 2
    push_cast
    ring
  unfold FT twist phase
  have E : (∫ t:ℝ,Complex.exp (((-ω*t:ℝ):ℂ)*I)*(kW a t:ℂ))=
      (2*(Real.pi:ℂ))⁻¹*(∫ t:ℝ,G ((-1/(2*Real.pi))*t)) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with t
    rw [kW_complex a t ha,oscFT_eq]
    dsimp [G,W]
    have E : -t/(2*Real.pi)=(-1/(2*Real.pi))*t := by ring
    rw [E]
    have HE : (2*Real.pi*((-1/(2*Real.pi))*t)*ω) = -ω*t := by field_simp [Real.pi_ne_zero] <;> ring
    rw [HE]
    ring
  rw [E,Measure.integral_comp_mul_left,HG]
  have HA : |(-1/(2*Real.pi))⁻¹|=2*Real.pi := by
    rw [inv_div,div_neg,div_one,abs_neg,abs_of_pos (by positivity : 0<2*Real.pi)]
  rw [HA,Complex.real_smul]
  push_cast
  field_simp [Real.pi_ne_zero]

theorem kernel_bound (a r : ℝ) (ha : 0<a) (hr : 0<r) (hr' : r<1/2) :
    ∃ C>0,∀ t:ℝ,|kernel a t|≤C*Real.exp (-r*|t|) := by
  obtain ⟨C,hC,H⟩:=plus_deriv_decay a r hr hr' 0
  refine ⟨C,hC,?_⟩
  intro t
  rcases le_total 0 t with h|h
  · rw [abs_of_nonneg h,kernel_plus a t h];simpa using H t h
  · rw [abs_of_nonpos h,← kernel_even a t ha,kernel_plus a (-t) (by linarith)];simpa using H (-t) (by linarith)

theorem kernel_integrable (a : ℝ) (ha : 0<a) : Integrable (kernel a) := by
  obtain ⟨C,hC,H⟩:=kernel_bound a (1/4) ha (by norm_num) (by norm_num)
  exact ((LogFourierKernel.exp_abs_integrable (1/4) (by norm_num)).const_mul C).mono'
    (kernel_continuous a).aestronglyMeasurable (ae_of_all _ (fun t=>by simpa only [Real.norm_eq_abs] using H t))

theorem kW_integrable (a : ℝ) (ha : 0<a) : Integrable (kW a) := by
  have H := (kernel_integrable a ha).add (g0_integrable.const_mul (C0 a))
  convert H using 1
  funext t
  unfold kernel g0
  simp only [Pi.add_apply]
  ring

theorem FT_kernel (a ω : ℝ) (ha : 0<a) :
    FT (fun t:ℝ=>(kernel a t:ℂ)) ω=(Wspec a (res ω)-C0 a*res ω:ℝ) := by
  have H1 := twist_integrable ω _ (Complex.ofRealCLM.integrable_comp (kW_integrable a ha))
  have H2 := twist_integrable ω _ (Complex.ofRealCLM.integrable_comp g0_integrable)
  have E : twist ω (fun t:ℝ=>(kernel a t:ℂ))=
    twist ω (fun t:ℝ=>(kW a t:ℂ))-(C0 a:ℂ) • twist ω (fun t:ℝ=>(g0 t:ℂ)) := by
    funext t
    unfold twist kernel g0
    push_cast
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  unfold FT
  rw [E]
  simp only [Pi.sub_apply,Pi.smul_apply]
  have I1 : Integrable (fun t:ℝ=>twist ω (fun t:ℝ=>(kW a t:ℂ)) t) := H1
  have I2 : Integrable (fun t:ℝ=>(C0 a:ℂ) • twist ω (fun t:ℝ=>(g0 t:ℂ)) t) := by
    simpa only [smul_eq_mul] using H2.const_mul (C0 a:ℂ)
  rw [integral_sub I1 I2]
  simp only [smul_eq_mul,integral_const_mul]
  change FT (fun t:ℝ=>(kW a t:ℂ)) ω-(C0 a:ℂ)*FT (fun t:ℝ=>(g0 t:ℂ)) ω=_
  rw [FT_kW a ω ha,FT_g0,Wc_real a ω ha]
  push_cast
  ring

#print axioms FT_kW
#print axioms kernel_integrable
#print axioms FT_kernel
end HilbertKernelFourier
