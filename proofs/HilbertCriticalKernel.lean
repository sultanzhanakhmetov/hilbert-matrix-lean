import HilbertKernelFourier
import HilbertCriticalWReal
open Filter Set MeasureTheory Complex
open scoped Topology FourierTransform InnerProductSpace ENNReal ComplexConjugate
namespace HilbertCriticalKernel
open HilbertKernelRegularity HilbertRetainedTail HilbertWReal HilbertWFourierSmooth HilbertFourierIBP HilbertReflectedPole HilbertWFlat ScalarFourierConvolution GreenSmoothSymbol HilbertKernelFourier HilbertCriticalWReal
set_option maxHeartbeats 1500000
theorem osc_even_crit (t : ℝ) :
    oscFT (fun x:ℝ=>Wc 0 (x:ℂ)) (-t)=oscFT (fun x:ℝ=>Wc 0 (x:ℂ)) t := by
  unfold oscFT
  let f := fun x:ℝ=>Complex.exp (((x*t:ℝ):ℂ)*I)*Wc 0 (x:ℂ)
  have E : (fun x:ℝ=>Complex.exp (((x*(-t):ℝ):ℂ)*I)*Wc 0 (x:ℂ))=fun x=>f (-x) := by
    funext x
    dsimp [f]
    rw [Wc_even_crit x]
    congr 2
    push_cast
    ring
  rw [E]
  change (∫ x:ℝ,f (-x))=∫ x:ℝ,f x
  have HH : Continuous f := (by dsimp [f]; exact (by fun_prop : Continuous (fun x:ℝ=>Complex.exp (((x*t:ℝ):ℂ)*I))).mul (HilbertAmplitudeDerivatives.Wc_smooth 0).continuous)
  have J := integral_map (by fun_prop : AEMeasurable (fun x:ℝ=>-x) volume) (HH.aestronglyMeasurable : AEStronglyMeasurable f (Measure.map (fun x:ℝ=>-x) volume))
  rw [Measure.map_neg_eq_self] at J
  exact J.symm


theorem kW_even_crit (t : ℝ) : kW 0 (-t)=kW 0 t := by
  unfold kW
  rw [osc_even_crit t]


theorem kernel_even_crit (t : ℝ) : kernel 0 (-t)=kernel 0 t := by simp [kernel,kW_even_crit t]

theorem osc_real_crit (t : ℝ) :
    conj (oscFT (fun x:ℝ=>Wc 0 (x:ℂ)) t)=oscFT (fun x:ℝ=>Wc 0 (x:ℂ)) t := by
  unfold oscFT
  rw [← integral_conj]
  have H : (∫ x:ℝ,conj (Complex.exp (((x*t:ℝ):ℂ)*I)*Wc 0 (x:ℂ))) =
      ∫ x:ℝ,Complex.exp (((x*(-t):ℝ):ℂ)*I)*Wc 0 (x:ℂ) := by
    apply integral_congr_ae
    filter_upwards with x
    rw [map_mul,← Complex.exp_conj,Wc_conj_crit x, map_mul, Complex.conj_ofReal,Complex.conj_I]
    congr 2
    push_cast
    ring
  rw [H]
  exact osc_even_crit t


theorem kW_complex_crit (t : ℝ) :
    (kW 0 t:ℂ)=oscFT (fun x:ℝ=>Wc 0 (x:ℂ)) t/(2*(Real.pi:ℂ)) := by
  unfold kW
  let z:=oscFT (fun x:ℝ=>Wc 0 (x:ℂ)) t/(2*(Real.pi:ℂ))
  have H : conj z=z := by unfold z;rw [map_div₀,osc_real_crit t,map_mul,map_ofNat,Complex.conj_ofReal]
  have hi : z.im=0 := by
    have HH:=congrArg Complex.im H
    simp only [Complex.conj_im] at HH
    linarith
  apply Complex.ext
  · simp
  · change 0=z.im
    exact hi.symm


theorem W_fourier_integrable_crit :
    Integrable (𝓕 (fun x:ℝ=>Wc 0 (x:ℂ))) := by
  obtain ⟨C,hC,H⟩:=W_osc_deriv_decay 0 (1/4) (by norm_num) (by norm_num) 0
  have HE (t:ℝ) : ‖oscFT (fun x:ℝ=>Wc 0 (x:ℂ)) t‖≤C*Real.exp (-(1/4:ℝ)*|t|) := by
    rcases le_total 0 t with h|h
    · rw [abs_of_nonneg h];simpa using H t h
    · rw [abs_of_nonpos h,← osc_even_crit t];simpa using H (-t) (by linarith)
  have HS : Integrable (oscFT (fun x:ℝ=>Wc 0 (x:ℂ))) :=
    ((LogFourierKernel.exp_abs_integrable (1/4) (by norm_num)).const_mul C).mono'
      (W_osc_smooth 0 0).continuous.aestronglyMeasurable (ae_of_all _ HE)
  have E : oscFT (fun x:ℝ=>Wc 0 (x:ℂ)) = fun t:ℝ=>𝓕 (fun x:ℝ=>Wc 0 (x:ℂ)) ((-1/(2*Real.pi))*t) := by
    funext t
    rw [oscFT_eq]
    congr 1
    ring
  rw [E] at HS
  exact (integrable_comp_mul_left_iff _ (by positivity : -1/(2*Real.pi)≠0)).mp HS


theorem FT_kW_crit (ω : ℝ) :
    FT (fun t:ℝ=>(kW 0 t:ℂ)) ω=Wc 0 (ω:ℂ) := by
  let W : ℝ→ℂ := fun x=>Wc 0 (x:ℂ)
  have H := (W_integrable 0).fourier_inversion (W_fourier_integrable_crit)
    ((HilbertAmplitudeDerivatives.Wc_smooth 0).continuous.continuousAt (x:=ω))
  rw [Real.fourierIntegralInv_eq_fourierIntegral_neg,Real.fourierIntegral_real_eq_integral_exp_smul] at H
  let G := fun ξ:ℝ=>Complex.exp (((2*Real.pi*ξ*ω:ℝ):ℂ)*I)*(𝓕 W) ξ
  have HG : (∫ ξ:ℝ,G ξ)=Wc 0 (ω:ℂ) := by
    refine Eq.trans ?_ H
    apply integral_congr_ae
    filter_upwards with ξ
    dsimp [G,W]
    congr 2
    push_cast
    ring
  unfold FT twist phase
  have E : (∫ t:ℝ,Complex.exp (((-ω*t:ℝ):ℂ)*I)*(kW 0 t:ℂ))=
      (2*(Real.pi:ℂ))⁻¹*(∫ t:ℝ,G ((-1/(2*Real.pi))*t)) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with t
    rw [kW_complex_crit t,oscFT_eq]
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


theorem kernel_bound_crit (r : ℝ) (hr : 0<r) (hr' : r<1/2) :
    ∃ C>0,∀ t:ℝ,|kernel 0 t|≤C*Real.exp (-r*|t|) := by
  obtain ⟨C,hC,H⟩:=plus_deriv_decay 0 r hr hr' 0
  refine ⟨C,hC,?_⟩
  intro t
  rcases le_total 0 t with h|h
  · rw [abs_of_nonneg h,kernel_plus 0 t h];simpa using H t h
  · rw [abs_of_nonpos h,← kernel_even_crit t,kernel_plus 0 (-t) (by linarith)];simpa using H (-t) (by linarith)


theorem kernel_integrable_crit : Integrable (kernel 0) := by
  obtain ⟨C,hC,H⟩:=kernel_bound_crit (1/4) (by norm_num) (by norm_num)
  exact ((LogFourierKernel.exp_abs_integrable (1/4) (by norm_num)).const_mul C).mono'
    (kernel_continuous 0).aestronglyMeasurable (ae_of_all _ (fun t=>by simpa only [Real.norm_eq_abs] using H t))


theorem kW_integrable_crit : Integrable (kW 0) := by
  have H := (kernel_integrable_crit).add (g0_integrable.const_mul (C0 0))
  convert H using 1
  funext t
  unfold kernel g0
  simp only [Pi.add_apply]
  ring


theorem FT_kernel_crit (ω : ℝ) :
    FT (fun t:ℝ=>(kernel 0 t:ℂ)) ω=(Wspec 0 (res ω)-C0 0*res ω:ℝ) := by
  have H1 := twist_integrable ω _ (Complex.ofRealCLM.integrable_comp (kW_integrable_crit))
  have H2 := twist_integrable ω _ (Complex.ofRealCLM.integrable_comp g0_integrable)
  have E : twist ω (fun t:ℝ=>(kernel 0 t:ℂ))=
    twist ω (fun t:ℝ=>(kW 0 t:ℂ))-(C0 0:ℂ) • twist ω (fun t:ℝ=>(g0 t:ℂ)) := by
    funext t
    unfold twist kernel g0
    push_cast
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  unfold FT
  rw [E]
  simp only [Pi.sub_apply,Pi.smul_apply]
  have I1 : Integrable (fun t:ℝ=>twist ω (fun t:ℝ=>(kW 0 t:ℂ)) t) := H1
  have I2 : Integrable (fun t:ℝ=>(C0 0:ℂ) • twist ω (fun t:ℝ=>(g0 t:ℂ)) t) := by
    simpa only [smul_eq_mul] using H2.const_mul (C0 0:ℂ)
  rw [integral_sub I1 I2]
  simp only [smul_eq_mul,integral_const_mul]
  change FT (fun t:ℝ=>(kW 0 t:ℂ)) ω-(C0 0:ℂ)*FT (fun t:ℝ=>(g0 t:ℂ)) ω=_
  rw [FT_kW_crit ω,FT_g0,Wc_real_crit ω]
  push_cast
  ring

#print axioms osc_even_crit
#print axioms kW_even_crit
#print axioms kernel_even_crit
#print axioms osc_real_crit
#print axioms kW_complex_crit
#print axioms W_fourier_integrable_crit
#print axioms FT_kW_crit
#print axioms kernel_bound_crit
#print axioms kernel_integrable_crit
#print axioms kW_integrable_crit
#print axioms FT_kernel_crit
end HilbertCriticalKernel
