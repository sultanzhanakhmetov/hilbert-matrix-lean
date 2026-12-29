import HilbertWReal
import HilbertCriticalWFlat
open Filter Set MeasureTheory Complex
open scoped Topology FourierTransform InnerProductSpace ENNReal ComplexConjugate
namespace HilbertCriticalWReal
open HilbertWReal HilbertWFlat HilbertComplexWRegular HilbertReflectedPole HilbertAmplitudeDerivatives HilbertWaveDensity HilbertReflectedGammaBound GreenSmoothSymbol HilbertCriticalWFlat
set_option maxHeartbeats 1500000
theorem cosh_ne_crit (x : ℝ) (hx : x≠0) (hx' : x≠-0) :
    Real.cosh (Real.pi*x)≠beta 0 := by
  intro H
  unfold beta at H
  have HH : Real.cosh |Real.pi*x|=Real.cosh (Real.pi*0) := by rwa [Real.cosh_abs]
  have J := Real.cosh_strictMonoOn.injOn (show |Real.pi*x|∈Ici 0 from mem_Ici.mpr (abs_nonneg _)) (show Real.pi*0∈Ici 0 from mem_Ici.mpr (by norm_num)) HH
  rw [abs_mul,abs_of_pos Real.pi_pos] at J
  have E : |x|=0 := (mul_left_cancel₀ Real.pi_ne_zero) J
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h] at E; exact hx E
  · rw [abs_of_nonpos h] at E; exact hx' (by linarith)


theorem Wc_real_away_crit (x : ℝ) (hd : Real.cosh (Real.pi*x)≠beta 0) :
    Wc 0 (x:ℂ)=((Wspec 0 (res x):ℝ):ℂ) := by
  have hc : Complex.cosh ((Real.pi:ℂ)*(x:ℂ))≠(beta 0:ℂ) := by
    rw [← ofReal_mul,← Complex.ofReal_cosh]
    exact_mod_cast hd
  unfold Wc
  rw [V_eq 0 (x:ℂ) hc,Wspec_formula_crit x hd]
  push_cast
  rw [← ofReal_mul,← Complex.ofReal_cosh]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring


theorem Wspec_continuous_crit :
    Continuous (fun x:ℝ=>((Wspec 0 (res x):ℝ):ℂ)) := by
  apply Complex.continuous_ofReal.comp
  exact (Wspec_C3_crit).continuousOn.comp_continuous
    (by unfold res; exact (by fun_prop : Continuous (fun x:ℝ=>x^2+1/4)).inv₀ (fun x=>by positivity)) (fun x=>res_mem x)


theorem Wc_real_crit (x : ℝ) :
    Wc 0 (x:ℂ)=((Wspec 0 (res x):ℝ):ℂ) := by
  have H : (fun x:ℝ=>Wc 0 (x:ℂ)) =ᵐ[(volume:Measure ℝ)] (fun x:ℝ=>((Wspec 0 (res x):ℝ):ℂ)) := by
    have H1 : ∀ᵐ x:ℝ, x≠0 := by simp [ae_iff,measure_singleton]
    have H2 : ∀ᵐ x:ℝ, x≠-0 := by simp [ae_iff,measure_singleton]
    filter_upwards [H1,H2] with y hy hy'
    exact Wc_real_away_crit y (cosh_ne_crit y hy hy')
  exact congrFun ((Continuous.ae_eq_iff_eq volume (Wc_smooth 0).continuous (Wspec_continuous_crit)).mp H) x


theorem Wc_even_crit (x : ℝ) :
    Wc 0 ((-x:ℝ):ℂ)=Wc 0 (x:ℂ) := by
  rw [Wc_real_crit (-x),Wc_real_crit x]
  simp [res]


theorem Wc_conj_crit (x : ℝ) :
    conj (Wc 0 (x:ℂ))=Wc 0 (x:ℂ) := by rw [Wc_real_crit x,conj_ofReal]


theorem reflected_conj_away_crit (α x : ℝ) (hα : 1/2≤α) (hx : x≠0) :
    reflected 0 (α-1/2) ((-x:ℝ):ℂ)=conj (reflected 0 (α-1/2) (x:ℂ)) := by
  rw [reflected_eq _ _ _ (by simpa using neg_ne_zero.mpr hx),reflected_eq _ _ _ (by simpa using hx),
    Wc_even_crit x,map_mul,Wc_conj_crit x,quotient_conj α x (by linarith) hx]


theorem reflected_conj_crit (α x : ℝ) (hα : 1/2≤α) :
    reflected 0 (α-1/2) ((-x:ℝ):ℂ)=conj (reflected 0 (α-1/2) (x:ℂ)) := by
  have H : (fun x:ℝ=>reflected 0 (α-1/2) ((-x:ℝ):ℂ)) =ᵐ[(volume:Measure ℝ)]
    (fun x:ℝ=>conj (reflected 0 (α-1/2) (x:ℂ))) := by
    have H1 : ∀ᵐ x:ℝ,x≠0 := by simp [ae_iff,measure_singleton]
    filter_upwards [H1] with y hy
    exact reflected_conj_away_crit α y hα hy
  have hc := (reflected_smooth 0 (α-1/2) (by linarith)).continuous
  exact congrFun ((Continuous.ae_eq_iff_eq volume (hc.comp continuous_neg) (continuous_conj.comp hc)).mp H) x

#print axioms cosh_ne_crit
#print axioms Wc_real_away_crit
#print axioms Wspec_continuous_crit
#print axioms Wc_real_crit
#print axioms Wc_even_crit
#print axioms Wc_conj_crit
#print axioms reflected_conj_away_crit
#print axioms reflected_conj_crit
end HilbertCriticalWReal
