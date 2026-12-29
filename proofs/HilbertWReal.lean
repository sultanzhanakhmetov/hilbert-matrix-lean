import HilbertAmplitudeDerivatives
import HilbertWaveDensity
import Mathlib.MeasureTheory.Measure.OpenPos
open Filter Set Complex MeasureTheory
open scoped Topology ComplexConjugate
namespace HilbertWReal
open HilbertWFlat HilbertComplexWRegular HilbertReflectedPole HilbertAmplitudeDerivatives
  HilbertWaveDensity HilbertReflectedGammaBound GreenSmoothSymbol
set_option maxHeartbeats 1000000

theorem cosh_ne (a x : ℝ) (ha : 0<a) (hx : x≠a) (hx' : x≠-a) :
    Real.cosh (Real.pi*x)≠beta a := by
  intro H
  unfold beta at H
  have HH : Real.cosh |Real.pi*x|=Real.cosh (Real.pi*a) := by rwa [Real.cosh_abs]
  have J := Real.cosh_strictMonoOn.injOn (show |Real.pi*x|∈Ici 0 from mem_Ici.mpr (abs_nonneg _)) (show Real.pi*a∈Ici 0 from mem_Ici.mpr (by positivity)) HH
  rw [abs_mul,abs_of_pos Real.pi_pos] at J
  have E : |x|=a := (mul_left_cancel₀ Real.pi_ne_zero) J
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h] at E; exact hx E
  · rw [abs_of_nonpos h] at E; exact hx' (by linarith)

theorem Wc_real_away (a x : ℝ) (ha : 0<a) (hd : Real.cosh (Real.pi*x)≠beta a) :
    Wc a (x:ℂ)=((Wspec a (res x):ℝ):ℂ) := by
  have hc : Complex.cosh ((Real.pi:ℂ)*(x:ℂ))≠(beta a:ℂ) := by
    rw [← ofReal_mul,← Complex.ofReal_cosh]
    exact_mod_cast hd
  unfold Wc
  rw [V_eq a (x:ℂ) hc,Wspec_formula a x ha hd]
  push_cast
  rw [← ofReal_mul,← Complex.ofReal_cosh]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem Wspec_continuous (a : ℝ) (ha : 0<a) :
    Continuous (fun x:ℝ=>((Wspec a (res x):ℝ):ℂ)) := by
  apply Complex.continuous_ofReal.comp
  exact (Wspec_C3 a ha).continuousOn.comp_continuous
    (by unfold res; exact (by fun_prop : Continuous (fun x:ℝ=>x^2+1/4)).inv₀ (fun x=>by positivity)) (fun x=>res_mem x)

theorem Wc_real (a x : ℝ) (ha : 0<a) :
    Wc a (x:ℂ)=((Wspec a (res x):ℝ):ℂ) := by
  have H : (fun x:ℝ=>Wc a (x:ℂ)) =ᵐ[(volume:Measure ℝ)] (fun x:ℝ=>((Wspec a (res x):ℝ):ℂ)) := by
    have H1 : ∀ᵐ x:ℝ, x≠a := by simp [ae_iff,measure_singleton]
    have H2 : ∀ᵐ x:ℝ, x≠-a := by simp [ae_iff,measure_singleton]
    filter_upwards [H1,H2] with y hy hy'
    exact Wc_real_away a y ha (cosh_ne a y ha hy hy')
  exact congrFun ((Continuous.ae_eq_iff_eq volume (Wc_smooth a).continuous (Wspec_continuous a ha)).mp H) x

theorem Wc_even (a x : ℝ) (ha : 0<a) :
    Wc a ((-x:ℝ):ℂ)=Wc a (x:ℂ) := by
  rw [Wc_real a (-x) ha,Wc_real a x ha]
  simp [res]

theorem Wc_conj (a x : ℝ) (ha : 0<a) :
    conj (Wc a (x:ℂ))=Wc a (x:ℂ) := by rw [Wc_real a x ha,conj_ofReal]

theorem quotient_conj (α x : ℝ) (hα : 0<α) (hx : x≠0) :
    quotient (α-1/2) ((-x:ℝ):ℂ)=conj (quotient (α-1/2) (x:ℂ)) := by
  rw [← B_quotient α (-x) hα (neg_ne_zero.mpr hx),← B_quotient α x hα hx]
  rw [map_div₀,← B_conj,← B_conj,neg_neg]

theorem reflected_conj_away (a α x : ℝ) (ha : 0<a) (hα : 1/2≤α) (hx : x≠0) :
    reflected a (α-1/2) ((-x:ℝ):ℂ)=conj (reflected a (α-1/2) (x:ℂ)) := by
  rw [reflected_eq _ _ _ (by simpa using neg_ne_zero.mpr hx),reflected_eq _ _ _ (by simpa using hx),
    Wc_even a x ha,map_mul,Wc_conj a x ha,quotient_conj α x (by linarith) hx]

theorem reflected_conj (a α x : ℝ) (ha : 0<a) (hα : 1/2≤α) :
    reflected a (α-1/2) ((-x:ℝ):ℂ)=conj (reflected a (α-1/2) (x:ℂ)) := by
  have H : (fun x:ℝ=>reflected a (α-1/2) ((-x:ℝ):ℂ)) =ᵐ[(volume:Measure ℝ)]
    (fun x:ℝ=>conj (reflected a (α-1/2) (x:ℂ))) := by
    have H1 : ∀ᵐ x:ℝ,x≠0 := by simp [ae_iff,measure_singleton]
    filter_upwards [H1] with y hy
    exact reflected_conj_away a α y ha hα hy
  have hc := (reflected_smooth a (α-1/2) (by linarith)).continuous
  exact congrFun ((Continuous.ae_eq_iff_eq volume (hc.comp continuous_neg) (continuous_conj.comp hc)).mp H) x

#print axioms Wc_real
#print axioms Wc_even
#print axioms reflected_conj
end HilbertWReal
