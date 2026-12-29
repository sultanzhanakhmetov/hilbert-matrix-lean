import GammaFourier
import DualHahnMass

open Set MeasureTheory Complex Filter
open scoped Topology ComplexConjugate
namespace ReferenceTiltedFourier
open GammaFourier
set_option maxHeartbeats 1000000

/-- Logistic substitution with a genuinely complex tilt, not just a
purely imaginary Fourier parameter. -/
theorem sigmoid_tilted_pointwise (a : ℂ) (t : ℝ) :
    (Real.sigmoid t*(1-Real.sigmoid t)) •
      ((Real.sigmoid t:ℂ)^((1/2:ℂ)+a-1)*
        (1-(Real.sigmoid t:ℂ))^((1/2:ℂ)-a-1)) =
      (((2*Real.cosh (t/2):ℝ):ℂ))⁻¹ * exp (a*(t:ℂ)) := by
  let p := Real.sigmoid t
  let q := 1-p
  have hp : 0<p := Real.sigmoid_pos _
  have hq : 0<q := sub_pos.mpr (Real.sigmoid_lt_one _)
  have hr : 0<2*Real.cosh (t/2) := by positivity
  change (p*q) • ((p:ℂ)^((1/2:ℂ)+a-1)*(1-(p:ℂ))^((1/2:ℂ)-a-1))=_
  rw [show (1-(p:ℂ))=(q:ℂ) by dsimp [q]; push_cast; ring,
    Complex.real_smul,ofReal_mul,
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr hp.ne'),
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr hq.ne'),
    ← ofReal_log hp.le,← ofReal_log hq.le]
  have hep : (p:ℂ)=exp (Real.log p:ℂ) := by rw [← ofReal_exp,Real.exp_log hp]
  have heq : (q:ℂ)=exp (Real.log q:ℂ) := by rw [← ofReal_exp,Real.exp_log hq]
  have her : (((2*Real.cosh (t/2):ℝ):ℂ))=exp (Real.log (2*Real.cosh (t/2)):ℂ) := by
    rw [← ofReal_exp,Real.exp_log hr]
  rw [hep,heq,her,← exp_neg]
  simp only [← exp_add]
  congr 1
  have H₁ := congrArg (fun r : ℝ => (r:ℂ)) (sigmoid_log_sum t)
  have H₂ := congrArg (fun r : ℝ => (r:ℂ)) (sigmoid_log_difference t)
  push_cast at H₁ H₂
  change (Real.log p:ℂ)+(Real.log q:ℂ)=-2*(Real.log (2*Real.cosh (t/2)):ℂ) at H₁
  change (Real.log p:ℂ)-(Real.log q:ℂ)=(t:ℂ) at H₂
  linear_combination (1/2:ℂ)*H₁+a*H₂

theorem beta_tilted_transform (a : ℂ) :
    betaIntegral ((1/2:ℂ)+a) ((1/2:ℂ)-a) =
      ∫ t : ℝ, (((2*Real.cosh (t/2):ℝ):ℂ))⁻¹ * exp (a*(t:ℂ)) := by
  let f : ℝ → ℂ := fun u =>
    (u:ℂ)^((1/2:ℂ)+a-1)*(1-(u:ℂ))^((1/2:ℂ)-a-1)
  have H := integral_image_eq_integral_deriv_smul_of_monotoneOn
    (s:=Set.univ) (f:=Real.sigmoid) (f':=fun t => Real.sigmoid t*(1-Real.sigmoid t))
    MeasurableSet.univ (fun t ht => (Real.hasDerivAt_sigmoid t).hasDerivWithinAt)
    (Real.sigmoid_strictMono.monotone.monotoneOn Set.univ) f
  rw [Set.image_univ,Real.range_sigmoid,setIntegral_univ] at H
  unfold betaIntegral
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),integral_Ioc_eq_integral_Ioo]
  change (∫ u in Ioo (0:ℝ) 1, f u)=_
  rw [H]
  apply integral_congr_ae
  filter_upwards with t
  exact sigmoid_tilted_pointwise a t

/-- The exact hyperbolic Fourier–Laplace transform on its entire
convergence strip. -/
theorem tilted_kernel (a : ℂ) (ha : |a.re|<1/2) :
    (∫ t : ℝ, (((2*Real.cosh (t/2):ℝ):ℂ))⁻¹ * exp (a*(t:ℂ))) =
      (Real.pi:ℂ)/cos ((Real.pi:ℂ)*a) := by
  have ha' := abs_lt.mp ha
  have h1 : 0<((1/2:ℂ)+a).re := by simp; linarith [ha'.1]
  have h2 : 0<((1/2:ℂ)-a).re := by simp; linarith [ha'.2]
  have H := Gamma_mul_Gamma_eq_betaIntegral h1 h2
  rw [show (1/2:ℂ)+a+(1/2-a)=1 by ring,Gamma_one,one_mul,beta_tilted_transform] at H
  have R := Gamma_mul_Gamma_one_sub ((1/2:ℂ)+a)
  rw [show 1-(1/2+a)=(1/2:ℂ)-a by ring,
    show (Real.pi:ℂ)*(1/2+a)=(Real.pi:ℂ)*a+(Real.pi:ℂ)/2 by ring,Complex.sin_add_pi_div_two] at R
  exact H.symm.trans R

theorem tilted_sech (a : ℂ) (ha : |a.re|<1/2) :
    (∫ x : ℝ, exp (a*((2*Real.pi*x:ℝ):ℂ))/(Real.cosh (Real.pi*x):ℂ)) =
      (cos ((Real.pi:ℂ)*a))⁻¹ := by
  let F := fun t : ℝ => (((2*Real.cosh (t/2):ℝ):ℂ))⁻¹ * exp (a*(t:ℂ))
  have E : (fun x : ℝ => exp (a*((2*Real.pi*x:ℝ):ℂ))/(Real.cosh (Real.pi*x):ℂ)) =
      fun x : ℝ => (2:ℝ) • F ((2*Real.pi)*x) := by
    funext x
    unfold F
    rw [show 2*Real.pi*x/2=Real.pi*x by ring,Complex.real_smul]
    push_cast
    field_simp [show (Real.cosh (Real.pi*x):ℂ)≠0 by exact ofReal_ne_zero.mpr (Real.cosh_pos _).ne']
    <;> ring
  rw [E,integral_smul,Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr (by positivity : 0<2*Real.pi))]
  rw [show (∫ t : ℝ, F t) = _ from tilted_kernel a ha]
  rw [smul_smul,show (2:ℝ)*(2*Real.pi)⁻¹=Real.pi⁻¹ by field_simp]
  rw [Complex.real_smul,ofReal_inv,div_eq_mul_inv,← mul_assoc,
    inv_mul_cancel₀ (ofReal_ne_zero.mpr Real.pi_ne_zero),one_mul]

#print axioms sigmoid_tilted_pointwise
#print axioms tilted_kernel
#print axioms tilted_sech
end ReferenceTiltedFourier
