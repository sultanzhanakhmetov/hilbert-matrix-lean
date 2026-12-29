import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Tactic

/-! Direct beta/logistic change of variables for the Fourier transform of
the two-sided hyperbolic power. This avoids calling an unformalized
continuous dual Hahn or Wilson integral. -/

open Set MeasureTheory Complex Filter
open scoped Topology ComplexConjugate
namespace GammaFourier

theorem sigmoid_log_difference (t : ℝ) :
    Real.log (Real.sigmoid t)-Real.log (1-Real.sigmoid t)=t := by
  have H := Real.sigmoid_mul_rexp_neg t
  rw [Real.sigmoid_neg] at H
  rw [← H,Real.log_mul (Real.sigmoid_pos _).ne' (Real.exp_pos _).ne',Real.log_exp]
  ring

theorem sigmoid_product (t : ℝ) :
    Real.sigmoid t*(1-Real.sigmoid t)=((2*Real.cosh (t/2))^2)⁻¹ := by
  have H := Real.sigmoid_mul_rexp_neg t
  rw [Real.sigmoid_neg] at H
  rw [← H,Real.sigmoid_def,Real.cosh_eq]
  have hE : Real.exp (-t)=(Real.exp (-t/2))^2 := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num; ring
  rw [hE,show -(t/2)= -t/2 by ring,show t/2=-(-t/2) by ring,Real.exp_neg]
  have he : (Real.exp (-t/2))≠0 := (Real.exp_pos _).ne'
  field_simp [he]
  <;> ring

theorem sigmoid_log_sum (t : ℝ) :
    Real.log (Real.sigmoid t)+Real.log (1-Real.sigmoid t)=
      -2*Real.log (2*Real.cosh (t/2)) := by
  rw [← Real.log_mul (Real.sigmoid_pos _).ne'
    (sub_pos.mpr (Real.sigmoid_lt_one _)).ne',sigmoid_product,Real.log_inv,Real.log_pow]
  ring

/-- The pointwise substitution in the complex beta integrand. This is
valid for all real b,x,t, not only a positive integration exponent. -/
theorem sigmoid_beta_pointwise (b x t : ℝ) :
    (Real.sigmoid t*(1-Real.sigmoid t)) •
      ((Real.sigmoid t:ℂ)^((b:ℂ)+(x:ℂ)*I-1)*
        (1-(Real.sigmoid t:ℂ))^((b:ℂ)-(x:ℂ)*I-1)) =
      (((2*Real.cosh (t/2):ℝ):ℂ)^(-2*(b:ℂ))) *
        exp (((x*t:ℝ):ℂ)*I) := by
  let p := Real.sigmoid t
  let q := 1-p
  have hp : 0<p := Real.sigmoid_pos _
  have hq : 0<q := sub_pos.mpr (Real.sigmoid_lt_one _)
  have hr : 0<2*Real.cosh (t/2) := by positivity
  change (p*q) • ((p:ℂ)^((b:ℂ)+(x:ℂ)*I-1)*
    (1-(p:ℂ))^((b:ℂ)-(x:ℂ)*I-1)) = _
  rw [show (1-(p:ℂ))=(q:ℂ) by dsimp [q]; push_cast; ring,
    Complex.real_smul,ofReal_mul,
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr hp.ne'),
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr hq.ne'),
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr hr.ne'),
    ← ofReal_log hp.le,← ofReal_log hq.le,← ofReal_log hr.le]
  have hep : (p:ℂ)=exp (Real.log p:ℂ) := by rw [← ofReal_exp,Real.exp_log hp]
  have heq : (q:ℂ)=exp (Real.log q:ℂ) := by rw [← ofReal_exp,Real.exp_log hq]
  rw [hep,heq]
  simp only [← exp_add]
  congr 1
  have H₁ := congrArg (fun r : ℝ => (r:ℂ)) (sigmoid_log_sum t)
  have H₂ := congrArg (fun r : ℝ => (r:ℂ)) (sigmoid_log_difference t)
  push_cast at H₁ H₂ ⊢
  change (Real.log p:ℂ)+(Real.log q:ℂ) =
    -2*(Real.log (2*Real.cosh (t/2)):ℂ) at H₁
  change (Real.log p:ℂ)-(Real.log q:ℂ)=(t:ℂ) at H₂
  linear_combination (b:ℂ)*H₁+(x:ℂ)*I*H₂

/-- A rigorously justified whole-line beta transform. The exponent pair
b±ix is precisely the pair producing the squared Gamma modulus. -/
theorem beta_hyperbolic_transform (b x : ℝ) :
    betaIntegral ((b:ℂ)+(x:ℂ)*I) ((b:ℂ)-(x:ℂ)*I) =
      ∫ t : ℝ, (((2*Real.cosh (t/2):ℝ):ℂ)^(-2*(b:ℂ))) *
        exp (((x*t:ℝ):ℂ)*I) := by
  let f : ℝ → ℂ := fun u =>
    (u:ℂ)^((b:ℂ)+(x:ℂ)*I-1)*(1-(u:ℂ))^((b:ℂ)-(x:ℂ)*I-1)
  have H := integral_image_eq_integral_deriv_smul_of_monotoneOn
    (s:=Set.univ) (f:=Real.sigmoid) (f':=fun t => Real.sigmoid t*(1-Real.sigmoid t))
    MeasurableSet.univ (fun t ht => (Real.hasDerivAt_sigmoid t).hasDerivWithinAt)
    (Real.sigmoid_strictMono.monotone.monotoneOn Set.univ) f
  rw [Set.image_univ,Real.range_sigmoid,setIntegral_univ] at H
  unfold betaIntegral
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),integral_Ioc_eq_integral_Ioo]
  change (∫ u in Ioo (0:ℝ) 1, f u) = _
  rw [H]
  apply integral_congr_ae
  filter_upwards with t
  exact sigmoid_beta_pointwise b x t

/-- Gamma norm squared is the positive factor of the beta Fourier transform. -/
theorem gamma_product_transform (b x : ℝ) (hb : 0<b) :
    ((‖Gamma ((b:ℂ)+(x:ℂ)*I)‖^2:ℝ):ℂ) =
      Gamma ((2*b:ℝ):ℂ) *
        ∫ t : ℝ, (((2*Real.cosh (t/2):ℝ):ℂ)^(-2*(b:ℂ))) *
          exp (((x*t:ℝ):ℂ)*I) := by
  let u : ℂ := (b:ℂ)+(x:ℂ)*I
  let v : ℂ := (b:ℂ)-(x:ℂ)*I
  have hv : v=conj u := by dsimp [u,v]; simp [map_add,map_mul,conj_I]; ring
  have hu : 0<u.re := by simpa [u] using hb
  have hvp : 0<v.re := by simpa [v] using hb
  have H := Gamma_mul_Gamma_eq_betaIntegral hu hvp
  have hs : u+v=((2*b:ℝ):ℂ) := by dsimp [u,v]; push_cast; ring
  rw [hs, show betaIntegral u v = _ by exact beta_hyperbolic_transform b x,hv,Gamma_conj] at H
  change ((‖Gamma u‖^2:ℝ):ℂ)=_
  rw [Complex.sq_norm]
  rw [← H]
  apply Complex.ext <;> simp [Complex.normSq_apply, pow_two] <;> ring

#print axioms sigmoid_log_difference
#print axioms sigmoid_product
#print axioms sigmoid_log_sum
#print axioms sigmoid_beta_pointwise
#print axioms beta_hyperbolic_transform
#print axioms gamma_product_transform

end GammaFourier
