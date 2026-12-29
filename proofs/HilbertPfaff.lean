import HilbertEulerHypergeom
import LocalBinomialTransform

open Filter Set Complex MeasureTheory
open scoped Topology
namespace HilbertPfaff
open HilbertPochhammer HilbertBetaMoments HilbertBinomialPower HilbertEulerHypergeom
set_option maxHeartbeats 1000000

theorem beta_ne_zero (t v : ℂ) (ht : 0<t.re) (hv : 0<v.re) :
    betaIntegral t v≠0 := by
  rw [betaIntegral_eq_Gamma_mul_div _ _ ht hv]
  exact div_ne_zero (mul_ne_zero (Gamma_ne_zero_of_re_pos ht) (Gamma_ne_zero_of_re_pos hv))
    (Gamma_ne_zero_of_re_pos (by simp; linarith))

theorem powF_pfaff (s : ℂ) (z x : ℝ) (hz : 0≤z) (hz1 : z<1) (hx : x∈Ioo (0:ℝ) 1) :
    powF s (((-z/(1-z):ℝ):ℂ)*((1-x:ℝ):ℂ)) =
      ((1-z:ℝ):ℂ)^s*powF s ((z:ℂ)*(x:ℂ)) := by
  have hd : 0<1-z := by linarith
  have hp : 0<1-z*x := by nlinarith [mul_le_mul_of_nonneg_left hx.2.le hz]
  have HE : 1-(-z/(1-z))*(1-x)=(1-z*x)/(1-z) := by field_simp; ring
  unfold powF
  have H : 1-((-z/(1-z):ℝ):ℂ)*((1-x:ℝ):ℂ)=(((1-z*x)/(1-z):ℝ):ℂ) := by
    exact_mod_cast HE
  rw [H,div_eq_mul_inv,ofReal_mul,mul_cpow_ofReal_nonneg hp.le (inv_nonneg.mpr hd.le)]
  have Hinv : (((1-z)⁻¹:ℝ):ℂ)^(-s)=((1-z:ℝ):ℂ)^s := by
    rw [Complex.ofReal_inv,Complex.inv_cpow]
    · rw [cpow_neg,inv_inv]
    · rw [arg_ofReal_of_nonneg hd.le]; exact Real.pi_ne_zero.symm
  rw [Hinv]
  push_cast
  ring

theorem betaWeight_flip (t v : ℂ) (x : ℝ) :
    betaWeight t v (1-x)=betaWeight v t x := by
  unfold betaWeight
  push_cast
  rw [sub_sub_cancel]
  ring

theorem flip_Ioo_integral (f : ℝ→ℂ) :
    (∫ x in Ioo (0:ℝ) 1,f x)=(∫ x in Ioo (0:ℝ) 1,f (1-x)) := by
  have H := intervalIntegral.integral_comp_sub_left (a:=(0:ℝ)) (b:=1) f (1:ℝ)
  simp only [sub_self,sub_zero] at H
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),
    intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),
    integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo] at H
  exact H.symm

/-- Pfaff's transformation on a real interval, proved by the Euler integral
and the substitution u to 1-u. -/
theorem pfaff_real (s t v : ℂ) (hs : 0<s.re) (ht : 0<t.re) (hv : 0<v.re)
    (z : ℝ) (hz : 0≤z) (hz1 : z<1/2) :
    ordinaryHypergeometric s t (t+v) ((-z/(1-z):ℝ):ℂ)=
      ((1-z:ℝ):ℂ)^s*ordinaryHypergeometric s v (t+v) (z:ℂ) := by
  have hd : 0<1-z := by linarith
  have hzC : ‖(z:ℂ)‖<1 := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hz]; linarith
  have hwC : ‖((-z/(1-z):ℝ):ℂ)‖<1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos hd,abs_neg,abs_of_nonneg hz]
    exact (div_lt_one hd).2 (by linarith)
  have H := euler_hypergeom s t v ((-z/(1-z):ℝ):ℂ) hs ht hv hwC
  rw [flip_Ioo_integral] at H
  have E : (∫ x in Ioo (0:ℝ) 1,powF s (((-z/(1-z):ℝ):ℂ)*↑(1-x))*betaWeight t v (1-x))=
    ((1-z:ℝ):ℂ)^s*(∫ x in Ioo (0:ℝ) 1,powF s ((z:ℂ)*x)*betaWeight v t x) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro x hx
    dsimp
    rw [powF_pfaff s z x hz (by linarith) hx,betaWeight_flip]
    ring
  rw [E,← euler_hypergeom s v t (z:ℂ) hs hv ht hzC,betaIntegral_symm t v,add_comm v t] at H
  apply mul_left_cancel₀ (beta_ne_zero t v ht hv)
  linear_combination H

theorem local_q_generating_pfaff (α x z : ℝ) (ha : 1/2<α) (hz : 0≤z)
    (hzK : (1+HilbertGeneratingBasis.boundK x)*z<1) :
    (∑' n : ℕ,(DualHahnCore.q α (x^2) n:ℂ)*(z:ℂ)^n)=
      ((1-z:ℝ):ℂ)^(-1/2+(x:ℂ)*I)*
      ordinaryHypergeometric (1/2+(x:ℂ)*I) ((α-1/2:ℝ)+((x:ℂ)*I)) (α:ℂ) (z:ℂ) := by
  have hzK' : (1+HilbertGeneratingBasis.boundK x)*‖(z:ℂ)‖<1 := by
    simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hz] using hzK
  have hz1 : z<1/2 := by
    unfold HilbertGeneratingBasis.boundK at hzK
    nlinarith [mul_nonneg (sq_nonneg x) hz]
  rw [LocalBinomialTransform.local_q_generating α x (le_of_lt ha) z hzK']
  let s : ℂ := 1/2+(x:ℂ)*I
  let t : ℂ := 1/2-(x:ℂ)*I
  let v : ℂ := ((α-1/2:ℝ):ℂ)+(x:ℂ)*I
  have hs : 0<s.re := by simp [s]
  have ht : 0<t.re := by simp [t]
  have hv : 0<v.re := by simp [v]; linarith
  have htv : t+v=(α:ℂ) := by dsimp [s,t,v]; push_cast; ring
  have H := pfaff_real s t v hs ht hv z hz hz1
  rw [htv] at H
  change (1-(z:ℂ))⁻¹*ordinaryHypergeometric s t (α:ℂ) (-(z:ℂ)/(1-(z:ℂ))) =
    (((1-z:ℝ):ℂ)^(-1/2+(x:ℂ)*I))*ordinaryHypergeometric s v (α:ℂ) (z:ℂ)
  push_cast at H
  rw [H]
  have hzc : 1-(z:ℂ)≠0 := by intro E; have H := congrArg Complex.re E; simp at H; linarith
  rw [← cpow_neg_one,← mul_assoc,← cpow_add _ _ hzc]
  rw [show (-1:ℂ)+s=-1/2+(x:ℂ)*I by dsimp [s]; ring]
  push_cast
  rfl

#print axioms beta_ne_zero
#print axioms powF_pfaff
#print axioms pfaff_real
#print axioms local_q_generating_pfaff
end HilbertPfaff
