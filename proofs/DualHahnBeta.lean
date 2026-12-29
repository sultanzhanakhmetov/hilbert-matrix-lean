import DualHahnCore
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

open MeasureTheory Set Filter Finset
open scoped Topology
namespace DualHahnBeta
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048

noncomputable def weight (a b t : ℝ) : ℝ := t^(a-1)*(1-t)^(b-1)
noncomputable def beta (a b : ℝ) : ℝ := Real.Gamma a * Real.Gamma b / Real.Gamma (a+b)

theorem beta_pos {a b : ℝ} (ha : 0<a) (hb : 0<b) : 0<beta a b := by
  unfold beta
  exact div_pos (mul_pos (Real.Gamma_pos_of_pos ha) (Real.Gamma_pos_of_pos hb))
    (Real.Gamma_pos_of_pos (add_pos ha hb))

theorem weight_complex (a b : ℝ) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    (weight a b t : ℂ) =
      (t:ℂ)^((a:ℂ)-1)*(1-(t:ℂ))^((b:ℂ)-1) := by
  unfold weight
  push_cast
  rw [Complex.ofReal_cpow (by linarith [ht.1]), Complex.ofReal_cpow (by linarith [ht.2])]
  push_cast
  rfl

theorem weight_measurable (a b : ℝ) : Measurable (weight a b) := by
  unfold weight
  fun_prop

theorem weight_pos (a b : ℝ) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : 0<weight a b t := by
  unfold weight
  exact mul_pos (Real.rpow_pos_of_pos ht.1 _) (Real.rpow_pos_of_pos (sub_pos.mpr ht.2) _)

theorem weight_integrable (a b : ℝ) (ha : 0<a) (hb : 0<b) :
    IntegrableOn (weight a b) (Ioo (0:ℝ) 1) := by
  have H := Complex.betaIntegral_convergent (u:=(a:ℂ)) (v:=(b:ℂ)) (by simpa) (by simpa)
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0:ℝ)≤1)] at H
  have HR := H.re
  refine HR.congr ?_
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t ht
  rw [← weight_complex a b ht]
  rfl

theorem weight_integral (a b : ℝ) (ha : 0<a) (hb : 0<b) :
    (∫ t in Ioo (0:ℝ) 1, weight a b t)=beta a b := by
  have H := Complex.betaIntegral_eq_Gamma_mul_div (a:ℂ) (b:ℂ) (by simpa) (by simpa)
  rw [Complex.betaIntegral,intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),
    integral_Ioc_eq_integral_Ioo] at H
  have E : (∫ t in Ioo (0:ℝ) 1, (weight a b t : ℂ)) =
      ∫ t in Ioo (0:ℝ) 1, (t:ℂ)^((a:ℂ)-1)*(1-(t:ℂ))^((b:ℂ)-1) :=
    setIntegral_congr_fun measurableSet_Ioo (fun t ht => weight_complex a b ht)
  rw [← E,integral_complex_ofReal] at H
  unfold beta
  rw [← Complex.ofReal_add,Complex.Gamma_ofReal,Complex.Gamma_ofReal,Complex.Gamma_ofReal] at H
  exact_mod_cast H

theorem beta_step (a b : ℝ) (ha : 0<a) (hb : 0<b) :
    beta (a+1) b = (a/(a+b))*beta a b := by
  unfold beta
  rw [show a+1+b=a+b+1 by ring,Real.Gamma_add_one ha.ne',
    Real.Gamma_add_one (ne_of_gt (add_pos ha hb))]
  field_simp [ne_of_gt (Real.Gamma_pos_of_pos (add_pos ha hb)),ne_of_gt (add_pos ha hb)]

theorem beta_symm (a b : ℝ) : beta a b=beta b a := by
  unfold beta
  rw [mul_comm,add_comm]

theorem beta_step_right (a b : ℝ) (ha : 0<a) (hb : 0<b) :
    beta a (b+1) = (b/(a+b))*beta a b := by
  rw [beta_symm a (b+1),beta_step b a hb ha,beta_symm b a,add_comm b a]

theorem moment_weight_eq (a b : ℝ) (k : ℕ) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    t^k*weight a b t=weight (a+k) b t := by
  unfold weight
  rw [show a+(k:ℝ)-1=(k:ℝ)+(a-1) by ring,Real.rpow_add ht.1,Real.rpow_natCast]
  ring

theorem weight_moment_integrable (a b : ℝ) (ha : 0<a) (hb : 0<b) (k : ℕ) :
    IntegrableOn (fun t => t^k*weight a b t) (Ioo (0:ℝ) 1) := by
  refine (weight_integrable (a+k) b (by positivity) hb).congr ?_
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t ht
  exact (moment_weight_eq a b k ht).symm

theorem weight_moment (a b : ℝ) (ha : 0<a) (hb : 0<b) (k : ℕ) :
    (∫ t in Ioo (0:ℝ) 1, t^k*weight a b t)=beta (a+k) b := by
  rw [setIntegral_congr_fun measurableSet_Ioo (fun t ht => moment_weight_eq a b k ht),
    weight_integral _ _ (by positivity) hb]

/-- The terminating dual Hahn basis at imaginary argument is the product
of two beta moments. Parameters a,c satisfy a+c=1. -/
theorem basis_beta (a c α : ℝ) (ha : 0<a) (hc : 0<c) (hα : a<α)
    (hac : a+c=1) (k : ℕ) :
    DualHahnCore.basis α (-(c-1/2)^2) k =
      (beta (a+k) (α-a)/beta a (α-a))*(beta (c+k) a/beta c a) := by
  have hb : 0<α-a := sub_pos.mpr hα
  induction k with
  | zero =>
    simp [DualHahnCore.basis,(beta_pos ha hb).ne',(beta_pos hc ha).ne']
  | succ k ih =>
    rw [DualHahnCore.basis,ih]
    push_cast
    rw [show a+((k:ℝ)+1)=(a+k)+1 by ring,
      show c+((k:ℝ)+1)=(c+k)+1 by ring,
      beta_step _ _ (by positivity) hb,beta_step _ _ (by positivity) ha]
    have E : -(c-1/2)^2+((k:ℝ)+1/2)^2=(a+k)*(c+k) := by nlinarith [hac]
    rw [E,show a+(k:ℝ)+(α-a)=α+k by ring,show c+(k:ℝ)+a=(k:ℝ)+1 by linarith]
    field_simp [(beta_pos ha hb).ne',(beta_pos hc ha).ne',
      show (k:ℝ)+1≠0 by positivity,show α+(k:ℝ)≠0 by linarith]
    <;> ring


/-- A finite binomial transform, written in a form suitable for integration. -/
theorem binomial_kernel (n : ℕ) (t u : ℝ) :
    (1-t*u)^n=∑ k ∈ range (n+1), (DualHahnCore.coeff n k*t^k)*u^k := by
  rw [show 1-t*u=-(t*u)+1 by ring,add_pow]
  apply Finset.sum_congr rfl
  intro k _
  rw [neg_pow,mul_pow,one_pow,mul_one]
  unfold DualHahnCore.coeff
  ring

noncomputable def kernel (c a : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ∫ u in Ioo (0:ℝ) 1, (1-t*u)^n*weight c a u

theorem kernel_sum (c a : ℝ) (hc : 0<c) (ha : 0<a) (n : ℕ) (t : ℝ) :
    kernel c a n t=∑ k ∈ range (n+1), (DualHahnCore.coeff n k*t^k)*beta (c+k) a := by
  unfold kernel
  simp_rw [binomial_kernel,Finset.sum_mul]
  have E (k : ℕ) (u : ℝ) : ((DualHahnCore.coeff n k*t^k)*u^k)*weight c a u =
      (DualHahnCore.coeff n k*t^k)*(u^k*weight c a u) := by ring
  simp_rw [E]
  rw [integral_finset_sum]
  · apply Finset.sum_congr rfl
    intro k _
    rw [integral_const_mul,weight_moment c a hc ha k]
  · intro k _
    exact (weight_moment_integrable c a hc ha k).const_mul _

theorem kernel_measurable (c a : ℝ) (hc : 0<c) (ha : 0<a) (n : ℕ) :
    Measurable (kernel c a n) := by
  change Measurable (fun t => kernel c a n t)
  simp_rw [kernel_sum c a hc ha n]
  fun_prop

theorem kernel_integrable (c a : ℝ) (hc : 0<c) (ha : 0<a) (n : ℕ) (t : ℝ) :
    IntegrableOn (fun u => (1-t*u)^n*weight c a u) (Ioo (0:ℝ) 1) := by
  simp_rw [binomial_kernel,Finset.sum_mul]
  have E (k : ℕ) (u : ℝ) : ((DualHahnCore.coeff n k*t^k)*u^k)*weight c a u =
      (DualHahnCore.coeff n k*t^k)*(u^k*weight c a u) := by ring
  simp_rw [E]
  apply integrable_finset_sum
  intro k _
  exact (weight_moment_integrable c a hc ha k).const_mul _

theorem kernel_nonneg (c a : ℝ) (n : ℕ) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    0≤kernel c a n t := by
  apply setIntegral_nonneg measurableSet_Ioo
  intro u hu
  have H : 0≤1-t*u := by nlinarith [mul_le_mul_of_nonneg_left hu.2.le ht.1.le,ht.2]
  exact mul_nonneg (pow_nonneg H _) (weight_pos c a hu).le

theorem kernel_le (c a : ℝ) (hc : 0<c) (ha : 0<a) (n : ℕ) {t : ℝ}
    (ht : t ∈ Ioo (0:ℝ) 1) : kernel c a n t≤beta c a := by
  rw [← weight_integral c a hc ha]
  unfold kernel
  apply setIntegral_mono_on (kernel_integrable c a hc ha n t) (weight_integrable c a hc ha) measurableSet_Ioo
  intro u hu
  have H : 0≤1-t*u := by nlinarith [mul_le_mul_of_nonneg_left hu.2.le ht.1.le,ht.2]
  have H' : 1-t*u≤1 := by nlinarith [mul_nonneg ht.1.le hu.1.le]
  simpa only [one_pow,one_mul] using mul_le_mul_of_nonneg_right (pow_le_pow_left₀ H H' n) (weight_pos c a hu).le

noncomputable def doubleIntegral (a b c : ℝ) (n : ℕ) : ℝ :=
  ∫ t in Ioo (0:ℝ) 1, kernel c a n t*weight a b t

theorem double_integrable (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (n : ℕ) :
    IntegrableOn (fun t => kernel c a n t*weight a b t) (Ioo (0:ℝ) 1) := by
  simp_rw [kernel_sum c a hc ha n,Finset.sum_mul]
  apply integrable_finset_sum
  intro k _
  have H := (weight_moment_integrable a b ha hb k).const_mul
    (DualHahnCore.coeff n k * beta (c+k) a)
  convert H using 1
  ext t
  ring

theorem double_sum (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (n : ℕ) :
    doubleIntegral a b c n=∑ k ∈ range (n+1),
      DualHahnCore.coeff n k*beta (a+k) b*beta (c+k) a := by
  unfold doubleIntegral
  simp_rw [kernel_sum c a hc ha n,Finset.sum_mul]
  rw [integral_finset_sum]
  · apply Finset.sum_congr rfl
    intro k _
    have E (t : ℝ) : ((DualHahnCore.coeff n k*t^k)*beta (c+k) a)*weight a b t =
        (DualHahnCore.coeff n k*beta (c+k) a)*(t^k*weight a b t) := by ring
    simp_rw [E,integral_const_mul,weight_moment a b ha hb k]
    ring
  · intro k _
    have H := (weight_moment_integrable a b ha hb k).const_mul
      (DualHahnCore.coeff n k * beta (c+k) a)
    convert H using 1
    ext t
    ring

/-- Positive beta-integral representation, avoiding analytic continuation
of the hypergeometric generating function for imaginary frequencies. -/
theorem q_beta (a c α : ℝ) (ha : 0<a) (hc : 0<c) (hα : a<α) (hac : a+c=1) (n : ℕ) :
    DualHahnCore.q α (-(c-1/2)^2) n =
      doubleIntegral a (α-a) c n/(beta a (α-a)*beta c a) := by
  have hb : 0<α-a := by linarith
  rw [double_sum a (α-a) c ha hb hc n,Finset.sum_div]
  unfold DualHahnCore.q
  apply Finset.sum_congr rfl
  intro k _
  rw [basis_beta a c α ha hc hα hac k]
  ring

#print axioms binomial_kernel
#print axioms kernel_integrable
#print axioms double_integrable
#print axioms q_beta
#print axioms weight_integrable
#print axioms weight_integral
#print axioms beta_step
#print axioms weight_moment
#print axioms basis_beta
end DualHahnBeta
