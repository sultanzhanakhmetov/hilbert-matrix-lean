import OneSidedPowerMoments

open Filter Set MeasureTheory
open scoped Topology ENNReal
namespace OneSidedExpSummability
open OneSidedOperators OneSidedWeightedKernel OneSidedPowerMoments WeightedConvolution
set_option maxHeartbeats 1000000

noncomputable def coeff (s : ℝ) (n : ℕ) : ℝ := s^(n+1)/((n+1).factorial:ℝ)
noncomputable def mass (a : ℝ) : ℝ := ∫ t,vp a t
noncomputable def moment (a : ℝ) : ℝ := ∫ t,weight (vp a) t

theorem mass_nonneg (a : ℝ) : 0≤mass a := integral_nonneg (vp_nonneg a)

theorem coeff_abs (s : ℝ) (n : ℕ) :
    |coeff s n|=|s|^(n+1)/((n+1).factorial:ℝ) := by
  rw [coeff,abs_div,abs_pow,abs_of_nonneg (by positivity : 0≤((n+1).factorial:ℝ))]

theorem exp_kernel_L1_summable (a s : ℝ) :
    Summable (fun n : ℕ => ∫ t,‖coeff s n*cpow (vp a) n t‖) := by
  have H := (summable_nat_add_iff 1).mpr (Real.summable_pow_div_factorial (|s| * mass a))
  apply H.congr
  intro n
  simp_rw [norm_mul,integral_const_mul,vp_cpow_norm_integral,Real.norm_eq_abs,coeff_abs]
  change (|s| * mass a)^(n+1)/((n+1).factorial:ℝ) = |s|^(n+1)/((n+1).factorial:ℝ)*mass a^(n+1)
  rw [mul_pow]
  ring

theorem weighted_exp_kernel_L1_summable (a s : ℝ) :
    Summable (fun n : ℕ => ∫ t,‖coeff s n*weight (cpow (vp a) n) t‖) := by
  have H := (Real.summable_pow_div_factorial (|s| * mass a)).mul_left (|s| * moment a)
  apply H.congr
  intro n
  simp_rw [norm_mul,integral_const_mul,weight_vp_cpow_norm_integral,Real.norm_eq_abs,coeff_abs]
  change |s| * moment a*((|s| * mass a)^n/(n.factorial:ℝ)) =
    (|s|^(n+1)/((n+1).factorial:ℝ))*(((n:ℝ)+1)*mass a^n*moment a)
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,mul_pow,pow_succ]
  have hn : (n.factorial:ℝ)≠0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hn' : (n:ℝ)+1≠0 := by positivity
  field_simp [hn,hn']
  <;> ring

#print axioms exp_kernel_L1_summable
#print axioms weighted_exp_kernel_L1_summable
end OneSidedExpSummability
