import ReferenceGenerating
import Mathlib.Analysis.SpecificLimits.Normed

open ReferencePollaczek ReferenceGenerating
namespace ReferenceSeries
set_option maxHeartbeats 1000000

theorem p_series_summable (x z : ℝ) (h : (2*|x|+2)*|z|<1) :
    Summable (fun n => p x n*z^n) := by
  apply Summable.of_norm_bounded (summable_geometric_of_lt_one (by positivity : 0≤(2*|x|+2)*|z|) h)
  intro n
  rw [Real.norm_eq_abs,abs_mul,abs_pow,mul_pow]
  exact mul_le_mul_of_nonneg_right (p_growth x n) (pow_nonneg (abs_nonneg z) n)

theorem p_derivative_summable (x z : ℝ) (h : (2*|x|+2)*|z|<1) :
    Summable (fun n : ℕ => ((n:ℝ)+1)*p x (n+1)*z^n) := by
  let M := 2*|x|+2
  let r := M*|z|
  have hr0 : 0≤r := by unfold r M; positivity
  have hr : ‖r‖<1 := by rwa [Real.norm_eq_abs,abs_of_nonneg hr0]
  have A : Summable (fun n : ℕ => ((n:ℝ)+1)*r^n) := by
    have H := summable_pow_mul_geometric_of_norm_lt_one 1 hr
    have H' := summable_geometric_of_lt_one hr0 h
    convert H.add H' using 1
    funext n
    simp only [pow_one]
    ring
  apply Summable.of_norm_bounded (A.mul_left M)
  intro n
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (by positivity : 0≤(n:ℝ)+1),abs_pow]
  have H := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (p_growth x (n+1)) (by positivity : 0≤(n:ℝ)+1))
    (pow_nonneg (abs_nonneg z) n)
  change _≤M*(((n:ℝ)+1)*r^n)
  refine H.trans_eq ?_
  change ((n:ℝ)+1)*M^(n+1)*|z|^n=_
  rw [pow_succ,show r=M*|z| by rfl,mul_pow]
  ring

noncomputable def S (x z : ℝ) := ∑' n : ℕ, p x n*z^n
noncomputable def D (x z : ℝ) := ∑' n : ℕ, ((n:ℝ)+1)*p x (n+1)*z^n

theorem shifted_summable (x z : ℝ) (h : (2*|x|+2)*|z|<1) :
    Summable (fun n : ℕ => p x (n+1)*z^n) := by
  let M := 2*|x|+2
  have hs := (summable_geometric_of_lt_one (show 0≤M*|z| by unfold M; positivity) h).mul_left M
  apply Summable.of_norm_bounded hs
  intro n
  rw [Real.norm_eq_abs,abs_mul,abs_pow,mul_pow]
  have H := mul_le_mul_of_nonneg_right (p_growth x (n+1)) (pow_nonneg (abs_nonneg z) n)
  change _≤M*(M^n*|z|^n)
  refine H.trans_eq ?_
  change M^(n+1)*|z|^n=_
  rw [pow_succ]
  ring

theorem S_split (x z : ℝ) (h : (2*|x|+2)*|z|<1) :
    S x z=1+z*(∑' n : ℕ, p x (n+1)*z^n) := by
  unfold S
  rw [(p_series_summable x z h).tsum_eq_zero_add,← tsum_mul_left]
  simp only [p, pow_zero,mul_one]
  congr 1
  apply tsum_congr
  intro n
  rw [pow_succ]
  ring

theorem moment_series_summable (x z : ℝ) (h : (2*|x|+2)*|z|<1) :
    Summable (fun n : ℕ => (n:ℝ)*p x n*z^n) := by
  rw [← summable_nat_add_iff 1]
  have H := (p_derivative_summable x z h).mul_right z
  apply H.congr
  intro n
  push_cast
  rw [pow_succ]
  ring

theorem moment_series (x z : ℝ) (h : (2*|x|+2)*|z|<1) :
    (∑' n : ℕ, (n:ℝ)*p x n*z^n)=z*D x z := by
  rw [(moment_series_summable x z h).tsum_eq_zero_add]
  simp only [Nat.cast_zero,zero_mul,zero_add]
  unfold D
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  push_cast
  rw [pow_succ]
  ring

/-- Algebraic differential equation for the absolutely convergent sums;
termwise differentiation will identify D with the derivative of S. -/
theorem series_ode (x z : ℝ) (h : (2*|x|+2)*|z|<1) :
    (1+z^2)*D x z=(2*x-z)*S x z := by
  have HS := p_series_summable x z h
  have HD := p_derivative_summable x z h
  have HQ := shifted_summable x z h
  have HM := moment_series_summable x z h
  have Hsum : Summable (fun n : ℕ => ((n:ℝ)+1)*p x n*z^n) := by
    apply (HM.add HS).congr
    intro n
    ring
  have E : (∑' n : ℕ, ((n:ℝ)+1)*p x n*z^n)=z*D x z+S x z := by
    have H := HM.tsum_add HS
    rw [moment_series x z h] at H
    unfold S
    rw [← H]
    apply tsum_congr
    intro n
    ring
  have Hsplit : D x z=2*x+z*((2*x)*(∑' n : ℕ, p x (n+1)*z^n)-
      (∑' n : ℕ, ((n:ℝ)+1)*p x n*z^n)) := by
    unfold D
    rw [HD.tsum_eq_zero_add]
    simp only [Nat.cast_zero,zero_add,one_mul,pow_zero,mul_one,show p x 1=2*x by rfl]
    rw [← tsum_mul_left (a:=2*x) (f:=fun n : ℕ => p x (n+1)*z^n),← (HQ.mul_left (2*x)).tsum_sub Hsum,← tsum_mul_left]
    congr 1
    apply tsum_congr
    intro n
    have R := p_recurrence x n
    push_cast
    rw [pow_succ]
    linear_combination -z^(n+1)*R
  rw [E] at Hsplit
  have H := S_split x z h
  linear_combination Hsplit-(2*x)*H

#print axioms p_series_summable
#print axioms p_derivative_summable
#print axioms shifted_summable
#print axioms series_ode
end ReferenceSeries
