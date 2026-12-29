import ReferenceSeries
import Mathlib.Analysis.Calculus.SmoothSeries

open ReferencePollaczek ReferenceGenerating ReferenceSeries
open Set Filter
open scoped Topology
namespace ReferenceGlobalSeries
set_option maxHeartbeats 1000000

/-- For fixed x the recurrence coefficients have polynomial, not merely
geometric, growth. Consequently their generating series converges
throughout the open unit disk. -/
theorem p_polynomial_bound (x : ℝ) (k : ℕ) (hk : 2*|x|≤(k:ℝ)) (n : ℕ) :
    |p x n|≤((n:ℝ)+1)^k := by
  induction n using Nat.twoStepInduction with
  | zero => simp [p]
  | one =>
    rw [p,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    have H := one_add_mul_le_pow (a:=(1:ℝ)) (by norm_num) k
    norm_num at H ⊢
    linarith
  | more n h0 h1 =>
    let M := (n:ℝ)+2
    have hM : 0<M := by unfold M; positivity
    have hM' : (n:ℝ)+1≤M := by unfold M; linarith
    have h1' : |p x (n+1)|≤M^k := by push_cast at h1; convert h1 using 1 <;> unfold M <;> ring
    have h0' : |p x n|≤M^k := h0.trans (pow_le_pow_left₀ (by positivity) hM' k)
    rw [p,abs_div,abs_of_nonneg (by positivity : 0≤(n:ℝ)+2)]
    have Habs : |2*x*p x (n+1)-((n:ℝ)+1)*p x n|≤
        |2*x*p x (n+1)|+|((n:ℝ)+1)*p x n| := by
      simpa using abs_sub_le (2*x*p x (n+1)) 0 (((n:ℝ)+1)*p x n)
    rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2),
      abs_of_nonneg (by positivity : 0≤(n:ℝ)+1)] at Habs
    have HB := add_le_add (mul_le_mul_of_nonneg_left h1' (by positivity : 0≤2*|x|))
      (mul_le_mul_of_nonneg_left h0' (by positivity : 0≤(n:ℝ)+1))
    have HC : |2*x*p x (n+1)-((n:ℝ)+1)*p x n| ≤ (M+(k:ℝ))*M^k := by
      refine Habs.trans (HB.trans ?_)
      rw [← add_mul]
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hM.le _)
      unfold M
      linarith
    have HD := div_le_div_of_nonneg_right HC hM.le
    change _ / M ≤ _
    refine HD.trans ?_
    have Hb := one_add_mul_le_pow (a:=1/M) (show -2≤1/M by linarith [show 0≤1/M by positivity]) k
    have HE : (M+(k:ℝ))*M^k/M=(1+(k:ℝ)*(1/M))*M^k := by
      field_simp [hM.ne']
      <;> ring
    rw [HE]
    have HH := mul_le_mul_of_nonneg_right Hb (pow_nonneg hM.le k)
    refine HH.trans_eq ?_
    rw [← mul_pow]
    congr 1
    unfold M
    push_cast
    field_simp
    <;> ring

theorem p_poly_summable (x z : ℝ) (hz : |z|<1) : Summable (fun n : ℕ => p x n*z^n) := by
  obtain ⟨k,hk⟩ := exists_nat_ge (2*|x|)
  have hr : ‖|z|‖<1 := by simpa only [Real.norm_eq_abs,abs_abs] using hz
  have H := summable_pow_mul_geometric_of_norm_lt_one k hr
  have H' := H.comp_injective Nat.succ_injective
  have Hbound : Summable (fun n : ℕ => ((n:ℝ)+1)^k*|z|^n) := by
    -- Avoid division by z at zero; dominate (n+1)^k by (2n)^k for n≥1.
    rw [← summable_nat_add_iff 1]
    apply Summable.of_norm_bounded ((H'.mul_left ((2:ℝ)^k)))
    intro n
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    push_cast
    simp only [Function.comp_apply,Nat.succ_eq_add_one,Nat.cast_add,Nat.cast_one]
    rw [← mul_assoc,← mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) k) (by positivity)
  apply Summable.of_norm_bounded Hbound
  intro n
  rw [Real.norm_eq_abs,abs_mul,abs_pow]
  exact mul_le_mul_of_nonneg_right (p_polynomial_bound x k hk n) (pow_nonneg (abs_nonneg z) n)

theorem shifted_poly_summable (x z : ℝ) (hz : |z|<1) : Summable (fun n : ℕ => p x (n+1)*z^n) := by
  obtain ⟨k,hk⟩ := exists_nat_ge (2*|x|)
  have hr : ‖|z|‖<1 := by simpa only [Real.norm_eq_abs,abs_abs] using hz
  have H := summable_pow_mul_geometric_of_norm_lt_one k hr
  rw [← summable_nat_add_iff 1]
  apply Summable.of_norm_bounded (((H.comp_injective Nat.succ_injective)).mul_left ((3:ℝ)^k))
  intro n
  rw [Real.norm_eq_abs,abs_mul,abs_pow]
  have HB := p_polynomial_bound x k hk (n+1+1)
  push_cast at HB ⊢
  refine (mul_le_mul_of_nonneg_right HB (by positivity)).trans ?_
  simp only [Function.comp_apply,Nat.succ_eq_add_one,Nat.cast_add,Nat.cast_one]
  rw [← mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) k) (by positivity)

theorem derivative_poly_abs_summable (x z : ℝ) (hz : |z|<1) :
    Summable (fun n : ℕ => ‖((n:ℝ)+1)*p x (n+1)*z^n‖) := by
  obtain ⟨k,hk⟩ := exists_nat_ge (2*|x|)
  have hr : ‖|z|‖<1 := by simpa only [Real.norm_eq_abs,abs_abs] using hz
  have H := summable_pow_mul_geometric_of_norm_lt_one (k+1) hr
  rw [← summable_nat_add_iff 1]
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (((H.comp_injective Nat.succ_injective)).mul_left ((3:ℝ)^(k+1)))
  intro n
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (by positivity : 0≤((n+1:ℕ):ℝ)+1),abs_pow]
  have HB := p_polynomial_bound x k hk (n+1+1)
  push_cast at HB ⊢
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left HB (by positivity)) (by positivity)).trans ?_
  simp only [Function.comp_apply,Nat.succ_eq_add_one,Nat.cast_add,Nat.cast_one]
  rw [← mul_assoc,← mul_pow]
  have Hbase : (n:ℝ)+3≤3*((n:ℝ)+1) := by linarith [show (0:ℝ)≤n by positivity]
  have Hpow := pow_le_pow_left₀ (show 0≤(n:ℝ)+3 by positivity) Hbase k
  have Hmul := mul_le_mul (show (n:ℝ)+2≤3*((n:ℝ)+1) by linarith) Hpow (by positivity) (by positivity)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [pow_succ (3*((n:ℝ)+1)) k,mul_comm ((3*((n:ℝ)+1))^k)]
  simpa only [show (n:ℝ)+1+1=(n:ℝ)+2 by ring,show (n:ℝ)+1+1+1=(n:ℝ)+3 by ring,show (n:ℝ)+2+1=(n:ℝ)+3 by ring] using Hmul

theorem derivative_poly_summable (x z : ℝ) (hz : |z|<1) :
    Summable (fun n : ℕ => ((n:ℝ)+1)*p x (n+1)*z^n) :=
  (derivative_poly_abs_summable x z hz).of_norm

theorem global_S_split (x z : ℝ) (h : |z|<1) :
    S x z=1+z*(∑' n : ℕ, p x (n+1)*z^n) := by
  unfold S
  rw [(p_poly_summable x z h).tsum_eq_zero_add,← tsum_mul_left]
  simp only [p, pow_zero,mul_one]
  congr 1
  apply tsum_congr
  intro n
  rw [pow_succ]
  ring

theorem global_moment_series_summable (x z : ℝ) (h : |z|<1) :
    Summable (fun n : ℕ => (n:ℝ)*p x n*z^n) := by
  rw [← summable_nat_add_iff 1]
  have H := (derivative_poly_summable x z h).mul_right z
  apply H.congr
  intro n
  push_cast
  rw [pow_succ]
  ring

theorem global_moment_series (x z : ℝ) (h : |z|<1) :
    (∑' n : ℕ, (n:ℝ)*p x n*z^n)=z*D x z := by
  rw [(global_moment_series_summable x z h).tsum_eq_zero_add]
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
theorem global_series_ode (x z : ℝ) (h : |z|<1) :
    (1+z^2)*D x z=(2*x-z)*S x z := by
  have HS := p_poly_summable x z h
  have HD := derivative_poly_summable x z h
  have HQ := shifted_poly_summable x z h
  have HM := global_moment_series_summable x z h
  have Hsum : Summable (fun n : ℕ => ((n:ℝ)+1)*p x n*z^n) := by
    apply (HM.add HS).congr
    intro n
    ring
  have E : (∑' n : ℕ, ((n:ℝ)+1)*p x n*z^n)=z*D x z+S x z := by
    have H := HM.tsum_add HS
    rw [global_moment_series x z h] at H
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
  have H := global_S_split x z h
  linear_combination Hsplit-(2*x)*H

#print axioms p_polynomial_bound
#print axioms p_poly_summable
#print axioms shifted_poly_summable
#print axioms derivative_poly_summable
#print axioms global_series_ode
end ReferenceGlobalSeries
