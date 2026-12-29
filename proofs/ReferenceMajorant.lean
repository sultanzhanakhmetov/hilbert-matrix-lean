import ReferenceSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Semiring

open ReferencePollaczek ReferenceGenerating ReferenceSeries
open scoped Topology
namespace ReferenceMajorant
set_option maxHeartbeats 1000000

noncomputable def B (k n : ℕ) : ℝ := ((n+k).choose k:ℝ)

theorem B_nonneg (k n : ℕ) : 0≤B k n := by unfold B; positivity

theorem B_zero (k : ℕ) : B k 0=1 := by simp [B]

theorem B_rec (k n : ℕ) : ((n:ℝ)+1)*B k (n+1)=((n:ℝ)+k+1)*B k n := by
  have H := Nat.choose_mul_succ_eq (n+k) k
  rw [show n+k+1-k=n+1 by omega,show n+k+1=n+1+k by omega] at H
  unfold B
  have HR : ((n+1+k).choose k:ℝ)*((n:ℝ)+1)=((n+k).choose k:ℝ)*((n:ℝ)+1+(k:ℝ)) := by exact_mod_cast H.symm
  linear_combination HR

theorem B_mono (k n : ℕ) : B k n≤B k (n+1) := by
  have H := B_rec k n
  have H' := mul_le_mul_of_nonneg_right (show (n:ℝ)+1≤(n:ℝ)+k+1 by linarith [show (0:ℝ)≤k by positivity]) (B_nonneg k n)
  rw [← H] at H'
  exact le_of_mul_le_mul_left H' (by positivity : 0<(n:ℝ)+1)

/-- Positive binomial majorant for all x and n. Unlike the fixed-x
polynomial estimate it provides a useful exponential-in-x bound on
the absolute generating series for small parameters. -/
theorem p_binomial_bound (x : ℝ) (k : ℕ) (hk : 2*|x|≤(k:ℝ)+1) (n : ℕ) :
    |p x n|≤B k n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [p,B_zero]
  | one =>
    rw [p,abs_mul,abs_of_nonneg (by norm_num : 0≤(2:ℝ))]
    have H := B_rec k 0
    simp only [Nat.cast_zero,zero_add,one_mul,B_zero,mul_one] at H
    simpa [H] using hk
  | more n h0 h1 =>
    rw [p,abs_div,abs_of_nonneg (by positivity : 0≤(n:ℝ)+2)]
    apply (div_le_iff₀ (by positivity : 0<(n:ℝ)+2)).mpr
    have Habs : |2*x*p x (n+1)-((n:ℝ)+1)*p x n|≤
        |2*x*p x (n+1)|+|((n:ℝ)+1)*p x n| := by
      simpa using abs_sub_le (2*x*p x (n+1)) 0 (((n:ℝ)+1)*p x n)
    rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2),
      abs_of_nonneg (by positivity : 0≤(n:ℝ)+1)] at Habs
    refine Habs.trans ((add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity))
      (mul_le_mul_of_nonneg_left (h0.trans (B_mono k n)) (by positivity))).trans ?_)
    rw [← add_mul]
    have H := B_rec k (n+1)
    push_cast at H
    rw [mul_comm (B k (n+2))]
    have E : (n:ℝ)+1+1=(n:ℝ)+2 := by ring
    rw [E] at H
    rw [H]
    exact mul_le_mul_of_nonneg_right (by linarith [hk]) (B_nonneg _ _)

theorem abs_series_majorant (x r : ℝ) (k : ℕ) (hk : 2*|x|≤(k:ℝ)+1)
    (hr0 : 0≤r) (hr : r<1) :
    (∑' n : ℕ, |p x n| * r^n)≤1/(1-r)^(k+1) := by
  have H := hasSum_choose_mul_geometric_of_norm_lt_one k (show ‖r‖<1 by rwa [Real.norm_eq_abs,abs_of_nonneg hr0])
  have H' : Summable (fun n : ℕ => |p x n| * r^n) :=
    Summable.of_nonneg_of_le (fun n => mul_nonneg (abs_nonneg _) (pow_nonneg hr0 _))
      (fun n => mul_le_mul_of_nonneg_right (p_binomial_bound x k hk n) (pow_nonneg hr0 _)) H.summable
  rw [← H.tsum_eq]
  exact H'.tsum_le_tsum (fun n => mul_le_mul_of_nonneg_right (p_binomial_bound x k hk n) (pow_nonneg hr0 _)) H.summable

theorem small_series_bound (x : ℝ) :
    (∑' n : ℕ, |p x n| * (1/8:ℝ)^n)≤Real.exp ((|x|+1)/2) := by
  let k := ⌈2*|x|⌉₊
  have hk : 2*|x|≤(k:ℝ) := Nat.le_ceil _
  have hkle : (k:ℝ)<2*|x|+1 := Nat.ceil_lt_add_one (by positivity)
  have H := abs_series_majorant x (1/8) k (by linarith) (by norm_num) (by norm_num)
  refine H.trans ?_
  have E : 1/(1-(1/8:ℝ))^(k+1)=((8/7:ℝ))^(k+1) := by
    rw [one_div,← inv_pow]
    norm_num
  rw [E,← Real.rpow_natCast]
  have Hb : (1:ℝ)≤8/7 := by norm_num
  refine (Real.rpow_le_rpow_of_exponent_le Hb (show ((k+1:ℕ):ℝ)≤2*|x|+2 by push_cast; linarith)).trans ?_
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<8/7)]
  apply Real.exp_le_exp.mpr
  have Hlog := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8/7)
  have Hlog' : Real.log (8/7:ℝ)≤1/4 := by linarith
  have H2 := mul_le_mul_of_nonneg_right Hlog' (by positivity : 0≤2*|x|+2)
  linarith only [H2]

#print axioms B_rec
#print axioms p_binomial_bound
#print axioms abs_series_majorant
#print axioms small_series_bound
end ReferenceMajorant
