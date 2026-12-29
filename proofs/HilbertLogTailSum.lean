import CenteredGreenWeighted

open Filter Set
open scoped Topology
namespace HilbertLogTailSum
open CenteredGreenWeighted
set_option maxHeartbeats 1000000

theorem log_power_bound (u : ℝ) (hu : 1≤u) (m : ℕ) (hm : 1≤m) :
    (1+Real.log u)^m≤(m:ℝ)^m*u := by
  have hup : 0<u := by linarith
  have hm1 : (1:ℝ)≤m := by exact_mod_cast hm
  have hmp : 0<(m:ℝ) := by linarith
  have hlog := Real.log_nonneg hu
  let r := u^(1/(m:ℝ))
  have hr : 0<r := Real.rpow_pos_of_pos hup _
  have H := Real.log_le_sub_one_of_pos hr
  rw [show Real.log r=Real.log u*(1/(m:ℝ)) by dsimp [r]; rw [Real.log_rpow hup, mul_comm]] at H
  have H1 : Real.log u≤(m:ℝ)*(r-1) := by
    have HH : Real.log u/(m:ℝ)≤r-1 := by simpa [div_eq_mul_inv] using H
    exact (div_le_iff₀ hmp).mp HH |>.trans_eq (mul_comm _ _)
  have H2 : 1+Real.log u≤(m:ℝ)*r := by linarith
  calc
    _ ≤ ((m:ℝ)*r)^m := pow_le_pow_left₀ (by linarith) H2 m
    _ = (m:ℝ)^m*u := by
      rw [mul_pow]
      congr 1
      dsimp [r]
      rw [← Real.rpow_natCast,← Real.rpow_mul hup.le]
      rw [one_div,mul_comm, mul_inv_cancel₀ hmp.ne',Real.rpow_one]

theorem log_tail_sum (b : ℝ) (hb : 1≤b) (m : ℕ) (hm : 1≤m) :
    Summable (fun k : ℕ => (1+Real.log ((b+k)/b))^m/(b+k)^3) ∧
    (∑' k : ℕ,(1+Real.log ((b+k)/b))^m/(b+k)^3)≤2*(m:ℝ)^m/b^2 := by
  have hbp : 0<b := by linarith
  have H := inv_square_sum_bound b hb
  have Hpoint (k : ℕ) :
      (1+Real.log ((b+k)/b))^m/(b+k)^3 ≤ ((m:ℝ)^m/b)*(1/(b+k)^2) := by
    have hk : 1≤(b+k)/b := (le_div_iff₀ hbp).2 (by linarith [Nat.cast_nonneg (α:=ℝ) k])
    calc
      _ ≤ ((m:ℝ)^m*((b+k)/b))/(b+k)^3 := div_le_div_of_nonneg_right (log_power_bound _ hk m hm) (by positivity)
      _ = _ := by field_simp
  have HS := H.1.mul_left ((m:ℝ)^m/b)
  have Hf := Summable.of_nonneg_of_le (fun k => by
    have hk : 1≤(b+k)/b := (le_div_iff₀ hbp).2 (by linarith [Nat.cast_nonneg (α:=ℝ) k])
    have h := Real.log_nonneg hk
    positivity) Hpoint HS
  refine ⟨Hf,(Hf.tsum_le_tsum Hpoint HS).trans ?_⟩
  rw [tsum_mul_left]
  calc
    _ ≤ ((m:ℝ)^m/b)*(2/b) := mul_le_mul_of_nonneg_left H.2 (by positivity)
    _ = _ := by ring

#print axioms log_power_bound
#print axioms log_tail_sum
end HilbertLogTailSum
