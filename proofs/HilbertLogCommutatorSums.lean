import HilbertLogCommutatorScalar
open Filter Set Finset MeasureTheory
open scoped Topology
namespace HilbertLogCommutatorSums
set_option maxHeartbeats 1000000

theorem rpow_step_bound (x p : ℝ) (hx : 0<x) (hp : p≤0) (hp1 : p≠-1) :
    (x+1)^p≤((x+1)^(p+1)-x^(p+1))/(p+1) := by
  have hle : x≤x+1 := by linarith
  have HC : ContinuousOn (fun t : ℝ => t^p) (uIcc x (x+1)) := by
    rw [uIcc_of_le hle]
    intro t ht
    exact (Real.continuousAt_rpow_const t p (Or.inl (hx.trans_le ht.1).ne')).continuousWithinAt
  have HI : IntervalIntegrable (fun t : ℝ => t^p) volume x (x+1) := HC.intervalIntegrable
  have H := intervalIntegral.integral_mono_on (f:=fun _ : ℝ => (x+1)^p) hle (intervalIntegrable_const) HI (fun t ht => by
    exact Real.rpow_le_rpow_of_nonpos (hx.trans_le ht.1) ht.2 hp)
  have hnot : (0:ℝ)∉uIcc x (x+1) := by
    rw [uIcc_of_le hle]
    intro H
    linarith [H.1]
  rw [intervalIntegral.integral_const,integral_rpow (Or.inr ⟨hp1,hnot⟩)] at H
  simpa using H

theorem rpow_prefix_bound (b : ℝ) (hb : 0<b) (n : ℕ) :
    (∑ l∈range (n+1),(b+(l:ℝ))^(-3/4:ℝ))≤
      b^(-3/4:ℝ)+4*((b+(n:ℝ))^(1/4:ℝ)-b^(1/4:ℝ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have H := rpow_step_bound (b+(n:ℝ)) (-3/4) (by positivity) (by norm_num) (by norm_num)
    have E : (-3/4:ℝ)+1=1/4 := by norm_num
    rw [E] at H
    push_cast
    rw [← add_assoc]
    change (∑ l∈range (n+1),(b+(l:ℝ))^(-3/4:ℝ))+(b+(n:ℝ)+1)^(-3/4:ℝ)≤
      b^(-3/4:ℝ)+4*((b+(n:ℝ)+1)^(1/4:ℝ)-b^(1/4:ℝ))
    linarith

theorem rpow_tail_sum_bound (b : ℝ) (hb : 0<b) :
    Summable (fun l : ℕ => (b+(l:ℝ))^(-5/4:ℝ)) ∧
    (∑' l : ℕ,(b+(l:ℝ))^(-5/4:ℝ))≤b^(-5/4:ℝ)+4*b^(-1/4:ℝ) := by
  have H (n : ℕ) : (∑ l∈range (n+1),(b+(l:ℝ))^(-5/4:ℝ))≤
      b^(-5/4:ℝ)+4*(b^(-1/4:ℝ)-(b+(n:ℝ))^(-1/4:ℝ)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ]
      have H := rpow_step_bound (b+(n:ℝ)) (-5/4) (by positivity) (by norm_num) (by norm_num)
      have E : (-5/4:ℝ)+1= -1/4 := by norm_num
      rw [E] at H
      push_cast
      rw [← add_assoc]
      change (∑ l∈range (n+1),(b+(l:ℝ))^(-5/4:ℝ))+(b+(n:ℝ)+1)^(-5/4:ℝ)≤
        b^(-5/4:ℝ)+4*(b^(-1/4:ℝ)-(b+(n:ℝ)+1)^(-1/4:ℝ))
      linarith
  have H' (n : ℕ) : ∑ l∈range n,(b+(l:ℝ))^(-5/4:ℝ)≤b^(-5/4:ℝ)+4*b^(-1/4:ℝ) := by
    cases n with
    | zero => simp;positivity
    | succ n =>
      have HN := H n
      linarith [Real.rpow_nonneg (show 0≤b+(n:ℝ) by positivity) (-1/4)]
  have HS := summable_of_sum_range_le (f:=fun l : ℕ=>(b+(l:ℝ))^(-5/4:ℝ))
    (fun l=>Real.rpow_nonneg (by positivity) _) H'
  refine ⟨HS,?_⟩
  exact le_of_tendsto_of_tendsto' HS.hasSum.tendsto_sum_nat tendsto_const_nhds H'

#print axioms rpow_step_bound
#print axioms rpow_prefix_bound
#print axioms rpow_tail_sum_bound
end HilbertLogCommutatorSums
