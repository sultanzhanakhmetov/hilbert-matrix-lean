import CenteredGreenKernel

open Filter Set Finset
open scoped Topology
namespace CenteredGreenRowBound
open CenteredGreenTail CenteredGreenKernel
set_option maxHeartbeats 1000000

theorem squareTel_nonneg (z : ℝ) (hz : 0<z) :
    0≤1/z^2-1/(z+1)^2 := sub_nonneg.mpr
  (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hz.le (by linarith) _))

theorem squareTel_hasSum (x : ℝ) (hx : 0<x) :
    HasSum (fun k : ℕ => 1/(x+k)^2-1/(x+k+1)^2) (1/x^2) := by
  have H (n : ℕ) : (∑ k∈range n,(1/(x+k)^2-1/(x+k+1)^2))=1/x^2-1/(x+n)^2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,ih]
      push_cast
      rw [show x+(n:ℝ)+1=x+((n:ℝ)+1) by ring]
      ring
  have hs : Summable (fun k : ℕ => 1/(x+k)^2-1/(x+k+1)^2) := by
    apply summable_of_sum_range_le (fun k => squareTel_nonneg _ (by positivity)) (c:=1/x^2)
    intro n
    rw [H]
    exact sub_le_self _ (by positivity)
  rw [Summable.hasSum_iff_tendsto_nat hs]
  simp_rw [H]
  have HT : Tendsto (fun n : ℕ => 1/(x+n)^2) atTop (𝓝 0) := by
    have Hx : Tendsto (fun n : ℕ => x+(n:ℝ)) atTop atTop := tendsto_atTop_add_const_left atTop x tendsto_natCast_atTop_atTop
    have hi := tendsto_inv_atTop_zero.comp Hx
    simpa only [Function.comp_apply,one_div,inv_pow,zero_pow (by norm_num : (2:ℕ)≠0)] using hi.pow 2
  simpa using tendsto_const_nhds.sub HT

theorem inv_cube_le_squareTel (z : ℝ) (hz : 1≤z) :
    1/z^3≤4*(1/z^2-1/(z+1)^2) := by
  have hz0 : 0<z := by linarith
  have H1 : (z+1)^2≤4*z^2 := by
    have H := pow_le_pow_left₀ (show 0≤z+1 by positivity) (show z+1≤2*z by linarith) 2
    nlinarith
  have H2 : z≤(z+1)^2-z^2 := by nlinarith
  have H3 : (z+1)^2≤4*z*((z+1)^2-z^2) := by
    calc
      _ ≤ 4*z^2 := H1
      _ = (4*z)*z := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left H2 (by positivity)
  rw [show 4*(1/z^2-1/(z+1)^2)=4*((z+1)^2-z^2)/(z^2*(z+1)^2) by field_simp <;> ring]
  apply (div_le_div_iff₀ (by positivity : 0<z^3) (by positivity : 0<z^2*(z+1)^2)).mpr
  nlinarith [mul_le_mul_of_nonneg_left H3 (sq_nonneg z)]

theorem inv_cube_sum_bound (x : ℝ) (hx : 1≤x) :
    Summable (fun k : ℕ => 1/(x+k)^3) ∧ (∑' k : ℕ,1/(x+k)^3)≤4/x^2 := by
  have H := (squareTel_hasSum x (by linarith)).summable.mul_left 4
  have HB (k : ℕ) := inv_cube_le_squareTel (x+k) (by linarith [Nat.cast_nonneg (α:=ℝ) k])
  have HS := Summable.of_nonneg_of_le (fun _ => by positivity) HB H
  refine ⟨HS,(HS.tsum_le_tsum HB H).trans_eq ?_⟩
  rw [tsum_mul_left,(squareTel_hasSum x (by linarith)).tsum_eq]
  ring

/-- Uniform scalar row bound for the centered Green error, before the
bounded reciprocal-factor remainder is added. -/
theorem centered_scalar_row (α : ℝ) (n j : ℕ) (hn : 1≤X α n) :
    Summable (fun k : ℕ => 1/(X α (max j (n+k)))^3) ∧
      (∑' k : ℕ,1/(X α (max j (n+k)))^3)≤4/(X α n)^2 := by
  have H := inv_cube_sum_bound (X α n) hn
  have HB (k : ℕ) : 1/(X α (max j (n+k)))^3≤1/(X α n+k)^3 := by
    apply one_div_le_one_div_of_le (by positivity)
    apply pow_le_pow_left₀ (by linarith [Nat.cast_nonneg (α:=ℝ) k])
    unfold X
    push_cast
    have Hn : ((n+k:ℕ):ℝ)≤((max j (n+k):ℕ):ℝ) := by exact_mod_cast le_max_right j (n+k)
    push_cast at Hn
    linarith
  have HC (k : ℕ) : 0≤1/(X α (max j (n+k)))^3 := by
    apply div_nonneg (by norm_num)
    apply pow_nonneg
    have Hn : ((n:ℕ):ℝ)≤((max j (n+k):ℕ):ℝ) := by exact_mod_cast (Nat.le_add_right n k |>.trans (le_max_right j (n+k)))
    unfold X at hn ⊢
    linarith
  have HS := Summable.of_nonneg_of_le HC HB H.1
  exact ⟨HS,(HS.tsum_le_tsum HB H.1).trans H.2⟩

#print axioms inv_cube_sum_bound
#print axioms centered_scalar_row
end CenteredGreenRowBound
