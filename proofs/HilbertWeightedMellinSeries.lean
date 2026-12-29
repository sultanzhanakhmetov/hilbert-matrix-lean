import HilbertHurwitzMellinSeries
open Real Complex Set Filter MeasureTheory
open scoped Topology
namespace HilbertWeightedMellinSeries
open HilbertHurwitzMellinSeries
set_option maxHeartbeats 1500000

theorem power_summable (q s:ℝ) (hq:0<q) (hs:1<s):
    Summable (fun n:ℕ=>(q+n)^(-s)):=by
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le (f:=fun n:ℕ=>(n+1:ℝ)^(-s)) (g:=fun n:ℕ=>(q+((n+1:ℕ):ℝ))^(-s)) (fun n=>Real.rpow_nonneg (by positivity) _) ?_ ?_
  · intro n
    push_cast
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
  · have H:Summable (fun n:ℕ=>(n:ℝ)^(-s)):=(Real.summable_nat_rpow.mpr (by linarith))
    simpa using (summable_nat_add_iff 1).mpr H

theorem weighted_power_eq (q s:ℝ) (hq:0<q) (n:ℕ):
    (n:ℝ)*(q+n)^(-s)=(q+n)^(-(s-1))-q*(q+n)^(-s):=by
  have hr:0<q+(n:ℝ):=by positivity
  rw [show -(s-1)=1+(-s) by ring,Real.rpow_add hr,Real.rpow_one]
  ring

theorem weighted_power_summable (q s:ℝ) (hq:0<q) (hs:2<s):
    Summable (fun n:ℕ=>(n:ℝ)*(q+n)^(-s)):=by
  simp_rw [weighted_power_eq q s hq]
  exact (power_summable q (s-1) hq (by linarith)).sub ((power_summable q s hq (by linarith)).mul_left q)

theorem weighted_norm_summable (q s:ℝ) (hq:0<q) (hs:2<s):
    Summable (fun n:ℕ=>∫ t in Ioi (0:ℝ),‖(n:ℝ)*term q s n t‖):=by
  have E (n:ℕ):(∫ t in Ioi (0:ℝ),‖(n:ℝ)*term q s n t‖)=(n:ℝ)*(q+n)^(-s)*Real.Gamma s:=by
    have H:(∫ t in Ioi (0:ℝ),‖(n:ℝ)*term q s n t‖)=∫ t in Ioi (0:ℝ),(n:ℝ)*term q s n t:=by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_of_nonneg]
      unfold term
      exact mul_nonneg (Nat.cast_nonneg n) (mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (Real.exp_nonneg _))
    rw [H,integral_const_mul,term_integral q s hq (by linarith)]
    ring
  simp_rw [E]
  exact (weighted_power_summable q s hq hs).mul_right _

theorem weighted_integral (q s:ℝ) (hq:0<q) (hs:2<s):
    (∫ t in Ioi (0:ℝ),t^(s-1)*(Real.exp (-q*t)*Real.exp (-t)/(1-Real.exp (-t))^2))=
      ((∑' n:ℕ, (q+n)^(-(s-1)))-q*(∑' n:ℕ,(q+n)^(-s)))*Real.Gamma s:=by
  have E:∀ᵐ t∂volume.restrict (Ioi (0:ℝ)),t^(s-1)*(Real.exp (-q*t)*Real.exp (-t)/(1-Real.exp (-t))^2)=∑' n:ℕ,(n:ℝ)*term q s n t:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have h1:‖Real.exp (-t)‖<1:=by rw [Real.norm_of_nonneg (Real.exp_nonneg _)];exact Real.exp_lt_one_iff.mpr (by linarith [show 0<t from ht])
    simp_rw [term,show ∀ n:ℕ,Real.exp (-(q+n)*t)=Real.exp (-q*t)*Real.exp (-t)^n by
      intro n;rw [← Real.exp_nat_mul,← Real.exp_add];congr 1;ring]
    simp_rw [show ∀ n:ℕ,(n:ℝ)*(t^(s-1)*(Real.exp (-q*t)*Real.exp (-t)^n))=(t^(s-1)*Real.exp (-q*t))*((n:ℝ)*Real.exp (-t)^n) by intro n;ring]
    rw [tsum_mul_left,tsum_coe_mul_geometric_of_norm_lt_one h1]
    ring
  have HI (n:ℕ):IntegrableOn (fun t=>(n:ℝ)*term q s n t) (Ioi 0):=(term_integrable q s hq (by linarith) n).const_mul _
  rw [integral_congr_ae E,← integral_tsum_of_summable_integral_norm HI (weighted_norm_summable q s hq hs)]
  simp_rw [integral_const_mul,term_integral q s hq (by linarith),← mul_assoc,weighted_power_eq q s hq]
  rw [tsum_mul_right,(power_summable q (s-1) hq (by linarith)).tsum_sub ((power_summable q s hq (by linarith)).mul_left q),tsum_mul_left]

#print axioms power_summable
#print axioms weighted_power_eq
#print axioms weighted_power_summable
#print axioms weighted_norm_summable
#print axioms weighted_integral
end HilbertWeightedMellinSeries
