import Mathlib
open Real Complex Set Filter MeasureTheory
open scoped Topology
namespace HilbertHurwitzMellinSeries
set_option maxHeartbeats 1800000

noncomputable def term (q s:ℝ) (n:ℕ) (t:ℝ):ℝ:=t^(s-1)*Real.exp (-(q+n)*t)

theorem term_integrable (q s:ℝ) (hq:0<q) (hs:0<s) (n:ℕ):
    IntegrableOn (term q s n) (Ioi 0):=by
  let r:=q+(n:ℝ)
  have hr:0<r:=by dsimp [r];positivity
  have H:= (integrableOn_Ioi_comp_mul_left_iff (fun t:ℝ=>Real.exp (-t)*t^(s-1)) 0 hr).mpr
    (by simpa using Real.GammaIntegral_convergent hs)
  have H':IntegrableOn (fun t:ℝ=>r^(-(s-1))*(Real.exp (-(r*t))*(r*t)^(s-1))) (Ioi 0):=H.const_mul _
  apply H'.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.mul_rpow hr.le ht.le]
  unfold term
  change r^(-(s-1))*(Real.exp (-(r*t))*(r^(s-1)*t^(s-1)))=t^(s-1)*Real.exp (-r*t)
  rw [show r^(-(s-1))*(Real.exp (-(r*t))*(r^(s-1)*t^(s-1)))=(r^(-(s-1))*r^(s-1))*(Real.exp (-(r*t))*t^(s-1)) by ring,
    ← Real.rpow_add hr,neg_add_cancel,Real.rpow_zero,one_mul]
  ring

theorem term_integral (q s:ℝ) (hq:0<q) (hs:0<s) (n:ℕ):
    (∫ t in Ioi (0:ℝ),term q s n t)=(q+n)^(-s)*Real.Gamma s:=by
  have hr:0<q+(n:ℝ):=by positivity
  unfold term
  simp_rw [show ∀ t:ℝ,-(q+(n:ℝ))*t=-((q+n)*t) by intro t;ring]
  rw [Real.integral_rpow_mul_exp_neg_mul_Ioi hs hr,one_div,Real.inv_rpow hr.le,← Real.rpow_neg hr.le]

theorem sum_norm_integral (q s:ℝ) (hq:0<q) (hs:1<s):
    Summable (fun n:ℕ=>∫ t in Ioi (0:ℝ),‖term q s n t‖):=by
  have E (n:ℕ):(∫ t in Ioi (0:ℝ),‖term q s n t‖)=(q+n)^(-s)*Real.Gamma s:=by
    rw [← term_integral q s hq (by linarith) n]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (show 0≤term q s n t by unfold term; exact mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (Real.exp_nonneg _))]
  simp_rw [E]
  apply Summable.mul_right
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le (f:=fun n:ℕ=>(n+1:ℝ)^(-s)) (g:=fun n:ℕ=>(q+((n+1:ℕ):ℝ))^(-s)) (fun n=>Real.rpow_nonneg (by positivity) _) ?_ ?_
  · intro n
    push_cast
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
  · have H:Summable (fun n:ℕ=>(n:ℝ)^(-s)):=(Real.summable_nat_rpow.mpr (by linarith))
    simpa using (summable_nat_add_iff 1).mpr H

theorem series_integral (q s:ℝ) (hq:0<q) (hs:1<s):
    (∫ t in Ioi (0:ℝ),t^(s-1)*(Real.exp (-q*t)/(1-Real.exp (-t))))=
      (∑' n:ℕ, (q+n)^(-s))*Real.Gamma s:=by
  have E:∀ᵐ t∂volume.restrict (Ioi (0:ℝ)),t^(s-1)*(Real.exp (-q*t)/(1-Real.exp (-t)))=∑' n:ℕ,term q s n t:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have h1:‖Real.exp (-t)‖<1:=by rw [Real.norm_of_nonneg (Real.exp_nonneg _)];exact Real.exp_lt_one_iff.mpr (by linarith [show 0<t from ht])
    simp_rw [term,show ∀ n:ℕ,Real.exp (-(q+n)*t)=Real.exp (-q*t)*Real.exp (-t)^n by
      intro n;rw [← Real.exp_nat_mul,← Real.exp_add];congr 1;ring,← mul_assoc]
    rw [tsum_mul_left,tsum_geometric_of_norm_lt_one h1,div_eq_mul_inv,mul_assoc]
  rw [integral_congr_ae E,← integral_tsum_of_summable_integral_norm (term_integrable q s hq (by linarith)) (sum_norm_integral q s hq hs)]
  simp_rw [term_integral q s hq (by linarith)]
  rw [tsum_mul_right]


#print axioms term_integrable
#print axioms term_integral
#print axioms sum_norm_integral
#print axioms series_integral
end HilbertHurwitzMellinSeries
