import HilbertGapMellinTerms
import HilbertGapMellinAnalytic
open MeasureTheory Set Filter
open scoped Topology
namespace HilbertGapIntegrationByParts
open HilbertGapKernel HilbertGapKernelBounds HilbertGapMellinTerms HilbertGapMellinAnalytic
set_option maxHeartbeats 1200000

theorem B_deriv (t:ℝ):HasDerivAt B (-D t) t:=by
  unfold B
  exact (D_deriv t).const_sub 1

theorem B_bounds (t:ℝ) (ht:0≤t):0≤B t ∧ B t≤3*q t:=by
  obtain ⟨h0,h1,_,_,_,_⟩:=q_bounds t ht
  have hsq:q t^2≤q t:=by nlinarith [mul_nonneg h0.le (sub_nonneg.mpr h1)]
  unfold B
  rw [V_q]
  have E:1-(1-q t/(1+q t)^2-q t^2/(1+q t^2)^2-q t/(1+q t^2))=
      q t/(1+q t)^2+q t^2/(1+q t^2)^2+q t/(1+q t^2):=by ring
  rw [E]
  constructor
  · positivity
  · have A:q t/(1+q t)^2≤q t:=div_le_self h0.le (by nlinarith [sq_nonneg (q t)])
    have B:q t^2/(1+q t^2)^2≤q t:= (div_le_self (sq_nonneg _) (by nlinarith [sq_nonneg (q t),sq_nonneg (q t^2)])).trans hsq
    have C:q t/(1+q t^2)≤q t:=div_le_self h0.le (by linarith [sq_nonneg (q t)])
    linarith

theorem boundary_zero (s:ℝ) (hs:0<s):
    Tendsto (fun t:ℝ=>t^s*B t) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  have HB:ContinuousAt B 0:=(B_deriv 0).continuousAt
  have HP:ContinuousAt (fun t:ℝ=>t^s) 0:=continuousAt_id.rpow_const (Or.inr hs.le)
  have H:ContinuousAt (fun t:ℝ=>t^s*B t) 0:=HP.mul HB
  simpa [Real.zero_rpow hs.ne'] using (H.tendsto.mono_left nhdsWithin_le_nhds : Tendsto (fun t:ℝ=>t^s*B t) (𝓝[>] (0:ℝ)) (𝓝 ((0:ℝ)^s*B 0)))

theorem boundary_infty (s:ℝ):Tendsto (fun t:ℝ=>t^s*B t) atTop (𝓝 0):=by
  have H3:Tendsto (fun t:ℝ=>3*(t^s*Real.exp (-(1:ℝ)*t))) atTop (𝓝 (3*0)) :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s 1 (by norm_num)).const_mul 3
  simp only [mul_zero,neg_one_mul] at H3
  refine squeeze_zero' ?_ ?_ H3
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    exact mul_nonneg (Real.rpow_nonneg ht _) (B_bounds t ht).1
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    have H:=mul_le_mul_of_nonneg_left (B_bounds t ht).2 (Real.rpow_nonneg ht s)
    simpa [q,mul_assoc,mul_left_comm,mul_comm] using H

theorem ibp (s:ℝ) (hs:2<s):
    (∫ t in Ioi (0:ℝ),t^s*D t)=s*(∫ t in Ioi (0:ℝ),t^(s-1)*B t):=by
  have HU (t:ℝ) (ht:t∈Ioi (0:ℝ)):HasDerivAt (fun t:ℝ=>t^s) (s*t^(s-1)) t:=by
    simpa [mul_comm] using (Real.hasDerivAt_rpow_const (p:=s) (Or.inl (ne_of_gt ht)))
  have HV (t:ℝ) (_:t∈Ioi (0:ℝ)):HasDerivAt B (-D t) t:=B_deriv t
  have H1:IntegrableOn (fun t:ℝ=>t^s*(-D t)) (Ioi 0):=by
    simp_rw [mul_neg]
    exact (D_weight_integrable s (by linarith)).neg
  have H2:IntegrableOn (fun t:ℝ=>(s*t^(s-1))*B t) (Ioi 0):=by
    simp_rw [mul_assoc]
    exact (B_integrable s hs).const_mul _
  have H:=integral_Ioi_mul_deriv_eq_deriv_mul HU HV H1 H2 (boundary_zero s (by linarith)) (boundary_infty s)
  simp only [mul_neg,integral_neg,sub_zero,zero_sub,mul_assoc,integral_const_mul] at H
  linarith only [H]

#print axioms B_deriv
#print axioms B_bounds
#print axioms boundary_zero
#print axioms boundary_infty
#print axioms ibp
end HilbertGapIntegrationByParts
