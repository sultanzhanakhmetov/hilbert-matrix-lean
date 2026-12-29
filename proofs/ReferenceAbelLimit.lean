import ReferenceAbelIntegral
import ReferenceAbelEstimates

open MeasureTheory Set Filter
open scoped Topology
namespace ReferenceAbelLimit
open ReferenceEvenKernel ReferenceAbelEstimates HilbertStatement
set_option maxHeartbeats 1000000

noncomputable def c (a : ℝ) := (1+a^4+3*v0 a)+(2+a^2+v0 a)*(|a|+1)

theorem v0_nonneg (a : ℝ) : 0≤v0 a := by unfold v0 exponent; nlinarith

theorem c_nonneg (a : ℝ) : 0≤c a := by unfold c; have := v0_nonneg a; positivity

theorem v_lipschitz_zero (a t : ℝ) (ht : 0<t) (ht1 : t≤1) :
    |v a t-v0 a|≤c a*t := by
  have hv0 := v0_nonneg a
  by_cases ha : |a*t|≤1
  · have H := v_local_expansion a t ht ht1 ha
    have E : v a t-v0 a=(v a t-v0 a*(1-t)) + (-v0 a*t) := by ring
    rw [E]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_neg,abs_of_nonneg hv0,abs_of_pos ht]
    have H' := mul_le_mul_of_nonneg_left (show t^2≤t by nlinarith) (show 0≤1+a^4+2*v0 a by positivity)
    have HC : 1+a^4+3*v0 a≤c a := by unfold c; exact le_add_of_nonneg_right (by positivity)
    nlinarith [H,H',mul_le_mul_of_nonneg_right HC ht.le]
  · have HE : 1 < |a| * t := by rw [← abs_of_pos ht,← abs_mul]; exact lt_of_not_ge ha
    refine (abs_sub_bound _ _).trans ?_
    rw [abs_of_nonneg (v_nonneg a t ht),abs_of_nonneg hv0]
    have H := v_small_bound a t ht ht1
    have HB : 0≤2+a^2+v0 a := by positivity
    have HC : 2+a^2+v0 a ≤ (2+a^2+v0 a)*((|a|+1)*t) := by
      apply le_mul_of_one_le_right HB
      nlinarith [HE]
    have HD : (2+a^2+v0 a)*(|a|+1)≤c a := by unfold c; exact le_add_of_nonneg_left (by positivity)
    nlinarith [HC,mul_le_mul_of_nonneg_right HD ht.le]

theorem model_pos (δ t : ℝ) (ht : 0<t) : 0<model δ t := by unfold model; positivity

theorem model_bound (δ t : ℝ) (ht : 0<t) : model δ t≤t⁻¹ := by
  unfold model
  have E := Real.sq_sqrt (show 0≤δ^2+t^2 by positivity)
  have H := Real.sqrt_nonneg (δ^2+t^2)
  have HT : t≤Real.sqrt (δ^2+t^2) := by nlinarith [sq_nonneg δ]
  exact (inv_le_inv₀ (lt_of_lt_of_le ht HT) ht).mpr HT

theorem K_tail_bound (r t : ℝ) (hr0 : 1/2≤r) (ht : 1≤t) : K r t≤2 := by
  unfold K
  have hs : t/2≤Real.sinh (t/2) := Real.self_le_sinh_iff.mpr (by linarith)
  have hY : t/2≤(1+r)*Real.sinh (t/2) := by
    have H := mul_le_mul_of_nonneg_left hs (show 0≤1+r by linarith)
    have H' := mul_le_mul_of_nonneg_right (show (1:ℝ)≤1+r by linarith) (show 0≤t/2 by linarith)
    nlinarith only [H,H']
  let A := Real.sqrt ((1-r)^2+(1+r)^2*Real.sinh (t/2)^2)
  have HA : A^2=(1-r)^2+(1+r)^2*Real.sinh (t/2)^2 := Real.sq_sqrt (by positivity)
  have H0 : 0≤A := Real.sqrt_nonneg _
  have H2 : (1/2:ℝ)≤A := by
    have HH : (1/2:ℝ)≤(1+r)*Real.sinh (t/2) := by linarith
    nlinarith [sq_nonneg (1-r)]
  change A⁻¹≤2
  have HH := (inv_le_inv₀ (show 0<A by linarith) (by norm_num : (0:ℝ)<1/2)).mpr H2
  norm_num at HH ⊢
  exact HH

noncomputable def rem (a r t : ℝ) :=
  v a t*K r t-(if t<1 then v0 a*model (1-r) t else 0)

noncomputable def dom (a t : ℝ) :=
  (Ioo (0:ℝ) 1).indicator (fun _ => 2+a^2+c a) t+2*|v a t|

theorem dom_integrable (a : ℝ) : IntegrableOn (dom a) (Ioi (0:ℝ)) := by
  have H : Integrable ((Ioo (0:ℝ) 1).indicator (fun _ => 2+a^2+c a)) := by
    rw [integrable_indicator_iff measurableSet_Ioo]
    exact integrableOn_const (by simp)
  exact H.integrableOn.add ((HilbertStatement.v_integrable a).abs.const_mul 2)

theorem rem_bound (a r t : ℝ) (hr0 : 1/2≤r) (hr : r<1) (ht : 0<t) :
    |rem a r t|≤dom a t := by
  by_cases ht1 : t<1
  · have E : rem a r t= v a t*(K r t-model (1-r) t)+(v a t-v0 a)*model (1-r) t := by
      unfold rem
      rw [if_pos ht1]
      ring
    rw [E]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (v_nonneg a t ht),abs_of_pos (model_pos _ t ht)]
    have H1 := mul_le_mul_of_nonneg_left (K_model_difference r t hr0 hr ht ht1.le) (v_nonneg a t ht)
    have H2 := mul_le_mul (v_lipschitz_zero a t ht ht1.le) (model_bound (1-r) t ht)
      (model_pos _ t ht).le (by have := c_nonneg a; positivity)
    have E2 : c a*t*t⁻¹=c a := by field_simp [ht.ne']
    rw [E2] at H2
    unfold dom
    rw [indicator_of_mem (show t∈Ioo (0:ℝ) 1 from ⟨ht,ht1⟩)]
    nlinarith [v_small_bound a t ht ht1.le,abs_nonneg (v a t)]
  · unfold rem dom
    rw [if_neg ht1,sub_zero,indicator_of_notMem (show t∉Ioo (0:ℝ) 1 from fun h => ht1 h.2),zero_add,
      abs_mul,abs_of_nonneg (K_pos r t hr).le]
    rw [mul_comm 2]
    exact mul_le_mul_of_nonneg_left (K_tail_bound r t hr0 (le_of_not_gt ht1)) (abs_nonneg _)

theorem K_one (t : ℝ) (ht : 0<t) : K 1 t=1/(2*Real.sinh (t/2)) := by
  unfold K
  rw [show (1-(1:ℝ))^2+(1+1)^2*Real.sinh (t/2)^2=(2*Real.sinh (t/2))^2 by ring,
    Real.sqrt_sq_eq_abs,abs_of_pos (by positivity : 0<2*Real.sinh (t/2)),one_div]

theorem rem_limit (a t : ℝ) (ht : 0<t) :
    Tendsto (fun r => rem a r t) (𝓝[<] (1:ℝ)) (𝓝 (LIntegrand a t)) := by
  have HC : ContinuousAt (fun r : ℝ => K r t) 1 := by
    unfold K
    apply ContinuousAt.inv₀ (by fun_prop)
    apply (Real.sqrt_pos.2 _).ne'
    have hs : 0<Real.sinh (t/2) := Real.sinh_pos_iff.mpr (by linarith)
    positivity
  have HD : ContinuousAt (fun r : ℝ => model (1-r) t) 1 := by
    unfold model
    apply ContinuousAt.inv₀ (by fun_prop)
    exact (Real.sqrt_pos.2 (by positivity : 0<(1-1:ℝ)^2+t^2)).ne'
  have HM : model 0 t=t⁻¹ := by unfold model; simp [Real.sqrt_sq_eq_abs,abs_of_pos ht]
  have H : ContinuousAt (fun r => rem a r t) 1 := by
    unfold rem
    by_cases h : t<1
    · simp only [if_pos h]; exact continuousAt_const.mul HC |>.sub (continuousAt_const.mul HD)
    · simp only [if_neg h,sub_zero]; exact continuousAt_const.mul HC
  have E : rem a 1 t=LIntegrand a t := by
    unfold rem LIntegrand
    rw [K_one t ht,sub_self,HM]
    split_ifs <;> ring
  rw [← E]
  exact H.tendsto.mono_left nhdsWithin_le_nhds

theorem rem_integral_limit (a : ℝ) :
    Tendsto (fun r => ∫ t in Ioi (0:ℝ), rem a r t)
      (𝓝[<] (1:ℝ)) (𝓝 (∫ t in Ioi (0:ℝ), LIntegrand a t)) := by
  have hnear : ∀ᶠ r : ℝ in 𝓝[<] (1:ℝ), 1/2≤r ∧ r<1 := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num : (1/2:ℝ)<1)),self_mem_nhdsWithin] with r h1 h2
    exact ⟨h1.le,h2⟩
  apply tendsto_integral_filter_of_dominated_convergence (dom a)
  · apply Filter.Eventually.of_forall
    intro r
    have H : Measurable (fun t => if t<1 then v0 a*model (1-r) t else 0) :=
      Measurable.ite measurableSet_Iio (by unfold model; fun_prop) measurable_const
    unfold rem
    exact ((v_measurable a).mul (by unfold K; fun_prop) |>.sub H).aestronglyMeasurable
  · filter_upwards [hnear] with r hr
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs]
    exact rem_bound a r t hr.1 hr.2 ht
  · exact dom_integrable a
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
    exact rem_limit a t ht

#print axioms v_lipschitz_zero
#print axioms rem_bound
#print axioms rem_integral_limit
end ReferenceAbelLimit
