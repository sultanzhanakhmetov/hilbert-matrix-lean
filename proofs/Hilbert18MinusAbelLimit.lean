import Hilbert18MinusIntegrable
import ReferenceAbelLimit
open MeasureTheory Set Filter
open scoped Topology
namespace Hilbert18MinusAbelLimit
open Hilbert18MinusKernel Hilbert18MinusKernelDecay Hilbert18MinusIntegrable ReferenceEvenKernel ReferenceAbelEstimates ReferenceAbelLimit
open Hilbert18MinusKernel
set_option maxHeartbeats 1500000
noncomputable def LIntegrand (d t:ℝ):ℝ:=w d t/(2*Real.sinh (t/2))-(if t<1 then w0 d/t else 0)

theorem w_lipschitz (d:ℝ):∃ M≥0,∀ t∈Icc (0:ℝ) 1,|w d t-w0 d|≤M*t:=by
  have HC:Continuous (deriv (w d)):=(w_contDiff d).continuous_deriv (by norm_num)
  obtain ⟨M,hM,HM⟩:=GreenSmoothSymbol.compact_bound _ HC.continuousOn
  refine ⟨M,hM,?_⟩
  intro t ht
  have H:‖w d t-w d 0‖≤M*‖t-0‖:=(convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_deriv_le
    (fun x _=>(w_contDiff d).differentiable (by norm_num) x)
    (fun x hx=>by simpa [Real.norm_eq_abs] using HM x ⟨hx.1,by linarith [hx.2]⟩)
    (by norm_num) ht
  rw [w_zero d,Real.norm_eq_abs,sub_zero,Real.norm_eq_abs,abs_of_nonneg ht.1] at H
  exact H
noncomputable def rem (a r t : ℝ) :=
  w a t*K r t-(if t<1 then w0 a*model (1-r) t else 0)

noncomputable def dom (a M t : ℝ) :=
  (Ioo (0:ℝ) 1).indicator (fun _ => M) t+2*|w a t|

theorem dom_integrable (a M : ℝ) (ha:0≤a) (ha1:True) : IntegrableOn (dom a M) (Ioi (0:ℝ)) := by
  have H : Integrable ((Ioo (0:ℝ) 1).indicator (fun _ => M)) := by
    rw [integrable_indicator_iff measurableSet_Ioo]
    exact integrableOn_const (by simp)
  exact H.integrableOn.add ((w_integrable_half a ha ha1).abs.const_mul 2)

theorem rem_bound (a M r t : ℝ) (hM:0≤M) (HL:∀ t∈Icc (0:ℝ) 1,|w a t-w0 a|≤M*t) (hr0 : 1/2≤r) (hr : r<1) (ht : 0<t) :
    |rem a r t|≤dom a M t := by
  by_cases ht1 : t<1
  · have E : rem a r t= w a t*(K r t-model (1-r) t)+(w a t-w0 a)*model (1-r) t := by
      unfold rem
      rw [if_pos ht1]
      ring
    rw [E]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos (model_pos _ t ht)]
    have H1 := mul_le_mul_of_nonneg_left (K_model_difference r t hr0 hr ht ht1.le) (abs_nonneg (w a t))
    have H2 := mul_le_mul (HL t ⟨ht.le,ht1.le⟩) (model_bound (1-r) t ht)
      (model_pos _ t ht).le (by positivity)
    have E2 : M*t*t⁻¹=M := by field_simp [ht.ne']
    rw [E2] at H2
    unfold dom
    rw [indicator_of_mem (show t∈Ioo (0:ℝ) 1 from ⟨ht,ht1⟩)]
    linarith [abs_nonneg (w a t)]
  · unfold rem dom
    rw [if_neg ht1,sub_zero,indicator_of_notMem (show t∉Ioo (0:ℝ) 1 from fun h => ht1 h.2),zero_add,
      abs_mul,abs_of_nonneg (K_pos r t hr).le]
    rw [mul_comm 2]
    exact mul_le_mul_of_nonneg_left (K_tail_bound r t hr0 (le_of_not_gt ht1)) (abs_nonneg _)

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

theorem rem_integral_limit (a : ℝ) (ha:0≤a) (ha1:True) :
    Tendsto (fun r => ∫ t in Ioi (0:ℝ), rem a r t)
      (𝓝[<] (1:ℝ)) (𝓝 (∫ t in Ioi (0:ℝ), LIntegrand a t)) := by
  obtain ⟨M,hM,HL⟩:=w_lipschitz a
  have hnear : ∀ᶠ r : ℝ in 𝓝[<] (1:ℝ), 1/2≤r ∧ r<1 := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num : (1/2:ℝ)<1)),self_mem_nhdsWithin] with r h1 h2
    exact ⟨h1.le,h2⟩
  apply tendsto_integral_filter_of_dominated_convergence (dom a M)
  · apply Filter.Eventually.of_forall
    intro r
    have H : Measurable (fun t => if t<1 then w0 a*model (1-r) t else 0) :=
      Measurable.ite measurableSet_Iio (by unfold model; fun_prop) measurable_const
    unfold rem
    exact ((w_measurable a).mul (by unfold K; fun_prop) |>.sub H).aestronglyMeasurable
  · filter_upwards [hnear] with r hr
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs]
    exact rem_bound a M r t hM HL hr.1 hr.2 ht
  · exact dom_integrable a M ha ha1
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
    exact rem_limit a t ht


#print axioms w_lipschitz
#print axioms rem_bound
#print axioms rem_integral_limit
end Hilbert18MinusAbelLimit
