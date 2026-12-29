import Hilbert18MinusReferenceMoments
import ReferenceAbelConstant
open MeasureTheory Set Filter
open scoped Topology
namespace Hilbert18MinusAbelConstant
open Hilbert18MinusKernel Hilbert18MinusIntegrable ReferenceEvenKernel ReferenceAbelConstant Hilbert18MinusReferenceMoments
open Hilbert18MinusKernel
set_option maxHeartbeats 1500000
theorem negative_integral_limit (a : ℝ) (ha:0≤a) (ha1:True) :
    Tendsto (fun r => ∫ t in Ioi (0:ℝ), w a t*K (-r) t)
      (𝓝[<] (1:ℝ)) (𝓝 (∫ t in Ioi (0:ℝ), w a t*(1/2))) := by
  have hnear : ∀ᶠ r : ℝ in 𝓝[<] (1:ℝ), 1/2≤r ∧ r<1 := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num : (1/2:ℝ)<1)),self_mem_nhdsWithin] with r h1 h2
    exact ⟨h1.le,h2⟩
  apply tendsto_integral_filter_of_dominated_convergence (fun t => |w a t|)
  · exact Filter.Eventually.of_forall (fun r => ((w_measurable a).mul (by unfold K; fun_prop)).aestronglyMeasurable)
  · filter_upwards [hnear] with r hr
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (K_pos _ _ (by linarith [hr.1])).le]
    apply mul_le_of_le_one_right (abs_nonneg _)
    have H := K_bound (-r) t (by linarith [hr.1])
    rw [sub_neg_eq_add] at H
    exact H.trans ((inv_le_one₀ (by linarith [hr.1] : 0<1+r)).mpr (by linarith [hr.1]))
  · exact (w_integrable_half a ha ha1).abs
  · filter_upwards with t
    have H : ContinuousAt (fun r : ℝ => K (-r) t) 1 := by
      unfold K
      apply ContinuousAt.inv₀ (by fun_prop)
      norm_num
    have HC : ContinuousAt (fun r : ℝ => w a t*K (-r) t) 1 := continuousAt_const.mul H
    have H' := HC.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))
    rw [K_neg_one] at H'
    exact H'

theorem f_zero_half (a : ℝ) (ha:0≤a) (ha1:True) :
    (∫ t in Ioi (0:ℝ), w a t*(1/2))=HilbertBelowSymbol.f ((beta a)) 0/4 := by
  have H := f_forward a ha ha1 0
  simp only [mul_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_mul] at H
  rw [integral_complex_ofReal] at H
  have Hreal : HilbertBelowSymbol.f ((beta a)) 0=∫ t, w a t := by exact_mod_cast H
  have HE := integral_add_compl (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ))) (w_integrable a ha ha1)
  rw [compl_Ioi,← neg_zero,← integral_comp_neg_Ioi,neg_zero] at HE
  simp_rw [w_even] at HE
  rw [integral_mul_const]
  linarith


#print axioms negative_integral_limit
#print axioms f_zero_half
end Hilbert18MinusAbelConstant
