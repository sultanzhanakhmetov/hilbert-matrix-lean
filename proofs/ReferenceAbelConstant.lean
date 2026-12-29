import ReferenceAbelLimit
import Mathlib.Analysis.SpecialFunctions.Sqrt

open MeasureTheory Set Filter
open scoped Topology
namespace ReferenceAbelConstant
open ReferenceEvenKernel ReferenceAbelEstimates ReferenceAbelLimit ReferenceAbelIntegral ReferenceFourierMoments
set_option maxHeartbeats 1000000

theorem model_integral (δ : ℝ) (hδ : 0<δ) :
    (∫ t in Ioo (0:ℝ) 1, model δ t)=Real.log (1+Real.sqrt (δ^2+1))-Real.log δ := by
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
  have HD (t : ℝ) (ht : t∈uIcc (0:ℝ) 1) :
      HasDerivAt (fun y : ℝ => Real.log (y+Real.sqrt (δ^2+y^2))) (model δ t) t := by
    rw [uIcc_of_le (by norm_num : (0:ℝ)≤1)] at ht
    have HA : 0<δ^2+t^2 := by positivity
    have hs : 0<Real.sqrt (δ^2+t^2) := Real.sqrt_pos.2 HA
    have Hs : HasDerivAt (fun y : ℝ => Real.sqrt (δ^2+y^2)) (t/Real.sqrt (δ^2+t^2)) t := by
      convert (Real.hasDerivAt_sqrt HA.ne').comp t (((hasDerivAt_id t).pow 2).const_add (δ^2)) using 1 <;> simp [add_comm] <;> field_simp [hs.ne']
    have Hlog := ((hasDerivAt_id t).add Hs).log (show t+Real.sqrt (δ^2+t^2)≠0 by linarith [ht.1])
    convert Hlog using 1
    unfold model
    simp only [Pi.add_apply,id_eq]
    field_simp [hs.ne',show t+Real.sqrt (δ^2+t^2)≠0 by linarith [ht.1]] <;> ring
  have hc : Continuous (model δ) := by
    unfold model
    apply Continuous.inv₀ (by fun_prop)
    intro t
    exact (Real.sqrt_pos.2 (by positivity : 0<δ^2+t^2)).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt HD (hc.intervalIntegrable 0 1)]
  simp [Real.sqrt_sq_eq_abs,abs_of_pos hδ]

theorem model_constant_limit :
    Tendsto (fun r : ℝ => (∫ t in Ioo (0:ℝ) 1, model (1-r) t)+Real.log (1-r))
      (𝓝[<] (1:ℝ)) (𝓝 (Real.log 2)) := by
  have HC : ContinuousAt (fun r : ℝ => Real.log (1+Real.sqrt ((1-r)^2+1))) 1 := by
    apply ContinuousAt.log (by fun_prop)
    positivity
  have H := HC.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))
  norm_num at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Iio (1:ℝ))] with r hr
  rw [model_integral (1-r) (sub_pos.mpr hr)]
  ring

theorem K_neg_one (t : ℝ) : K (-1) t=1/2 := by norm_num [K]

theorem negative_integral_limit (a : ℝ) :
    Tendsto (fun r => ∫ t in Ioi (0:ℝ), HilbertStatement.v a t*K (-r) t)
      (𝓝[<] (1:ℝ)) (𝓝 (∫ t in Ioi (0:ℝ), HilbertStatement.v a t*(1/2))) := by
  have hnear : ∀ᶠ r : ℝ in 𝓝[<] (1:ℝ), 1/2≤r ∧ r<1 := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num : (1/2:ℝ)<1)),self_mem_nhdsWithin] with r h1 h2
    exact ⟨h1.le,h2⟩
  apply tendsto_integral_filter_of_dominated_convergence (fun t => |HilbertStatement.v a t|)
  · exact Filter.Eventually.of_forall (fun r => ((HilbertStatement.v_measurable a).mul (by unfold K; fun_prop)).aestronglyMeasurable)
  · filter_upwards [hnear] with r hr
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (K_pos _ _ (by linarith [hr.1])).le]
    apply mul_le_of_le_one_right (abs_nonneg _)
    have H := K_bound (-r) t (by linarith [hr.1])
    rw [sub_neg_eq_add] at H
    exact H.trans ((inv_le_one₀ (by linarith [hr.1] : 0<1+r)).mpr (by linarith [hr.1]))
  · exact (HilbertStatement.v_integrable a).abs
  · filter_upwards with t
    have H : ContinuousAt (fun r : ℝ => K (-r) t) 1 := by
      unfold K
      apply ContinuousAt.inv₀ (by fun_prop)
      norm_num
    have HC : ContinuousAt (fun r : ℝ => HilbertStatement.v a t*K (-r) t) 1 := continuousAt_const.mul H
    have H' := HC.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))
    rw [K_neg_one] at H'
    exact H'

theorem f_zero_half (a : ℝ) (ha : 0<a) :
    (∫ t in Ioi (0:ℝ), HilbertStatement.v a t*(1/2))=FourierIdentity.f a 0/4 := by
  have H := f_forward a ha 0
  simp only [mul_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_mul] at H
  rw [integral_complex_ofReal] at H
  have Hreal : FourierIdentity.f a 0=∫ t, HilbertStatement.v a t := by exact_mod_cast H
  have HE := integral_add_compl (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ))) (FourierPair.v_integrable a)
  rw [compl_Ioi,← neg_zero,← integral_comp_neg_Ioi,neg_zero] at HE
  simp_rw [FourierPair.v_even] at HE
  rw [integral_mul_const]
  linarith

#print axioms model_integral
#print axioms model_constant_limit
#print axioms negative_integral_limit
#print axioms f_zero_half
end ReferenceAbelConstant
