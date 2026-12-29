import ReferenceAbelConstant

open MeasureTheory Set Filter
open scoped Topology
namespace ReferenceAbelAsymptotic
open ReferenceEvenKernel ReferenceAbelEstimates ReferenceAbelIntegral ReferenceAbelLimit ReferenceAbelConstant ReferenceFourierMoments
set_option maxHeartbeats 1000000

theorem vK_integrable (a r : ℝ) (hr : r<1) :
    IntegrableOn (fun t => HilbertStatement.v a t*K r t) (Ioi (0:ℝ)) := by
  have H := (HilbertStatement.v_integrable a).abs.mul_const ((1-r)⁻¹)
  apply Integrable.mono' H ((HilbertStatement.v_measurable a).mul (K_continuous _ hr).measurable).aestronglyMeasurable
  filter_upwards with t
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (K_pos _ _ hr)]
  exact mul_le_mul_of_nonneg_left (K_bound _ _ hr) (abs_nonneg _)

noncomputable def cutoff (a r t : ℝ) := if t<1 then HilbertStatement.v0 a*model (1-r) t else 0

theorem cutoff_integrable (a r : ℝ) (hr : r<1) :
    IntegrableOn (cutoff a r) (Ioi (0:ℝ)) := by
  have HC : Continuous (model (1-r)) := by
    unfold model
    apply Continuous.inv₀ (by fun_prop)
    intro t
    have HP : 0<(1-r)^2 := sq_pos_of_ne_zero (sub_pos.mpr hr).ne'
    exact (Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg HP (sq_nonneg t))).ne'
  have HM : IntegrableOn (model (1-r)) (Ioo (0:ℝ) 1) := by
    rw [← integrableOn_Ioc_iff_integrableOn_Ioo]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp (HC.intervalIntegrable 0 1)
  have E : (cutoff a r)=(Iio (1:ℝ)).indicator (fun t => HilbertStatement.v0 a*model (1-r) t) := by
    funext t
    by_cases ht : t<1
    · simp [cutoff,ht,indicator_of_mem,ht]
    · simp [cutoff,ht,indicator_of_notMem,ht]
  rw [E,IntegrableOn,integrable_indicator_iff measurableSet_Iio,IntegrableOn,Measure.restrict_restrict measurableSet_Iio]
  rw [Set.inter_comm, Ioi_inter_Iio]
  exact HM.const_mul _

theorem cutoff_integral (a r : ℝ) :
    (∫ t in Ioi (0:ℝ), cutoff a r t)=HilbertStatement.v0 a*(∫ t in Ioo (0:ℝ) 1, model (1-r) t) := by
  have E : (cutoff a r)=(Iio (1:ℝ)).indicator (fun t => HilbertStatement.v0 a*model (1-r) t) := by
    funext t
    by_cases ht : t<1
    · simp [cutoff,ht]
    · simp [cutoff,ht]
  rw [E,setIntegral_indicator measurableSet_Iio,Ioi_inter_Iio,integral_const_mul]

theorem abel_decomposition (a r : ℝ) (hr0 : 0≤r) (hr : r<1) :
    (∫ t in Ioi (0:ℝ), integrand a r t)=
      (∫ t in Ioi (0:ℝ), rem a r t)+HilbertStatement.v0 a*(∫ t in Ioo (0:ℝ) 1, model (1-r) t)+
      (∫ t in Ioi (0:ℝ), HilbertStatement.v a t*K (-r) t) := by
  have H := vK_integrable a r hr
  have HN := vK_integrable a (-r) (by linarith)
  have HC := cutoff_integrable a r hr
  have E : (fun t => integrand a r t)=(fun t => HilbertStatement.v a t*K r t+HilbertStatement.v a t*K (-r) t) := by
    funext t; unfold integrand; ring
  have ER : (rem a r)=(fun t => HilbertStatement.v a t*K r t-cutoff a r t) := rfl
  rw [E,integral_add H HN,ER,integral_sub H HC,cutoff_integral]
  ring

/-- Exact reference Abel constant, before changing variable from
1-r to -2 log r. -/
theorem reference_abel_asymptotic (a : ℝ) (ha : 0<a) :
    Tendsto (fun r => (∫ t in Ioi (0:ℝ), integrand a r t)+HilbertStatement.v0 a*Real.log (1-r))
      (𝓝[<] (1:ℝ))
      (𝓝 ((∫ t in Ioi (0:ℝ), HilbertStatement.LIntegrand a t)+HilbertStatement.v0 a*Real.log 2+FourierIdentity.f a 0/4)) := by
  have HM := (model_constant_limit).const_mul (HilbertStatement.v0 a)
  have HN := negative_integral_limit a
  rw [f_zero_half a ha] at HN
  have H := ((rem_integral_limit a).add HM).add HN
  apply H.congr'
  have hnear : ∀ᶠ r : ℝ in 𝓝[<] (1:ℝ), 1/2≤r ∧ r<1 := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num : (1/2:ℝ)<1)),self_mem_nhdsWithin] with r h1 h2
    exact ⟨h1.le,h2⟩
  filter_upwards [hnear] with r hr
  rw [abel_decomposition a r (by linarith [hr.1]) hr.2]
  ring

#print axioms cutoff_integrable
#print axioms abel_decomposition
#print axioms reference_abel_asymptotic
end ReferenceAbelAsymptotic
