import Mathlib.Probability.Moments.MGFAnalytic

open MeasureTheory ProbabilityTheory Set Filter Complex
open scoped Topology

namespace ExponentialMomentUniqueness

theorem exp_strip (μ : Measure ℝ) (s : ℝ) (hs : 0<s)
    (h : Integrable (fun x : ℝ => Real.exp (s*|x|)) μ) :
    Ioo (-s) s ⊆ interior (integrableExpSet id μ) := by
  apply interior_maximal _ isOpen_Ioo
  intro t ht
  have ht' : |t|≤s := abs_le.mpr ⟨ht.1.le,ht.2.le⟩
  change Integrable (fun x : ℝ => Real.exp (t*x)) μ
  apply Integrable.mono' h ((by fun_prop : Continuous (fun x : ℝ => Real.exp (t*x)))).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.mpr
  calc
    t*x ≤ |t*x| := le_abs_self _
    _ = |t| *|x| := abs_mul _ _
    _ ≤ s*|x| := mul_le_mul_of_nonneg_right ht' (abs_nonneg _)

/-- Two finite positive measures with an exponential absolute moment and
the same moments are equal. This is a rigorous uniqueness criterion for the
symmetrized signed-density argument used in polynomial completeness. -/
theorem measure_eq_of_moments (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (s : ℝ) (hs : 0<s)
    (hμ : Integrable (fun x : ℝ => Real.exp (s*|x|)) μ)
    (hν : Integrable (fun x : ℝ => Real.exp (s*|x|)) ν)
    (hm : ∀ n : ℕ, (∫ x, x^n ∂μ) = ∫ x, x^n ∂ν) : μ=ν := by
  let U : Set ℂ := {z | z.re ∈ Ioo (-s) s}
  have hU : IsPreconnected U := ((convex_Ioo (-s) s).linear_preimage Complex.reLm).isPreconnected
  have hzero : (0:ℂ) ∈ U := by simpa [U] using hs
  have hUμ : U ⊆ {z : ℂ | z.re ∈ interior (integrableExpSet id μ)} :=
    fun z hz => exp_strip μ s hs hμ hz
  have hUν : U ⊆ {z : ℂ | z.re ∈ interior (integrableExpSet id ν)} :=
    fun z hz => exp_strip ν s hs hν hz
  have haμ := (analyticOnNhd_complexMGF (X:=id) (μ:=μ)).mono hUμ
  have haν := (analyticOnNhd_complexMGF (X:=id) (μ:=ν)).mono hUν
  have hder (n : ℕ) : iteratedDeriv n (complexMGF id μ) 0 =
      iteratedDeriv n (complexMGF id ν) 0 := by
    rw [iteratedDeriv_complexMGF (hUμ hzero),iteratedDeriv_complexMGF (hUν hzero)]
    simp only [id_eq,zero_mul,exp_zero,mul_one,← ofReal_pow,integral_complex_ofReal]
    exact congrArg (fun r : ℝ => (r:ℂ)) (hm n)
  have hseries : (FormalMultilinearSeries.ofScalars ℂ
      (fun n => iteratedDeriv n (complexMGF id μ) 0/n.factorial)) =
      FormalMultilinearSeries.ofScalars ℂ
      (fun n => iteratedDeriv n (complexMGF id ν) 0/n.factorial) := by
    simp_rw [hder]
  have hp := (haμ 0 hzero).hasFPowerSeriesAt
  have hq := (haν 0 hzero).hasFPowerSeriesAt
  rw [hseries] at hp
  have HH : complexMGF id μ =ᶠ[𝓝 (0:ℂ)] complexMGF id ν := by
    have K := hp.sub hq
    rw [sub_self] at K
    filter_upwards [K.eventually_eq_zero] with z hz
    exact sub_eq_zero.mp hz
  have HE := haμ.eqOn_of_preconnected_of_eventuallyEq haν hU hzero HH
  apply Measure.ext_of_charFun
  funext t
  have H := HE (show (t:ℂ)*I ∈ U by simp [U,hs])
  rw [charFun_apply_real,charFun_apply_real]
  simp only [complexMGF,id_eq] at H
  convert H using 1 <;> apply integral_congr_ae <;> filter_upwards with x <;> congr 1 <;> ring

#print axioms exp_strip
#print axioms measure_eq_of_moments
end ExponentialMomentUniqueness
