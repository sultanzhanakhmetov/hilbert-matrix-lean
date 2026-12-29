import Hilbert18MinusAbelNormalized
import Hilbert18MinusCoefficientDecay
import ReferenceUnsmoothing
open MeasureTheory Set Filter
open scoped Topology
namespace Hilbert18MinusReferenceTrace
open Hilbert18MinusReferenceMoments Hilbert18MinusAbelNormalized Hilbert18MinusKernel ReferenceAbelNormalized SignedAbelTests ReferenceUnsmoothing
open Hilbert18MinusKernel
set_option maxHeartbeats 1500000
noncomputable def corrected (a : ℝ) (n : ℕ) : ℝ := b a (2*n)-w0 a/(n:ℝ)
noncomputable def K (a : ℝ) : ℝ :=
  L a-Real.eulerMascheroniConstant*w0 a

theorem corrected_decay (a : ℝ) (ha:0≤a) (ha1:True) :
    ∃ C≥0, ∀ n : ℕ, |corrected a n|≤C/((n:ℝ)+1) := by
  obtain ⟨C,hC,HC⟩ := Hilbert18MinusCoefficientDecay.b_decay a ha ha1
  refine ⟨C+2*|w0 a|,by positivity,fun n => ?_⟩
  unfold corrected
  refine (abs_sub _ _).trans ?_
  rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n),add_div]
  apply add_le_add (HC n)
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simp
  · have H1 := (Nat.cast_pos (α:=ℝ)).mpr hn
    have H2 : 1≤(n:ℝ) := by exact_mod_cast hn
    rw [div_le_div_iff₀ H1 (by positivity : 0<(n:ℝ)+1)]
    nlinarith [mul_nonneg (abs_nonneg (w0 a)) (sub_nonneg.mpr H2)]

theorem positive_abel_corrected (a : ℝ) (ha:0≤a) (ha1:True) :
    Tendsto (fun r : ℝ => ∑' n : ℕ, corrected a n*r^(2*n)) (𝓝[<] (1:ℝ)) (𝓝 (K a)) := by
  obtain ⟨C,hC,HC⟩ := Hilbert18MinusCoefficientDecay.b_decay a ha ha1
  have H := (abel_linear_constant a ha ha1).add (log_correction_limit.const_mul (w0 a))
  simp only [mul_zero,add_zero] at H
  apply H.congr'
  filter_upwards [near_one] with r hr
  have hr2 : 0≤r^2 := sq_nonneg _
  have hr21 : r^2<1 := by nlinarith [mul_pos hr.1 (sub_pos.mpr hr.2)]
  have HB : Summable (fun n : ℕ => b a (2*n)*r^(2*n)) := by
    refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hr2 hr21).mul_left C) (fun n => ?_)
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg hr.1.le _),pow_mul]
    exact mul_le_mul_of_nonneg_right (a_bound _ C hC HC n) (by positivity)
  obtain ⟨HS,HE⟩ := log_harmonic_sum (r^2) (by rw [abs_of_nonneg hr2]; exact hr21)
  have HH : Summable (fun n : ℕ => w0 a/(n:ℝ)*r^(2*n)) := by
    convert HS.mul_left (w0 a) using 1
    funext n
    rw [pow_mul]
    ring
  unfold corrected
  simp_rw [sub_mul]
  rw [HB.tsum_sub HH]
  have E : (∑' n : ℕ, w0 a/(n:ℝ)*r^(2*n)) = w0 a*(-Real.log (1-r^2)) := by
    rw [← HE,← tsum_mul_left]
    apply tsum_congr
    intro n
    rw [pow_mul]
    ring
  rw [E]
  ring

theorem corrected_abel_limit (a : ℝ) (ha:0≤a) (ha1:True) :
    Tendsto (SignedAbelTests.A (corrected a)) (𝓝[<] (1:ℝ)) (𝓝 (K a)) := by
  have H := (positive_abel_corrected a ha ha1).comp sqrt_tendsto_left
  have H1 : Tendsto (fun r : ℝ => r) (𝓝[<] (1:ℝ)) (𝓝 1) := tendsto_id.mono_right nhdsWithin_le_nhds
  have HH := H1.mul H
  simp only [one_mul] at HH
  apply HH.congr'
  filter_upwards [near_one] with r hr
  unfold SignedAbelTests.A
  simp only [Function.comp_apply]
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  change r*(corrected a n*(Real.sqrt r)^(2*n))=corrected a n*r^(n+1)
  rw [pow_mul,Real.sq_sqrt hr.1.le,pow_succ]
  ring

theorem corrected_partial_limit (a : ℝ) (ha:0≤a) (ha1:True) :
    Tendsto (fun N => ∑ n∈Finset.range (N+1), corrected a n) atTop (𝓝 (K a)) := by
  obtain ⟨C,hC,HC⟩ := corrected_decay a ha ha1
  exact SignedAbelTauberian.signed_abel_tauberian _ C _ hC HC (corrected_abel_limit a ha ha1)

theorem reference_partial_trace (a : ℝ) (ha:0≤a) (ha1:True) :
    Tendsto (fun N => (∑ n∈Finset.range (N+1), b a (2*n))-w0 a*Real.log (N:ℝ))
      atTop (𝓝 (L a)) := by
  have H := (corrected_partial_limit a ha ha1).add ((Real.tendsto_harmonic_sub_log).const_mul (w0 a))
  have E : K a+w0 a*Real.eulerMascheroniConstant=L a := by unfold K; ring
  rw [E] at H
  apply H.congr
  intro N
  unfold corrected
  simp_rw [Finset.sum_sub_distrib,div_eq_mul_inv,← Finset.mul_sum]
  have HH := harmonic_sum_range N
  simp only [one_div] at HH
  rw [HH]
  ring

theorem reference_trace (a : ℝ) (ha:0≤a) (ha1:True) :
    Tendsto (fun N => (∑ n∈Finset.range N, b a (2*n))-w0 a*Real.log (N:ℝ))
      atTop (𝓝 (L a)) := by
  obtain ⟨C,hC,HC⟩ := Hilbert18MinusCoefficientDecay.b_decay a ha ha1
  have HB : Tendsto (fun n : ℕ => b a (2*n)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero (fun _ => norm_nonneg _) (fun n => by simpa [Real.norm_eq_abs] using HC n)
    simpa [div_eq_mul_inv] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C
  have H := (reference_partial_trace a ha ha1).sub HB
  simp only [sub_zero] at H
  apply H.congr
  intro N
  rw [Finset.sum_range_succ]
  ring

#print axioms corrected_decay
#print axioms positive_abel_corrected
#print axioms corrected_abel_limit
#print axioms corrected_partial_limit
#print axioms reference_partial_trace
#print axioms reference_trace
end Hilbert18MinusReferenceTrace
