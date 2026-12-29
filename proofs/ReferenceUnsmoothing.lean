import ReferenceAbelNormalized
import ReferenceCoefficientDecay
import SignedAbelTauberian
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

open Filter Set
open scoped Topology
namespace ReferenceUnsmoothing
open ReferenceFourierMoments ReferenceAbelNormalized HilbertStatement SignedAbelTests
set_option maxHeartbeats 1000000

noncomputable def corrected (a : ℝ) (n : ℕ) : ℝ := b a (2*n)-v0 a/(n:ℝ)
noncomputable def K (a : ℝ) : ℝ :=
  Lstar a (Real.cosh (Real.pi*a))-Real.eulerMascheroniConstant*v0 a-Qv a

theorem corrected_decay (a : ℝ) :
    ∃ C≥0, ∀ n : ℕ, |corrected a n|≤C/((n:ℝ)+1) := by
  obtain ⟨C,hC,HC⟩ := ReferenceCoefficientDecay.b_decay a
  refine ⟨C+2*|v0 a|,by positivity,fun n => ?_⟩
  unfold corrected
  refine (abs_sub _ _).trans ?_
  rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n),add_div]
  apply add_le_add (HC n)
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simp
  · have H1 := (Nat.cast_pos (α:=ℝ)).mpr hn
    have H2 : 1≤(n:ℝ) := by exact_mod_cast hn
    rw [div_le_div_iff₀ H1 (by positivity : 0<(n:ℝ)+1)]
    nlinarith [mul_nonneg (abs_nonneg (v0 a)) (sub_nonneg.mpr H2)]

theorem log_harmonic_sum (z : ℝ) (hz : |z|<1) :
    Summable (fun n : ℕ => z^n/(n:ℝ)) ∧ (∑' n : ℕ, z^n/(n:ℝ))= -Real.log (1-z) := by
  have H := Real.hasSum_pow_div_log_of_abs_lt_one hz
  have HS : Summable (fun n : ℕ => z^n/(n:ℝ)) := by
    apply (summable_nat_add_iff 1).mp
    simpa only [Nat.cast_add,Nat.cast_one] using H.summable
  refine ⟨HS,?_⟩
  rw [HS.tsum_eq_zero_add]
  simp only [pow_zero,Nat.cast_zero,div_zero,zero_add]
  simpa only [Nat.cast_add,Nat.cast_one] using H.tsum_eq

theorem log_correction_limit :
    Tendsto (fun r : ℝ => Real.log (1-r^2)-Real.log (-2*Real.log r)) (𝓝[<] (1:ℝ)) (𝓝 0) := by
  have H : Tendsto (fun r : ℝ => Real.log (1+r)) (𝓝[<] (1:ℝ)) (𝓝 (Real.log 2)) := by
    have H' : ContinuousAt (fun r : ℝ => Real.log (1+r)) 1 := (continuous_const.add continuous_id).continuousAt.log (by norm_num)
    convert H'.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio (1:ℝ))) using 1 <;> norm_num
  have HH := H.sub log_normalize_limit
  simp only [sub_self] at HH
  apply HH.congr'
  filter_upwards [near_one] with r hr
  rw [show 1-r^2=(1-r)*(1+r) by ring,Real.log_mul (sub_pos.mpr hr.2).ne' (show 1+r≠0 by linarith [hr.1])]
  ring

theorem positive_abel_corrected (a : ℝ) (ha : 0<a) :
    Tendsto (fun r : ℝ => ∑' n : ℕ, corrected a n*r^(2*n)) (𝓝[<] (1:ℝ)) (𝓝 (K a)) := by
  obtain ⟨C,hC,HC⟩ := ReferenceCoefficientDecay.b_decay a
  have H := (abel_linear_constant a ha).add (log_correction_limit.const_mul (v0 a))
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
  have HH : Summable (fun n : ℕ => v0 a/(n:ℝ)*r^(2*n)) := by
    convert HS.mul_left (v0 a) using 1
    funext n
    rw [pow_mul]
    ring
  unfold corrected
  simp_rw [sub_mul]
  rw [HB.tsum_sub HH]
  have E : (∑' n : ℕ, v0 a/(n:ℝ)*r^(2*n)) = v0 a*(-Real.log (1-r^2)) := by
    rw [← HE,← tsum_mul_left]
    apply tsum_congr
    intro n
    rw [pow_mul]
    ring
  rw [E]
  ring

theorem sqrt_tendsto_left : Tendsto Real.sqrt (𝓝[<] (1:ℝ)) (𝓝[<] (1:ℝ)) := by
  apply tendsto_inf.mpr
  constructor
  · have H : ContinuousAt Real.sqrt 1 := Real.continuous_sqrt.continuousAt
    simpa using H.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))
  · apply tendsto_principal.mpr
    filter_upwards [near_one] with r hr
    exact (Real.sqrt_lt_sqrt hr.1.le hr.2).trans_eq Real.sqrt_one

theorem corrected_abel_limit (a : ℝ) (ha : 0<a) :
    Tendsto (SignedAbelTests.A (corrected a)) (𝓝[<] (1:ℝ)) (𝓝 (K a)) := by
  have H := (positive_abel_corrected a ha).comp sqrt_tendsto_left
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

theorem corrected_partial_limit (a : ℝ) (ha : 0<a) :
    Tendsto (fun N => ∑ n∈Finset.range (N+1), corrected a n) atTop (𝓝 (K a)) := by
  obtain ⟨C,hC,HC⟩ := corrected_decay a
  exact SignedAbelTauberian.signed_abel_tauberian _ C _ hC HC (corrected_abel_limit a ha)

theorem harmonic_sum_range (N : ℕ) :
    (∑ n∈Finset.range (N+1), (1:ℝ)/(n:ℝ))=(harmonic N:ℝ) := by
  induction N with
  | zero => simp [harmonic_zero]
  | succ N ih =>
    rw [Finset.sum_range_succ,ih,harmonic_succ]
    push_cast
    rw [one_div]

/-- Ordinary, unregularized finite reference trace asymptotic, including
the cancellation of Euler's constant in the signed Tauberian step. -/
theorem reference_partial_trace (a : ℝ) (ha : 0<a) :
    Tendsto (fun N => (∑ n∈Finset.range (N+1), b a (2*n))-v0 a*Real.log (N:ℝ))
      atTop (𝓝 (Lstar a (Real.cosh (Real.pi*a))-Qv a)) := by
  have H := (corrected_partial_limit a ha).add ((Real.tendsto_harmonic_sub_log).const_mul (v0 a))
  have E : K a+v0 a*Real.eulerMascheroniConstant=Lstar a (Real.cosh (Real.pi*a))-Qv a := by unfold K; ring
  rw [E] at H
  apply H.congr
  intro N
  unfold corrected
  simp_rw [Finset.sum_sub_distrib,div_eq_mul_inv,← Finset.mul_sum]
  have HH := harmonic_sum_range N
  simp only [one_div] at HH
  rw [HH]
  ring

theorem reference_trace (a : ℝ) (ha : 0<a) :
    Tendsto (fun N => (∑ n∈Finset.range N, b a (2*n))-v0 a*Real.log (N:ℝ))
      atTop (𝓝 (Lstar a (Real.cosh (Real.pi*a))-Qv a)) := by
  obtain ⟨C,hC,HC⟩ := ReferenceCoefficientDecay.b_decay a
  have HB : Tendsto (fun n : ℕ => b a (2*n)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero (fun _ => norm_nonneg _) (fun n => by simpa [Real.norm_eq_abs] using HC n)
    simpa [div_eq_mul_inv] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C
  have H := (reference_partial_trace a ha).sub HB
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
end ReferenceUnsmoothing
