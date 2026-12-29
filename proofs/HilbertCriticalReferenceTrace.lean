import HilbertCriticalFourier
import HilbertCriticalConstants
import ReferenceUnsmoothing
open MeasureTheory Set Filter Complex
open scoped Topology FourierTransform
namespace HilbertCriticalReferenceTrace
open ReferencePollaczek ReferenceJointSeries ReferenceMomentRecurrence ReferenceFullMomentBound FourierIdentity FourierPair
  ReferenceFourierMoments ReferenceAbelIntegral ReferenceAbelConstant ReferenceAbelAsymptotic ReferenceAbelNormalized
  ReferenceUnsmoothing ReferenceEvenKernel ReferenceAbelEstimates ReferenceAbelLimit SignedAbelTests HilbertStatement
  HilbertCriticalFourier HilbertCriticalConstants
set_option maxHeartbeats 1500000

noncomputable def Kcrit : ℝ := Lcrit-Real.eulerMascheroniConstant*v0 0-Qv 0

theorem f_zero_crit : FourierIdentity.f 0 0=Real.log (Real.pi^2/8) := by
  unfold FourierIdentity.f
  rw [critical_h]

theorem f_forward_crit (x : ℝ) :
    (f 0 x:ℂ)=∫ t : ℝ, exp (((t*x:ℝ):ℂ)*I)*(HilbertStatement.v 0 t:ℂ) := by
  have H := fourier_v_zero (-x/(2*Real.pi))
  rw [show 2*Real.pi*(-x/(2*Real.pi))= -x by field_simp [Real.pi_ne_zero],f_even,
    Real.fourierIntegral_real_eq_integral_exp_smul] at H
  rw [← H]
  apply integral_congr_ae
  filter_upwards with t
  congr 2
  push_cast
  field_simp [Real.pi_ne_zero]
  <;> ring


theorem b_fourier_crit (n : ℕ) :
    (b 0 n:ℂ)=∫ t : ℝ, (HilbertStatement.v 0 t:ℂ)*moment t n n := by
  have H := integral_integral_swap (μ:=volume) (ν:=volume) (f:=ReferenceFourierMoments.F 0 n) (F_integrable 0 n)
  have HL : (∫ x : ℝ, ∫ t : ℝ, ReferenceFourierMoments.F 0 n x t)=(b 0 n:ℂ) := by
    unfold b
    rw [← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards with x
    unfold ReferenceFourierMoments.F
    rw [integral_mul_const,← f_forward_crit]
    push_cast
    ring
  have HR : (∫ t : ℝ, ∫ x : ℝ, ReferenceFourierMoments.F 0 n x t)=∫ t : ℝ, (HilbertStatement.v 0 t:ℂ)*moment t n n := by
    apply integral_congr_ae
    filter_upwards with t
    unfold moment
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    unfold ReferenceFourierMoments.F
    push_cast
    rw [pow_two]
    ring
  exact HL.symm.trans (H.trans HR)


theorem reference_abel_integral_crit (r : ℝ) (hr0 : 0≤r) (hr : r<1) :
    (∑' n : ℕ, (b 0 (2*n):ℂ)*(r:ℂ)^(2*n))=
      (∫ t in Ioi (0:ℝ), integrand 0 r t : ℝ) := by
  have E (n : ℕ) : (b 0 (2*n):ℂ)*(r:ℂ)^(2*n)=∫ t, Aterm 0 r n t := by
    rw [b_fourier_crit,← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with t
    unfold Aterm
    ring
  simp_rw [E]
  rw [integral_tsum_of_summable_integral_norm (Aterm_integrable 0 r hr0) (Aterm_integral_norm_summable 0 r hr0 hr)]
  have EE (t : ℝ) : (∑' n, Aterm 0 r n t)=(1/2:ℂ)*(integrand 0 r t:ℂ) := by
    unfold Aterm
    rw [tsum_mul_left,even_series t r hr0 hr]
    unfold integrand
    push_cast
    ring
  simp_rw [EE]
  rw [integral_const_mul,integral_complex_ofReal,integrand_half 0 r hr0 hr]
  push_cast
  ring


theorem f_zero_half_crit :
    (∫ t in Ioi (0:ℝ), HilbertStatement.v 0 t*(1/2))=FourierIdentity.f 0 0/4 := by
  have H := f_forward_crit 0
  simp only [mul_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_mul] at H
  rw [integral_complex_ofReal] at H
  have Hreal : FourierIdentity.f 0 0=∫ t, HilbertStatement.v 0 t := by exact_mod_cast H
  have HE := integral_add_compl (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ))) (FourierPair.v_integrable 0)
  rw [compl_Ioi,← neg_zero,← integral_comp_neg_Ioi,neg_zero] at HE
  simp_rw [FourierPair.v_even] at HE
  rw [integral_mul_const]
  linarith


theorem reference_abel_asymptotic_crit :
    Tendsto (fun r => (∫ t in Ioi (0:ℝ), integrand 0 r t)+HilbertStatement.v0 0*Real.log (1-r))
      (𝓝[<] (1:ℝ))
      (𝓝 ((∫ t in Ioi (0:ℝ), HilbertStatement.LIntegrand 0 t)+HilbertStatement.v0 0*Real.log 2+FourierIdentity.f 0 0/4)) := by
  have HM := (model_constant_limit).const_mul (HilbertStatement.v0 0)
  have HN := negative_integral_limit 0
  rw [f_zero_half_crit] at HN
  have H := ((rem_integral_limit 0).add HM).add HN
  apply H.congr'
  have hnear : ∀ᶠ r : ℝ in 𝓝[<] (1:ℝ), 1/2≤r ∧ r<1 := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num : (1/2:ℝ)<1)),self_mem_nhdsWithin] with r h1 h2
    exact ⟨h1.le,h2⟩
  filter_upwards [hnear] with r hr
  rw [abel_decomposition 0 r (by linarith [hr.1]) hr.2]
  ring


theorem abel_series_real_crit (r : ℝ) (hr0 : 0≤r) (hr : r<1) :
    (∑' n : ℕ, b 0 (2*n)*r^(2*n))=∫ t in Ioi (0:ℝ), integrand 0 r t := by
  have Hnorm := Aterm_integral_norm_summable 0 r hr0 hr
  have Hs : Summable (fun n : ℕ => ∫ t, Aterm 0 r n t) :=
    Summable.of_norm_bounded Hnorm (fun _ => norm_integral_le_integral_norm _)
  have E (n : ℕ) : (b 0 (2*n):ℂ)*(r:ℂ)^(2*n)=∫ t, Aterm 0 r n t := by
    rw [b_fourier_crit,← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with t
    unfold Aterm
    ring
  have Hs' : Summable (fun n : ℕ => (b 0 (2*n):ℂ)*(r:ℂ)^(2*n)) :=
    Hs.congr (fun n => (E n).symm)
  have HH := Complex.reCLM.hasSum Hs'.hasSum
  rw [reference_abel_integral_crit r hr0 hr] at HH
  have Hreal : HasSum (fun n : ℕ => b 0 (2*n)*r^(2*n)) (∫ t in Ioi (0:ℝ), integrand 0 r t) := by
    convert HH using 1
    funext n
    simp [← Complex.ofReal_pow,← Complex.ofReal_mul]
  exact Hreal.tsum_eq


theorem abel_linear_constant_crit :
    Tendsto (fun r : ℝ => (∑' n : ℕ, b 0 (2*n)*r^(2*n))+v0 0*Real.log (-2*Real.log r))
      (𝓝[<] (1:ℝ)) (𝓝 (Lcrit-Real.eulerMascheroniConstant*v0 0-Qv 0)) := by
  have H := (reference_abel_asymptotic_crit).add (log_normalize_limit.const_mul (v0 0))
  rw [f_zero_crit] at H
  have E : (∫ t in Ioi (0:ℝ), LIntegrand 0 t)+v0 0*Real.log 2+
      Real.log (Real.pi^2/8)/4+v0 0*Real.log 2 =
      Lcrit-Real.eulerMascheroniConstant*v0 0-Qv 0 := by
    unfold Lcrit LIntegrand
    rw [show Real.log 4=Real.log 2+Real.log 2 by rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num]
    ring
  rw [E] at H
  apply H.congr'
  filter_upwards [near_one] with r hr
  rw [abel_series_real_crit r hr.1.le hr.2]
  ring


theorem positive_abel_corrected_crit :
    Tendsto (fun r : ℝ => ∑' n : ℕ, corrected 0 n*r^(2*n)) (𝓝[<] (1:ℝ)) (𝓝 (Kcrit)) := by
  obtain ⟨C,hC,HC⟩ := ReferenceCoefficientDecay.b_decay 0
  have H := (abel_linear_constant_crit).add (log_correction_limit.const_mul (v0 0))
  simp only [mul_zero,add_zero] at H
  apply H.congr'
  filter_upwards [near_one] with r hr
  have hr2 : 0≤r^2 := sq_nonneg _
  have hr21 : r^2<1 := by nlinarith [mul_pos hr.1 (sub_pos.mpr hr.2)]
  have HB : Summable (fun n : ℕ => b 0 (2*n)*r^(2*n)) := by
    refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hr2 hr21).mul_left C) (fun n => ?_)
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg hr.1.le _),pow_mul]
    exact mul_le_mul_of_nonneg_right (a_bound _ C hC HC n) (by positivity)
  obtain ⟨HS,HE⟩ := log_harmonic_sum (r^2) (by rw [abs_of_nonneg hr2]; exact hr21)
  have HH : Summable (fun n : ℕ => v0 0/(n:ℝ)*r^(2*n)) := by
    convert HS.mul_left (v0 0) using 1
    funext n
    rw [pow_mul]
    ring
  unfold corrected
  simp_rw [sub_mul]
  rw [HB.tsum_sub HH]
  have E : (∑' n : ℕ, v0 0/(n:ℝ)*r^(2*n)) = v0 0*(-Real.log (1-r^2)) := by
    rw [← HE,← tsum_mul_left]
    apply tsum_congr
    intro n
    rw [pow_mul]
    ring
  rw [E]
  ring


theorem corrected_abel_limit_crit :
    Tendsto (SignedAbelTests.A (corrected 0)) (𝓝[<] (1:ℝ)) (𝓝 (Kcrit)) := by
  have H := (positive_abel_corrected_crit).comp sqrt_tendsto_left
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
  change r*(corrected 0 n*(Real.sqrt r)^(2*n))=corrected 0 n*r^(n+1)
  rw [pow_mul,Real.sq_sqrt hr.1.le,pow_succ]
  ring


theorem corrected_partial_limit_crit :
    Tendsto (fun N => ∑ n∈Finset.range (N+1), corrected 0 n) atTop (𝓝 (Kcrit)) := by
  obtain ⟨C,hC,HC⟩ := corrected_decay 0
  exact SignedAbelTauberian.signed_abel_tauberian _ C _ hC HC (corrected_abel_limit_crit)


theorem reference_partial_trace_crit :
    Tendsto (fun N => (∑ n∈Finset.range (N+1), b 0 (2*n))-v0 0*Real.log (N:ℝ))
      atTop (𝓝 (Lcrit-Qv 0)) := by
  have H := (corrected_partial_limit_crit).add ((Real.tendsto_harmonic_sub_log).const_mul (v0 0))
  have E : Kcrit+v0 0*Real.eulerMascheroniConstant=Lcrit-Qv 0 := by unfold Kcrit; ring
  rw [E] at H
  apply H.congr
  intro N
  unfold corrected
  simp_rw [Finset.sum_sub_distrib,div_eq_mul_inv,← Finset.mul_sum]
  have HH := harmonic_sum_range N
  simp only [one_div] at HH
  rw [HH]
  ring


theorem reference_trace_crit :
    Tendsto (fun N => (∑ n∈Finset.range N, b 0 (2*n))-v0 0*Real.log (N:ℝ))
      atTop (𝓝 (Lcrit-Qv 0)) := by
  obtain ⟨C,hC,HC⟩ := ReferenceCoefficientDecay.b_decay 0
  have HB : Tendsto (fun n : ℕ => b 0 (2*n)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero (fun _ => norm_nonneg _) (fun n => by simpa [Real.norm_eq_abs] using HC n)
    simpa [div_eq_mul_inv] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C
  have H := (reference_partial_trace_crit).sub HB
  simp only [sub_zero] at H
  apply H.congr
  intro N
  rw [Finset.sum_range_succ]
  ring


#print axioms f_forward_crit
#print axioms b_fourier_crit
#print axioms reference_abel_integral_crit
#print axioms f_zero_half_crit
#print axioms reference_abel_asymptotic_crit
#print axioms abel_series_real_crit
#print axioms abel_linear_constant_crit
#print axioms positive_abel_corrected_crit
#print axioms corrected_abel_limit_crit
#print axioms corrected_partial_limit_crit
#print axioms reference_partial_trace_crit
#print axioms reference_trace_crit
#print axioms f_zero_crit
end HilbertCriticalReferenceTrace
