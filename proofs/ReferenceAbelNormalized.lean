import ReferenceAbelAsymptotic

open MeasureTheory Set Filter
open scoped Topology
namespace ReferenceAbelNormalized
open ReferenceEvenKernel ReferenceAbelIntegral ReferenceAbelAsymptotic ReferenceFourierMoments
open HilbertStatement
set_option maxHeartbeats 1000000

theorem near_one : ∀ᶠ r : ℝ in 𝓝[<] (1:ℝ), 0<r ∧ r<1 := by
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num : (0:ℝ)<1)),self_mem_nhdsWithin] with r h1 h2
  exact ⟨h1,h2⟩

theorem log_ratio_limit :
    Tendsto (fun r : ℝ => -Real.log r/(1-r)) (𝓝[<] (1:ℝ)) (𝓝 1) := by
  have HC : ContinuousAt (fun r : ℝ => r⁻¹) 1 := continuousAt_id.inv₀ (by norm_num)
  have HH : Tendsto (fun r : ℝ => r⁻¹) (𝓝[<] (1:ℝ)) (𝓝 1) := by
    simpa using HC.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds HH
  · filter_upwards [near_one] with r hr
    apply (le_div_iff₀ (sub_pos.mpr hr.2)).mpr
    linarith [Real.log_le_sub_one_of_pos hr.1]
  · filter_upwards [near_one] with r hr
    apply (div_le_iff₀ (sub_pos.mpr hr.2)).mpr
    have H := Real.log_le_sub_one_of_pos (inv_pos.mpr hr.1)
    rw [Real.log_inv] at H
    simpa only [mul_sub,mul_one,inv_mul_cancel₀ hr.1.ne'] using H

theorem log_normalize_limit :
    Tendsto (fun r : ℝ => Real.log (-2*Real.log r)-Real.log (1-r)) (𝓝[<] (1:ℝ)) (𝓝 (Real.log 2)) := by
  have H := log_ratio_limit.const_mul (2:ℝ)
  have H' := (Real.continuousAt_log (show (2*1:ℝ)≠0 by norm_num)).tendsto.comp H
  simp only [mul_one] at H'
  apply H'.congr'
  filter_upwards [near_one] with r hr
  change Real.log (2*(-Real.log r/(1-r)))=Real.log (-2*Real.log r)-Real.log (1-r)
  rw [← Real.log_div (show -2*Real.log r≠0 by
    have H := Real.log_neg hr.1 hr.2
    nlinarith) (sub_pos.mpr hr.2).ne']
  apply congrArg Real.log
  ring

theorem f_zero_exact (a : ℝ) (ha : 0<a) :
    FourierIdentity.f a 0=Real.log ((Real.cosh (Real.pi*a)-1)/(4*a^2)) := by
  unfold FourierIdentity.f
  have H := PositiveHilbertFactor.hX_identity a 0
  norm_num at H
  congr 1
  field_simp [ha.ne']
  nlinarith [H]

theorem abel_series_real (a r : ℝ) (ha : 0<a) (hr0 : 0≤r) (hr : r<1) :
    (∑' n : ℕ, b a (2*n)*r^(2*n))=∫ t in Ioi (0:ℝ), integrand a r t := by
  have Hnorm := Aterm_integral_norm_summable a r hr0 hr
  have Hs : Summable (fun n : ℕ => ∫ t, Aterm a r n t) :=
    Summable.of_norm_bounded Hnorm (fun _ => norm_integral_le_integral_norm _)
  have E (n : ℕ) : (b a (2*n):ℂ)*(r:ℂ)^(2*n)=∫ t, Aterm a r n t := by
    rw [b_fourier a ha,← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with t
    unfold Aterm
    ring
  have Hs' : Summable (fun n : ℕ => (b a (2*n):ℂ)*(r:ℂ)^(2*n)) :=
    Hs.congr (fun n => (E n).symm)
  have HH := Complex.reCLM.hasSum Hs'.hasSum
  rw [reference_abel_integral a r ha hr0 hr] at HH
  have Hreal : HasSum (fun n : ℕ => b a (2*n)*r^(2*n)) (∫ t in Ioi (0:ℝ), integrand a r t) := by
    convert HH using 1
    funext n
    simp [← Complex.ofReal_pow,← Complex.ofReal_mul]
  exact Hreal.tsum_eq

/-- The article's Abel-regularized linear trace asymptotic with the
correct constant (before the signed unsmoothing step). -/
theorem abel_linear_constant (a : ℝ) (ha : 0<a) :
    Tendsto (fun r : ℝ => (∑' n : ℕ, b a (2*n)*r^(2*n))+v0 a*Real.log (-2*Real.log r))
      (𝓝[<] (1:ℝ)) (𝓝 (Lstar a (Real.cosh (Real.pi*a))-Real.eulerMascheroniConstant*v0 a-Qv a)) := by
  have H := (reference_abel_asymptotic a ha).add (log_normalize_limit.const_mul (v0 a))
  rw [f_zero_exact a ha] at H
  have E : (∫ t in Ioi (0:ℝ), LIntegrand a t)+v0 a*Real.log 2+
      Real.log ((Real.cosh (Real.pi*a)-1)/(4*a^2))/4+v0 a*Real.log 2 =
      Lstar a (Real.cosh (Real.pi*a))-Real.eulerMascheroniConstant*v0 a-Qv a := by
    unfold Lstar LIntegrand
    rw [show Real.log 4=Real.log 2+Real.log 2 by rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num]
    ring
  rw [E] at H
  apply H.congr'
  filter_upwards [near_one] with r hr
  rw [abel_series_real a r ha hr.1.le hr.2]
  ring

#print axioms log_ratio_limit
#print axioms log_normalize_limit
#print axioms f_zero_exact
#print axioms abel_series_real
#print axioms abel_linear_constant
end ReferenceAbelNormalized
