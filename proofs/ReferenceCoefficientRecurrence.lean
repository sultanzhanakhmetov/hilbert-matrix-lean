import ReferenceJointSeries
import DoubleSeriesShift

open MeasureTheory Complex
open scoped Topology
namespace ReferenceCoefficientRecurrence
open ReferenceJointSeries ReferenceJointKernel DoubleSeriesShift ComplexSeriesUniqueness
set_option maxHeartbeats 1000000

noncomputable def A (t : ℝ) : Array := fun mn => ∫ x, F (1/8) (1/8) t mn x

theorem A_norm (t : ℝ) : Summable (fun mn => ‖A t mn‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_integral_le_integral_norm _)
    (F_integral_summable (1/8) (1/8) t (by norm_num) (by norm_num))

theorem eval_A (t r s : ℝ) (hr : |r|≤1) (hs : |s|≤1) :
    Eval (A t) r s=(denom (r/8) (s/8) t)⁻¹ := by
  have E (mn : ℕ×ℕ) :
      A t mn*(r:ℂ)^mn.1*(s:ℂ)^mn.2=∫ x, F (r/8) (s/8) t mn x := by
    unfold A
    rw [← integral_mul_const,← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with x
    unfold F
    push_cast
    simp only [div_pow,one_pow]
    ring
  unfold Eval
  simp_rw [E]
  apply joint_series_kernel
  · rw [abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤8)]
    linarith
  · rw [abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤8)]
    linarith

noncomputable def C (t : ℝ) : ℂ := (Real.cosh (t/2):ℂ)
noncomputable def J (t : ℝ) : ℂ := (Real.sinh (t/2):ℂ)*I

noncomputable def B0 (t : ℝ) : Array := fun mn => C t*A t mn
noncomputable def B1 (t : ℝ) : Array := fun mn => (C t/64)*shiftX (shiftY (A t)) mn
noncomputable def B2 (t : ℝ) : Array := fun mn => (J t/8)*shiftX (A t) mn
noncomputable def B3 (t : ℝ) : Array := fun mn => (J t/8)*shiftY (A t) mn
noncomputable def residual (t : ℝ) : Array := fun mn => B0 t mn-B1 t mn-B2 t mn-B3 t mn-origin mn

theorem B0_norm (t : ℝ) : Summable (fun mn => ‖B0 t mn‖) :=
  norm_scale _ (A_norm t) _
theorem B1_norm (t : ℝ) : Summable (fun mn => ‖B1 t mn‖) :=
  norm_scale _ (shiftX_norm _ (shiftY_norm _ (A_norm t))) _
theorem B2_norm (t : ℝ) : Summable (fun mn => ‖B2 t mn‖) :=
  norm_scale _ (shiftX_norm _ (A_norm t)) _
theorem B3_norm (t : ℝ) : Summable (fun mn => ‖B3 t mn‖) :=
  norm_scale _ (shiftY_norm _ (A_norm t)) _

theorem residual_norm (t : ℝ) : Summable (fun mn => ‖residual t mn‖) :=
  norm_sub _ _ (norm_sub _ _ (norm_sub _ _ (norm_sub _ _ (B0_norm t) (B1_norm t)) (B2_norm t)) (B3_norm t)) origin_norm

theorem scaled_denom_ne_zero (t r s : ℝ) (hr : |r|≤1) (hs : |s|≤1) :
    denom (r/8) (s/8) t≠0 := by
  have H : 0<1-r/8*(s/8) := by
    have H' : r*s≤1 := (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_one₀ hr (abs_nonneg _) hs)
    linarith
  intro h
  have h' := congrArg Complex.re h
  have Ereal : (denom (r/8) (s/8) t).re = Real.cosh (t/2)*(1-r/8*(s/8)) := by
    unfold denom
    simp [Complex.mul_re,Complex.mul_im]
    have HC : Complex.cosh ((t:ℂ)/2)=(Real.cosh (t/2):ℂ) := by push_cast; rfl
    have HS : Complex.sinh ((t:ℂ)/2)=(Real.sinh (t/2):ℂ) := by push_cast; rfl
    rw [HC,HS,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
  rw [Ereal,Complex.zero_re] at h'
  have E : 0<Real.cosh (t/2)*(1-r/8*(s/8)) := mul_pos (Real.cosh_pos _) H
  linarith

theorem eval_residual (t r s : ℝ) (hr : |r|≤1) (hs : |s|≤1) : Eval (residual t) r s=0 := by
  unfold residual
  have H0 := B0_norm t
  have H1 := B1_norm t
  have H2 := B2_norm t
  have H3 := B3_norm t
  have H01 := norm_sub _ _ H0 H1
  have H012 := norm_sub _ _ H01 H2
  have H0123 := norm_sub _ _ H012 H3
  rw [eval_sub _ _ H0123 origin_norm r s hr hs,
    eval_sub _ _ H012 H3 r s hr hs,
    eval_sub _ _ H01 H2 r s hr hs,
    eval_sub _ _ H0 H1 r s hr hs,eval_origin]
  unfold B0 B1 B2 B3
  rw [eval_scale,eval_scale,eval_scale,eval_scale,
    eval_shiftX _ (shiftY_norm _ (A_norm t)) r s hr hs,
    eval_shiftY _ (A_norm t) r s hr hs,
    eval_shiftX _ (A_norm t) r s hr hs,
    eval_A t r s hr hs]
  have E : C t*(denom (r/8) (s/8) t)⁻¹-
      C t/64*((r:ℂ)*((s:ℂ)*(denom (r/8) (s/8) t)⁻¹))-
      J t/8*((r:ℂ)*(denom (r/8) (s/8) t)⁻¹)-
      J t/8*((s:ℂ)*(denom (r/8) (s/8) t)⁻¹)-1 =
        denom (r/8) (s/8) t*(denom (r/8) (s/8) t)⁻¹-1 := by
    unfold C J
    unfold denom
    push_cast
    ring
  rw [E,mul_inv_cancel₀ (scaled_denom_ne_zero t r s hr hs),sub_self]

/-- Exact coefficient recurrence from the two-variable generating kernel,
with no unproved coefficient-extraction step. -/
theorem coefficient_recurrence (t : ℝ) (mn : ℕ×ℕ) : residual t mn=0 := by
  apply double_zero _ (residual_norm t) _ mn
  intro r s hr hr1 hs hs1
  exact eval_residual t r s (by rw [abs_of_pos hr]; exact hr1.le) (by rw [abs_of_pos hs]; exact hs1.le)

#print axioms A_norm
#print axioms eval_A
#print axioms eval_residual
#print axioms coefficient_recurrence
end ReferenceCoefficientRecurrence
