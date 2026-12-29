import ReferenceEvenKernel
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Hilbert18MinusReferenceMoments

open MeasureTheory Set Filter Complex
open scoped Topology
namespace Hilbert18MinusAbelIntegral
open ReferenceMomentRecurrence ReferenceMomentBound Hilbert18MinusReferenceMoments ReferenceEvenKernel Hilbert18MinusIntegrable Hilbert18MinusKernelDecay
open Hilbert18MinusKernel
set_option maxHeartbeats 1000000

noncomputable def Aterm (a r : ℝ) (n : ℕ) (t : ℝ) : ℂ :=
  (Hilbert18MinusKernel.w a t:ℂ)*(moment t (2*n) (2*n)*(r:ℂ)^(2*n))

theorem Aterm_bound (a r : ℝ) (hr0 : 0≤r) (n : ℕ) (t : ℝ) :
    ‖Aterm a r n t‖≤|Hilbert18MinusKernel.w a t| * r^(2*n) := by
  unfold Aterm
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr0]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (by positivity) (moment_diagonal_bound t _)) (abs_nonneg _)

theorem Aterm_integrable (a r : ℝ) (ha:0≤a) (ha1:True) (hr0 : 0≤r) (n : ℕ) : Integrable (Aterm a r n) := by
  have HM := (w_integrable a ha ha1).abs.mul_const (r^(2*n))
  apply Integrable.mono' HM
  · have H1 := (w_contDiff a).continuous
    have H2 := moment_continuous (2*n)
    exact (by unfold Aterm; fun_prop : Continuous (Aterm a r n)).aestronglyMeasurable
  · filter_upwards with t
    exact Aterm_bound a r hr0 n t

theorem Aterm_integral_norm_summable (a r : ℝ) (ha:0≤a) (ha1:True) (hr0 : 0≤r) (hr : r<1) :
    Summable (fun n => ∫ t, ‖Aterm a r n t‖) := by
  have HR : r^2<1 := by nlinarith [mul_pos (sub_pos.mpr hr) (show 0<1+r by linarith)]
  have H := (summable_geometric_of_lt_one (sq_nonneg r) HR).mul_left (∫ t, |Hilbert18MinusKernel.w a t|)
  apply Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _)) _ H
  intro n
  have HB := integral_mono (Aterm_integrable a r ha ha1 hr0 n).norm ((w_integrable a ha ha1).abs.mul_const (r^(2*n)))
    (Aterm_bound a r hr0 n)
  rw [integral_mul_const,pow_mul] at HB
  exact HB

noncomputable def integrand (a r : ℝ) (t : ℝ) :=
  Hilbert18MinusKernel.w a t*(K r t+K (-r) t)

theorem integrand_integrable (a r : ℝ) (ha:0≤a) (ha1:True) (hr0 : 0≤r) (hr : r<1) : Integrable (integrand a r) := by
  have hrneg : -r<1 := by linarith
  have HM := (w_integrable a ha ha1).abs.mul_const ((1-r)⁻¹+(1+r)⁻¹)
  apply Integrable.mono' HM
  · exact (((w_contDiff a).continuous).mul ((K_continuous _ hr).add (K_continuous _ hrneg))).aestronglyMeasurable
  · filter_upwards with t
    unfold integrand
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (add_nonneg (K_pos _ _ hr).le (K_pos _ _ hrneg).le)]
    refine mul_le_mul_of_nonneg_left (add_le_add (K_bound _ _ hr) (by simpa only [sub_neg_eq_add] using K_bound (-r) t hrneg)) (abs_nonneg _)

theorem integrand_even (a r t : ℝ) : integrand a r (-t)=integrand a r t := by
  unfold integrand
  rw [Hilbert18MinusKernel.w_even,K_even,K_even]

theorem integrand_half (a r : ℝ) (ha:0≤a) (ha1:True) (hr0 : 0≤r) (hr : r<1) :
    (∫ t, integrand a r t)=2*(∫ t in Ioi (0:ℝ), integrand a r t) := by
  have H := integral_add_compl (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ))) (integrand_integrable a r ha ha1 hr0 hr)
  rw [compl_Ioi,← neg_zero,← integral_comp_neg_Ioi,neg_zero] at H
  simp_rw [integrand_even] at H
  linarith

/-- Exact Abel generating integral for the article's reference diagonal
coefficients, for every 0≤r<1. -/
theorem reference_abel_integral (a r : ℝ) (ha:0≤a) (ha1:True) (hr0 : 0≤r) (hr : r<1) :
    (∑' n : ℕ, (b a (2*n):ℂ)*(r:ℂ)^(2*n))=
      (∫ t in Ioi (0:ℝ), integrand a r t : ℝ) := by
  have E (n : ℕ) : (b a (2*n):ℂ)*(r:ℂ)^(2*n)=∫ t, Aterm a r n t := by
    rw [b_fourier a ha ha1,← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with t
    unfold Aterm
    ring
  simp_rw [E]
  rw [integral_tsum_of_summable_integral_norm (Aterm_integrable a r ha ha1 hr0) (Aterm_integral_norm_summable a r ha ha1 hr0 hr)]
  have EE (t : ℝ) : (∑' n, Aterm a r n t)=(1/2:ℂ)*(integrand a r t:ℂ) := by
    unfold Aterm
    rw [tsum_mul_left,even_series t r hr0 hr]
    unfold integrand
    push_cast
    ring
  simp_rw [EE]
  rw [integral_const_mul,integral_complex_ofReal,integrand_half a r ha ha1 hr0 hr]
  push_cast
  ring

#print axioms Aterm_integral_norm_summable
#print axioms integrand_integrable
#print axioms reference_abel_integral
end Hilbert18MinusAbelIntegral
