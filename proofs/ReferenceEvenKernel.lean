import FourierC2Integrable
import ReferenceDiagonalKernel
import ReferenceNegativeKernel
import ReferenceFourierMoments

open MeasureTheory Set Filter Complex
open scoped Topology FourierTransform
namespace ReferenceEvenKernel
open ReferenceMomentRecurrence ReferenceMomentBound ReferenceFourierMoments ReferencePollaczek ReferenceJointSeries
set_option maxHeartbeats 1000000

noncomputable def K (r t : ℝ) := (Real.sqrt ((1-r)^2+(1+r)^2*Real.sinh (t/2)^2))⁻¹

theorem K_pos (r t : ℝ) (hr : r<1) : 0<K r t := by
  unfold K
  apply inv_pos.mpr
  apply Real.sqrt_pos.2
  have HP : 0<(1-r)^2 := sq_pos_of_ne_zero (by linarith)
  positivity

theorem K_bound (r t : ℝ) (hr : r<1) : K r t≤(1-r)⁻¹ := by
  unfold K
  have H : 1-r≤Real.sqrt ((1-r)^2+(1+r)^2*Real.sinh (t/2)^2) := by
    have HH := Real.sq_sqrt (show 0≤(1-r)^2+(1+r)^2*Real.sinh (t/2)^2 by positivity)
    nlinarith [Real.sqrt_nonneg ((1-r)^2+(1+r)^2*Real.sinh (t/2)^2),sq_nonneg (1+r),sq_nonneg (Real.sinh (t/2))]
  exact (inv_le_inv₀ (lt_of_lt_of_le (sub_pos.mpr hr) H) (by linarith)).mpr H

theorem K_even (r t : ℝ) : K r (-t)=K r t := by
  unfold K
  rw [show -t/2= -(t/2) by ring,Real.sinh_neg,neg_sq]

theorem K_continuous (r : ℝ) (hr : r<1) : Continuous (K r) := by
  unfold K
  apply Continuous.inv₀ (by fun_prop)
  intro t
  exact (Real.sqrt_pos.2 (show 0<(1-r)^2+(1+r)^2*Real.sinh (t/2)^2 by
    have HP : 0<(1-r)^2 := sq_pos_of_ne_zero (by linarith)
    positivity)).ne'

theorem positive_sum (t r : ℝ) (hr0 : 0≤r) (hr : r<1) :
    (∑' n : ℕ, moment t n n*(r:ℂ)^n)=(K r t:ℂ) := by
  rw [ReferenceDiagonalKernel.diagonal_kernel t r hr0 hr,K,Complex.ofReal_inv]

theorem negative_sum (t r : ℝ) (hr0 : 0≤r) (hr : r<1) :
    (∑' n : ℕ, moment t n n*((-r:ℝ):ℂ)^n)=(K (-r) t:ℂ) := by
  rw [ReferenceNegativeKernel.diagonal_kernel_negative t r hr0 hr,K,Complex.ofReal_inv]
  rw [sub_neg_eq_add,show (1:ℝ)+ -r=1-r by ring]

theorem even_series (t r : ℝ) (hr0 : 0≤r) (hr : r<1) :
    (∑' n : ℕ, moment t (2*n) (2*n)*(r:ℂ)^(2*n)) =
      (1/2:ℂ)*((K r t:ℂ)+(K (-r) t:ℂ)) := by
  have HP := (diagonal_summable t r (by rwa [abs_of_nonneg hr0])).of_norm
  have HN := (diagonal_summable t (-r) (by rw [abs_neg,abs_of_nonneg hr0]; exact hr)).of_norm
  let A := fun n : ℕ => moment t n n*(r:ℂ)^n+moment t n n*((-r:ℝ):ℂ)^n
  have HS : Summable A := HP.add HN
  have he : Function.Injective (fun n : ℕ => 2*n) := by intro a b h; change 2*a=2*b at h; omega
  have ho : Function.Injective (fun n : ℕ => 2*n+1) := by intro a b h; change 2*a+1=2*b+1 at h; omega
  have H := tsum_even_add_odd (HS.comp_injective he) (HS.comp_injective ho)
  have HA : (∑' n, A n)=(K r t:ℂ)+(K (-r) t:ℂ) := by
    unfold A
    rw [HP.tsum_add HN,positive_sum t r hr0 hr,negative_sum t r hr0 hr]
  have E (n : ℕ) : ((-r:ℝ):ℂ)^(2*n)=(r:ℂ)^(2*n) := by
    push_cast
    rw [pow_mul,pow_mul]
    congr 1
    ring
  have EE (n : ℕ) : A (2*n)=2*(moment t (2*n) (2*n)*(r:ℂ)^(2*n)) := by unfold A; rw [E]; ring
  have EO (n : ℕ) : A (2*n+1)=0 := by
    unfold A
    rw [pow_succ,pow_succ,E]
    push_cast
    ring
  simp_rw [EE,EO,tsum_mul_left,tsum_zero,add_zero,HA] at H
  linear_combination H/2

/-- The moment is continuous as a Fourier transform of an integrable function. -/
theorem moment_continuous (n : ℕ) : Continuous (fun t : ℝ => moment t n n) := by
  let g := fun x : ℝ => (((p x n)^2*w x:ℝ):ℂ)
  have hg : Integrable g := Complex.ofRealCLM.integrable_comp (ReferenceFullMomentBound.diagonal_integrable n)
  have E : (fun t : ℝ => moment t n n)=(fun t : ℝ => 𝓕 g (-t/(2*Real.pi))) := by
    funext t
    rw [Real.fourierIntegral_real_eq_integral_exp_smul]
    unfold moment
    apply integral_congr_ae
    filter_upwards with x
    unfold g
    have HE : -2*Real.pi*x*(-t/(2*Real.pi))=t*x := by field_simp [Real.pi_ne_zero] <;> ring
    rw [HE,smul_eq_mul]
    push_cast
    rw [pow_two]
    ring
  rw [E]
  exact (FourierC2Integrable.fourier_continuous g hg).comp (by fun_prop)

#print axioms K_bound
#print axioms even_series
#print axioms moment_continuous
end ReferenceEvenKernel
