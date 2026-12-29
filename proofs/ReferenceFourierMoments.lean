import ReferenceFullMomentBound
import FourierPair

open MeasureTheory Set Filter Complex
open scoped Topology FourierTransform
namespace ReferenceFourierMoments
open ReferencePollaczek ReferenceJointSeries ReferenceMomentRecurrence ReferenceFullMomentBound FourierIdentity FourierPair
set_option maxHeartbeats 1000000

noncomputable def b (a : ℝ) (n : ℕ) : ℝ := ∫ x : ℝ, f a x*(p x n)^2*w x

theorem f_forward (a : ℝ) (ha : 0<a) (x : ℝ) :
    (f a x:ℂ)=∫ t : ℝ, exp (((t*x:ℝ):ℂ)*I)*(HilbertStatement.v a t:ℂ) := by
  have H := FourierPair.fourier_v a ha (-x/(2*Real.pi))
  rw [show 2*Real.pi*(-x/(2*Real.pi))= -x by field_simp [Real.pi_ne_zero],f_even,
    Real.fourierIntegral_real_eq_integral_exp_smul] at H
  rw [← H]
  apply integral_congr_ae
  filter_upwards with t
  congr 2
  push_cast
  field_simp [Real.pi_ne_zero]
  <;> ring

noncomputable def F (a : ℝ) (n : ℕ) (x t : ℝ) : ℂ :=
    exp (((t*x:ℝ):ℂ)*I)*(HilbertStatement.v a t:ℂ)*(((p x n)^2*w x:ℝ):ℂ)

theorem F_integrable (a : ℝ) (n : ℕ) :
    Integrable (fun z : ℝ×ℝ => F a n z.1 z.2) (volume.prod volume) := by
  have HM := (diagonal_integrable n).mul_prod (FourierPair.v_integrable a).abs
  apply Integrable.mono' HM
  · have H1 := p_continuous n
    have H2 := FourierPair.v_continuous a
    have HW : Continuous w := by
      unfold w
      apply Continuous.inv₀ (by fun_prop)
      intro x
      exact (Real.cosh_pos _).ne'
    exact (by unfold F; fun_prop : Continuous (fun z : ℝ×ℝ => F a n z.1 z.2)).aestronglyMeasurable
  · filter_upwards with z
    unfold F
    rw [norm_mul,norm_mul,norm_exp_ofReal_mul_I,one_mul,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sq_nonneg _) (w_nonneg z.1))]
    exact le_of_eq (by ring)

/-- The actual diagonal reference moments of the article's Fourier
symbol, expressed as integral of the scalar Fourier kernel. -/
theorem b_fourier (a : ℝ) (ha : 0<a) (n : ℕ) :
    (b a n:ℂ)=∫ t : ℝ, (HilbertStatement.v a t:ℂ)*moment t n n := by
  have H := integral_integral_swap (μ:=volume) (ν:=volume) (f:=F a n) (F_integrable a n)
  have HL : (∫ x : ℝ, ∫ t : ℝ, F a n x t)=(b a n:ℂ) := by
    unfold b
    rw [← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards with x
    unfold F
    rw [integral_mul_const,← f_forward a ha]
    push_cast
    ring
  have HR : (∫ t : ℝ, ∫ x : ℝ, F a n x t)=∫ t : ℝ, (HilbertStatement.v a t:ℂ)*moment t n n := by
    apply integral_congr_ae
    filter_upwards with t
    unfold moment
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    unfold F
    push_cast
    rw [pow_two]
    ring
  exact HL.symm.trans (H.trans HR)

theorem moment_diag_even (t : ℝ) (n : ℕ) : moment (-t) n n=moment t n n := by
  unfold moment
  let g := fun x : ℝ => exp (((t*x:ℝ):ℂ)*I)*((p x n*p x n:ℝ):ℂ)*(w x:ℂ)
  have H := (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding.integral_map (μ:=volume) g
  change (∫ y : ℝ, g y ∂Measure.map (fun x : ℝ => -x) volume)=(∫ x : ℝ, g (-x)) at H
  rw [Measure.map_neg_eq_self (volume:Measure ℝ)] at H
  rw [H]
  apply integral_congr_ae
  filter_upwards with x
  unfold g w
  rw [p_parity,show Real.pi*(-x)= -(Real.pi*x) by ring,Real.cosh_neg]
  -- The parity signs cancel in the squared polynomial.
  have E : (-1:ℝ)^n*(-1:ℝ)^n=1 := by rw [← mul_pow]; norm_num
  have EE : ((-1:ℝ)^n*p x n)*((-1:ℝ)^n*p x n)=p x n*p x n := by
    rw [show ((-1:ℝ)^n*p x n)*((-1:ℝ)^n*p x n)=((-1:ℝ)^n*(-1:ℝ)^n)*(p x n*p x n) by ring,E,one_mul]
  rw [EE]
  push_cast
  ring

#print axioms f_forward
#print axioms F_integrable
#print axioms b_fourier
#print axioms moment_diag_even
end ReferenceFourierMoments
