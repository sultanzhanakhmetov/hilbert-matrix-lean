import ReferenceJointKernel
import ReferenceMajorant
import LogFourierKernel
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Set Filter Complex
open scoped Topology
namespace ReferenceJointSeries
open ReferencePollaczek ReferenceGenerating ReferenceSeries ReferenceGlobalSeries ReferenceGFIdentity ReferenceMajorant ReferenceJointKernel
set_option maxHeartbeats 1000000

noncomputable def w (x : ℝ) : ℝ := (Real.cosh (Real.pi*x))⁻¹

theorem w_nonneg (x : ℝ) : 0≤w x := by unfold w; positivity

theorem w_bound (x : ℝ) : w x≤2*Real.exp (-Real.pi*|x|) := by
  have H : Real.exp (Real.pi*|x|)/2≤Real.cosh (Real.pi*x) := by
    rw [← Real.cosh_abs (Real.pi*x),abs_mul,abs_of_pos Real.pi_pos,Real.cosh_eq]
    linarith [Real.exp_pos (-(Real.pi*|x|))]
  unfold w
  calc
    _ ≤ (Real.exp (Real.pi*|x|)/2)⁻¹ := (inv_le_inv₀ (Real.cosh_pos _) (by positivity)).mpr H
    _ = _ := by rw [inv_div,show -Real.pi*|x|=-(Real.pi*|x|) by ring,Real.exp_neg]; ring

noncomputable def majorant (x : ℝ) : ℝ := Real.exp (|x|+1)*w x

theorem majorant_integrable : Integrable majorant := by
  have H := (LogFourierKernel.exp_abs_integrable (Real.pi-1) (by linarith [Real.one_le_pi_div_two])).const_mul (2*Real.exp 1)
  apply Integrable.mono' H (by unfold majorant w; fun_prop : Measurable majorant).aestronglyMeasurable
  filter_upwards with x
  unfold majorant
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (w_nonneg x))]
  refine (mul_le_mul_of_nonneg_left (w_bound x) (Real.exp_pos _).le).trans_eq ?_
  rw [Real.exp_add,show -(Real.pi-1)*|x|=|x|+(-Real.pi*|x|) by ring,Real.exp_add]
  ring

theorem p_continuous (n : ℕ) : Continuous (fun x : ℝ => p x n) := by
  induction n using Nat.twoStepInduction with
  | zero => simpa only [p] using (continuous_const : Continuous (fun _ : ℝ => (1:ℝ)))
  | one => simp only [p]; fun_prop
  | more n h0 h1 =>
    simp only [p]
    fun_prop

noncomputable def h (x : ℝ) (n : ℕ) := |p x n| * (1/8:ℝ)^n

theorem h_nonneg (x : ℝ) (n : ℕ) : 0≤h x n := by unfold h; positivity

theorem h_summable (x : ℝ) : Summable (h x) := by
  obtain ⟨k,hk⟩ := exists_nat_ge (2*|x|)
  have H := hasSum_choose_mul_geometric_of_norm_lt_one k (show ‖(1/8:ℝ)‖<1 by norm_num)
  apply Summable.of_nonneg_of_le (h_nonneg x) _ H.summable
  intro n
  exact mul_le_mul_of_nonneg_right (p_binomial_bound x k (by linarith) n) (by positivity)

theorem h_product_bound (x : ℝ) (s : Finset (ℕ×ℕ)) :
    (∑ mn ∈ s, h x mn.1*h x mn.2)*w x≤majorant x := by
  have hs := (h_summable x).mul_of_nonneg (h_summable x) (h_nonneg x) (h_nonneg x)
  have H := hs.sum_le_tsum s (fun mn _ => mul_nonneg (h_nonneg x _) (h_nonneg x _))
  have E : (∑' mn : ℕ×ℕ, h x mn.1*h x mn.2)=(∑' n, h x n)^2 := by
    rw [hs.tsum_prod]
    simp_rw [tsum_mul_left]
    rw [tsum_mul_right,pow_two]
  rw [E] at H
  have Hsum : 0≤∑' n, h x n := tsum_nonneg (h_nonneg x)
  have Hbound : (∑' n, h x n)≤Real.exp ((|x|+1)/2) := small_series_bound x
  have HH := pow_le_pow_left₀ Hsum Hbound 2
  refine (mul_le_mul_of_nonneg_right (H.trans HH) (w_nonneg x)).trans_eq ?_
  unfold majorant
  rw [← Real.exp_nat_mul]
  congr 2
  push_cast
  ring

noncomputable def F (z u t : ℝ) (mn : ℕ×ℕ) (x : ℝ) : ℂ :=
  exp (((t*x:ℝ):ℂ)*I)*((p x mn.1*z^mn.1*(p x mn.2*u^mn.2):ℝ):ℂ)*(w x:ℂ)

theorem F_measurable (z u t : ℝ) (mn : ℕ×ℕ) : Measurable (F z u t mn) := by
  have H1 := p_continuous mn.1
  have H2 := p_continuous mn.2
  unfold F w
  fun_prop

theorem F_bound (z u t : ℝ) (hz : |z|≤1/8) (hu : |u|≤1/8) (mn : ℕ×ℕ) (x : ℝ) :
    ‖F z u t mn x‖≤(h x mn.1*h x mn.2)*w x := by
  rw [F,norm_mul,norm_mul,norm_exp_ofReal_mul_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (w_nonneg x),abs_mul,abs_mul,abs_mul,abs_pow,abs_pow]
  unfold h
  apply mul_le_mul_of_nonneg_right _ (w_nonneg x)
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hz _) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hu _) (abs_nonneg _))
    (by positivity) (by positivity)

theorem F_integrable (z u t : ℝ) (hz : |z|≤1/8) (hu : |u|≤1/8) (mn : ℕ×ℕ) :
    Integrable (F z u t mn) := by
  apply Integrable.mono' majorant_integrable (F_measurable z u t mn).aestronglyMeasurable
  filter_upwards with x
  exact (F_bound z u t hz hu mn x).trans (by simpa using h_product_bound x {mn})

theorem F_integral_summable (z u t : ℝ) (hz : |z|≤1/8) (hu : |u|≤1/8) :
    Summable (fun mn : ℕ×ℕ => ∫ x, ‖F z u t mn x‖) := by
  apply summable_of_sum_le (c:=∫ x, majorant x) (fun _ => integral_nonneg (fun _ => norm_nonneg _))
  intro s
  rw [← integral_finset_sum s (fun mn _ => (F_integrable z u t hz hu mn).norm)]
  apply integral_mono (integrable_finset_sum _ (fun mn _ => (F_integrable z u t hz hu mn).norm)) majorant_integrable
  intro x
  refine (Finset.sum_le_sum (fun mn _ => F_bound z u t hz hu mn x)).trans ?_
  rw [← Finset.sum_mul]
  exact h_product_bound x s

theorem scalar_norm_summable (x z : ℝ) (hz : |z|≤1/8) :
    Summable (fun n : ℕ => ‖((p x n*z^n:ℝ):ℂ)‖) := by
  apply Summable.of_nonneg_of_le (fun n => norm_nonneg _) _ (h_summable x)
  intro n
  rw [Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hz _) (abs_nonneg _)

theorem scalar_complex_sum (x z : ℝ) (hz : |z|<1) :
    (∑' n : ℕ, ((p x n*z^n:ℝ):ℂ))=(G x z:ℂ) := by
  have H := Complex.ofRealCLM.hasSum (p_poly_summable x z hz).hasSum
  have HH : HasSum (fun n : ℕ => ((p x n*z^n:ℝ):ℂ)) (S x z:ℂ) := H
  rw [generating_identity x z hz] at HH
  exact HH.tsum_eq

theorem F_tsum (z u t : ℝ) (hz : |z|≤1/8) (hu : |u|≤1/8) (x : ℝ) :
    (∑' mn : ℕ×ℕ, F z u t mn x) =
      exp (((t*x:ℝ):ℂ)*I)*((G x z*G x u:ℝ):ℂ)/(Real.cosh (Real.pi*x):ℂ) := by
  have H := summable_mul_of_summable_norm (scalar_norm_summable x z hz) (scalar_norm_summable x u hu)
  have E : (∑' mn : ℕ×ℕ, ((p x mn.1*z^mn.1:ℝ):ℂ)*((p x mn.2*u^mn.2:ℝ):ℂ))=
      (G x z:ℂ)*(G x u:ℂ) := by
    rw [H.tsum_prod]
    simp_rw [tsum_mul_left]
    rw [tsum_mul_right,scalar_complex_sum x z (hz.trans_lt (by norm_num)),scalar_complex_sum x u (hu.trans_lt (by norm_num))]
  have EE (mn : ℕ×ℕ) : F z u t mn x =
      (exp (((t*x:ℝ):ℂ)*I)*(w x:ℂ))*(((p x mn.1*z^mn.1:ℝ):ℂ)*((p x mn.2*u^mn.2:ℝ):ℂ)) := by
    unfold F
    push_cast
    ring
  simp_rw [EE]
  rw [tsum_mul_left,E,w,ofReal_inv,ofReal_mul,div_eq_mul_inv]
  push_cast
  ring

/-- Exact joint generating series of the integrated matrix elements.
Absolute summability justified the interchange of the two indices and
the integral. -/
theorem joint_series_kernel (z u t : ℝ) (hz : |z|≤1/8) (hu : |u|≤1/8) :
    (∑' mn : ℕ×ℕ, ∫ x, F z u t mn x)=(denom z u t)⁻¹ := by
  rw [integral_tsum_of_summable_integral_norm (F_integrable z u t hz hu) (F_integral_summable z u t hz hu)]
  simp_rw [F_tsum z u t hz hu]
  exact joint_kernel z u t (hz.trans_lt (by norm_num)) (hu.trans_lt (by norm_num))

#print axioms majorant_integrable
#print axioms h_product_bound
#print axioms F_integrable
#print axioms F_integral_summable
#print axioms joint_series_kernel
end ReferenceJointSeries
