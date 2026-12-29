import Mathlib.Analysis.Fourier.FourierTransformDeriv
open Filter Set Complex MeasureTheory
open scoped Topology FourierTransform
namespace HilbertFourierIBP
set_option maxHeartbeats 1000000

noncomputable def oscFT (f : ℝ→ℂ) (T : ℝ) : ℂ :=
  ∫ x:ℝ, Complex.exp (((x*T:ℝ):ℂ)*I)*f x

theorem oscFT_eq (f : ℝ→ℂ) (T : ℝ) : oscFT f T=𝓕 f (-T/(2*Real.pi)) := by
  rw [Real.fourierIntegral_real_eq_integral_exp_smul]
  unfold oscFT
  apply integral_congr_ae
  filter_upwards with x
  rw [smul_eq_mul]
  congr 2
  push_cast
  field_simp [Real.pi_ne_zero]
  <;> ring

theorem oscFT_bound (f : ℝ→ℂ) (T : ℝ) :
    ‖oscFT f T‖≤∫ x:ℝ,‖f x‖ := by
  unfold oscFT
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  apply integral_congr_ae
  filter_upwards with x
  rw [norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]

theorem oscFT_ibp (f : ℝ→ℂ) (n : ℕ) (hf : ContDiff ℝ n f)
    (hI : ∀ j : ℕ, j≤n → Integrable (iteratedDeriv j f)) (T : ℝ) :
    |T|^n*‖oscFT f T‖≤∫ x:ℝ,‖iteratedDeriv n f x‖ := by
  have J := congrFun (Real.fourierIntegral_iteratedDeriv hf
    (fun j hj=>hI j (by exact_mod_cast hj)) (n:=n) (by simp)) (-T/(2*Real.pi))
  rw [← oscFT_eq,← oscFT_eq,smul_eq_mul] at J
  have H := congrArg norm J
  rw [norm_mul,norm_pow] at H
  have E : (2:ℂ)*Real.pi*I*((-T/(2*Real.pi):ℝ):ℂ)=-I*(T:ℂ) := by
    push_cast
    field_simp [Real.pi_ne_zero]
    <;> ring
  rw [E,norm_mul,norm_neg,norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs] at H
  rw [← H]
  exact oscFT_bound _ _

theorem oscFT_decay (f : ℝ→ℂ) (n : ℕ) (hf : ContDiff ℝ n f)
    (hI : ∀ j : ℕ, j≤n → Integrable (iteratedDeriv j f)) (T : ℝ) :
    (1+|T|)^n*‖oscFT f T‖≤2^n*((∫ x:ℝ,‖f x‖)+(∫ x:ℝ,‖iteratedDeriv n f x‖)) := by
  have H0 := oscFT_bound f T
  have Hn := oscFT_ibp f n hf hI T
  have J0 : 0≤∫ x:ℝ,‖f x‖ := integral_nonneg (fun _=>norm_nonneg _)
  have Jn : 0≤∫ x:ℝ,‖iteratedDeriv n f x‖ := integral_nonneg (fun _=>norm_nonneg _)
  by_cases h : |T|≤1
  · have H : (1+|T|)^n≤(2:ℝ)^n := pow_le_pow_left₀ (by positivity) (by linarith) _
    calc
      _ ≤ 2^n*‖oscFT f T‖ := mul_le_mul_of_nonneg_right H (norm_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left (H0.trans (by linarith)) (by positivity)
  · have H : (1+|T|)^n≤(2*|T|)^n := pow_le_pow_left₀ (by positivity) (by linarith [le_of_not_ge h]) _
    calc
      _ ≤ (2*|T|)^n*‖oscFT f T‖ := mul_le_mul_of_nonneg_right H (norm_nonneg _)
      _ = 2^n*(|T|^n*‖oscFT f T‖) := by rw [mul_pow,mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Hn.trans (by linarith)) (by positivity)

#print axioms oscFT_ibp
#print axioms oscFT_decay
end HilbertFourierIBP
