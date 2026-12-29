import FourierShiftFunctional
import FourierC2Integrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Filter Set Complex
open scoped Topology FourierTransform
namespace FourierShiftSeries
open FourierShiftFunctional
set_option maxHeartbeats 1000000

theorem v_continuous (f : ℝ → ℂ) (hf : Integrable f) : Continuous (v f) := by
  have E : v f=fun t => (2*Real.pi)⁻¹ • 𝓕 f (-(t/(2*Real.pi))) := by
    funext t; rw [v_scale,Real.fourierIntegralInv_eq_fourierIntegral_neg]
  rw [E]
  exact ((FourierC2Integrable.fourier_continuous f hf).comp (by fun_prop)).const_smul _

theorem v_integrable (f : ℝ → ℂ) (hf : Integrable (𝓕 f)) : Integrable (v f) := by
  have V : v f=fun t => (2*Real.pi)⁻¹ • 𝓕 f (-(t/(2*Real.pi))) := by
    funext t; rw [v_scale,Real.fourierIntegralInv_eq_fourierIntegral_neg]
  rw [V]
  have H : Integrable (fun t : ℝ => 𝓕 f ((-(2*Real.pi)⁻¹)*t)) :=
    (integrable_comp_mul_left_iff (𝓕 f) (show -(2*Real.pi)⁻¹≠0 by exact neg_ne_zero.mpr (inv_ne_zero (by positivity)))).mpr hf
  have E (t : ℝ) : -(t/(2*Real.pi))=(-(2*Real.pi)⁻¹)*t := by ring
  simp_rw [E]
  exact H.smul _

theorem rest_v_integrable (b : ℝ) (hb : 0<b) (f : ℝ → ℂ) (hf : Integrable f) :
    IntegrableOn (fun t => (rest b t:ℂ)*v f t) (Ioi (0:ℝ)) := by
  have HM := (rest_integrable b hb).norm.const_mul ((2*Real.pi)⁻¹*(∫ x, ‖f x‖))
  apply Integrable.mono' HM
  · exact (by unfold rest; fun_prop : Measurable (fun t => (rest b t:ℂ))).aestronglyMeasurable.mul
      (v_continuous f hf).aestronglyMeasurable
  · filter_upwards with t
    rw [norm_mul,Complex.norm_real,mul_comm _ ‖rest b t‖]
    exact mul_le_mul_of_nonneg_left (v_norm f t) (norm_nonneg (rest b t))

/-- After removing the constant tail of the shift multiplier, the
right-hand trace functional depends continuously on L¹ and f(0). -/
noncomputable def Phi (b : ℝ) (f : ℝ → ℂ) : ℂ :=
  -(1/2:ℝ) • f 0 + ∫ t in Ioi (0:ℝ), (rest b t:ℂ)*v f t

theorem Phi_eq (b : ℝ) (hb : 0<b) (f : ℝ → ℂ) (hf : Integrable f)
    (hc : Continuous f) (he : ∀ x, f (-x)=f x) (hv : Integrable (v f)) :
    Phi b f = ∫ t in Ioi (0:ℝ), (shift b t:ℂ)*v f t := by
  unfold Phi
  have H := v_integral_half f hf hc he hv
  rw [neg_smul,← H,← integral_neg]
  have Hneg : IntegrableOn (fun t => -v f t) (Ioi (0:ℝ)) := hv.integrableOn.neg
  rw [← integral_add Hneg (rest_v_integrable b hb f hf)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  dsimp only
  rw [rest_eq_shift b t ht]
  push_cast
  ring

theorem rest_v_integral_norm (b : ℝ) (hb : 0<b) (f : ℝ → ℂ) (hf : Integrable f) :
    (∫ t in Ioi (0:ℝ), ‖(rest b t:ℂ)*v f t‖)≤
      ((2*Real.pi)⁻¹*(∫ x, ‖f x‖))*(∫ t in Ioi (0:ℝ), ‖rest b t‖) := by
  rw [← integral_const_mul]
  apply setIntegral_mono_on (rest_v_integrable b hb f hf).norm
    ((rest_integrable b hb).norm.const_mul _) measurableSet_Ioi
  intro t ht
  rw [norm_mul,Complex.norm_real,mul_comm _ ‖rest b t‖]
  exact mul_le_mul_of_nonneg_left (v_norm f t) (norm_nonneg (rest b t))

theorem Phi_norm_bound (b : ℝ) (hb : 0<b) (f : ℝ → ℂ) (hf : Integrable f) :
    ‖Phi b f‖≤(1/2)*‖f 0‖+
      ((2*Real.pi)⁻¹*(∫ x, ‖f x‖))*(∫ t in Ioi (0:ℝ), ‖rest b t‖) := by
  unfold Phi
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonpos (by norm_num : -(1/2:ℝ)≤0),neg_neg]
  exact add_le_add_left ((norm_integral_le_integral_norm _).trans (rest_v_integral_norm b hb f hf)) _

/-- Absolutely L¹-summable symbols can be substituted termwise under
the new Fourier trace functional. -/
theorem Phi_series (b : ℝ) (hb : 0<b) (F : ℕ → ℝ → ℂ)
    (hF : ∀ n, Integrable (F n))
    (hL1 : Summable (fun n => ∫ x, ‖F n x‖))
    (h0 : Summable (fun n => ‖F n 0‖)) :
    Phi b (fun x => ∑' n, F n x)=∑' n, Phi b (F n) := by
  have hv (t : ℝ) : v (fun x => ∑' n, F n x) t=∑' n, v (F n) t := by
    unfold v
    let G := fun n (x : ℝ) => Complex.exp (((x*t:ℝ):ℂ)*I)*F n x
    have HG (n : ℕ) : Integrable (G n) := by
      apply Integrable.mono' (hF n).norm
        ((by fun_prop : Continuous (fun x : ℝ => Complex.exp (((x*t:ℝ):ℂ)*I))).aestronglyMeasurable.mul (hF n).aestronglyMeasurable)
      filter_upwards with x
      change ‖Complex.exp (((x*t:ℝ):ℂ)*I)*F n x‖≤‖F n x‖
      rw [norm_mul,norm_exp_ofReal_mul_I,one_mul]
    
    have HE (n : ℕ) : (∫ x, ‖G n x‖)=∫ x, ‖F n x‖ := by
      apply integral_congr_ae
      filter_upwards with x
      change ‖Complex.exp (((x*t:ℝ):ℂ)*I)*F n x‖=‖F n x‖
      rw [norm_mul,norm_exp_ofReal_mul_I,one_mul]
    have H := integral_tsum_of_summable_integral_norm HG (by simpa only [HE] using hL1)
    simp_rw [← tsum_mul_left]
    change (2*Real.pi)⁻¹ • (∫ x, ∑' n, G n x)=_
    rw [← H]
    have Hs : Summable (fun n => ∫ x, G n x) :=
      (show Summable (fun n => ∫ x, ‖G n x‖) by simpa only [HE] using hL1).of_norm_bounded (fun n => norm_integral_le_integral_norm _)
    exact (Hs.tsum_const_smul ((2*Real.pi)⁻¹)).symm
  have HR (n : ℕ) := rest_v_integrable b hb (F n) (hF n)
  have HS : Summable (fun n => ∫ t in Ioi (0:ℝ), ‖(rest b t:ℂ)*v (F n) t‖) := by
    apply Summable.of_nonneg_of_le (fun n => integral_nonneg (fun _ => norm_nonneg _))
      (fun n => rest_v_integral_norm b hb (F n) (hF n)) ?_
    exact (hL1.mul_left ((2*Real.pi)⁻¹)).mul_right _
  have Hsum := integral_tsum_of_summable_integral_norm HR HS
  have E : (∫ t in Ioi (0:ℝ), (rest b t:ℂ)*v (fun x => ∑' n, F n x) t)=
      ∑' n, ∫ t in Ioi (0:ℝ), (rest b t:ℂ)*v (F n) t := by
    rw [Hsum]
    apply integral_congr_ae
    filter_upwards with t
    rw [hv,tsum_mul_left]
  have hleft : Summable (fun n => -(1/2:ℝ) • F n 0) := h0.of_norm.const_smul _
  have hright : Summable (fun n => ∫ t in Ioi (0:ℝ), (rest b t:ℂ)*v (F n) t) :=
    HS.of_norm_bounded (fun n => norm_integral_le_integral_norm _)
  unfold Phi
  rw [E]
  change -(1/2:ℝ) • (∑' n, F n 0) + (∑' n, ∫ t in Ioi (0:ℝ), (rest b t:ℂ)*v (F n) t) = _
  rw [← h0.of_norm.tsum_const_smul (-(1/2:ℝ)),← hleft.tsum_add hright]


theorem v_const_mul (f : ℝ → ℂ) (c : ℂ) (t : ℝ) :
    v (fun x => c*f x) t=c*v f t := by
  unfold v
  have E (x : ℝ) : Complex.exp (((x*t:ℝ):ℂ)*I)*(c*f x)=
      c*(Complex.exp (((x*t:ℝ):ℂ)*I)*f x) := by ring
  simp_rw [E,integral_const_mul,Complex.real_smul]
  ring

theorem Phi_const_mul (b : ℝ) (f : ℝ → ℂ) (c : ℂ) :
    Phi b (fun x => c*f x)=c*Phi b f := by
  unfold Phi
  simp_rw [v_const_mul]
  have E (t : ℝ) : (rest b t:ℂ)*(c*v f t)=c*((rest b t:ℂ)*v f t) := by ring
  simp_rw [E,integral_const_mul,Complex.real_smul]
  ring

#print axioms Phi_const_mul
#print axioms Phi_eq
#print axioms Phi_norm_bound
#print axioms Phi_series
end FourierShiftSeries
