import TraceGammaIntegral
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory Set Filter Complex
open scoped Topology FourierTransform
namespace FourierShiftFunctional
set_option maxHeartbeats 1000000

noncomputable def shift (b t : ℝ) : ℝ := (Real.exp (-b*t)-1)/(1-Real.exp (-t))
noncomputable def rest (b t : ℝ) : ℝ := (Real.exp (-b*t)-Real.exp (-t))/(1-Real.exp (-t))

theorem rest_eq_shift (b t : ℝ) (ht : 0<t) : rest b t=shift b t+1 := by
  unfold rest shift
  have H : 0<1-Real.exp (-t) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  field_simp [H.ne']
  <;> ring

theorem shift_bound (b : ℝ) (hb : 0≤b) (m : ℕ) (hm : b≤m) {t : ℝ} (ht : 0<t) :
    |shift b t|≤(m:ℝ) := by
  have H : 0<1-Real.exp (-t) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have Hn : Real.exp (-b*t)-1≤0 := sub_nonpos.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
  unfold shift
  rw [abs_div,abs_of_nonpos Hn,abs_of_pos H]
  apply (div_le_iff₀ H).mpr
  linarith [TraceGammaIntegral.exp_shift_bound b t hb ht m hm]

theorem rest_integrable (b : ℝ) (hb : 0<b) :
    IntegrableOn (rest b) (Ioi (0:ℝ)) := by
  obtain ⟨m,hm⟩ := exists_nat_ge b
  have Hmeas : Measurable (rest b) := by unfold rest; fun_prop
  have Hsmall : IntegrableOn (rest b) (Ioc (0:ℝ) 1) := by
    have HC : Integrable (fun _ : ℝ => (m:ℝ)+1) (volume.restrict (Ioc (0:ℝ) 1)) := integrable_const _
    refine Integrable.mono' HC Hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs,rest_eq_shift b t ht.1]
    exact (abs_add_le _ _).trans (by rw [abs_one]; linarith [shift_bound b hb.le m hm ht.1])
  have Hlarge : IntegrableOn (rest b) (Ioi (1:ℝ)) := by
    let C := (1-Real.exp (-(1:ℝ)))⁻¹
    have HCpos : 0<C := inv_pos.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num)))
    have HM := ((integrableOn_exp_mul_Ioi (show -b<0 by linarith) 1).add
      (integrableOn_exp_mul_Ioi (show -(1:ℝ)<0 by norm_num) 1)).const_mul C
    apply Integrable.mono' HM Hmeas.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
    have ht0 : 0<t := by linarith [show 1<t from ht]
    have Hden : 0<1-Real.exp (-t) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    have Hden' : 1-Real.exp (-(1:ℝ))≤1-Real.exp (-t) := by
      apply sub_le_sub_left
      exact Real.exp_le_exp.mpr (by linarith [show 1<t from ht])
    unfold rest
    rw [Real.norm_eq_abs,abs_div,abs_of_pos Hden]
    calc
      _ ≤ (Real.exp (-b*t)+Real.exp (-t))/(1-Real.exp (-t)) := by
        apply div_le_div_of_nonneg_right _ Hden.le
        simpa only [sub_zero,zero_sub,abs_neg,abs_of_pos (Real.exp_pos _)] using abs_sub_le (Real.exp (-b*t)) 0 (Real.exp (-t))
      _ ≤ (Real.exp (-b*t)+Real.exp (-t))/(1-Real.exp (-(1:ℝ))) :=
        div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))) Hden'
      _ = _ := by simp [C]; ring
  rw [← Ioc_union_Ioi_eq_Ioi (show (0:ℝ)≤1 by norm_num)]
  exact Hsmall.union Hlarge

/-- Inverse Fourier transform in the angular-frequency convention. -/
noncomputable def v (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  (2*Real.pi)⁻¹ • ∫ x : ℝ, Complex.exp (((x*t:ℝ):ℂ)*I)*f x

theorem v_norm (f : ℝ → ℂ) (t : ℝ) :
    ‖v f t‖≤(2*Real.pi)⁻¹*(∫ x, ‖f x‖) := by
  unfold v
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  apply integral_congr_ae
  filter_upwards with x
  rw [norm_mul,norm_exp_ofReal_mul_I,one_mul]

theorem v_scale (f : ℝ → ℂ) (t : ℝ) :
    v f t=(2*Real.pi)⁻¹ • (𝓕⁻ f (t/(2*Real.pi))) := by
  unfold v
  rw [Real.fourierIntegralInv_eq_fourierIntegral_neg,Real.fourierIntegral_real_eq_integral_exp_smul]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  simp only [smul_eq_mul]
  congr 2
  push_cast
  field_simp [Real.pi_ne_zero]
  <;> ring

theorem v_even (f : ℝ → ℂ) (hf : ∀ x, f (-x)=f x) (t : ℝ) :
    v f (-t)=v f t := by
  unfold v
  congr 1
  have A : MeasurableEmbedding (fun x : ℝ => -x) := (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding
  have E := A.integral_map (μ:=volume) (fun x : ℝ => Complex.exp (((x*t:ℝ):ℂ)*I)*f x)
  rw [Measure.map_neg_eq_self (volume:Measure ℝ)] at E
  rw [E]
  apply integral_congr_ae
  filter_upwards with x
  rw [hf]
  congr 2
  push_cast
  ring

/-- The constant part of the shift kernel is evaluated by Fourier inversion
at zero. -/
theorem v_integral_half (f : ℝ → ℂ) (hf : Integrable f) (hc : Continuous f)
    (hfEven : ∀ x, f (-x)=f x) (hv : Integrable (v f)) :
    (∫ t in Ioi (0:ℝ), v f t)=(1/2:ℝ) • f 0 := by
  have Hscale : (𝓕⁻ f) = fun t => (2*Real.pi) • v f (2*Real.pi*t) := by
    funext t
    rw [v_scale,smul_smul,show 2*Real.pi*t/(2*Real.pi)=t by field_simp,
      mul_inv_cancel₀ (by positivity : 2*Real.pi≠0),one_smul]
  have Hinv : Integrable (𝓕⁻ f) := by
    rw [Hscale]
    exact ((integrable_comp_mul_left_iff (v f) (show 2*Real.pi≠0 by positivity)).mpr hv).smul _
  have Hforward : Integrable (𝓕 f) := by
    have HE := Hinv
    rw [← Measure.map_neg_eq_self (volume:Measure ℝ)] at HE
    have HE' := HE.comp_measurable (by fun_prop : Measurable (fun t : ℝ => -t))
    convert HE' using 1
    funext t
    change 𝓕 f t=𝓕⁻ f (-t)
    rw [Real.fourierIntegralInv_eq_fourierIntegral_neg,neg_neg]
  have H := hf.fourier_inversion_inv Hforward (hc.continuousAt (x:=0))
  rw [Real.fourierIntegral_real_eq_integral_exp_smul] at H
  simp at H
  have Hnorm : (∫ t : ℝ, v f t)=f 0 := by
    simp_rw [v_scale,integral_smul,div_eq_mul_inv,mul_comm _ ((2*Real.pi)⁻¹)]
    rw [Measure.integral_comp_mul_left,inv_inv,abs_of_pos (by positivity : 0<2*Real.pi)]
    rw [smul_smul,inv_mul_cancel₀ (by positivity : 2*Real.pi≠0),one_smul]
    exact H
  have Hsplit : (∫ t : ℝ, v f t)=(2:ℝ) • (∫ t in Ioi (0:ℝ), v f t) := by
    rw [two_smul]
    have E := integral_add_compl (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ))) hv
    rw [compl_Ioi,← neg_zero,← integral_comp_neg_Ioi,neg_zero] at E
    simp_rw [v_even f hfEven] at E
    exact E.symm
  rw [Hsplit] at Hnorm
  rw [← Hnorm,smul_smul]
  norm_num


#print axioms v_integral_half
#print axioms rest_integrable
#print axioms v_norm
#print axioms v_scale
#print axioms v_even
end FourierShiftFunctional
