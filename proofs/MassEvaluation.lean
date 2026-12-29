import GammaInversion
import TanhTransform
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory Set Filter Complex
open scoped Topology FourierTransform
namespace MassEvaluation
set_option maxHeartbeats 1200000
open GammaInversion DualHahnMass DualHahnBounds DualHahnGamma TanhTransform

noncomputable abbrev mu : Measure ℝ := volume.restrict (Ioi 0)

private theorem continuous_g (b : ℝ) (hb : 0<b) : Continuous (g b) := by
  unfold g
  apply Continuous.pow
  apply Continuous.norm
  apply continuous_iff_continuousAt.mpr
  intro x
  have hnot : ∀ m : ℕ, ((b:ℂ)+(x:ℂ)*I)≠ -(m:ℂ) := by
    intro m h
    have H := congrArg Complex.re h
    simp at H
    linarith [show 0 ≤ (m:ℝ) by positivity]
  have H := (Complex.differentiableAt_Gamma _ hnot).continuousAt
  have hinner : ContinuousAt (fun t : ℝ => (b:ℂ)+(t:ℂ)*I) x := by fun_prop
  exact ContinuousAt.comp (f:=fun t : ℝ => (b:ℂ)+(t:ℂ)*I) (g:=Gamma) H hinner

theorem sinh_bound (t : ℝ) (ht : 0<t) :
    t/Real.sinh (t/2) ≤ 4*Real.exp (-t/4) := by
  have hsp : 0<Real.sinh (t/2) := Real.sinh_pos_iff.mpr (by positivity)
  have h1 := Real.self_le_sinh_iff.mpr (show 0≤t/4 by positivity)
  have h2 : Real.exp (t/4) ≤ 2*Real.cosh (t/4) := by rw [Real.cosh_eq]; linarith [Real.exp_pos (-(t/4))]
  have h3 : t*Real.exp (t/4) ≤ 4*Real.sinh (t/2) := by
    rw [show t/2=2*(t/4) by ring,Real.sinh_two_mul]
    calc
      _ ≤ t*(2*Real.cosh (t/4)) := mul_le_mul_of_nonneg_left h2 ht.le
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right h1 (Real.cosh_pos (t/4)).le]
  apply (div_le_iff₀ hsp).mpr
  rw [show -t/4= -(t/4) by ring,Real.exp_neg]
  rw [show 4*(Real.exp (t/4))⁻¹*Real.sinh (t/2)=(Real.exp (t/4))⁻¹*(4*Real.sinh (t/2)) by ring]
  exact (le_inv_mul_iff₀ (Real.exp_pos (t/4))).mpr (by nlinarith)

theorem fubini_integrable (b : ℝ) (hb : 0<b) :
    Integrable (fun z : ℝ × ℝ => z.1*Real.sin (z.1*z.2)*g b z.1/Real.sinh (z.2/2))
      (mu.prod mu) := by
  have hx : Integrable (fun x : ℝ => x^2*g b x) mu := by
    have H := g_abs_moment_integrable b hb 2 (by norm_num)
    have H' : Integrable (fun x : ℝ => x^2*g b x) := by simpa [sq_abs] using H
    exact H'.integrableOn
  have ht : Integrable (fun t : ℝ => 4*Real.exp (-t/4)) mu := by
    have H := integrableOn_exp_mul_Ioi (a:=(-1/4:ℝ)) (by norm_num) 0
    convert H.const_mul 4 using 1 <;> congr 2 <;> ring
  have hm := hx.mul_prod ht
  apply Integrable.mono' hm
  · apply Measurable.aestronglyMeasurable
    exact (((measurable_fst.mul (Real.measurable_sin.comp (measurable_fst.mul measurable_snd))).mul
      ((continuous_g b hb).measurable.comp measurable_fst)).div
        (Real.measurable_sinh.comp (measurable_snd.div_const 2)))
  · apply (Measure.ae_prod_iff_ae_ae (by
      apply measurableSet_le
      · exact (((measurable_fst.mul (Real.measurable_sin.comp (measurable_fst.mul measurable_snd))).mul
          ((continuous_g b hb).measurable.comp measurable_fst)).div
          (Real.measurable_sinh.comp (measurable_snd.div_const 2))).norm
      · exact (measurable_fst.pow_const 2).mul ((continuous_g b hb).measurable.comp measurable_fst) |>.mul
          (measurable_const.mul (Real.measurable_exp.comp (measurable_snd.neg.div_const 4))))).mpr
    all_goals
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx'
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht'
      have hx0 : 0<x := hx'
      have ht0 : 0<t := ht'
      have hg : 0≤g b x := by unfold g; positivity
      have hs : 0<Real.sinh (t/2) := Real.sinh_pos_iff.mpr (by positivity)
      simp only [Real.norm_eq_abs,abs_div,abs_mul,abs_of_pos hx0,abs_of_nonneg hg,abs_of_pos hs]
      calc
        _ ≤ x*(x*t)*g b x/Real.sinh (t/2) := by
          apply div_le_div_of_nonneg_right _ hs.le
          apply mul_le_mul_of_nonneg_right _ hg
          apply mul_le_mul_of_nonneg_left _ hx0.le
          simpa [abs_of_pos (mul_pos hx0 ht0)] using (Real.abs_sin_le_abs (x:=x*t))
        _ = (x^2*g b x)*(t/Real.sinh (t/2)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (sinh_bound t ht0) (by positivity)

theorem half_phi_mass (b : ℝ) (hb : 0<b) :
    (∫ t in Ioi (0:ℝ), phi b t) = Real.Gamma b^2/(2*Real.Gamma (2*b)) := by
  have H := phi_fourier b 0 hb
  simp only [mul_zero] at H
  rw [Real.fourierIntegral_real_eq_integral_exp_smul] at H
  simp only [mul_zero,ofReal_zero,zero_mul,exp_zero,one_smul] at H
  have hf : Integrable (fun t : ℝ => (phi b t:ℂ)) := Complex.ofRealCLM.integrable_comp (phi_integrable b hb)
  have Hr := congrArg Complex.re H
  have Hr2 := integral_re hf
  change (∫ t : ℝ, ((phi b t:ℂ)).re) = (∫ t : ℝ, (phi b t:ℂ)).re at Hr2
  rw [← Hr2] at Hr
  simp only [ofReal_re] at Hr
  have E : (fun t : ℝ => phi b t) = fun t : ℝ => phi b |t| := by
    funext t
    by_cases ht : 0≤t
    · rw [abs_of_nonneg ht]
    · rw [abs_of_neg (lt_of_not_ge ht),phi_even]
  rw [E,integral_comp_abs] at Hr
  unfold g at Hr
  simp only [ofReal_zero,zero_mul,add_zero,Gamma_ofReal,Complex.norm_real,Real.norm_eq_abs,sq_abs] at Hr
  have hG : 0<Real.Gamma (2*b) := Real.Gamma_pos_of_pos (by positivity)
  field_simp [hG.ne'] at Hr ⊢
  linarith

theorem base_mass_pos (b : ℝ) (hb : 0<b) :
    (∫ x in Ioi (0:ℝ), weight (1/2) b (1/2) x) =
       2*Real.pi*Real.Gamma (b+1/2)^2 := by
  have HF := integral_integral_swap (μ:=mu) (ν:=mu) (f:=fun x t : ℝ => x*Real.sin (x*t)*g b x/Real.sinh (t/2)) (fubini_integrable b hb)
  change (∫ x in Ioi (0:ℝ), ∫ t in Ioi (0:ℝ),
    x*Real.sin (x*t)*g b x/Real.sinh (t/2)) =
    ∫ t in Ioi (0:ℝ), ∫ x in Ioi (0:ℝ),
    x*Real.sin (x*t)*g b x/Real.sinh (t/2) at HF
  have HL : (∫ x in Ioi (0:ℝ), ∫ t in Ioi (0:ℝ),
    x*Real.sin (x*t)*g b x/Real.sinh (t/2)) =
    ∫ x in Ioi (0:ℝ), x*g b x*(Real.pi*(Real.sinh (Real.pi*x)/Real.cosh (Real.pi*x))) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    dsimp
    rw [← sine_over_sinh x hx,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with t
    ring
  have HR : (∫ t in Ioi (0:ℝ), ∫ x in Ioi (0:ℝ),
    x*Real.sin (x*t)*g b x/Real.sinh (t/2)) =
    ∫ t in Ioi (0:ℝ), (Real.pi*b*Real.Gamma (2*b))*2*phi (b+1/2) t := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    dsimp
    have ht0 : 0<t := ht
    have hs : 0<Real.sinh (t/2) := Real.sinh_pos_iff.mpr (by positivity)
    have hc : 0<Real.cosh (t/2) := Real.cosh_pos _
    rw [integral_div,gamma_sine_moment b t hb]
    unfold phi
    rw [show -2*(b+1/2)= -2*b+(-1) by ring,Real.rpow_add (by positivity),Real.rpow_neg_one]
    field_simp [hs.ne',hc.ne']
    <;> ring
  rw [HL,HR,integral_const_mul,half_phi_mass _ (by positivity)] at HF
  have Hgamma : Real.Gamma (2*(b+1/2)) = 2*b*Real.Gamma (2*b) := by
    rw [show 2*(b+1/2)=2*b+1 by ring,Real.Gamma_add_one (by positivity : 2*b ≠ 0)]
  rw [Hgamma] at HF
  have hg : 0<Real.Gamma (2*b) := Real.Gamma_pos_of_pos (by positivity)
  have Hmass : (∫ x in Ioi (0:ℝ), weight (1/2) b (1/2) x) =
      4*(∫ x in Ioi (0:ℝ), x*g b x*(Real.pi*(Real.sinh (Real.pi*x)/Real.cosh (Real.pi*x)))) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    dsimp
    rw [base_weight_rewrite b x hx]
    unfold g
    ring
  rw [Hmass,HF]
  field_simp [hb.ne',hg.ne']
  <;> ring

/-- Entire unshifted continuous dual Hahn mass, including the endpoint. -/
theorem base_mass (b : ℝ) (hb : 0≤b) :
    mass (1/2) b (1/2)=2*Real.pi*Real.Gamma (b+1/2)^2 := by
  rcases eq_or_lt_of_le hb with he | hp
  · subst b
    unfold mass
    calc
      _ = 4*Real.pi^2*(∫ x in Ioi (0:ℝ), 1/Real.cosh (Real.pi*x)) := by
        rw [← integral_const_mul]
        apply setIntegral_congr_fun measurableSet_Ioi
        intro x hx
        dsimp
        rw [base_weight_zero x hx]
        ring
      _ = _ := by
        rw [halfline_sech]
        norm_num [Real.Gamma_one_half_eq]
        rw [Real.sq_sqrt Real.pi_pos.le]
        ring
  · exact base_mass_pos b hp

theorem shifted_mass (k : ℕ) (b : ℝ) (hb : 0≤b) :
    mass (1/2+k) b (1/2)=targetMass k b :=
  shifted_mass_of_base (fun b hb => ⟨base_weight_integrable b hb,base_mass b hb⟩) k b hb

theorem basis_moments (α : ℝ) (hα : 1/2≤α) (k : ℕ) :
    (∫ x in Ioi (0:ℝ), DualHahnCore.basis α (x^2) k*density α x)=1 :=
  all_basis_moments_of_base (fun b hb => ⟨base_weight_integrable b hb,base_mass b hb⟩) α hα k

#print axioms base_mass
#print axioms shifted_mass
#print axioms basis_moments
#print axioms base_mass_pos

#print axioms sinh_bound
#print axioms fubini_integrable
#print axioms half_phi_mass
end MassEvaluation
