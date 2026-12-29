import DualHahnBounds
import GammaFourier
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
Continuation of the one-parameter mass argument: Fourier inversion for
the hyperbolic power and squared Gamma, with integrability established
by the elementary Gamma bounds rather than a Stirling expansion.
-/
open MeasureTheory Set Filter Complex
open scoped Topology FourierTransform ComplexConjugate
namespace GammaInversion
open DualHahnBounds GammaFourier

noncomputable def g (b x : ℝ) : ℝ := ‖Gamma ((b:ℂ)+(x:ℂ)*I)‖^2
noncomputable def phi (b t : ℝ) : ℝ := (2*Real.cosh (t/2))^(-2*b)

theorem g_even (b x : ℝ) : g b (-x)=g b x := by
  unfold g
  rw [show (b:ℂ)+((-x:ℝ):ℂ)*I=conj ((b:ℂ)+(x:ℂ)*I) by push_cast; simp [map_add,map_mul,conj_I],
    Gamma_conj,norm_conj]

theorem phi_even (b t : ℝ) : phi b (-t)=phi b t := by
  unfold phi
  rw [show -t/2= -(t/2) by ring,Real.cosh_neg]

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

private theorem phi_continuous (b : ℝ) : Continuous (phi b) := by
  unfold phi
  apply Continuous.rpow_const (by fun_prop)
  intro t
  exact Or.inl (by positivity)

private theorem even_integrable {f : ℝ → ℝ} (he : ∀ x, f (-x)=f x)
    (hf : IntegrableOn f (Ioi 0)) : Integrable f := by
  have hi : IntegrableOn f (Iic 0) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    let m : MeasurableEmbedding (fun x : ℝ => -x) := (Homeomorph.neg ℝ).measurableEmbedding
    rw [m.integrableOn_map_iff]
    simp_rw [Function.comp_def, he,neg_preimage,neg_Iic,neg_zero]
    exact (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr hf
  have H := integrableOn_union.mpr ⟨hi,hf⟩
  rwa [Iic_union_Ioi,integrableOn_univ] at H

/-- Integrable Gamma squared norm and first two absolute moments. -/
theorem g_abs_moment_integrable (b : ℝ) (hb : 0<b) (n : ℕ) (hn : n≤2) :
    Integrable (fun x : ℝ => |x|^n*g b x) := by
  apply even_integrable (fun x => by rw [abs_neg,g_even])
  have hc : Continuous (fun x : ℝ => |x|^n*g b x) := (continuous_abs.pow n).mul (continuous_g b hb)
  rw [← Ioc_union_Ioi_eq_Ioi (show (0:ℝ) ≤ 1 by norm_num),integrableOn_union]
  constructor
  · have hg : IntegrableOn (fun _ : ℝ => (Real.Gamma b)^2) (Ioc 0 1) :=
      integrableOn_const (by simp [Real.volume_Ioc]) (by finiteness)
    apply Integrable.mono' hg hc.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [abs_of_nonneg hx.1.le,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (pow_nonneg hx.1.le n) (by unfold g; positivity))]
    unfold g
    have hg := pow_le_pow_left₀ (norm_nonneg _) (gamma_vertical_norm_le b x hb) 2
    have hn' : x^n ≤ 1 := pow_le_one₀ hx.1.le hx.2
    exact (mul_le_of_le_one_left (sq_nonneg _) hn').trans hg
  · have hpow : (n:ℝ)-4 < -1 := by exact_mod_cast (show (n:ℤ)-4 < -1 by omega)
    have hg : IntegrableOn (fun x : ℝ => (Real.Gamma (b+2))^2*x^((n:ℝ)-4)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt hpow (by norm_num)).const_mul _
    apply Integrable.mono' hg hc.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hp : 0<x := lt_trans (by norm_num) hx
    rw [abs_of_pos hp,Real.norm_eq_abs,abs_of_nonneg (by unfold g; positivity)]
    unfold g
    calc
      _ ≤ x^n*((Real.Gamma (b+2))^2/x^4) :=
        mul_le_mul_of_nonneg_left (gamma_vertical_tail b x hb hx.le) (by positivity)
      _ = _ := by
        rw [Real.rpow_sub hp,Real.rpow_natCast,show x^(4:ℝ)=x^4 by norm_num]
        ring

theorem g_integrable (b : ℝ) (hb : 0<b) : Integrable (g b) := by
  simpa using g_abs_moment_integrable b hb 0 (by decide)

/-- Absolute integrability of the hyperbolic power for b>0. -/
theorem phi_integrable (b : ℝ) (hb : 0<b) : Integrable (phi b) := by
  apply even_integrable (phi_even b)
  have hg : IntegrableOn (fun t : ℝ => Real.exp (-b*t)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (a:= -b) (by linarith) 0
  apply Integrable.mono' hg (phi_continuous b).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have htpos : 0<t := ht
  unfold phi
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  have h : Real.exp (t/2) ≤ 2*Real.cosh (t/2) := by
    rw [Real.cosh_eq]; linarith [Real.exp_pos (-(t/2))]
  calc
    _ ≤ (Real.exp (t/2))^(-2*b) :=
      Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) h (by linarith)
    _ = _ := by rw [← Real.exp_mul]; congr 1; ring

/-- Normalized Fourier transform of the hyperbolic power; mathlib uses
exp(-2π i ξ t), so the Gamma argument is scaled by 2π. -/
theorem phi_fourier (b ξ : ℝ) (hb : 0<b) :
    𝓕 (fun t : ℝ => (phi b t:ℂ)) ξ =
      ((g b (2*Real.pi*ξ)/Real.Gamma (2*b):ℝ):ℂ) := by
  rw [Real.fourierIntegral_real_eq_integral_exp_smul]
  have H := gamma_product_transform b (-2*Real.pi*ξ) hb
  change ((g b (-2*Real.pi*ξ):ℝ):ℂ)=_ at H
  have hnorm : g b (-2*Real.pi*ξ)=g b (2*Real.pi*ξ) := by
    rw [show -2*Real.pi*ξ=-(2*Real.pi*ξ) by ring,g_even]
  rw [hnorm,Gamma_ofReal] at H
  have hnonzero : (Real.Gamma (2*b):ℂ)≠0 :=
    ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (by positivity)).ne'
  have heq : (∫ t : ℝ, exp (((-2*Real.pi*t*ξ:ℝ):ℂ)*I) • (phi b t:ℂ)) =
      ∫ t : ℝ, (((2*Real.cosh (t/2):ℝ):ℂ)^(-2*(b:ℂ))) *
        exp (((-2*Real.pi*ξ*t:ℝ):ℂ)*I) := by
    apply integral_congr_ae
    filter_upwards with t
    rw [smul_eq_mul,phi,Complex.ofReal_cpow (by positivity)]
    push_cast
    ring_nf
  rw [heq]
  push_cast
  rw [eq_div_iff hnonzero]
  rw [mul_comm]
  push_cast at H
  exact H.symm

#print axioms g_even
#print axioms g_abs_moment_integrable
#print axioms g_integrable
#print axioms phi_integrable
#print axioms phi_fourier

/-- Inversion of the Gamma squared norm, with explicit radian normalization.
The hypotheses of mathlib's Fourier inversion theorem are all checked. -/
theorem gamma_inverse (b t : ℝ) (hb : 0<b) :
    (∫ x : ℝ, exp (((x*t:ℝ):ℂ)*I)*(g b x:ℂ)) =
      ((2*Real.pi*Real.Gamma (2*b)*phi b t:ℝ):ℂ) := by
  let f : ℝ → ℂ := fun s => (phi b s:ℂ)
  have hf : Integrable f := Complex.ofRealCLM.integrable_comp (phi_integrable b hb)
  have hc : Continuous f := Complex.continuous_ofReal.comp (phi_continuous b)
  have he : (𝓕 f) = fun w : ℝ => ((g b (2*Real.pi*w)/Real.Gamma (2*b):ℝ):ℂ) := by
    ext w
    exact phi_fourier b w hb
  have hp : 0<2*Real.pi := by positivity
  have hG : 0<Real.Gamma (2*b) := Real.Gamma_pos_of_pos (by positivity)
  have hg : Integrable (𝓕 f) := by
    rw [he]
    have hg' : Integrable (fun w : ℝ => g b (2*Real.pi*w)/Real.Gamma (2*b)) :=
      (integrable_comp_mul_left_iff (fun w : ℝ => g b w/Real.Gamma (2*b)) hp.ne').mpr
        ((g_integrable b hb).div_const _)
    exact Complex.ofRealCLM.integrable_comp hg'
  have H := hf.fourier_inversion hg hc.continuousAt (v:=t)
  rw [Real.fourierIntegralInv_eq_fourierIntegral_neg,
    Real.fourierIntegral_real_eq_integral_exp_smul, he] at H
  have hchange : (∫ v : ℝ, exp (((-2*Real.pi*v*(-t):ℝ):ℂ)*I) •
      ((g b (2*Real.pi*v)/Real.Gamma (2*b):ℝ):ℂ)) =
      (2*Real.pi)⁻¹ • ∫ x : ℝ, exp (((x*t:ℝ):ℂ)*I) *
        ((g b x/Real.Gamma (2*b):ℝ):ℂ) := by
    let F : ℝ → ℂ := fun x => exp (((x*t:ℝ):ℂ)*I)*((g b x/Real.Gamma (2*b):ℝ):ℂ)
    calc
      _ = ∫ v : ℝ, F (2*Real.pi*v) := by
        apply integral_congr_ae
        filter_upwards with v
        dsimp [F]
        congr 2 <;> push_cast <;> ring
      _ = _ := by rw [Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr hp)]
  rw [hchange,Complex.real_smul] at H
  simp only [ofReal_div] at H
  have H' : (∫ x : ℝ, exp (((x*t:ℝ):ℂ)*I)*(g b x:ℂ))*((Real.Gamma (2*b):ℂ)⁻¹) =
      ∫ x : ℝ, exp (((x*t:ℝ):ℂ)*I)*((g b x:ℂ)/(Real.Gamma (2*b):ℂ)) := by
    rw [← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with x
    ring
  rw [← H'] at H
  dsimp [f] at H
  push_cast at H ⊢
  field_simp [Real.pi_ne_zero,Complex.ofReal_ne_zero.mpr hG.ne'] at H ⊢
  convert H using 1 <;> congr 2 <;> ring

/-- The full-line cosine transform; the imaginary part vanishes by symmetry
but the proof only needs the real part of the verified complex inversion. -/
theorem gamma_cos_full (b t : ℝ) (hb : 0<b) :
    (∫ x : ℝ, Real.cos (x*t)*g b x) = 2*Real.pi*Real.Gamma (2*b)*phi b t := by
  have H := congrArg Complex.re (gamma_inverse b t hb)
  have hg : Integrable (fun x : ℝ => exp (((x*t:ℝ):ℂ)*I)*(g b x:ℂ)) := by
    apply Integrable.mono' (g_integrable b hb)
    · exact ((by fun_prop : Continuous (fun x : ℝ => exp (((x*t:ℝ):ℂ)*I))).mul (Complex.continuous_ofReal.comp (continuous_g b hb))).aestronglyMeasurable
    · filter_upwards with x
      rw [norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (show 0≤g b x by unfold g; positivity)]
  have Hr := integral_re hg
  change (∫ x : ℝ, (exp (((x*t:ℝ):ℂ)*I)*(g b x:ℂ)).re) = (∫ x : ℝ, exp (((x*t:ℝ):ℂ)*I)*(g b x:ℂ)).re at Hr
  rw [← Hr] at H
  calc
    _ = ∫ x : ℝ, (exp (((x*t:ℝ):ℂ)*I)*(g b x:ℂ)).re := by
      apply integral_congr_ae
      filter_upwards with x
      simp only [Complex.mul_re,ofReal_re,ofReal_im,Complex.exp_ofReal_mul_I_re,mul_zero,sub_zero]
    _ = _ := by simpa using H

/-- Half-line cosine transform, obtained by evenness of the integrand. -/
theorem gamma_cos_half (b t : ℝ) (hb : 0<b) :
    (∫ x in Ioi (0:ℝ), Real.cos (x*t)*g b x) = Real.pi*Real.Gamma (2*b)*phi b t := by
  have he (x : ℝ) : Real.cos ((-x)*t)*g b (-x)=Real.cos (x*t)*g b x := by
    rw [neg_mul,Real.cos_neg,g_even]
  have h := gamma_cos_full b t hb
  have H : (∫ x : ℝ, Real.cos (x*t)*g b x) =
      2*(∫ x in Ioi (0:ℝ), Real.cos (x*t)*g b x) := by
    have E : (fun x : ℝ => Real.cos (x*t)*g b x) = fun x : ℝ => Real.cos (|x| * t)*g b |x| := by
      funext x
      by_cases hx : 0≤x
      · rw [abs_of_nonneg hx]
      · rw [abs_of_neg (lt_of_not_ge hx),he]
    calc
      _ = ∫ x : ℝ, Real.cos (|x| * t)*g b |x| := congrArg (fun f : ℝ → ℝ => ∫ x, f x) E
      _ = _ := integral_comp_abs (f:=fun x => Real.cos (x*t)*g b x)
  linarith

/-- Derivative of the half-line cosine transform under a dominated integral. -/
theorem gamma_cos_deriv (b t : ℝ) (hb : 0<b) :
    HasDerivAt (fun u : ℝ => ∫ x in Ioi (0:ℝ), Real.cos (x*u)*g b x)
      (∫ x in Ioi (0:ℝ), -(x*Real.sin (x*t))*g b x) t := by
  let F : ℝ → ℝ → ℝ := fun u x => Real.cos (x*u)*g b x
  let F' : ℝ → ℝ → ℝ := fun u x => -(x*Real.sin (x*u))*g b x
  have hg := g_integrable b hb
  have hm : Integrable (fun x : ℝ => |x| *g b x) := by
    simpa using g_abs_moment_integrable b hb 1 (by norm_num)
  have hi : IntegrableOn (F t) (Ioi 0) := by
    apply Integrable.mono' hg.integrableOn ((by dsimp [F]; exact (by fun_prop : Continuous (fun x : ℝ => Real.cos (x*t))).mul (continuous_g b hb) : Continuous (F t))).aestronglyMeasurable
    filter_upwards with x
    dsimp [F]
    rw [abs_mul,abs_of_nonneg (show 0≤g b x by unfold g; positivity)]
    simpa using mul_le_mul_of_nonneg_right (Real.abs_cos_le_one (x*t)) (show 0≤g b x by unfold g; positivity)
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=F) (F':=F')
    (bound:=fun x => |x| *g b x) (μ:=volume.restrict (Ioi (0:ℝ))) (ε:=1)
    (by norm_num) ?_ hi ?_ ?_ hm.integrableOn ?_).2
  · filter_upwards with u
    exact ((by dsimp [F]; exact (by fun_prop : Continuous (fun x : ℝ => Real.cos (x*u))).mul (continuous_g b hb) : Continuous (F u))).aestronglyMeasurable
  · exact ((by dsimp [F']; exact (by fun_prop : Continuous (fun x : ℝ => -(x*Real.sin (x*t)))).mul (continuous_g b hb) : Continuous (F' t))).aestronglyMeasurable
  · filter_upwards with x
    intro u _
    dsimp [F']
    rw [abs_mul,abs_neg,abs_mul,abs_of_nonneg (show 0≤g b x by unfold g; positivity)]
    calc
      _ ≤ |x| *1*g b x := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)) (show 0≤g b x by unfold g; positivity)
      _ = _ := by ring
  · filter_upwards with x
    intro u _
    dsimp [F,F']
    convert ((Real.hasDerivAt_cos (x*u)).comp u ((hasDerivAt_id u).const_mul x)).mul_const (g b x) using 1 <;> ring

theorem phi_deriv (b t : ℝ) :
    HasDerivAt (phi b) (-b*phi b t*(Real.sinh (t/2)/Real.cosh (t/2))) t := by
  have hp : 0<2*Real.cosh (t/2) := by positivity
  have H := (Real.hasDerivAt_rpow_const (x:=2*Real.cosh (t/2)) (p:= -2*b) (Or.inl hp.ne')).comp t
    (((Real.hasDerivAt_cosh (t/2)).comp t ((hasDerivAt_id t).div_const 2)).const_mul 2)
  convert H using 1
  unfold phi
  rw [show -2*b-1=(-2*b)+(-1) by ring,Real.rpow_add hp,Real.rpow_neg_one]
  field_simp [Real.cosh_pos (t/2) |>.ne']
  <;> ring

theorem gamma_sine_moment (b t : ℝ) (hb : 0<b) :
    (∫ x in Ioi (0:ℝ), x*Real.sin (x*t)*g b x) =
      Real.pi*b*Real.Gamma (2*b)*phi b t*(Real.sinh (t/2)/Real.cosh (t/2)) := by
  have H := gamma_cos_deriv b t hb
  have H' := (phi_deriv b t).const_mul (Real.pi*Real.Gamma (2*b))
  have E : (fun u : ℝ => ∫ x in Ioi (0:ℝ), Real.cos (x*u)*g b x) =
      fun u => Real.pi*Real.Gamma (2*b)*phi b u := funext (fun u => gamma_cos_half b u hb)
  rw [E] at H
  have J := H.unique H'
  simp_rw [neg_mul,integral_neg] at J
  linarith

#print axioms gamma_cos_deriv
#print axioms phi_deriv
#print axioms gamma_sine_moment

#print axioms gamma_inverse
#print axioms gamma_cos_full
#print axioms gamma_cos_half

end GammaInversion
