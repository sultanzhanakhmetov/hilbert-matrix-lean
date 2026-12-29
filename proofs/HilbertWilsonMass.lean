import MassEvaluation
import DualHahnOrthogonality

open MeasureTheory Set Filter Complex
open scoped Topology
namespace HilbertWilsonMass
open DualHahnGamma DualHahnMass DualHahnBounds GammaInversion MassEvaluation TanhTransform

noncomputable def multiplier (x : ℝ) : ℝ := Real.pi/Real.cosh (Real.pi*x)
noncomputable def w (k : ℕ) (b x : ℝ) : ℝ :=
  weight (1/2+k) b (1/2) x*multiplier x

noncomputable def W (k : ℕ) (b : ℝ) : ℝ := ∫ x in Ioi (0:ℝ), w k b x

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

theorem phi_bound (b t : ℝ) (hb : 0<b) (ht : 0≤t) :
    phi b t ≤ Real.exp (-b*t) := by
  unfold phi
  have h : Real.exp (t/2) ≤ 2*Real.cosh (t/2) := by
    rw [Real.cosh_eq]; linarith [Real.exp_pos (-(t/2))]
  calc
    _ ≤ (Real.exp (t/2))^(-2*b) :=
      Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) h (by linarith)
    _ = _ := by rw [← Real.exp_mul]; congr 1; ring

theorem hyperbolic_ratio_bound (t : ℝ) (ht : 0≤t) : 0≤Real.sinh t/Real.cosh t ∧ Real.sinh t/Real.cosh t≤1 := by
  constructor
  · exact div_nonneg (Real.sinh_nonneg_iff.mpr ht) (Real.cosh_pos _).le
  · apply (div_le_iff₀ (Real.cosh_pos _)).mpr
    rw [Real.sinh_eq,Real.cosh_eq]
    linarith [Real.exp_pos (-t)]

theorem sech_sine_derivative (x : ℝ) :
    (∫ t in Ioi (0:ℝ), t*Real.sin (x*t)/Real.cosh (t/2)) =
      Real.pi^2*Real.sinh (Real.pi*x)/(Real.cosh (Real.pi*x))^2 := by
  have hp : 0<2*Real.pi := by positivity
  let F : ℝ → ℝ := fun y => y*Real.sin (y*(2*Real.pi*x))*g (1/2) y
  have H := integral_comp_mul_left_Ioi (fun t : ℝ => t*Real.sin (x*t)/Real.cosh (t/2)) 0 hp
  simp only [mul_zero,smul_eq_mul] at H
  have E : (∫ y in Ioi (0:ℝ), (2*Real.pi*y)*Real.sin (x*(2*Real.pi*y))/Real.cosh ((2*Real.pi*y)/2)) =
      2*(∫ y in Ioi (0:ℝ), F y) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y hy
    dsimp [F,g]
    push_cast
    rw [gamma_half_norm_sq y,show 2*Real.pi*y/2=Real.pi*y by ring,
      show x*(2*Real.pi*y)=y*(2*Real.pi*x) by ring]
    ring
  rw [E] at H
  have J := gamma_sine_moment (1/2) (2*Real.pi*x) (by norm_num)
  change (∫ y in Ioi (0:ℝ), F y) = _ at J
  unfold phi at J
  rw [show -2*(1/2:ℝ)= -1 by norm_num,Real.rpow_neg_one,
    show 2*(1/2:ℝ)=1 by norm_num,Real.Gamma_one,
    show 2*Real.pi*x/2=Real.pi*x by ring] at J
  rw [J] at H
  field_simp [Real.pi_ne_zero,(Real.cosh_pos (Real.pi*x)).ne'] at H ⊢
  nlinarith

theorem phi_linear_integrable (b : ℝ) (hb : 0<b) :
    IntegrableOn (fun t : ℝ => t*phi b t) (Ioi 0) := by
  apply Integrable.mono' (linear_exp_integrable b hb)
  · have H : Continuous (phi b) := by
      unfold phi
      exact Continuous.rpow_const (by fun_prop) (fun _ => Or.inl (by positivity))
    exact (continuous_id.mul H).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0<t := ht
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos ht0,abs_of_nonneg (by unfold phi; positivity : 0≤phi b t)]
    exact mul_le_mul_of_nonneg_left (phi_bound b t hb ht0.le) ht0.le

theorem phi_tanh_linear_integrable (b : ℝ) (hb : 0<b) :
    IntegrableOn (fun t : ℝ => t*phi b t*(Real.sinh (t/2)/Real.cosh (t/2))) (Ioi 0) := by
  apply Integrable.mono' (phi_linear_integrable b hb)
  · have H : Continuous (phi b) := by
      unfold phi
      exact Continuous.rpow_const (by fun_prop) (fun _ => Or.inl (by positivity))
    exact ((continuous_id.mul H).mul ((by fun_prop : Continuous fun t : ℝ => Real.sinh (t/2)).div
      (by fun_prop) (fun t => (Real.cosh_pos (t/2)).ne'))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0<t := ht
    have Hr := hyperbolic_ratio_bound (t/2) (by positivity)
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos ht0,abs_of_nonneg (by unfold phi; positivity : 0≤phi b t),
      abs_of_nonneg Hr.1]
    simpa using mul_le_mul_of_nonneg_left Hr.2
      (mul_nonneg ht0.le (by unfold phi; positivity : 0≤phi b t))

theorem weighted_phi_integral (b : ℝ) (hb : 0<b) :
    (∫ t in Ioi (0:ℝ), t*phi b t*(Real.sinh (t/2)/Real.cosh (t/2))) =
      (∫ t in Ioi (0:ℝ), phi b t)/b := by
  have Hd (t : ℝ) : HasDerivAt (fun t : ℝ => t*phi b t)
      (phi b t-b*(t*phi b t*(Real.sinh (t/2)/Real.cosh (t/2)))) t := by
    convert (hasDerivAt_id t).mul (phi_deriv b t) using 1 <;> simp [id] <;> ring
  have Hi : IntegrableOn (fun t : ℝ => phi b t-b*(t*phi b t*(Real.sinh (t/2)/Real.cosh (t/2)))) (Ioi 0) :=
    (phi_integrable b hb).integrableOn.sub ((phi_tanh_linear_integrable b hb).const_mul b)
  have Hlim : Tendsto (fun t : ℝ => t*phi b t) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ (by simpa [Real.rpow_one,neg_mul] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 b hb)
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
      unfold phi; positivity
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
      simpa [neg_mul] using mul_le_mul_of_nonneg_left (phi_bound b t hb ht) ht
  have H := integral_Ioi_of_hasDerivAt_of_tendsto' (a:=0) (fun t _ => Hd t) Hi Hlim
  simp only [zero_mul,sub_zero] at H
  rw [integral_sub (phi_integrable b hb).integrableOn ((phi_tanh_linear_integrable b hb).const_mul b),
    integral_const_mul] at H
  apply (eq_div_iff hb.ne').mpr
  linarith

theorem fubini_w_integrable (b : ℝ) (hb : 0<b) :
    Integrable (fun z : ℝ × ℝ => z.1*Real.sin (z.1*z.2)*g b z.1*z.2/Real.cosh (z.2/2))
      (mu.prod mu) := by
  have hx : Integrable (fun x : ℝ => |x| *g b x) mu := by
    have H : Integrable (fun x : ℝ => |x| *g b x) := by
      simpa using g_abs_moment_integrable b hb 1 (by norm_num)
    exact H.integrableOn
  have ht := (linear_exp_integrable (1/2) (by norm_num)).const_mul 2
  have hm := hx.mul_prod ht
  have hf : Continuous (fun z : ℝ × ℝ => z.1*Real.sin (z.1*z.2)*g b z.1*z.2/Real.cosh (z.2/2)) := by
    apply Continuous.div
    · exact ((continuous_fst.mul (by fun_prop)).mul ((continuous_g b hb).comp continuous_fst)).mul continuous_snd
    · fun_prop
    · intro z; exact (Real.cosh_pos _).ne'
  have hM : Continuous (fun z : ℝ × ℝ => (|z.1| * g b z.1)*(2*(z.2*Real.exp (-(1/2)*z.2)))) := by
    exact (continuous_fst.abs.mul ((continuous_g b hb).comp continuous_fst)).mul (by fun_prop)
  apply Integrable.mono' hm hf.aestronglyMeasurable
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_le hf.norm.measurable hM.measurable)).mpr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx'
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht'
  have hx0 : 0<x := hx'
  have ht0 : 0<t := ht'
  have hg : 0≤g b x := by unfold g; positivity
  have hc : 0<Real.cosh (t/2) := Real.cosh_pos _
  have Hcosh : 1/Real.cosh (t/2) ≤ 2*Real.exp (-(1/2)*t) := by
    apply (div_le_iff₀ hc).mpr
    rw [Real.cosh_eq,show -(1/2)*t= -(t/2) by ring,Real.exp_neg]
    have H := mul_inv_cancel₀ (Real.exp_pos (t/2)).ne'
    nlinarith [sq_nonneg ((Real.exp (t/2))⁻¹)]
  simp only [Real.norm_eq_abs,abs_div,abs_mul,abs_of_pos hx0,abs_of_nonneg hg,abs_of_pos ht0,abs_of_pos hc]
  calc
    _ ≤ x*1*g b x*t/Real.cosh (t/2) := by
      apply div_le_div_of_nonneg_right _ hc.le
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) hx0.le) hg) ht0.le
    _ = (x*g b x*t)*(1/Real.cosh (t/2)) := by ring
    _ ≤ (x*g b x*t)*(2*Real.exp (-(1/2)*t)) := mul_le_mul_of_nonneg_left Hcosh (by positivity)
    _ = _ := by ring

theorem base_w_pos (b : ℝ) (hb : 0<b) :
    W 0 b = 2*Real.pi*Real.Gamma (b+1/2)^2/(b+1/2) := by
  have HF := integral_integral_swap (μ:=mu) (ν:=mu)
    (f:=fun x t : ℝ => x*Real.sin (x*t)*g b x*t/Real.cosh (t/2)) (fubini_w_integrable b hb)
  change (∫ x in Ioi (0:ℝ), ∫ t in Ioi (0:ℝ),
    x*Real.sin (x*t)*g b x*t/Real.cosh (t/2)) =
    ∫ t in Ioi (0:ℝ), ∫ x in Ioi (0:ℝ),
    x*Real.sin (x*t)*g b x*t/Real.cosh (t/2) at HF
  have HL : (∫ x in Ioi (0:ℝ), ∫ t in Ioi (0:ℝ),
    x*Real.sin (x*t)*g b x*t/Real.cosh (t/2)) =
    ∫ x in Ioi (0:ℝ), x*g b x*(Real.pi^2*Real.sinh (Real.pi*x)/(Real.cosh (Real.pi*x))^2) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    dsimp
    rw [← sech_sine_derivative x,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with t
    ring
  have HR : (∫ t in Ioi (0:ℝ), ∫ x in Ioi (0:ℝ),
    x*Real.sin (x*t)*g b x*t/Real.cosh (t/2)) =
    ∫ t in Ioi (0:ℝ), (2*Real.pi*b*Real.Gamma (2*b))*
      (t*phi (b+1/2) t*(Real.sinh (t/2)/Real.cosh (t/2))) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    dsimp
    rw [integral_div,integral_mul_const,gamma_sine_moment b t hb]
    unfold phi
    rw [show -2*(b+1/2)= -2*b+(-1) by ring,Real.rpow_add (by positivity),Real.rpow_neg_one]
    field_simp [(Real.cosh_pos (t/2)).ne']
    <;> ring
  rw [HL,HR,integral_const_mul,weighted_phi_integral _ (by positivity),half_phi_mass _ (by positivity)] at HF
  have HG : Real.Gamma (2*(b+1/2))=2*b*Real.Gamma (2*b) := by
    rw [show 2*(b+1/2)=2*b+1 by ring,Real.Gamma_add_one (by positivity : 2*b≠0)]
  rw [HG] at HF
  have Hmass : W 0 b =
      4*(∫ x in Ioi (0:ℝ), x*g b x*(Real.pi^2*Real.sinh (Real.pi*x)/(Real.cosh (Real.pi*x))^2)) := by
    unfold W w multiplier
    simp only [Nat.cast_zero,add_zero]
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    dsimp
    rw [base_weight_rewrite b x hx]
    unfold g
    field_simp [(Real.cosh_pos (Real.pi*x)).ne']
    <;> ring
  rw [Hmass,HF]
  field_simp [hb.ne',(Real.Gamma_pos_of_pos (show 0<2*b by positivity)).ne',show b+1/2≠0 by positivity]
  <;> ring

theorem halfline_sech_sq :
    (∫ x in Ioi (0:ℝ), 1/(Real.cosh (Real.pi*x))^2)=1/Real.pi := by
  let F : ℝ → ℝ := fun x => Real.sinh (Real.pi*x)/Real.cosh (Real.pi*x)
  have hd (x : ℝ) : HasDerivAt F (Real.pi/(Real.cosh (Real.pi*x))^2) x := by
    have Hs := (Real.hasDerivAt_sinh (Real.pi*x)).comp x ((hasDerivAt_id x).const_mul Real.pi)
    have Hc := (Real.hasDerivAt_cosh (Real.pi*x)).comp x ((hasDerivAt_id x).const_mul Real.pi)
    convert Hs.div Hc (Real.cosh_pos (Real.pi*x)).ne' using 1
    dsimp
    field_simp [(Real.cosh_pos (Real.pi*x)).ne']
    nlinarith [Real.cosh_sq_sub_sinh_sq (Real.pi*x)]
  have hi : IntegrableOn (fun x : ℝ => Real.pi/(Real.cosh (Real.pi*x))^2) (Ioi 0) := by
    have h := (integrableOn_exp_mul_Ioi (a:= -Real.pi) (by linarith [Real.pi_pos]) 0).const_mul (2*Real.pi)
    apply Integrable.mono' h ((continuous_const.div (by fun_prop : Continuous (fun x : ℝ => (Real.cosh (Real.pi*x))^2)) (fun x => pow_ne_zero _ (Real.cosh_pos _).ne')) : Continuous (fun x : ℝ => Real.pi/(Real.cosh (Real.pi*x))^2)).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs]
    change |Real.pi/(Real.cosh (Real.pi*x))^2| ≤ _
    rw [abs_of_nonneg (div_nonneg Real.pi_pos.le (sq_nonneg _))]
    have hc := Real.one_le_cosh (Real.pi*x)
    have h1 : 1/Real.cosh (Real.pi*x) ≤ 2*Real.exp (-Real.pi*x) := by
      apply (div_le_iff₀ (Real.cosh_pos _)).mpr
      rw [Real.cosh_eq,show -Real.pi*x= -(Real.pi*x) by ring,Real.exp_neg]
      have H := mul_inv_cancel₀ (Real.exp_pos (Real.pi*x)).ne'
      nlinarith [sq_nonneg ((Real.exp (Real.pi*x))⁻¹)]
    calc
      _ ≤ Real.pi/Real.cosh (Real.pi*x) := by
        apply div_le_div_of_nonneg_left Real.pi_pos.le (Real.cosh_pos _) 
        nlinarith
      _ = Real.pi*(1/Real.cosh (Real.pi*x)) := by ring
      _ ≤ Real.pi*(2*Real.exp (-Real.pi*x)) := mul_le_mul_of_nonneg_left h1 Real.pi_pos.le
      _ = _ := by ring
  have hF : Tendsto F atTop (𝓝 1) := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (show 0<2*Real.pi by positivity))
    have H : Tendsto (fun x : ℝ => Real.exp (-(2*Real.pi*x))) atTop (𝓝 0) := h
    have h1 : Tendsto (fun _ : ℝ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have J := (h1.sub H).div (h1.add H) (by norm_num : (1:ℝ)+0≠0)
    convert J using 1
    · funext x
      dsimp [F]
      rw [Real.sinh_eq,Real.cosh_eq,
        show -(2*Real.pi*x)=-(Real.pi*x)+ -(Real.pi*x) by ring,Real.exp_add,
        Real.exp_neg]
      field_simp [Real.exp_ne_zero, (Real.exp_pos (Real.pi*x)).ne', (Real.exp_pos (- (Real.pi*x))).ne']
      <;> ring
    · norm_num
  have H := integral_Ioi_of_hasDerivAt_of_tendsto' (a:=0) (fun x _ => hd x) hi hF
  simp [F] at H
  simp_rw [div_eq_mul_inv,one_mul] at *
  rw [integral_const_mul] at H
  rw [← one_div]
  exact (eq_div_iff Real.pi_ne_zero).mpr (by nlinarith)

theorem base_w (b : ℝ) (hb : 0≤b) :
    W 0 b = 2*Real.pi*Real.Gamma (b+1/2)^2/(b+1/2) := by
  rcases eq_or_lt_of_le hb with he | hp
  · subst b
    unfold W w multiplier
    simp only [Nat.cast_zero,add_zero,zero_add]
    calc
      _ = 4*Real.pi^3*(∫ x in Ioi (0:ℝ), 1/(Real.cosh (Real.pi*x))^2) := by
        rw [← integral_const_mul]
        apply setIntegral_congr_fun measurableSet_Ioi
        intro x hx
        dsimp
        rw [base_weight_zero x hx]
        ring
      _ = _ := by
        rw [halfline_sech_sq,Real.Gamma_one_half_eq,Real.sq_sqrt Real.pi_pos.le]
        field_simp [Real.pi_ne_zero]
        <;> ring
  · exact base_w_pos b hp

theorem multiplier_continuous : Continuous multiplier := by
  unfold multiplier
  exact continuous_const.div (by fun_prop) (fun x => (Real.cosh_pos _).ne')

theorem multiplier_bound (x : ℝ) : 0≤multiplier x ∧ multiplier x≤Real.pi := by
  unfold multiplier
  exact ⟨by positivity,(div_le_iff₀ (Real.cosh_pos _)).mpr
    (by nlinarith [Real.one_le_cosh (Real.pi*x),Real.pi_pos])⟩

theorem w_integrable (k : ℕ) (b : ℝ) (hb : 0≤b) :
    IntegrableOn (w k b) (Ioi 0) := by
  have H := all_shifted_integrable k b hb
  apply Integrable.mono' (H.const_mul Real.pi) (H.aestronglyMeasurable.mul multiplier_continuous.aestronglyMeasurable)
  filter_upwards with x
  dsimp [w]
  have hw : 0≤weight (1/2+k) b (1/2) x := by unfold weight; positivity
  rw [abs_mul,abs_of_nonneg hw,abs_of_nonneg (multiplier_bound x).1]
  calc
    _ ≤ weight (1/2+k) b (1/2) x*Real.pi := mul_le_mul_of_nonneg_left (multiplier_bound x).2 hw
    _ = _ := by ring

theorem w_recurrence (k : ℕ) (b : ℝ) (hb : 0≤b) :
    W (k+1) b = W k (b+1)+(((k:ℝ)+1/2)^2-b^2)*W k b := by
  unfold W
  calc
    _ = ∫ x in Ioi (0:ℝ), w k (b+1) x+(((k:ℝ)+1/2)^2-b^2)*w k b x := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      dsimp [w]
      rw [shifted_weight_recurrence b x hx k]
      ring
    _ = _ := by
      rw [integral_add (w_integrable k (b+1) (by linarith)) ((w_integrable k b hb).const_mul _), integral_const_mul]

noncomputable def target (k : ℕ) (b : ℝ) : ℝ :=
  2*Real.pi*Real.Gamma ((k:ℝ)+1)^2*Real.Gamma (b+1/2)^2/(b+1/2+k)

theorem target_recurrence (k : ℕ) (b : ℝ) (hb : 0≤b) :
    target (k+1) b = target k (b+1)+(((k:ℝ)+1/2)^2-b^2)*target k b := by
  unfold target
  push_cast
  rw [show (k:ℝ)+1+1=((k:ℝ)+1)+1 by ring,Real.Gamma_add_one (by positivity : (k:ℝ)+1≠0),
    show b+1+1/2=(b+1/2)+1 by ring,Real.Gamma_add_one (by positivity : b+1/2≠0)]
  field_simp [show b+1/2+(k:ℝ)≠0 by positivity,show b+1/2+((k:ℝ)+1)≠0 by positivity,
    show b+1+1/2+(k:ℝ)≠0 by positivity,
    show b+1/2+1+(k:ℝ)≠0 by positivity]
  <;> ring

theorem all_w (k : ℕ) (b : ℝ) (hb : 0≤b) : W k b=target k b := by
  induction k generalizing b with
  | zero => simpa [target,Real.Gamma_one] using base_w b hb
  | succ k ih =>
    rw [w_recurrence k b hb,ih (b+1) (by linarith),ih b hb,target_recurrence k b hb]

theorem weighted_basis_integrable (α : ℝ) (ha : 1/2≤α) (k : ℕ) :
    IntegrableOn (fun x => DualHahnCore.basis α (x^2) k*density α x*multiplier x) (Ioi 0) := by
  have H := w_integrable k (α-1/2) (by linarith)
  have E (x : ℝ) : DualHahnCore.basis α (x^2) k*density α x*multiplier x =
      w k (α-1/2) x/(DualHahnOrthogonality.denom α k*(2*Real.pi*(Real.Gamma α)^2)) := by
    rw [DualHahnOrthogonality.basis_weight_eq α ha k]
    unfold w
    ring
  simp_rw [E]
  exact H.div_const _

noncomputable def betaMoment (α : ℝ) (k : ℕ) : ℝ :=
  Real.Gamma ((k:ℝ)+1)*Real.Gamma α/Real.Gamma (α+k+1)

theorem weighted_basis_moment (α : ℝ) (ha : 1/2≤α) (k : ℕ) :
    (∫ x in Ioi (0:ℝ), DualHahnCore.basis α (x^2) k*density α x*multiplier x)=betaMoment α k := by
  have hα : 0<α := by linarith
  have E (x : ℝ) : DualHahnCore.basis α (x^2) k*density α x*multiplier x =
      w k (α-1/2) x/(DualHahnOrthogonality.denom α k*(2*Real.pi*(Real.Gamma α)^2)) := by
    rw [DualHahnOrthogonality.basis_weight_eq α ha k]
    unfold w
    ring
  simp_rw [E,integral_div]
  change W k (α-1/2)/_ = _
  rw [all_w k (α-1/2) (by linarith)]
  unfold target betaMoment DualHahnOrthogonality.denom
  rw [show α-1/2+1/2=α by ring,Real.Gamma_nat_eq_factorial,
    Real.Gamma_add_one (show α+(k:ℝ)≠0 by positivity),real_gamma_shift α hα k]
  have hp : (∏ m ∈ Finset.range k, (α+(m:ℝ)))≠0 :=
    ne_of_gt (Finset.prod_pos (fun m _ => by positivity))
  field_simp [hp,(Real.Gamma_pos_of_pos hα).ne',Real.pi_ne_zero,
    show α+(k:ℝ)≠0 by positivity,show (k.factorial:ℝ)≠0 by positivity]
  <;> ring

theorem betaMoment_step (α : ℝ) (ha : 0<α) (k : ℕ) :
    betaMoment α (k+1)=betaMoment α k-betaMoment (α+1) k := by
  unfold betaMoment
  push_cast
  rw [show (k:ℝ)+1+1=((k:ℝ)+1)+1 by ring,Real.Gamma_add_one (by positivity : (k:ℝ)+1≠0),
    show α+((k:ℝ)+1)+1=(α+k+1)+1 by ring,
    show α+1+(k:ℝ)+1=(α+k+1)+1 by ring,
    Real.Gamma_add_one (by positivity : α+(k:ℝ)+1≠0),
    Real.Gamma_add_one ha.ne']
  field_simp [(Real.Gamma_pos_of_pos (show 0<α+(k:ℝ)+1 by positivity)).ne',
    show α+(k:ℝ)+1≠0 by positivity]
  <;> ring

open Finset DualHahnCore

theorem beta_sum (α : ℝ) (ha : 0<α) (n : ℕ) :
    (∑ k ∈ range (n+1), coeff n k*betaMoment α k)=1/(α+n) := by
  induction n generalizing α with
  | zero =>
    simp [coeff,betaMoment,Real.Gamma_one,Real.Gamma_add_one ha.ne']
    field_simp [ha.ne',(Real.Gamma_pos_of_pos ha).ne']
  | succ n ih =>
    have E (k : ℕ) : coeff (n+1) (k+1)*betaMoment α (k+1) =
      coeff n (k+1)*betaMoment α (k+1)-coeff n k*betaMoment α (k+1) := by
      linear_combination (-betaMoment α (k+1))*coeff_pascal n k
    rw [sum_range_succ']
    simp_rw [E,sum_sub_distrib,coeff_zero,one_mul]
    have H : betaMoment α 0 + (∑ k ∈ range (n+1), coeff n (k+1)*betaMoment α (k+1)) =
        ∑ k ∈ range (n+1), coeff n k*betaMoment α k := by
      calc
        _ = (∑ k ∈ range (n+1), coeff n (k+1)*betaMoment α (k+1))+coeff n 0*betaMoment α 0 := by
          rw [coeff_zero,one_mul]; ring
        _ = ∑ k ∈ range (n+2), coeff n k*betaMoment α k :=
          (sum_range_succ' (f:=fun k => coeff n k*betaMoment α k) (n+1)).symm
        _ = _ := by rw [sum_range_succ,coeff_vanish (show n<n+1 by omega),zero_mul,add_zero]
    have H' : betaMoment α 0 + ((∑ k ∈ range (n+1), coeff n (k+1)*betaMoment α (k+1)) -
      (∑ k ∈ range (n+1), coeff n k*betaMoment α (k+1))) =
        (∑ k ∈ range (n+1), coeff n k*betaMoment α k) -
          ∑ k ∈ range (n+1), coeff n k*betaMoment α (k+1) := by linarith
    rw [add_comm _ (betaMoment α 0),H',← sum_sub_distrib]
    simp_rw [betaMoment_step α ha, mul_sub]
    have Hsum : (∑ k ∈ range (n+1), (coeff n k*betaMoment α k -
        (coeff n k*betaMoment α k-coeff n k*betaMoment (α+1) k))) =
        ∑ k ∈ range (n+1), coeff n k*betaMoment (α+1) k := by
      apply sum_congr rfl
      intro k hk
      ring
    rw [Hsum,ih (α+1) (by positivity)]
    push_cast
    ring

theorem first_row (α : ℝ) (ha : 1/2≤α) (n : ℕ) :
    (∫ x in Ioi (0:ℝ), q α (x^2) n*density α x*multiplier x)=1/(α+n) := by
  have E : (fun x : ℝ => q α (x^2) n*density α x*multiplier x) =
      fun x => ∑ k ∈ range (n+1), coeff n k*(basis α (x^2) k*density α x*multiplier x) := by
    funext x
    unfold q
    simp_rw [sum_mul]
    apply sum_congr rfl
    intro k hk
    ring
  rw [E,integral_finset_sum]
  · simp_rw [integral_const_mul,weighted_basis_moment α ha]
    exact beta_sum α (by linarith) n
  · intro k hk
    exact (weighted_basis_integrable α ha k).const_mul _

#print axioms beta_sum
#print axioms first_row

#print axioms weighted_basis_integrable
#print axioms weighted_basis_moment
#print axioms betaMoment_step

#print axioms w_integrable
#print axioms w_recurrence
#print axioms target_recurrence
#print axioms all_w

#print axioms halfline_sech_sq
#print axioms base_w

#print axioms fubini_w_integrable
#print axioms base_w_pos

#print axioms sech_sine_derivative
#print axioms weighted_phi_integral
end HilbertWilsonMass
