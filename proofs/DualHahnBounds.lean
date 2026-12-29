import DualHahnMass
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

/-! Integrability of the unshifted Gamma weight, without Stirling's formula.
Useful for the analytic spectral measure reduction. -/

open MeasureTheory Set Filter Complex Finset
open scoped BigOperators Topology
namespace DualHahnBounds
open DualHahnGamma DualHahnMass

/-- Elementary uniform bound from Euler's integral, valid on the right half-plane. -/
theorem gamma_vertical_norm_le (b x : ℝ) (hb : 0<b) :
    ‖Gamma ((b:ℂ)+(x:ℂ)*I)‖ ≤ Real.Gamma b := by
  rw [Complex.Gamma_eq_integral (by simpa using hb), Real.Gamma_eq_integral hb, GammaIntegral]
  calc
    _ ≤ ∫ t in Ioi (0:ℝ), ‖(Real.exp (-t):ℂ)*(t:ℂ)^((b:ℂ)+(x:ℂ)*I-1)‖ :=
      norm_integral_le_integral_norm _
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      change ‖(Real.exp (-t):ℂ)*(t:ℂ)^((b:ℂ)+(x:ℂ)*I-1)‖ = Real.exp (-t)*t^(b-1)
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.exp_nonneg _),
        norm_cpow_eq_rpow_re_of_pos ht]
      simp

/-- For x≥1, shifting the Gamma argument twice yields an x^-4 bound for its squared norm. -/
theorem gamma_vertical_tail (b x : ℝ) (hb : 0<b) (hx : 1≤x) :
    ‖Gamma ((b:ℂ)+(x:ℂ)*I)‖^2 ≤ (Real.Gamma (b+2))^2/x^4 := by
  have hxp : 0<x := by linarith
  have H := complex_gamma_shift_sq b x hb 2
  norm_num [Finset.prod_range_succ] at H
  have hG := gamma_vertical_norm_le (b+2) x (by positivity)
  have hGs := pow_le_pow_left₀ (norm_nonneg _) hG 2
  have hprod : x^4 ≤ (b^2+x^2)*((b+1)^2+x^2) := by
    calc
      x^4 = x^2*x^2 := by ring
      _ ≤ _ := mul_le_mul (by nlinarith) (by nlinarith) (sq_nonneg _) (by positivity)
  have hmul := mul_le_mul_of_nonneg_right hprod (sq_nonneg ‖Gamma ((b:ℂ)+(x:ℂ)*I)‖)
  have hF : ‖Gamma (((b+2:ℝ):ℂ)+(x:ℂ)*I)‖^2 =
      (b^2+x^2)*((b+1)^2+x^2)*‖Gamma ((b:ℂ)+(x:ℂ)*I)‖^2 := by
    push_cast
    exact H
  rw [hF] at hGs
  apply (le_div_iff₀ (by positivity : 0<x^4)).2
  nlinarith

/-- Every unshifted Gamma weight is continuous on x>0 (including b=0). -/
theorem base_weight_continuousOn (b : ℝ) :
    ContinuousOn (weight (1/2) b (1/2)) (Ioi 0) := by
  have hΓ : ContinuousOn (fun x : ℝ => Gamma ((b:ℂ)+(x:ℂ)*I)) (Ioi 0) := by
    apply continuousOn_of_forall_continuousAt
    intro x hx
    have hnot : ∀ m : ℕ, ((b:ℂ)+(x:ℂ)*I) ≠ -(m:ℂ) := by
      intro m he
      have hi := congrArg Complex.im he
      simp at hi
      have hxp : 0<x := hx
      linarith
    have H := (Complex.differentiableAt_Gamma _ hnot).continuousAt
    have hinner : ContinuousAt (fun t : ℝ => (b:ℂ)+(t:ℂ)*I) x := by fun_prop
    exact ContinuousAt.comp (f := fun t : ℝ => (b:ℂ)+(t:ℂ)*I) (g:=Complex.Gamma) H hinner
  have hs : ContinuousOn (fun x : ℝ => 4*Real.pi*x*
      (Real.sinh (Real.pi*x)/Real.cosh (Real.pi*x))*‖Gamma ((b:ℂ)+(x:ℂ)*I)‖^2) (Ioi 0) := by
    apply ContinuousOn.mul
    · fun_prop (disch := exact fun x hx => (Real.cosh_pos _).ne')
    · exact hΓ.norm.pow 2
  exact hs.congr (fun x hx => base_weight_rewrite b x hx)

theorem base_weight_nonneg (b x : ℝ) : 0 ≤ weight (1/2) b (1/2) x := by
  unfold weight
  positivity

/-- The hyperbolic factor is between zero and one on the positive half-line. -/
private theorem tanh_bounds {x : ℝ} (hx : 0<x) :
    0 ≤ Real.sinh (Real.pi*x)/Real.cosh (Real.pi*x) ∧
      Real.sinh (Real.pi*x)/Real.cosh (Real.pi*x) ≤ 1 := by
  constructor
  · exact div_nonneg (Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos hx)).le (Real.cosh_pos _).le
  · apply (div_le_one (Real.cosh_pos _)).mpr
    have H := Real.cosh_sub_sinh (Real.pi*x)
    linarith [Real.exp_pos (-(Real.pi*x))]

/-- A simple bounded majorant on the interval (0,1] for b>0. -/
theorem base_weight_small (b x : ℝ) (hb : 0<b) (hx : 0<x) (hx1 : x≤1) :
    weight (1/2) b (1/2) x ≤ 4*Real.pi*(Real.Gamma b)^2 := by
  rw [base_weight_rewrite b x hx]
  have H := pow_le_pow_left₀ (norm_nonneg _) (gamma_vertical_norm_le b x hb) 2
  have ht := tanh_bounds hx
  calc
    _ ≤ (4*Real.pi*x)*1*‖Gamma ((b:ℂ)+(x:ℂ)*I)‖^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht.2 (by positivity)) (sq_nonneg _)
    _ ≤ _ := by
      rw [mul_one]
      calc
        _ ≤ (4*Real.pi*x)*(Real.Gamma b)^2 := mul_le_mul_of_nonneg_left H (by positivity)
        _ ≤ _ := by
          nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le (sq_nonneg (Real.Gamma b))) (show 0≤1-x by linarith)]

theorem base_weight_tail (b x : ℝ) (hb : 0<b) (hx : 1≤x) :
    weight (1/2) b (1/2) x ≤ (4*Real.pi*(Real.Gamma (b+2))^2)*x^(-3:ℝ) := by
  have hxp : 0<x := by linarith
  rw [base_weight_rewrite b x hxp]
  have H := gamma_vertical_tail b x hb hx
  have ht := tanh_bounds hxp
  calc
    _ ≤ (4*Real.pi*x)*1*‖Gamma ((b:ℂ)+(x:ℂ)*I)‖^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht.2 (by positivity)) (sq_nonneg _)
    _ ≤ (4*Real.pi*x)*((Real.Gamma (b+2))^2/x^4) := by
      rw [mul_one]
      exact mul_le_mul_of_nonneg_left H (by positivity)
    _ = _ := by
      rw [show (-3:ℝ)=-(3:ℝ) by norm_num,Real.rpow_neg hxp.le,show x^(3:ℝ)=x^3 by norm_num]
      field_simp [hxp.ne']
      <;> ring

/-- Unshifted mass integrability for b>0, proved by bounded behavior at zero
and a polynomially decaying bound at infinity, not an assumed Gamma asymptotic. -/
theorem base_weight_integrable_pos (b : ℝ) (hb : 0<b) :
    IntegrableOn (weight (1/2) b (1/2)) (Ioi 0) := by
  have hc := base_weight_continuousOn b
  rw [← Ioc_union_Ioi_eq_Ioi (show (0:ℝ) ≤ 1 by norm_num),integrableOn_union]
  constructor
  · have hg : IntegrableOn (fun _ : ℝ => 4*Real.pi*(Real.Gamma b)^2) (Ioc 0 1) :=
      integrableOn_const (by simp [Real.volume_Ioc]) (by finiteness)
    apply Integrable.mono' hg ((hc.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (base_weight_nonneg b x)]
    exact base_weight_small b x hb hx.1 hx.2
  · have hg : IntegrableOn (fun x : ℝ => (4*Real.pi*(Real.Gamma (b+2))^2)*x^(-3:ℝ)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (a:= -3) (c:=1) (by norm_num) (by norm_num)).const_mul _
    apply Integrable.mono' hg ((hc.mono (Ioi_subset_Ioi (by norm_num))).aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (base_weight_nonneg b x)]
    exact base_weight_tail b x hb hx.le

/-- At b=0, the unnormalized weight reduces to a sech density. -/
theorem base_weight_zero (x : ℝ) (hx : 0<x) :
    weight (1/2) 0 (1/2) x = 4*Real.pi^2/Real.cosh (Real.pi*x) := by
  rw [base_weight_rewrite 0 x hx]
  norm_num
  rw [gamma_imag_norm_sq x hx]
  have hs := Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos hx)
  field_simp [hx.ne',hs.ne',(Real.cosh_pos _).ne']
  <;> ring

theorem base_weight_integrable_zero :
    IntegrableOn (weight (1/2) 0 (1/2)) (Ioi 0) := by
  have hg : IntegrableOn (fun x : ℝ => 8*Real.pi^2*Real.exp (-Real.pi*x)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (a:= -Real.pi) (by linarith [Real.pi_pos]) 0).const_mul _
  apply Integrable.mono' hg ((base_weight_continuousOn 0).aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [Real.norm_eq_abs,abs_of_nonneg (base_weight_nonneg 0 x),base_weight_zero x hx]
  have hpos := Real.cosh_pos (Real.pi*x)
  apply (div_le_iff₀ hpos).mpr
  rw [Real.cosh_eq,show -Real.pi*x=-(Real.pi*x) by ring,Real.exp_neg]
  have H : Real.exp (Real.pi*x) * (Real.exp (Real.pi*x))⁻¹ = 1 :=
    mul_inv_cancel₀ (Real.exp_pos _).ne'
  have H2 := congrArg (fun t : ℝ => 4*Real.pi^2*t) H
  nlinarith [H2, mul_nonneg (sq_nonneg Real.pi) (sq_nonneg ((Real.exp (Real.pi*x))⁻¹))]

/-- The full unshifted family is integrable; hence every required shifted
weight is integrable by the previously established recurrence. -/
theorem base_weight_integrable (b : ℝ) (hb : 0≤b) :
    IntegrableOn (weight (1/2) b (1/2)) (Ioi 0) := by
  rcases eq_or_lt_of_le hb with he | hp
  · simpa [← he] using base_weight_integrable_zero
  · exact base_weight_integrable_pos b hp

theorem all_shifted_integrable (k : ℕ) (b : ℝ) (hb : 0≤b) :
    IntegrableOn (weight (1/2+k) b (1/2)) (Ioi 0) :=
  shifted_weight_integrable base_weight_integrable k b hb

#print axioms gamma_vertical_norm_le
#print axioms gamma_vertical_tail
#print axioms base_weight_continuousOn
#print axioms base_weight_small
#print axioms base_weight_tail
#print axioms base_weight_integrable_pos
#print axioms base_weight_zero
#print axioms base_weight_integrable_zero
#print axioms base_weight_integrable
#print axioms all_shifted_integrable

end DualHahnBounds
