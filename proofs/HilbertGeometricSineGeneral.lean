import GeometricSine

open MeasureTheory Set Filter
open scoped Topology
namespace HilbertGeometricSineGeneral
open TanhTransform

/-- The exponential geometric kernel can be integrated against sine
termwise. The absolute-integral majorant is a convergent p-series. -/
theorem geometric_sine_general (r s x : ℝ) (hs : 0<s) (hr : 0<r) :
    (∫ t in Ioi (0:ℝ), Real.exp (-r*t)/(1-Real.exp (-s*t))*Real.sin (x*t)) =
      ∑' n : ℕ, x/((r+s*(n:ℝ))^2+x^2) := by
  let F : ℕ → ℝ → ℝ := fun n t => Real.exp (-(r+s*(n:ℝ))*t)*Real.sin (x*t)
  have hc (n : ℕ) : 0<r+s*(n:ℝ) := by
    linarith [mul_nonneg hs.le (show 0≤(n:ℝ) by positivity)]
  have hi (n : ℕ) : IntegrableOn (F n) (Ioi 0) := by
    have B := (linear_exp_integrable (r+s*(n:ℝ)) (hc n)).const_mul |x|
    apply Integrable.mono' B ((by dsimp [F]; fun_prop : Continuous (F n))).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0<t := ht
    dsimp [F]
    rw [abs_mul,abs_of_nonneg (Real.exp_nonneg _)]
    calc
      _ ≤ Real.exp (-(r+s*(n:ℝ))*t)*|x*t| := mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (Real.exp_nonneg _)
      _ = _ := by rw [abs_mul,abs_of_pos ht']; ring
  let m:=min r s
  have hm:0<m:=lt_min hr hs
  have hsumm : Summable (fun n : ℕ => ∫ t in Ioi (0:ℝ), ‖F n t‖) := by
    have H := (Real.summable_one_div_nat_add_rpow 1 2).mpr (by norm_num)
    have H' : Summable (fun n : ℕ => 1/((n:ℝ)+1)^2) := H.congr (fun n => by
      rw [abs_of_nonneg (by positivity),Real.rpow_two])
    apply Summable.of_nonneg_of_le (fun n => integral_nonneg (fun _ => norm_nonneg _)) _
      (H'.mul_left (|x| /m^2))
    intro n
    simp only [F,Real.norm_eq_abs]
    calc
      _ ≤ |x| /(r+s*(n:ℝ))^2 := exp_sin_abs_bound x _ (hc n)
      _ ≤ |x| /(m*((n:ℝ)+1))^2 := by
        apply div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
        have hle : m*((n:ℝ)+1)≤r+s*(n:ℝ) := by
          have H:=mul_le_mul_of_nonneg_right (min_le_right r s) (show 0≤(n:ℝ) by positivity)
          dsimp [m] at *;nlinarith [min_le_left r s]
        exact pow_le_pow_left₀ (by positivity) hle 2
      _ = _ := by rw [mul_pow]; field_simp [hm.ne',show (n:ℝ)+1≠0 by positivity]
  have H := integral_tsum_of_summable_integral_norm hi hsumm
  have He (t : ℝ) (ht : 0<t) :
      (∑' n : ℕ, F n t) = Real.exp (-r*t)/(1-Real.exp (-s*t))*Real.sin (x*t) := by
    have hq : ‖Real.exp (-s*t)‖<1 := by
      rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_lt_one_iff]
      exact mul_neg_of_neg_of_pos (neg_neg_of_pos hs) ht
    have HF (n : ℕ) : F n t = (Real.exp (-r*t)*Real.sin (x*t))*(Real.exp (-s*t))^n := by
      dsimp [F]
      rw [← Real.exp_nat_mul,mul_comm _ (Real.exp ((n:ℝ)*(-s*t))),← mul_assoc,← Real.exp_add]
      congr 2 <;> ring
    simp_rw [HF,tsum_mul_left,tsum_geometric_of_norm_lt_one hq]
    ring
  have HL : (∑' n : ℕ, ∫ t in Ioi (0:ℝ), F n t) = ∑' n : ℕ, x/((r+s*(n:ℝ))^2+x^2) := by
    apply tsum_congr
    intro n
    dsimp [F]
    rw [exp_sin_integral x _ (hc n)]
  rw [HL] at H
  rw [H]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact (He t ht).symm


theorem geometric_sine_integrable_general (r s x : ℝ) (hs : 0<s) (hr : 0<r) :
    IntegrableOn (fun t : ℝ => Real.exp (-r*t)/(1-Real.exp (-s*t))*Real.sin (x*t)) (Ioi 0) := by
  have H0 : IntegrableOn (fun t:ℝ=>Real.exp (-r*t)*Real.sin (x*t)) (Ioi 0) := by
    have B := (linear_exp_integrable r hr).const_mul |x|
    apply Integrable.mono' B (by fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
    have H:=mul_le_mul_of_nonneg_left (Real.abs_sin_le_abs (x:=x*t)) (Real.exp_nonneg (-r*t))
    rw [abs_mul,abs_of_pos (show 0<t from ht)] at H
    exact H.trans_eq (by ring)
  have H1 := GeometricSine.geometric_sine_integrable (r+s) s x hs (by linarith)
  apply (H0.add H1).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hp:0<t:=ht
  have hd:0<1-Real.exp (-s*t):=sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
  simp only [Pi.add_apply]
  rw [show -(r+s)*t=-r*t+(-s*t) by ring,Real.exp_add]
  change Real.exp (-r*t)*Real.sin (x*t)+Real.exp (-r*t)*Real.exp (-s*t)/(1-Real.exp (-s*t))*Real.sin (x*t)=_
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
  apply (eq_div_iff hd.ne').mpr
  rw [add_mul,div_mul_cancel₀ _ hd.ne']
  ring

#print axioms geometric_sine_general
#print axioms geometric_sine_integrable_general
end HilbertGeometricSineGeneral
