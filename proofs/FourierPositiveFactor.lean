import HilbertStatement
import PositiveHilbertFactor
import CothSeries
import GeometricSine
import Mathlib.Analysis.Calculus.ParametricIntegral

open MeasureTheory Set Filter
open scoped Topology
namespace FourierPositiveFactor
open HilbertStatement PositiveHilbertFactor

noncomputable def F (a x : ℝ) : ℝ :=
    2*(∫ t in Ioi (0:ℝ), v a t*Real.cos (x*t))

theorem tv_integrable (a : ℝ) : IntegrableOn (fun t => t*v a t) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi (show (0:ℝ) ≤ 1 by norm_num),integrableOn_union]
  constructor
  · have H : IntegrableOn (fun _ : ℝ => 2+a^2) (Ioc 0 1) :=
      integrableOn_const (by simp [Real.volume_Ioc]) (by finiteness)
    apply Integrable.mono' H (measurable_id.mul (v_measurable a)).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs]
    change |t*v a t| ≤ _
    rw [abs_of_nonneg (mul_nonneg ht.1.le (v_nonneg a t ht.1))]
    nlinarith [v_small_bound a t ht.1 ht.2,mul_nonneg (show 0≤1-t by linarith [ht.2]) (v_nonneg a t ht.1)]
  · have H := (TanhTransform.linear_exp_integrable 1 (by norm_num)).const_mul 6
    apply Integrable.mono' (IntegrableOn.mono_set H (Ioi_subset_Ioi (by norm_num))) (measurable_id.mul (v_measurable a)).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0<t := lt_trans (by norm_num) ht
    rw [Real.norm_eq_abs]
    change |t*v a t| ≤ _
    rw [abs_of_nonneg (mul_nonneg ht0.le (v_nonneg a t ht0))]
    have H' := mul_le_mul_of_nonneg_left (v_tail_bound a t ht.le) ht0.le
    simpa only [one_mul,neg_mul,neg_one_mul,mul_left_comm] using H'

theorem F_deriv (a x : ℝ) :
    HasDerivAt (F a) (-2*(∫ t in Ioi (0:ℝ), t*v a t*Real.sin (x*t))) x := by
  let G : ℝ → ℝ → ℝ := fun x t => v a t*Real.cos (x*t)
  let G' : ℝ → ℝ → ℝ := fun x t => -(t*v a t*Real.sin (x*t))
  have hi : IntegrableOn (G x) (Ioi 0) := by
    apply Integrable.mono' (v_integrable a).abs ((v_measurable a).mul (by fun_prop)).aestronglyMeasurable
    filter_upwards with t
    rw [Real.norm_eq_abs,abs_mul]
    simpa using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (x*t)) (abs_nonneg (v a t))
  have Hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=G) (F':=G')
    (bound:=fun t => |t*v a t|) (μ:=volume.restrict (Ioi (0:ℝ))) (ε:=1)
    (by norm_num) ?_ hi ?_ ?_ (tv_integrable a).abs ?_).2
  · have H := Hd.const_mul (2:ℝ)
    convert H using 1
    simp only [G',integral_neg]
    ring
  · filter_upwards with u
    exact ((v_measurable a).mul (by fun_prop : Measurable (fun t : ℝ => Real.cos (u*t)))).aestronglyMeasurable
  · exact (((measurable_id.mul (v_measurable a)).mul (by fun_prop : Measurable (fun t : ℝ => Real.sin (x*t)))).neg).aestronglyMeasurable
  · filter_upwards with t
    intro u _
    dsimp [G']
    rw [abs_neg,abs_mul]
    simpa using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (u*t)) (abs_nonneg (t*v a t))
  · filter_upwards with t
    intro u _
    dsimp [G,G']
    convert (((Real.hasDerivAt_cos (u*t)).comp u ((hasDerivAt_id u).mul_const t)).const_mul (v a t)) using 1 <;> ring

noncomputable def S (r s x : ℝ) : ℝ := ∑' n : ℕ, x/((r+s*(n:ℝ))^2+x^2)

theorem sine_v_series (a x : ℝ) :
    (∫ t in Ioi (0:ℝ), t*v a t*Real.sin (x*t)) =
      S (3/2) 1 x - (S 2 2 (x+a)+S 2 2 (x-a)) := by
  let K : ℝ → ℝ → ℝ → ℝ → ℝ := fun r s x t =>
    Real.exp (-r*t)/(1-Real.exp (-s*t))*Real.sin (x*t)
  have HE : (fun t => t*v a t*Real.sin (x*t)) =ᵐ[volume.restrict (Ioi (0:ℝ))]
      fun t => K (3/2) 1 x t-(K 2 2 (x+a) t+K 2 2 (x-a) t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0<t := ht
    have h1 : 0<1-Real.exp (-t) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    have h2 : 0<1-Real.exp (-2*t) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    have h3 : 0<Real.exp (2*t)-1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
    have htrig : Real.sin ((x+a)*t)+Real.sin ((x-a)*t)=2*Real.sin (x*t)*Real.cos (a*t) := by
      rw [add_mul,sub_mul,Real.sin_add,Real.sin_sub]
      ring
    unfold v K
    simp only [if_neg ht0.ne',abs_of_pos ht0,one_mul,neg_one_mul]
    rw [show -(3/2)*t= -3*t/2 by ring]
    have hratio : Real.exp (-2*t)/(1-Real.exp (-2*t))=1/(Real.exp (2*t)-1) := by
      rw [show -2*t= -(2*t) by ring,Real.exp_neg]
      field_simp [(Real.exp_pos _).ne',h3.ne']
      <;> ring
    rw [hratio]
    rw [← mul_add,htrig]
    field_simp [ht0.ne',h1.ne',h3.ne']
    <;> ring
  have h1 : IntegrableOn (K (3/2) 1 x) (Ioi 0) := GeometricSine.geometric_sine_integrable _ _ _ (by norm_num) (by norm_num)
  have h2 : IntegrableOn (K 2 2 (x+a)) (Ioi 0) := GeometricSine.geometric_sine_integrable _ _ _ (by norm_num) (by norm_num)
  have h3 : IntegrableOn (K 2 2 (x-a)) (Ioi 0) := GeometricSine.geometric_sine_integrable _ _ _ (by norm_num) (by norm_num)
  have H23 : IntegrableOn (fun t => K 2 2 (x+a) t+K 2 2 (x-a) t) (Ioi 0) := h2.add h3
  rw [integral_congr_ae HE,integral_sub h1 H23,integral_add h2 h3]
  unfold K S
  rw [GeometricSine.geometric_sine _ _ _ (by norm_num) (by norm_num),
    GeometricSine.geometric_sine _ _ _ (by norm_num) (by norm_num),
    GeometricSine.geometric_sine _ _ _ (by norm_num) (by norm_num)]

theorem tanh_tail (x : ℝ) (hx : 0<x) :
    2*S (3/2) 1 x =
      Real.pi*(Real.sinh (Real.pi*x)/Real.cosh (Real.pi*x))-2*x/(x^2+1/4) := by
  have H := TanhTransform.tanh_half_integer_series x hx
  have Hs := TanhTransform.term_summable x
  have Hsplit := Hs.tsum_eq_zero_add
  have E : S (3/2) 1 x = x*(∑' n, TanhTransform.term x (n+1)) := by
    unfold S
    rw [← tsum_mul_left]
    apply tsum_congr
    intro n
    unfold TanhTransform.term
    push_cast
    congr 2 <;> ring
  rw [E]
  rw [Hsplit] at H
  unfold TanhTransform.term at H ⊢
  simp only [Nat.cast_zero,zero_add] at H
  linear_combination -H

theorem coth_tail (x : ℝ) (hx : x≠0) :
    2*S 2 2 x = (Real.pi/2)*(Real.cosh (Real.pi*x/2)/Real.sinh (Real.pi*x/2))-1/x := by
  have H := CothSeries.coth_scaled x hx
  unfold S
  rw [H]
  congr 1
  apply tsum_congr
  intro n
  congr 2 <;> ring

#print axioms tv_integrable
#print axioms F_deriv
#print axioms sine_v_series
#print axioms tanh_tail
#print axioms coth_tail
end FourierPositiveFactor
