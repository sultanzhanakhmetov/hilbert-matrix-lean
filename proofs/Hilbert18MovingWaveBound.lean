import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic
open Complex
namespace Hilbert18MovingWaveBound

theorem sine_over_a (a L t : ℝ) (ha : 0<a) (hL : 0≤L) (ht : 0≤t) :
    |Real.sin (a*(L+t))|/a ≤ min L (1/a)+t := by
  have h1 : |Real.sin (a*(L+t))|/a≤L+t := by
    apply (div_le_iff₀ ha).2
    have H := Real.abs_sin_le_abs (x:=a*(L+t))
    rw [abs_of_nonneg (mul_nonneg ha.le (add_nonneg hL ht))] at H
    linarith
  have h2 : |Real.sin (a*(L+t))|/a≤1/a := by
    exact div_le_div_of_nonneg_right (abs_le.mpr ⟨Real.neg_one_le_sin _,Real.sin_le_one _⟩) ha.le
  by_cases h : L≤1/a
  · rw [min_eq_left h]
    exact h1
  · rw [min_eq_right (le_of_not_ge h)]
    linarith

theorem abs_re_pole (ν a L t : ℝ) (ha : 0<a) (hL : 0≤L) (ht : 0≤t) :
    |(((ν:ℂ)/((a:ℂ)*I))*Complex.exp (((a*(L+t):ℝ):ℂ)*I)).re|
      ≤ |ν| *(min L (1/a)+t) := by
  have H : (ν:ℂ)/((a:ℂ)*I) = -((ν/a:ℝ):ℂ)*I := by
    push_cast
    field_simp [ofReal_ne_zero.mpr ha.ne',I_ne_zero]
    simp [I_mul_I]
  rw [H,Complex.mul_re,Complex.mul_re,Complex.mul_im]
  simp only [neg_re,neg_im,ofReal_re,ofReal_im,I_re,I_im,mul_zero,zero_mul,sub_self,
    zero_sub,add_zero,zero_add,neg_neg]
  rw [Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]
  simp only [neg_zero,zero_mul,one_mul,mul_one,zero_sub,neg_mul,neg_neg]
  rw [abs_mul,abs_div,abs_of_pos ha]
  have HH := mul_le_mul_of_nonneg_left (sine_over_a a L t ha hL ht) (abs_nonneg ν)
  calc
    _ = |ν| *(|Real.sin (a*(L+t))|/a) := by ring
    _ ≤ _ := HH

#print axioms sine_over_a
#print axioms abs_re_pole
end Hilbert18MovingWaveBound
