import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic
open Set
namespace Hilbert18EigenLipschitz
set_option maxHeartbeats 1200000
noncomputable def eigen (a:ℝ):ℝ:=Real.pi/Real.cosh (Real.pi*a)

theorem sinh_le_mul_cosh (z:ℝ) (hz:0≤z):Real.sinh z≤z*Real.cosh z:=by
  have Hd (t:ℝ)(ht:t∈Icc 0 z):HasDerivWithinAt Real.sinh (Real.cosh t) (Icc 0 z) t:=(Real.hasDerivAt_sinh t).hasDerivWithinAt
  have H:=norm_image_sub_le_of_norm_deriv_le_segment' Hd (C:=Real.cosh z)
    (fun t ht=>by rw [Real.norm_eq_abs,abs_of_pos (Real.cosh_pos _)];rw [Real.cosh_le_cosh,abs_of_nonneg ht.1,abs_of_nonneg hz];exact ht.2.le) z ⟨hz,le_rfl⟩
  rw [Real.sinh_zero,sub_zero,Real.norm_eq_abs,sub_zero,abs_of_nonneg (Real.sinh_nonneg_iff.mpr hz)] at H
  linarith

theorem eigen_deriv (a:ℝ):HasDerivAt eigen (-(Real.pi^2)*Real.sinh (Real.pi*a)/(Real.cosh (Real.pi*a))^2) a := by
  unfold eigen
  have H:= (hasDerivAt_const a Real.pi).div ((Real.hasDerivAt_cosh (Real.pi*a)).comp a ((hasDerivAt_id a).const_mul Real.pi)) (Real.cosh_pos _).ne'
  convert H using 1 <;> simp [Function.comp_def] <;> ring

theorem eigen_deriv_bound (a:ℝ) (ha:0≤a):|deriv eigen a|≤Real.pi^3*a:=by
  rw [(eigen_deriv a).deriv]
  have hs:0≤Real.sinh (Real.pi*a):=Real.sinh_nonneg_iff.mpr (by positivity)
  have hc:1≤Real.cosh (Real.pi*a):=Real.one_le_cosh _
  rw [abs_div,abs_mul,abs_neg,abs_of_nonneg (sq_nonneg _),abs_of_nonneg hs,abs_of_nonneg (sq_nonneg _)]
  apply (div_le_iff₀ (sq_pos_of_pos (Real.cosh_pos _))).mpr
  have H:=mul_le_mul_of_nonneg_left (sinh_le_mul_cosh (Real.pi*a) (by positivity)) (sq_nonneg Real.pi)
  have H2:Real.cosh (Real.pi*a)≤(Real.cosh (Real.pi*a))^2:=by nlinarith
  have H3:=mul_le_mul_of_nonneg_left H2 (show 0≤Real.pi^3*a by positivity)
  nlinarith

theorem eigen_diff (x y M:ℝ) (hx:x∈Icc 0 M) (hy:y∈Icc 0 M):
    |eigen x-eigen y|≤Real.pi^3*M*|x-y|:=by
  have H(a b:ℝ)(ha:a∈Icc 0 M)(hb:b∈Icc 0 M)(hab:a≤b):
      |eigen b-eigen a|≤Real.pi^3*M*(b-a):=by
    have Hd(t:ℝ)(ht:t∈Icc a b):HasDerivWithinAt eigen (deriv eigen t) (Icc a b) t:=by rw [(eigen_deriv t).deriv];exact (eigen_deriv t).hasDerivWithinAt
    have Hn:=norm_image_sub_le_of_norm_deriv_le_segment' Hd (C:=Real.pi^3*M)
      (fun t ht=>by rw [Real.norm_eq_abs];exact (eigen_deriv_bound t (ha.1.trans ht.1)).trans (mul_le_mul_of_nonneg_left (ht.2.le.trans hb.2) (by positivity))) b ⟨hab,le_rfl⟩
    simpa [Real.norm_eq_abs] using Hn
  rcases le_total y x with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)];exact H y x hy hx h
  · rw [abs_sub_comm,abs_sub_comm x y,abs_of_nonneg (sub_nonneg.mpr h)];exact H x y hx hy h

#print axioms sinh_le_mul_cosh
#print axioms eigen_deriv
#print axioms eigen_deriv_bound
#print axioms eigen_diff
end Hilbert18EigenLipschitz
