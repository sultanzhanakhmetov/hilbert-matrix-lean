import ChebyshevScalar
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

open Set
namespace ChebyshevLipschitz
open ChebyshevDifference ChebyshevScalar

theorem T_contDiff (n : ℕ) : ContDiff ℝ 1 (fun x : ℝ => T x n) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [T]; exact contDiff_const
  | one => simp [T]; exact contDiff_id
  | more n ih₀ ih₁ =>
    simp only [T]
    exact ((contDiff_const.mul contDiff_id).mul ih₁).sub ih₀

theorem T_deriv_interior (n : ℕ) (x : ℝ) (hx : x∈Ioo (-1:ℝ) 1) :
    deriv (fun y => T y (n+1)) x = ((n:ℝ)+1)*U x n := by
  let θ := Real.arccos x
  have hcos : Real.cos θ=x := Real.cos_arccos hx.1.le hx.2.le
  have hsin : 0<Real.sin θ := by
    unfold θ
    rw [Real.sin_arccos]
    apply Real.sqrt_pos.2
    nlinarith [mul_pos (show 0<1-x by linarith [hx.2]) (show 0<1+x by linarith [hx.1])]
  have H1 := (((T_contDiff (n+1)).differentiable (by norm_num) (Real.cos θ)).hasDerivAt).comp θ
    (Real.hasDerivAt_cos θ)
  have H2 := (Real.hasDerivAt_sin (((n:ℝ)+1)*θ))
  have H3 : HasDerivAt (fun t : ℝ => Real.cos (((n:ℝ)+1)*t))
      (-Real.sin (((n:ℝ)+1)*θ)*((n:ℝ)+1)) θ :=
    (Real.hasDerivAt_cos _).comp θ (by simpa using (hasDerivAt_id θ).const_mul ((n:ℝ)+1))
  have E : (fun t : ℝ => T (Real.cos t) (n+1))=fun t => Real.cos (((n:ℝ)+1)*t) := by
    funext t
    rw [T_cos,Nat.cast_add,Nat.cast_one]
  change HasDerivAt (fun t => T (Real.cos t) (n+1)) _ θ at H1
  rw [E,hcos] at H1
  have H := H1.unique H3
  rw [← U_cos_sin θ n,hcos] at H
  apply (mul_right_cancel₀ hsin.ne')
  nlinarith only [H]

theorem T_deriv_bound (n : ℕ) (x : ℝ) (hx : x∈Icc (-1:ℝ) 1) :
    |deriv (fun y => T y (n+1)) x|≤((n:ℝ)+1)^2 := by
  have HC : IsClosed {y : ℝ | |deriv (fun z => T z (n+1)) y|≤((n:ℝ)+1)^2} :=
    isClosed_le ((show ContDiff ℝ (0+1) (fun z : ℝ => T z (n+1)) from by simpa using T_contDiff (n+1)).deriv'.continuous.abs) continuous_const
  have H : Ioo (-1:ℝ) 1 ⊆ {y : ℝ | |deriv (fun z => T z (n+1)) y|≤((n:ℝ)+1)^2} := by
    intro y hy
    change |deriv (fun z => T z (n+1)) y|≤_
    rw [T_deriv_interior n y hy,abs_mul,abs_of_nonneg (by positivity : 0≤(n:ℝ)+1),pow_two]
    exact mul_le_mul_of_nonneg_left (U_bound y ⟨hy.1.le,hy.2.le⟩ n) (by positivity)
  have H' := closure_minimal H HC
  rw [closure_Ioo (by norm_num : (-1:ℝ)≠1)] at H'
  exact H' hx

/-- Subtracting the value at the left endpoint yields an O(n² u)
bound on the Chebyshev polynomial on the Green interval [0,4]. -/
theorem T_shifted_bound (n : ℕ) (u : ℝ) (hu : u∈Icc 0 4) :
    |T (u/2-1) (n+1)-T (-1:ℝ) (n+1)|≤((n:ℝ)+1)^2*(u/2) := by
  have hx : u/2-1∈Icc (-1:ℝ) 1 := ⟨by linarith [hu.1],by linarith [hu.2]⟩
  have H := (convex_Icc (-1:ℝ) 1).norm_image_sub_le_of_norm_deriv_le
    (f:=fun x => T x (n+1))
    (fun x _ => (T_contDiff (n+1)).differentiable (by norm_num) x)
    (fun x hx => by simpa [Real.norm_eq_abs] using T_deriv_bound n x hx)
    (show (-1:ℝ)∈Icc (-1:ℝ) 1 by norm_num) hx
  rw [Real.norm_eq_abs,Real.norm_eq_abs,show u/2-1-(-1)=u/2 by ring,
    abs_of_nonneg (show 0≤u/2 by linarith [hu.1])] at H
  exact H

#print axioms T_deriv_bound
#print axioms T_shifted_bound
end ChebyshevLipschitz
