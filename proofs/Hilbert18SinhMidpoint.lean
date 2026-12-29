import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic

/-! Exact algebraic form of the log-concavity argument in §5.
It avoids differentiating log |sinh| and proves the same midpoint
inequality whenever the two ends have the same sign. -/
namespace Hilbert18SinhMidpoint

theorem sinh_midpoint_identity (x d : ℝ) :
    Real.sinh x^2 - Real.sinh (x-d)*Real.sinh (x+d) = Real.sinh d^2 := by
  rw [Real.sinh_sub,Real.sinh_add]
  calc
    _ = Real.sinh x^2*(1-Real.cosh d^2)+Real.cosh x^2*Real.sinh d^2 := by ring
    _ = _ := by rw [Real.cosh_sq x,Real.cosh_sq d]; ring

theorem sinh_ratio_ge_one (x d : ℝ)
    (h : 0<Real.sinh (x-d)*Real.sinh (x+d)) :
    1≤(Real.sinh x)^2/|Real.sinh (x-d)*Real.sinh (x+d)| := by
  rw [abs_of_pos h]
  apply (le_div_iff₀ h).2
  have H := sinh_midpoint_identity x d
  nlinarith [sq_nonneg (Real.sinh d)]

theorem linear_ratio_ge_one (x d : ℝ) (h : 0<(x-d)*(x+d)) :
    1≤x^2/|(x-d)*(x+d)| := by
  rw [abs_of_pos h]
  apply (le_div_iff₀ h).2
  nlinarith [sq_nonneg d]

theorem exp_quadratic_ratio (L x d : ℝ) (hL : 0≤L) :
    1≤ Real.exp (-L*x^2/2)^2 /
      (Real.exp (-L*(x-d)^2/2)*Real.exp (-L*(x+d)^2/2)) := by
  have e : Real.exp (-L*x^2/2)^2 /
      (Real.exp (-L*(x-d)^2/2)*Real.exp (-L*(x+d)^2/2)) = Real.exp (L*d^2) := by
    rw [pow_two,← Real.exp_add,← Real.exp_add,← Real.exp_sub]
    congr 1
    ring
  rw [e]
  exact Real.one_le_exp (by positivity)

#print axioms sinh_midpoint_identity
#print axioms sinh_ratio_ge_one
#print axioms linear_ratio_ge_one
#print axioms exp_quadratic_ratio
end Hilbert18SinhMidpoint
