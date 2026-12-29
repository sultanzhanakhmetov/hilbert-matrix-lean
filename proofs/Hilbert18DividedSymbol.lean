import ReferenceSymbolAnalytic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
open Filter Set MeasureTheory
open scoped Topology Interval
namespace Hilbert18DividedSymbol
open ReferenceSymbolAnalytic

theorem C_diff : Differentiable ℝ C := fun x => (C_analytic x).differentiableAt
theorem C_deriv_cont : Continuous (deriv C) :=
  continuous_iff_continuousAt.mpr (fun x => (C_analytic x).deriv.continuousAt)

theorem D_integral (a y : ℝ) :
    D a y = ∫ t in (0:ℝ)..1, deriv C (a^2+t*(y-a^2)) := by
  by_cases hy : y=a^2
  · subst y
    simp [D,dslope_same]
  · let g := fun t:ℝ=>C (a^2+t*(y-a^2))
    have hg (t:ℝ): HasDerivAt g (deriv C (a^2+t*(y-a^2))*(y-a^2)) t := by
      have HH : HasDerivAt (fun t:ℝ=>a^2+t*(y-a^2)) (y-a^2) t := by simpa using (((hasDerivAt_id t).mul_const (y-a^2)).const_add (a^2))
      exact (C_diff _).hasDerivAt.comp t HH
    have hcont : Continuous (fun t:ℝ=>deriv C (a^2+t*(y-a^2))*(y-a^2)) :=
      (C_deriv_cont.comp (by fun_prop)).mul continuous_const
    have H := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>hg t) (hcont.intervalIntegrable 0 1)
    rw [intervalIntegral.integral_mul_const] at H
    have Hright : g 1-g 0=C y-C (a^2) := by
      dsimp [g]
      ring_nf
    rw [Hright] at H
    unfold D
    rw [dslope_of_ne _ hy,slope_def_field]
    exact (div_eq_iff (sub_ne_zero.mpr hy)).mpr H.symm

#print axioms C_diff
#print axioms C_deriv_cont
#print axioms D_integral
end Hilbert18DividedSymbol
