import ChebyshevDifference
import Mathlib.Analysis.PSeries

open Filter
namespace ChebyshevSummability

/-- Bessel control of the third derivative suffices for summability with
degree squared, by the summable reciprocal-square majorant. -/
theorem weighted_abs_summable (a : ℕ → ℝ)
    (h : Summable (fun n => (a n)^2*((n:ℝ)+1)^6)) :
    Summable (fun n => |a n| *((n:ℝ)+1)^2) := by
  have H := (Real.summable_one_div_nat_add_rpow 1 2).mpr (by norm_num)
  have H' : Summable (fun n : ℕ => 1/((n:ℝ)+1)^2) := H.congr (fun n => by
    rw [abs_of_nonneg (by positivity),Real.rpow_two])
  apply Summable.of_nonneg_of_le (fun n => mul_nonneg (abs_nonneg _) (sq_nonneg _)) _
    ((h.add H').mul_left (1/2:ℝ))
  intro n
  have hn : 0<(n:ℝ)+1 := by positivity
  have HE : |a n| *((n:ℝ)+1)^2 = (|a n| *((n:ℝ)+1)^3)*((n:ℝ)+1)⁻¹ := by
    field_simp [hn.ne']
    <;> ring
  rw [HE]
  have HS : 0≤(|a n| *((n:ℝ)+1)^3-((n:ℝ)+1)⁻¹)^2 := sq_nonneg _
  have Hsq : (|a n| *((n:ℝ)+1)^3)^2=(a n)^2*((n:ℝ)+1)^6 := by
    rw [mul_pow,sq_abs]
    ring
  have Hinv : (((n:ℝ)+1)⁻¹)^2=1/((n:ℝ)+1)^2 := by rw [inv_pow,one_div]
  nlinarith only [HS,Hsq,Hinv]

#print axioms weighted_abs_summable
end ChebyshevSummability
