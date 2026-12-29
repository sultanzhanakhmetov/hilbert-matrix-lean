import Mathlib
open Complex
namespace HilbertComplexHyperbolicBounds
set_option maxHeartbeats 1200000

theorem cosh_norm (z:ℂ):‖Complex.cosh z‖≤Real.exp ‖z‖:=by
  rw [Complex.cosh, norm_div]
  norm_num
  calc
    _ ≤ (‖Complex.exp z‖+‖Complex.exp (-z)‖)/2 := div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num)
    _ ≤ (Real.exp ‖z‖+Real.exp ‖-z‖)/2 := div_le_div_of_nonneg_right (add_le_add (Complex.norm_exp_le_exp_norm _) (Complex.norm_exp_le_exp_norm _)) (by norm_num)
    _ = _:=by rw [norm_neg];ring

theorem sinh_norm (z:ℂ):‖Complex.sinh z‖≤Real.exp ‖z‖:=by
  rw [Complex.sinh, norm_div]
  norm_num
  calc
    _ ≤ (‖Complex.exp z‖+‖Complex.exp (-z)‖)/2 := div_le_div_of_nonneg_right (norm_sub_le _ _) (by norm_num)
    _ ≤ (Real.exp ‖z‖+Real.exp ‖-z‖)/2 := div_le_div_of_nonneg_right (add_le_add (Complex.norm_exp_le_exp_norm _) (Complex.norm_exp_le_exp_norm _)) (by norm_num)
    _ = _:=by rw [norm_neg];ring

theorem cosh_remainder (z:ℂ):‖Complex.cosh z-1-z^2/2‖≤‖z‖^3*Real.exp ‖z‖:=by
  have H1:=Complex.norm_exp_sub_sum_le_norm_mul_exp z 3
  have H2:=Complex.norm_exp_sub_sum_le_norm_mul_exp (-z) 3
  norm_num [Finset.sum_range_succ,Nat.factorial] at H1 H2
  rw [Complex.cosh,show (Complex.exp z+Complex.exp (-z))/2-1-z^2/2=
    ((Complex.exp z-(1+z+z^2/2))+(Complex.exp (-z)-(1+(-z)+(-z)^2/2)))/2 by ring,norm_div]
  norm_num
  refine (div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num)).trans ?_
  have H1':‖Complex.exp z-(1+z+z^2/2)‖≤‖z‖^3*Real.exp ‖z‖:=by simpa only [add_assoc] using H1
  have H2':‖Complex.exp (-z)-(1+(-z)+(-z)^2/2)‖≤‖z‖^3*Real.exp ‖z‖:=by rw [show (-z)^2=z^2 by ring];simpa only [add_assoc] using H2
  linarith only [H1,H2]

theorem sinh_remainder (z:ℂ):‖Complex.sinh z-z‖≤‖z‖^3*Real.exp ‖z‖:=by
  have H1:=Complex.norm_exp_sub_sum_le_norm_mul_exp z 3
  have H2:=Complex.norm_exp_sub_sum_le_norm_mul_exp (-z) 3
  norm_num [Finset.sum_range_succ,Nat.factorial] at H1 H2
  rw [Complex.sinh,show (Complex.exp z-Complex.exp (-z))/2-z=
    ((Complex.exp z-(1+z+z^2/2))-(Complex.exp (-z)-(1+(-z)+(-z)^2/2)))/2 by ring,norm_div]
  norm_num
  refine (div_le_div_of_nonneg_right (norm_sub_le _ _) (by norm_num)).trans ?_
  have H1':‖Complex.exp z-(1+z+z^2/2)‖≤‖z‖^3*Real.exp ‖z‖:=by simpa only [add_assoc] using H1
  have H2':‖Complex.exp (-z)-(1+(-z)+(-z)^2/2)‖≤‖z‖^3*Real.exp ‖z‖:=by rw [show (-z)^2=z^2 by ring];simpa only [add_assoc] using H2
  linarith only [H1,H2]

#print axioms cosh_norm
#print axioms sinh_norm
#print axioms cosh_remainder
#print axioms sinh_remainder
end HilbertComplexHyperbolicBounds
