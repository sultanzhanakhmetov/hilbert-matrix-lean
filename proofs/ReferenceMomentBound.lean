import ReferenceMomentRecurrence

open MeasureTheory Complex
open scoped Topology
namespace ReferenceMomentBound
open ReferencePollaczek ReferenceJointSeries ReferenceCoefficientRecurrence ReferenceMomentRecurrence
set_option maxHeartbeats 1000000

theorem moment_orthogonal (m n : ℕ) : moment 0 m n=if m=n then 1 else 0 := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => simpa [C] using moment_zero 0
    | succ n => simpa [C,J] using moment_right 0 n
  | succ m ih =>
    cases n with
    | zero => simpa [C,J] using moment_left 0 m
    | succ n =>
      have H := moment_recurrence 0 m n
      simp only [C,J,zero_div,Real.cosh_zero,Real.sinh_zero,ofReal_one,ofReal_zero,zero_mul,
        one_mul,add_zero] at H
      rw [H,ih]
      simp

theorem moment_diagonal_bound (t : ℝ) (n : ℕ) :
    ‖moment t n n‖≤1 := by
  have H : (∫ x : ℝ, (p x n)^2*w x)=1 := by
    have E : moment 0 n n=((∫ x : ℝ, (p x n)^2*w x : ℝ):ℂ) := by
      rw [← integral_complex_ofReal]
      unfold moment
      apply integral_congr_ae
      filter_upwards with x
      simp [pow_two]
    have HH := moment_orthogonal n n
    rw [E,if_pos rfl] at HH
    exact_mod_cast HH
  unfold moment
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  rw [← H]
  apply integral_congr_ae
  filter_upwards with x
  rw [norm_mul,norm_mul,norm_exp_ofReal_mul_I,one_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (w_nonneg x),abs_of_nonneg (mul_self_nonneg _),pow_two]

theorem diagonal_summable (t r : ℝ) (hr : |r|<1) :
    Summable (fun n : ℕ => ‖moment t n n*(r:ℂ)^n‖) := by
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (summable_geometric_of_lt_one (abs_nonneg r) hr)
  intro n
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (by positivity) (moment_diagonal_bound t n)

#print axioms moment_orthogonal
#print axioms moment_diagonal_bound
#print axioms diagonal_summable
end ReferenceMomentBound
