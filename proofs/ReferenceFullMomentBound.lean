import ReferenceMomentBound

open MeasureTheory Complex
open scoped Topology
namespace ReferenceFullMomentBound
open ReferencePollaczek ReferenceJointSeries ReferenceMomentRecurrence ReferenceMomentBound
set_option maxHeartbeats 1000000

theorem diagonal_integral (n : ℕ) : (∫ x : ℝ, (p x n)^2*w x)=1 := by
  have E : moment 0 n n=((∫ x : ℝ, (p x n)^2*w x : ℝ):ℂ) := by
    rw [← integral_complex_ofReal]
    unfold moment
    apply integral_congr_ae
    filter_upwards with x
    simp [pow_two]
  have HH := moment_orthogonal n n
  rw [E,if_pos rfl] at HH
  exact_mod_cast HH

theorem diagonal_integrable (n : ℕ) : Integrable (fun x : ℝ => (p x n)^2*w x) := by
  have HH := (F_integrable (1/8) (1/8) 0 (by norm_num) (by norm_num) (n,n)).norm.const_mul ((64:ℝ)^n)
  convert HH using 1
  funext x
  unfold F
  rw [norm_mul,norm_mul,norm_exp_ofReal_mul_I,one_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (w_nonneg x)]
  simp only [abs_mul,abs_pow,abs_of_nonneg (by norm_num : 0≤(1/8:ℝ))]
  have H : |p x n| * |p x n|=(p x n)^2 := by rw [← pow_two,sq_abs]
  have Hpow : (64:ℝ)^n*((1/8:ℝ)^n*(1/8:ℝ)^n)=1 := by
    rw [← mul_pow,← mul_pow]
    norm_num
  calc
    _ = (p x n)^2*w x * (64^n*((1/8:ℝ)^n*(1/8:ℝ)^n)) := by rw [Hpow,mul_one]
    _ = _ := by rw [← H]; ring

/-- All Fourier matrix elements have modulus at most one, by the
orthonormality at t=0 and the elementary product inequality. -/
theorem full_moment_bound (t : ℝ) (m n : ℕ) : ‖moment t m n‖≤1 := by
  unfold moment
  refine (norm_integral_le_integral_norm _).trans ?_
  have H : Integrable (fun x : ℝ => ((p x m)^2*w x+(p x n)^2*w x)/2) :=
    ((diagonal_integrable m).add (diagonal_integrable n)).div_const 2
  have E : (∫ x : ℝ, ((p x m)^2*w x+(p x n)^2*w x)/2)=1 := by
    rw [integral_div,integral_add (diagonal_integrable m) (diagonal_integrable n),
      diagonal_integral,diagonal_integral]
    norm_num
  rw [← E]
  apply integral_mono_of_nonneg (ae_of_all _ (fun x => norm_nonneg _)) H
  filter_upwards with x
  rw [norm_mul,norm_mul,norm_exp_ofReal_mul_I,one_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (w_nonneg x),abs_mul]
  have HH : |p x m| * |p x n|≤((p x m)^2+(p x n)^2)/2 := by
    nlinarith [sq_nonneg (|p x m|-|p x n|),sq_abs (p x m),sq_abs (p x n)]
  exact (mul_le_mul_of_nonneg_right HH (w_nonneg x)).trans_eq (by ring)

#print axioms diagonal_integrable
#print axioms full_moment_bound
end ReferenceFullMomentBound
