import DualHahnCore
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

open Filter Finset
open scoped Topology
namespace HilbertGeneratingBasis
open DualHahnCore
set_option maxHeartbeats 1000000

noncomputable def boundK (x : ℝ) : ℝ := 2*(x^2+1)

theorem boundK_pos (x : ℝ) : 0<boundK x := by unfold boundK; positivity

theorem basis_nonneg (α x : ℝ) (ha : 1/2≤α) (n : ℕ) : 0≤basis α (x^2) n := by
  induction n with
  | zero => simp [basis]
  | succ n ih =>
    rw [basis]
    have hn : 0≤α+(n:ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) n]
    positivity

theorem basis_ratio_bound (α x : ℝ) (ha : 1/2≤α) (n : ℕ) :
    (x^2+((n:ℝ)+1/2)^2)/(((n:ℝ)+1)*(α+n))≤boundK x := by
  have hn : 0≤(n:ℝ) := by positivity
  have hα : 0<α+(n:ℝ) := by linarith
  have H1 : (((n:ℝ)+1/2)^2)≤((n:ℝ)+1)^2 := by nlinarith
  have H2 : x^2≤x^2*((n:ℝ)+1)^2 := by
    have H := mul_le_mul_of_nonneg_left (show 1≤((n:ℝ)+1)^2 by nlinarith) (sq_nonneg x)
    simpa using H
  have H3 : ((n:ℝ)+1)^2≤2*(((n:ℝ)+1)*(α+n)) := by
    nlinarith [mul_nonneg (show 0≤(n:ℝ)+1 by positivity) (show 0≤2*α-1 by linarith)]
  apply (div_le_iff₀ (by positivity)).2
  unfold boundK
  calc
    _ ≤ (x^2+1)*((n:ℝ)+1)^2 := by nlinarith
    _ ≤ (x^2+1)*(2*(((n:ℝ)+1)*(α+n))) := mul_le_mul_of_nonneg_left H3 (by positivity)
    _ = _ := by ring

theorem basis_bound (α x : ℝ) (ha : 1/2≤α) (n : ℕ) :
    basis α (x^2) n≤(boundK x)^n := by
  induction n with
  | zero => simp [basis]
  | succ n ih =>
    rw [basis,pow_succ]
    have hn : 0≤basis α (x^2) n := basis_nonneg α x ha n
    exact (mul_le_mul (basis_ratio_bound α x ha n) ih hn (boundK_pos x).le).trans_eq (mul_comm _ _)

theorem signed_basis_bound (α x : ℝ) (ha : 1/2≤α) (n : ℕ) :
    ‖(-1:ℂ)^n*(basis α (x^2) n:ℂ)‖≤(boundK x)^n := by
  rw [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (basis_nonneg α x ha n)]
  exact basis_bound α x ha n

#print axioms basis_ratio_bound
#print axioms signed_basis_bound
end HilbertGeneratingBasis
