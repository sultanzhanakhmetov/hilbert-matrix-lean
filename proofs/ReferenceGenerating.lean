import ReferencePollaczek
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

open Filter
open scoped Topology
namespace ReferenceGenerating
open ReferencePollaczek
set_option maxHeartbeats 1000000

noncomputable def G (x z : ℝ) :=
  Real.exp (2*x*Real.arctan z-(1/2:ℝ)*Real.log (1+z^2))

theorem G_zero (x : ℝ) : G x 0=1 := by simp [G]

theorem G_contDiff (x : ℝ) : ContDiff ℝ ⊤ (G x) := by
  have H : ContDiff ℝ ⊤ (fun z : ℝ => 1+z^2) := by fun_prop
  have HA : ContDiff ℝ ⊤ Real.arctan := Real.contDiff_arctan
  have HB : ContDiff ℝ ⊤ (fun z : ℝ => Real.log (1+z^2)) := H.log (fun z => by positivity)
  unfold G
  exact ((contDiff_const.mul HA).sub (contDiff_const.mul HB)).exp

theorem G_derivative (x z : ℝ) :
    HasDerivAt (G x) ((2*x-z)/(1+z^2)*G x z) z := by
  have A := (Real.hasDerivAt_arctan z).const_mul (2*x)
  have B : HasDerivAt (fun z : ℝ => 1+z^2) (2*z) z := by
    convert ((hasDerivAt_id z).pow 2).const_add 1 using 1 <;> simp
  have C := (B.log (show 1+z^2≠0 by positivity)).const_mul (1/2:ℝ)
  have H := (A.sub C).exp
  convert H using 1
  unfold G
  simp only [Pi.sub_apply]
  field_simp
  <;> ring

theorem G_ode (x z : ℝ) : (1+z^2)*deriv (G x) z=(2*x-z)*G x z := by
  rw [(G_derivative x z).deriv]
  field_simp

/-- Coefficients have an elementary geometric bound, so the recurrence
defines an honest power series on a nonzero interval. -/
theorem p_growth (x : ℝ) (n : ℕ) : |p x n|≤(2*|x|+2)^n := by
  let M := 2*|x|+2
  have hM : 2≤M := by unfold M; linarith [abs_nonneg x]
  have hM0 : 0≤M := by linarith
  change |p x n|≤M^n
  induction n using Nat.twoStepInduction with
  | zero => simp [p]
  | one =>
    rw [p,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2),pow_one]
    unfold M
    linarith
  | more n h0 h1 =>
    rw [p,abs_div,abs_of_nonneg (by positivity : 0≤(n:ℝ)+2)]
    apply (div_le_iff₀ (by positivity : 0<(n:ℝ)+2)).mpr
    have A : |2*x*p x (n+1)-((n:ℝ)+1)*p x n| ≤ |2*x*p x (n+1)|+|((n:ℝ)+1)*p x n| := by
      simpa using abs_sub_le (2*x*p x (n+1)) 0 (((n:ℝ)+1)*p x n)
    rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2),
      abs_of_nonneg (by positivity : 0≤(n:ℝ)+1)] at A
    refine A.trans ?_
    have B := add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity : 0≤2*|x|))
      (mul_le_mul_of_nonneg_left h0 (by positivity : 0≤(n:ℝ)+1))
    refine B.trans ?_
    simp only [pow_succ]
    have H : 2*|x| * M+((n:ℝ)+1)≤M^2*((n:ℝ)+2) := by
      have H1 : 2*|x| * M≤M^2 := by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right (by unfold M; linarith) hM0
      have H2 : (n:ℝ)+1≤M^2*((n:ℝ)+1) := by
        simpa using mul_le_mul_of_nonneg_right (show (1:ℝ)≤M^2 by nlinarith) (by positivity : 0≤(n:ℝ)+1)
      nlinarith only [H1,H2]
    calc
      _ = M^n*(2*|x| * M+((n:ℝ)+1)) := by ring
      _ ≤ M^n*(M^2*((n:ℝ)+2)) := mul_le_mul_of_nonneg_left H (pow_nonneg hM0 _)
      _ = _ := by ring

#print axioms G_contDiff
#print axioms G_derivative
#print axioms G_ode
#print axioms p_growth
end ReferenceGenerating
