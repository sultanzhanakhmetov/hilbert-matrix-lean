import HilbertStatement
import Mathlib.LinearAlgebra.Matrix.Spectrum

/-! Exact real-frequency phase and finite matrix eigenvalue objects for
Hexagon 2612.09662v1. The imaginary part of the continuous log-Gamma
along u+ia is defined by integrating Re (Gamma'/Gamma), normalized to
zero at a=0. Its equality with the continuous analytic logarithm is
a separate mathematical lemma, not an assumed phase branch. -/
namespace Hilbert18Statement
open Complex MeasureTheory Matrix
open scoped Topology

noncomputable def gammaPhase (u a : ℝ) : ℝ :=
  ∫ t in (0:ℝ)..a, ((deriv Complex.Gamma (u + (t:ℂ)*I)) /
      Complex.Gamma (u + (t:ℂ)*I)).re

noncomputable def theta (α a : ℝ) : ℝ :=
  let b := α-1/2
  let v := 3*a*Real.log 2 + gammaPhase 1 a - 2*gammaPhase (1/2) a
  if b=0 then v else v-Real.pi/2+gammaPhase 1 a-gammaPhase b a

noncomputable def phase (α : ℝ) (n : ℕ) (a : ℝ) : ℝ :=
  Real.log ((n:ℝ)+(α-1)/2)*a + theta α a

theorem theta_zero (α : ℝ) :
    theta α 0 = if α=1/2 then 0 else -Real.pi/2 := by
  simp [theta, gammaPhase, sub_eq_zero]
  split_ifs <;> ring

theorem hilbert_hermitian (n : ℕ) (α : ℝ) :
    (HilbertStatement.hilbert n α).IsHermitian := by
  ext i j
  simp [HilbertStatement.hilbert, Matrix.conjTranspose_apply, add_comm]

noncomputable def lambda (n : ℕ) (α : ℝ) (j : Fin (Fintype.card (Fin n))) : ℝ :=
  (hilbert_hermitian n α).eigenvalues₀ j

theorem lambda_antitone (n : ℕ) (α : ℝ) : Antitone (lambda n α) :=
  (hilbert_hermitian n α).eigenvalues₀_antitone

noncomputable def freq (lam : ℝ) : ℝ := HilbertStatement.frequency (Real.pi/lam)
noncomputable def g (ε u : ℝ) : ℝ := HilbertStatement.frequency (Real.cosh (Real.pi*u)/ε)

#print axioms theta_zero
#print axioms hilbert_hermitian
#print axioms lambda_antitone
end Hilbert18Statement
