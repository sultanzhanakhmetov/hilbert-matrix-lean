import Hilbert18Statement
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Strict threshold equivalence for relative numerical rank, equation (7.1).
The largest eigenvalue must be retained in the threshold. -/
namespace Hilbert18RelativeThreshold
open Hilbert18Statement

theorem freq_pos (lam : ℝ) (hlam : 0 < lam) (hπ : lam < Real.pi) :
    0 < freq lam := by
  exact HilbertStatement.frequency_pos ((lt_div_iff₀ hlam).2 (by simpa using hπ))

theorem cosh_freq (lam : ℝ) (hlam : 0 < lam) (hπ : lam < Real.pi) :
    Real.cosh (Real.pi*freq lam) = Real.pi/lam := by
  exact HilbertStatement.frequency_cosh ((lt_div_iff₀ hlam).2 (by simpa using hπ))

theorem g_pos (ε u : ℝ) (hε : 0 < ε) (hε1 : ε < 1) : 0 < g ε u := by
  apply HilbertStatement.frequency_pos
  apply (lt_div_iff₀ hε).2
  rw [one_mul]
  exact lt_of_lt_of_le hε1 (Real.one_le_cosh _)

theorem cosh_g (ε u : ℝ) (hε : 0 < ε) (hε1 : ε < 1) :
    Real.cosh (Real.pi*g ε u) = Real.cosh (Real.pi*u)/ε := by
  apply HilbertStatement.frequency_cosh
  apply (lt_div_iff₀ hε).2
  rw [one_mul]
  exact lt_of_lt_of_le hε1 (Real.one_le_cosh _)

theorem strict_threshold (lam μ ε : ℝ) (hlam : 0 < lam) (hlamπ : lam < Real.pi)
    (hμ : 0 < μ) (hμπ : μ < Real.pi) (hε : 0 < ε) (hε1 : ε < 1) :
    lam > ε*μ ↔ freq lam < g ε (freq μ) := by
  have hf := freq_pos lam hlam hlamπ
  have hg := g_pos ε (freq μ) hε hε1
  have H₁ : 0 ≤ Real.pi*freq lam := by positivity
  have H₂ : 0 ≤ Real.pi*g ε (freq μ) := by positivity
  have H : (Real.cosh (Real.pi*freq lam) <
      Real.cosh (Real.pi*g ε (freq μ))) ↔
      freq lam < g ε (freq μ) := by
    rw [Real.cosh_lt_cosh, abs_of_nonneg H₁, abs_of_nonneg H₂]
    exact mul_lt_mul_left Real.pi_pos
  rw [cosh_freq lam hlam hlamπ, cosh_g ε (freq μ) hε hε1,
    cosh_freq μ hμ hμπ] at H
  rw [← H]
  have hεμ : 0 < ε*μ := mul_pos hε hμ
  rw [div_div, mul_comm μ ε]
  rw [div_lt_div_iff₀ hlam hεμ]
  exact (mul_lt_mul_left Real.pi_pos).symm

#print axioms freq_pos
#print axioms cosh_freq
#print axioms g_pos
#print axioms cosh_g
#print axioms strict_threshold
end Hilbert18RelativeThreshold
