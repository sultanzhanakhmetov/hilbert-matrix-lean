import Hilbert18ExceptionCount
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity

/-! Cardinality estimate using the original proof of Corollary 7.2:
the count is linear in the available range of integer phase labels. -/
namespace Hilbert18ExceptionAsymptotic
open Finset Hilbert18ExceptionCount

theorem count_le_range (S : Finset ℕ) (G E : ℕ → ℝ) (z : ℕ → ℤ)
    (lo hi : ℝ) (hlohi : lo ≤ hi)
    (hclose : ∀ n ∈ S, |G n - (z n : ℝ)| ≤ E n)
    (hrange : ∀ n ∈ S, lo ≤ G n-E n ∧ G n+E n ≤ hi)
    (hsep : ∀ n ∈ S, ∀ k ∈ S, n < k → E n+E k < G k-G n) :
    (S.card : ℝ) ≤ hi-lo+1 := by
  have H := integer_label_count S G E z lo hi hclose hrange hsep
  let m : ℤ := ⌊hi⌋ - ⌈lo⌉ + 1
  change S.card ≤ m.toNat at H
  by_cases hm : 0 ≤ m
  · have H' : (S.card : ℤ) ≤ m := by
      have HC : (S.card : ℤ) ≤ (m.toNat : ℤ) := by exact_mod_cast H
      rwa [Int.toNat_of_nonneg hm] at HC
    have hR : (S.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast H'
    have hiF := Int.floor_le hi
    have loC := Int.le_ceil lo
    dsimp [m] at hR
    push_cast at hR
    linarith
  · have H' : S.card = 0 := by
      have hz : m.toNat = 0 := Int.toNat_eq_zero.mpr (le_of_not_ge hm)
      rw [hz] at H
      omega
    simp [H']
    linarith

theorem separation_from_increments (G E : ℕ → ℝ) (m : ℕ)
    (hinc : ∀ n ≥ m, 0 < G (n+1)-G n)
    (hsmall : ∀ n ≥ m, ∀ k > n, E n + E k < G (n+1)-G n) :
    ∀ n ≥ m, ∀ k > n, E n+E k < G k-G n := by
  intro n hn k hk
  have H : ∀ r : ℕ, G (n+1) ≤ G (n+1+r) := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      have h := hinc (n+1+r) (by omega)
      change G (n+1) ≤ G (n+1+r+1)
      linarith
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (show n+1 ≤ k by omega)
  have hh := H r
  rw [← hr] at hh
  linarith [hsmall n hn k hk]

theorem log_count_bound (S : Finset ℕ) (G E : ℕ → ℝ) (z : ℕ → ℤ)
    (X A B lo : ℝ) (hX : 1 ≤ X) (hA : 0 ≤ A)
    (hbound : lo ≤ A * Real.log (2*X)+B)
    (hclose : ∀ n ∈ S, |G n - (z n : ℝ)| ≤ E n)
    (hrange : ∀ n ∈ S, lo ≤ G n-E n ∧ G n+E n ≤ A*Real.log (2*X)+B)
    (hsep : ∀ n ∈ S, ∀ k ∈ S, n < k → E n+E k < G k-G n) :
    (S.card : ℝ) ≤ A*Real.log (2*X)+(B-lo+1) := by
  have H := count_le_range S G E z lo (A*Real.log (2*X)+B) hbound hclose hrange hsep
  linarith

#print axioms count_le_range
#print axioms separation_from_increments
#print axioms log_count_bound
end Hilbert18ExceptionAsymptotic
