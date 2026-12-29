import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Int.Interval
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! The injection into integer phase labels in Corollary 7.2.
The analytic phase growth and shrinking tolerance are separate inputs. -/
namespace Hilbert18ExceptionCount

open Finset

theorem integer_label_count (S : Finset ℕ) (G E : ℕ → ℝ) (z : ℕ → ℤ)
    (lo hi : ℝ)
    (hclose : ∀ n ∈ S, |G n - (z n : ℝ)| ≤ E n)
    (hrange : ∀ n ∈ S, lo ≤ G n-E n ∧ G n+E n ≤ hi)
    (hsep : ∀ n ∈ S, ∀ k ∈ S, n < k → E n+E k < G k-G n) :
    S.card ≤ (⌊hi⌋ - ⌈lo⌉ + 1).toNat := by
  classical
  have hmap : Set.MapsTo z (S : Set ℕ) (Icc ⌈lo⌉ ⌊hi⌋ : Finset ℤ) := by
    intro n hn
    change n ∈ S at hn
    change z n ∈ Finset.Icc _ _
    have H := hclose n hn
    rw [abs_le] at H
    have h := hrange n hn
    exact mem_Icc.mpr ⟨Int.ceil_le.mpr (by linarith [H.2, h.1]),
      Int.le_floor.mpr (by linarith [H.1, h.2])⟩
  have hinj : (S : Set ℕ).InjOn z := by
    intro n hn k hk he
    change n ∈ S at hn
    change k ∈ S at hk
    have H := hclose n hn
    have J := hclose k hk
    rw [abs_le] at H J
    rw [he] at H
    rcases lt_trichotomy n k with h | h | h
    · have hd := hsep n hn k hk h
      linarith [H.1, J.2]
    · exact h
    · have hd := hsep k hk n hn h
      linarith [H.2, J.1]
  have H := card_le_card_of_injOn z hmap hinj
  rw [Int.card_Icc] at H
  simpa only [show ⌊hi⌋ + 1 - ⌈lo⌉ = ⌊hi⌋ - ⌈lo⌉ + 1 by ring] using H

theorem separated_labels_of_increment (G : ℕ → ℝ) (m : ℕ) (d : ℝ)
    (hd : 0 < d) (hinc : ∀ n ≥ m, d ≤ G (n+1)-G n) :
    ∀ n ≥ m, ∀ k > n, d ≤ G k-G n := by
  intro n hn k hk
  have H : ∀ r : ℕ, d ≤ G (n+1+r)-G n := by
    intro r
    induction r with
    | zero => simpa using hinc n hn
    | succ r ih =>
      have h := hinc (n+1+r) (by omega)
      change d ≤ G (n+1+r+1)-G n
      linarith
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show n+1 ≤ k by omega)
  exact H r

#print axioms integer_label_count
#print axioms separated_labels_of_increment
end Hilbert18ExceptionCount
