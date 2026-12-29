import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! The exact finite rounding step of Theorem 7.1, independently of
the spectral analysis. Indices in the array are zero-based, so their
quantization labels are j+1. The threshold is strict. -/
namespace Hilbert18RankRounding

open Finset

theorem phase_decision (x y δ C : ℝ) (hδ : 0 ≤ δ) (hC : δ < C)
    (h : |y - x| ≤ δ) :
    (x ≤ -C → y < 0) ∧ (0 ≤ x - C → 0 < y) := by
  rw [abs_le] at h
  constructor <;> intro hh <;> linarith [h.1, h.2]

theorem rank_bounds (m l u : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (hl : l ≤ m)
    (hlo : ∀ j < l, P j)
    (hhi : ∀ j < m, P j → j < u) :
    l ≤ ((range m).filter P).card ∧ ((range m).filter P).card ≤ u := by
  constructor
  · calc
      l = (range l).card := (card_range l).symm
      _ ≤ ((range m).filter P).card := by
        apply card_le_card
        intro j hj
        have hj' := mem_range.mp hj
        exact mem_filter.mpr ⟨mem_range.mpr (lt_of_lt_of_le hj' hl), hlo j hj'⟩
  · calc
      ((range m).filter P).card ≤ (range u).card := by
        apply card_le_card
        intro j hj
        exact mem_range.mpr (hhi j (mem_range.mp (mem_filter.mp hj).1) (mem_filter.mp hj).2)
      _ = u := card_range u

theorem phase_rank_bounds (m : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (x δ C : ℝ) (V : ℕ → ℝ)
    (hδ : 0 ≤ δ) (hC : δ < C) (hxl : 0 ≤ x-C)
    (hm : ⌊x-C⌋₊ ≤ m)
    (happrox : ∀ j < m, |V j - (((j+1 : ℕ) : ℝ) - x)| ≤ δ)
    (hP : ∀ j < m, P j ↔ V j < 0) :
    ⌊x-C⌋₊ ≤ ((range m).filter P).card ∧
      ((range m).filter P).card ≤ ⌊x+C⌋₊ := by
  apply rank_bounds m ⌊x-C⌋₊ ⌊x+C⌋₊ P hm
  · intro j hj
    have hjm := lt_of_lt_of_le hj hm
    have hle : ((j+1 : ℕ) : ℝ) ≤ x-C := by
      have hnat : j+1 ≤ ⌊x-C⌋₊ := by omega
      exact (Nat.cast_le.mpr hnat).trans (Nat.floor_le hxl)
    apply (hP j hjm).2
    have hh := happrox j hjm
    rw [abs_le] at hh
    linarith [hh.2]
  · intro j hj hPJ
    have hv := (hP j hj).1 hPJ
    have hh := happrox j hj
    rw [abs_le] at hh
    have hle : ((j+1 : ℕ) : ℝ) ≤ x+C := by linarith [hh.1]
    have hs : j+1 ≤ ⌊x+C⌋₊ := (Nat.le_floor_iff (by linarith : 0 ≤ x+C)).2 hle
    omega

/-- If x is farther than C from every integer, the two enclosing
integer floors and the central prediction agree. -/
theorem stable_floor (x C : ℝ) (hC : 0 ≤ C)
    (h : ∀ z : ℤ, C < |x - (z : ℝ)|) :
    ⌊x-C⌋ = ⌊x⌋ ∧ ⌊x+C⌋ = ⌊x⌋ := by
  have h₁ := h ⌊x⌋
  have hlo := Int.floor_le x
  have hhi := Int.lt_floor_add_one x
  rw [abs_of_nonneg (sub_nonneg.mpr hlo)] at h₁
  have h₂ := h (⌊x⌋+1)
  push_cast at h₂
  rw [abs_of_nonpos (by linarith : x - ((⌊x⌋ : ℝ)+1) ≤ 0)] at h₂
  constructor
  · apply Int.floor_eq_iff.mpr
    constructor <;> linarith
  · apply Int.floor_eq_iff.mpr
    constructor <;> linarith

#print axioms stable_floor
#print axioms phase_decision
#print axioms rank_bounds
#print axioms phase_rank_bounds
end Hilbert18RankRounding
