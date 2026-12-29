import Hilbert18RelativeRankFinal
open Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace Hilbert18RankFrequency
open Hilbert18Statement Hilbert18SortedSpectrum Hilbert18RelativeRankFinal Hilbert18RelativeThreshold

noncomputable def thresholdRank (n : ℕ) (hn : 0<n) (α ε : ℝ) : ℕ :=
  Fintype.card {i : Fin (Fintype.card (Fin n)) //
    freq (lambda n α i)<g ε (freq (firstEigen n hn α))}

theorem numerical_rank_frequency (n : ℕ) (hn : 0<n) (α ε : ℝ)
    (ha : 1/2≤α) (hε : 0<ε) (hε1 : ε<1) :
    let A := HilbertStatement.hilbert n α
    let r := ε*‖A‖
    let k := thresholdRank n hn α ε
    (∃ R : Matrix (Fin n) (Fin n) ℝ, ‖A-R‖≤r ∧ R.rank=k) ∧
      ∀ R : Matrix (Fin n) (Fin n) ℝ, ‖A-R‖≤r → k≤R.rank := by
  dsimp only
  unfold thresholdRank
  have H := relative_rank_exact n hn α ε ha hε.le
  dsimp only at H
  have Hfirst := sorted_bounds n α ha (firstIndex n hn)
  have HC : Fintype.card {i : Fin (Fintype.card (Fin n)) // lambda n α i>ε*firstEigen n hn α} =
    Fintype.card {i : Fin (Fintype.card (Fin n)) // freq (lambda n α i)<g ε (freq (firstEigen n hn α))} := by
    apply Fintype.card_congr
    apply Equiv.subtypeEquivRight
    intro i
    have Hi := sorted_bounds n α ha i
    exact strict_threshold _ _ _ Hi.1 Hi.2 Hfirst.1 Hfirst.2 hε hε1
  rw [HC] at H
  exact H

#print axioms numerical_rank_frequency
end Hilbert18RankFrequency
