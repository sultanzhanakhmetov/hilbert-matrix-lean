import Hilbert18NumericalRank
import Hilbert18DiagonalNormExact
import Hilbert18SortedSpectrum
open Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace Hilbert18RelativeRankFinal
open Hilbert18Statement Hilbert18SortedSpectrum Hilbert18UnitaryInvariant Hilbert18NumericalRank

def firstIndex (n : ℕ) (hn : 0<n) : Fin (Fintype.card (Fin n)) := ⟨0,by simpa⟩

noncomputable def firstEigen (n : ℕ) (hn : 0<n) (α : ℝ) := lambda n α (firstIndex n hn)

theorem hilbert_norm_eq_first (n : ℕ) (hn : 0<n) (α : ℝ) (ha : 1/2≤α) :
    ‖HilbertStatement.hilbert n α‖=firstEigen n hn α := by
  let A := HilbertStatement.hilbert n α
  let H := hilbert_hermitian n α
  let U := H.eigenvectorUnitary
  let D := diagonal H.eigenvalues
  have HA : A=(U : Matrix (Fin n) (Fin n) ℝ)*D*star (U : Matrix (Fin n) (Fin n) ℝ) := H.spectral_theorem
  change ‖A‖=_
  rw [HA,conjugate_norm]
  change ‖diagonal H.eigenvalues‖=lambda n α (firstIndex n hn)
  have HP := sorted_bounds n α ha (firstIndex n hn)
  rw [lambda_eq]
  have HE := Hilbert18DiagonalNormExact.norm_eq_at_max H.eigenvalues (specEquiv n (firstIndex n hn)) (by
    intro j
    let k := (specEquiv n).symm j
    have Hk := sorted_bounds n α ha k
    have Hlam : lambda n α k=H.eigenvalues j := by
      rw [lambda_eq]
      simp [k]
    have Hlam0 := lambda_eq n α (firstIndex n hn)
    have Hle := lambda_antitone n α (show firstIndex n hn≤k from by
      change 0≤k.val
      exact Nat.zero_le _)
    rw [← Hlam,← Hlam0,abs_of_pos Hk.1,abs_of_pos HP.1]
    exact Hle)
  rw [HE,abs_of_pos]
  rw [← lambda_eq]
  exact HP.1

theorem relative_rank_exact (n : ℕ) (hn : 0<n) (α ε : ℝ)
    (ha : 1/2≤α) (hε : 0≤ε) :
    let A := HilbertStatement.hilbert n α
    let r := ε*‖A‖
    let k := Fintype.card {i : Fin (Fintype.card (Fin n)) // lambda n α i>ε*firstEigen n hn α}
    (∃ R : Matrix (Fin n) (Fin n) ℝ, ‖A-R‖≤r ∧ R.rank=k) ∧
      ∀ R : Matrix (Fin n) (Fin n) ℝ, ‖A-R‖≤r → k≤R.rank := by
  dsimp only
  have H := hilbert_rank_optimal n α ε ha hε
  dsimp only at H
  have HC : Fintype.card {i : Fin (Fintype.card (Fin n)) // lambda n α i>ε*firstEigen n hn α} =
    Fintype.card {i : Fin n // (hilbert_hermitian n α).eigenvalues i>ε*‖HilbertStatement.hilbert n α‖} := by
    rw [hilbert_norm_eq_first n hn α ha]
    apply Fintype.card_congr
    exact (specEquiv n).subtypeEquiv (by intro i; rw [lambda_eq])
  rw [HC]
  exact H

#print axioms hilbert_norm_eq_first
#print axioms relative_rank_exact
end Hilbert18RelativeRankFinal
