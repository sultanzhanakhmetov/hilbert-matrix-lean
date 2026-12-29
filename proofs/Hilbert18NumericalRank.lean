import Hilbert18RankOptimal
import Hilbert18UnitaryInvariant
import Hilbert18EigenBounds
open Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace Hilbert18NumericalRank
open Hilbert18RankOptimal Hilbert18UnitaryInvariant Hilbert18EigenBounds

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem hermitian_rank_optimal (A : Matrix ι ι ℝ) (hA : A.IsHermitian)
    (hd : ∀ i, 0≤hA.eigenvalues i) (r : ℝ) (hr : 0≤r) :
    (∃ R : Matrix ι ι ℝ, ‖A-R‖≤r ∧ R.rank=Fintype.card {i // hA.eigenvalues i>r}) ∧
    ∀ R : Matrix ι ι ℝ, ‖A-R‖≤r → Fintype.card {i // hA.eigenvalues i>r}≤R.rank := by
  let U := hA.eigenvectorUnitary
  let D := diagonal hA.eigenvalues
  have HA : A = (U : Matrix ι ι ℝ)*D*star (U : Matrix ι ι ℝ) := hA.spectral_theorem
  obtain ⟨⟨T,herr,hT⟩,hlower⟩ := diagonal_rank_optimal hA.eigenvalues r hr hd
  constructor
  · let R := (U : Matrix ι ι ℝ)*T*star (U : Matrix ι ι ℝ)
    refine ⟨R,?_ ,?_⟩
    · have H : A-R = (U : Matrix ι ι ℝ)*(D-T)*star (U : Matrix ι ι ℝ) := by
        rw [HA]; simp only [R,mul_sub,sub_mul]
      rw [H,conjugate_norm]; exact herr
    · exact (conjugate_rank U T).trans hT
  · intro R hR
    let T := star (U : Matrix ι ι ℝ)*R*(U : Matrix ι ι ℝ)
    have Hback : (U : Matrix ι ι ℝ)*T*star (U : Matrix ι ι ℝ)=R := by
      have H := conjugate_back (star U) R
      simpa only [T,star_star] using H
    have H : A-R = (U : Matrix ι ι ℝ)*(D-T)*star (U : Matrix ι ι ℝ) := by
      rw [mul_sub,sub_mul,← HA,Hback]
    rw [H,conjugate_norm] at hR
    have HR := conjugate_rank (star U) R
    change (star (U : Matrix ι ι ℝ)*R*star (star (U : Matrix ι ι ℝ))).rank=R.rank at HR
    rw [star_star] at HR
    exact (hlower T hR).trans_eq HR

theorem hilbert_rank_optimal (n : ℕ) (α ε : ℝ) (ha : 1/2≤α) (hε : 0≤ε) :
    let A := HilbertStatement.hilbert n α
    let r := ε*‖A‖
    let k := Fintype.card {i // (Hilbert18Statement.hilbert_hermitian n α).eigenvalues i>r}
    (∃ R : Matrix (Fin n) (Fin n) ℝ, ‖A-R‖≤r ∧ R.rank=k) ∧
      ∀ R : Matrix (Fin n) (Fin n) ℝ, ‖A-R‖≤r → k≤R.rank := by
  dsimp only
  apply hermitian_rank_optimal
  · intro i; exact (eigenvalue_bounds n α ha i).1.le
  · positivity

#print axioms hermitian_rank_optimal
#print axioms hilbert_rank_optimal
end Hilbert18NumericalRank
