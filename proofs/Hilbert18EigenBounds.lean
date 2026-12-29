import Hilbert18SpectralBounds
open Matrix
namespace Hilbert18EigenBounds
open Hilbert18Statement Hilbert18SpectralBounds

theorem eigenvalue_bounds (n : ℕ) (α : ℝ) (ha : 1/2≤α) (i : Fin n) :
    0<(hilbert_hermitian n α).eigenvalues i ∧
      (hilbert_hermitian n α).eigenvalues i<Real.pi := by
  let A := HilbertStatement.hilbert n α
  let H := hilbert_hermitian n α
  let v : Fin n → ℝ := ⇑(H.eigenvectorBasis i)
  have hv : v≠0 := by
    intro hh
    apply H.eigenvectorBasis.orthonormal.ne_zero i
    apply PiLp.ext
    intro j
    exact congrFun hh j
  have hp : 0 < H.eigenvalues i := (hilbert_posDef α ha n).eigenvalues_pos i
  have hq := (complement_posDef α ha n).2 v hv
  change 0 < (star v) ⬝ᵥ ((1-(1/Real.pi) • A) *ᵥ v) at hq
  have he : A *ᵥ v = (H.eigenvalues i) • v := H.mulVec_eigenvectorBasis i
  rw [Matrix.sub_mulVec,Matrix.one_mulVec,Matrix.smul_mulVec,he] at hq
  simp only [dotProduct_sub,dotProduct_smul,smul_eq_mul] at hq
  have hstar : star v = v := by funext j; simp
  have hd : 0 < (star v) ⬝ᵥ v := by
    rw [hstar]
    have hh : 0 ≤ v ⬝ᵥ v := by
      unfold dotProduct
      exact Finset.sum_nonneg (fun j _ => mul_self_nonneg _)
    exact lt_of_le_of_ne hh (Ne.symm (fun eq => hv (dotProduct_self_eq_zero.mp eq)))
  have hR : 0 < 1-(1/Real.pi)*H.eigenvalues i := by
    have Hm : 0 < (1-(1/Real.pi)*H.eigenvalues i)*((star v) ⬝ᵥ v) := by
      convert hq using 1 <;> ring
    exact (mul_pos_iff.mp Hm).resolve_right (fun H => not_lt_of_ge hd.le H.2) |>.1
  refine ⟨hp,?_⟩
  rw [one_div, ← div_eq_inv_mul] at hR
  exact (div_lt_iff₀ Real.pi_pos).mp (by linarith) |>.trans_eq (one_mul _)

#print axioms eigenvalue_bounds
end Hilbert18EigenBounds
