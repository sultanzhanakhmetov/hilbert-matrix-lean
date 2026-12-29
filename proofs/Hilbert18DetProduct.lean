import Hilbert18Statement
open Matrix Finset
namespace Hilbert18DetProduct

theorem det_one_sub_smul {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (hA : A.IsHermitian) (c : ℝ) :
    (1-c • A).det = ∏ i, (1-c*hA.eigenvalues i) := by
  classical
  let U : Matrix n n ℝ := hA.eigenvectorUnitary
  have HU : star U * U = 1 := unitary.coe_star_mul_self _
  have HD := hA.star_mul_self_mul_eq_diagonal
  change star U * A * U = diagonal (fun i => hA.eigenvalues i) at HD
  have H : star U * (1-c • A) * U = diagonal (fun i => 1-c*hA.eigenvalues i) := by
    rw [mul_sub,sub_mul,mul_one,mul_smul_comm,smul_mul_assoc,HU,HD]
    ext i j
    by_cases h : i=j
    · subst j; simp [Matrix.diagonal_apply_eq,smul_eq_mul]
    · simp [Matrix.one_apply_ne h,Matrix.diagonal_apply_ne _ h,smul_eq_mul]
  have Hdet := congrArg Matrix.det H
  rw [Matrix.det_diagonal] at Hdet
  have HUdet : (star U).det * U.det = 1 := by
    rw [← Matrix.det_mul,HU,Matrix.det_one]
  rw [Matrix.det_mul,Matrix.det_mul] at Hdet
  calc
    _ = ((star U).det*U.det)*(1-c • A).det := by rw [HUdet,one_mul]
    _ = (star U).det*(1-c • A).det*U.det := by ring
    _ = _ := Hdet

theorem hilbert_det_product (n : ℕ) (α β : ℝ) :
    HilbertStatement.detHilbert n α β =
      ∏ i : Fin n, (1-(β/Real.pi)*(Hilbert18Statement.hilbert_hermitian n α).eigenvalues i) :=
  det_one_sub_smul _ (Hilbert18Statement.hilbert_hermitian n α) _

#print axioms det_one_sub_smul
#print axioms hilbert_det_product
end Hilbert18DetProduct
