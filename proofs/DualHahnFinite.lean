import HilbertCore
import DualHahnCore

/-! Finite spectral consequences of the algebraic continuous dual Hahn recurrence.
This does not establish the infinite spectral measure or its orthogonality. -/

open Matrix HilbertOscillations DualHahnCore
namespace DualHahnFinite

theorem q_zero (α y : ℝ) : q α y 0 = 1 := by simp [q,coeff,basis]

/-- At a zero of q_n, the recurrence vector is an exact eigenvector of the
n×n Dirichlet tridiagonal compression. -/
theorem q_root_eigenvector (α y : ℝ) (n : ℕ) (hα : 0 < α) (hroot : q α y n=0) :
    M n α *ᵥ (fun i => q α y i.val) =
      (y+1/4) • (fun i => q α y i.val) := by
  ext i
  rw [M_mulVec]
  have hout (j : Fin n) :
      (if h : j.val+1 < n then q α y (⟨j.val+1,h⟩:Fin n).val else 0) =
        q α y (j.val+1) := by
    by_cases hj : j.val+1<n
    · simp [hj]
    · rw [dif_neg hj]
      have he : j.val+1=n := by have := j.isLt; omega
      rw [he,hroot]
  simp only [hout, Pi.smul_apply, smul_eq_mul]
  by_cases hi : 0 < i.val
  · rw [dif_pos hi]
    simp only [d, Fin.val_mk]
    have hpred : i.val-1+1=i.val := by omega
    rw [hpred, dif_pos i.isLt, Nat.cast_sub (by omega : 1 ≤ i.val)]
    push_cast
    have H := dual_hahn_recurrence α y i.val hi hα
    change ((i.val:ℝ)+1)*((i.val:ℝ)+α)*(q α y i.val-q α y (i.val+1)) +
      (i.val:ℝ)*((i.val:ℝ)+α-1)*(q α y i.val-q α y (i.val-1)) =
        (y+1/4)*q α y i.val at H
    convert H using 1 <;> ring
  · have hz : i.val=0 := by omega
    rw [dif_neg hi, sub_zero]
    simp only [d]
    have Hi := dual_hahn_zero α y hα
    change ((i.val:ℝ)+1)*((i.val:ℝ)+α)*(q α y i.val-q α y (i.val+1)) =
      (y+1/4)*q α y i.val
    rw [hz]
    simpa using Hi

/-- Every real zero of q_n is an eigenvalue y+1/4 of the finite matrix M,
in the precise sense that the corresponding characteristic determinant vanishes. -/
theorem q_root_det_zero (α y : ℝ) (n : ℕ) (hn : 0<n) (hα : 0<α)
    (hroot : q α y n=0) :
    (M n α-(y+1/4) • (1:Matrix (Fin n) (Fin n) ℝ)).det = 0 := by
  let u : Fin n → ℝ := fun i => q α y i.val
  let A : Matrix (Fin n) (Fin n) ℝ := M n α-(y+1/4) • 1
  have hne : u ≠ 0 := by
    intro hu
    have h := congrFun hu (⟨0,hn⟩:Fin n)
    simpa [u,q_zero] using h
  have hAu : A *ᵥ u = 0 := by
    dsimp [A,u]
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      q_root_eigenvector α y n hα hroot, sub_self]
  change A.det=0
  by_contra hdet
  have hunit : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hdet)
  have hinj := Matrix.mulVec_injective_iff_isUnit.mpr hunit
  apply hne
  apply hinj
  rw [hAu,Matrix.mulVec_zero]

#print axioms q_root_eigenvector
#print axioms q_root_det_zero
end DualHahnFinite
