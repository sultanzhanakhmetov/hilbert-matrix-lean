import HilbertTailPivot
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
open Filter Set
open scoped Topology ENNReal InnerProductSpace
namespace HilbertFinitePivot
open HilbertTailCompression HilbertTailPivot HilbertOperatorRow CoerciveCompression
set_option maxHeartbeats 1500000

noncomputable def prefixMat (A : Seq→L[ℝ] Seq) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j=>A (lp.single 2 j.val 1) i.val

theorem shift_before (n : ℕ) (x : Seq) (i:ℕ) (hi:i<n) : shift n x i=0 := by
  have H := row_hasSum (shift n) x i
  have E (j:ℕ) : shift n (lp.single 2 j 1) i=0 := by
    rw [shift_single]
    have h : n+j≠i := by omega
    simp [lp.single_apply,Pi.single_apply,h,Ne.symm h]
  simp_rw [E,zero_mul] at H
  exact H.unique (hasSum_zero : HasSum (fun _ : ℕ => (0:ℝ)) 0)

theorem finite_action (A : Seq→L[ℝ] Seq) (x : Seq) (n i:ℕ)
    (hx : ∀ j≥n,x j=0) :
    A x i=∑ j:Fin n,A (lp.single 2 j.val 1) i*x j.val := by
  have H := row_hasSum A x i
  let f : ℕ→ℝ := fun j=>A (lp.single 2 j 1) i*x j
  change A x i=∑ j:Fin n,f j.val
  rw [Fin.sum_univ_eq_sum_range f]
  rw [← H.tsum_eq]
  exact tsum_eq_sum (s:=Finset.range n) (fun j hj=>by rw [hx j (by simpa using hj),mul_zero])

theorem prefix_det_step (A : Seq→L[ℝ] Seq) (n:ℕ) (x:Seq)
    (hx : ∀ j>n,x j=0) (hx1:x n=1) (hlim:∀ i<n,A x i=0) :
    (prefixMat A (n+1)).det=(prefixMat A n).det*A x n := by
  let M:=prefixMat A (n+1)
  let B:=M.updateCol (Fin.last n) (fun i=>A x i.val)
  have Hcol : (fun i:Fin (n+1)=>A x i.val)=(fun i=>∑ j:Fin (n+1),x j.val • M i j) := by
    funext i
    rw [finite_action A x (n+1) i.val (fun j hj=>hx j (by omega))]
    simp only [M,prefixMat,smul_eq_mul,mul_comm]
  have Hdet : B.det=M.det := by
    unfold B
    rw [Hcol,Matrix.det_updateCol_sum]
    simp [hx1]
  rw [← Hdet,Matrix.det_succ_column B (Fin.last n)]
  rw [Finset.sum_eq_single (Fin.last n)]
  · have Hsub : B.submatrix (Fin.last n).succAbove (Fin.last n).succAbove=prefixMat A n := by
      ext i j
      have hj : (Fin.last n).succAbove j≠Fin.last n := Fin.succAbove_ne _ _
      simp [B,Matrix.submatrix_apply,Matrix.updateCol_apply,hj,M,prefixMat,Fin.succAbove_last]
    rw [Hsub]
    simp [B,Matrix.updateCol_apply,pow_add,mul_comm,mul_left_comm,mul_assoc,← mul_pow]
  · intro i hi hne
    have hi' : i.val<n := by
      have H := i.isLt
      have H' : i.val≠n := fun he=>hne (Fin.ext he)
      omega
    simp [B,Matrix.updateCol_apply,hlim i.val hi']
  · simp

#print axioms prefix_det_step
end HilbertFinitePivot
