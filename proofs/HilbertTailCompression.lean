import GreenTraceShift
import Mathlib.Analysis.InnerProductSpace.Adjoint
open Filter Set
open scoped Topology ENNReal InnerProductSpace
namespace HilbertTailCompression
open GreenTraceShift
set_option maxHeartbeats 1000000

theorem shift_orthonormal (n : ℕ) : Orthonormal ℝ (fun j:ℕ=>canonicalBasis (n+j)) :=
  canonicalBasis.orthonormal.comp (fun j=>n+j) (fun i j h=>by change n+i=n+j at h; omega)

noncomputable def shiftIso (n : ℕ) : Seq→ₗᵢ[ℝ] Seq :=
  (shift_orthonormal n).orthogonalFamily.linearIsometry

noncomputable def shift (n : ℕ) : Seq→L[ℝ] Seq :=
  (shiftIso n).toContinuousLinearMap

theorem shift_single (n j : ℕ) : shift n (lp.single 2 j 1)=lp.single 2 (n+j) 1 := by
  unfold shift shiftIso
  rw [LinearIsometry.coe_toContinuousLinearMap,OrthogonalFamily.linearIsometry_apply_single]
  change (1:ℝ) • canonicalBasis (n+j)=_
  simp [canonicalBasis_apply]

theorem shift_norm (n : ℕ) : ‖shift n‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  change ‖shiftIso n x‖≤1*‖x‖
  rw [LinearIsometry.norm_map,one_mul]

theorem shift_adjoint_coordinate (n : ℕ) (x : Seq) (i : ℕ) :
    ((shift n).adjoint x) i=x (n+i) := by
  calc
    _ = ⟪lp.single 2 i (1:ℝ),(shift n).adjoint x⟫_ℝ := by rw [lp.inner_single_left];simp
    _ = ⟪shift n (lp.single 2 i (1:ℝ)),x⟫_ℝ := by rw [ContinuousLinearMap.adjoint_inner_right]
    _ = _ := by rw [shift_single,lp.inner_single_left];simp

noncomputable def tail (n : ℕ) (A : Seq→L[ℝ] Seq) : Seq→L[ℝ] Seq :=
  (shift n).adjoint*A*shift n

theorem tail_entry (n : ℕ) (A : Seq→L[ℝ] Seq) (i j : ℕ) :
    tail n A (lp.single 2 j 1) i=A (lp.single 2 (n+j) 1) (n+i) := by
  unfold tail
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,shift_single,shift_adjoint_coordinate]

theorem tail_norm (n : ℕ) (A : Seq→L[ℝ] Seq) : ‖tail n A‖≤‖A‖ := by
  unfold tail
  calc
    _ ≤ ‖(shift n).adjoint*A‖*‖shift n‖ := norm_mul_le _ _
    _ ≤ (‖(shift n).adjoint‖*‖A‖)*1 := mul_le_mul (norm_mul_le _ _) (shift_norm n) (norm_nonneg _) (by positivity)
    _ ≤ _ := by rw [ContinuousLinearMap.adjoint.norm_map,mul_one];exact mul_le_of_le_one_left (norm_nonneg _) (shift_norm n)

#print axioms tail_entry
#print axioms tail_norm
end HilbertTailCompression
