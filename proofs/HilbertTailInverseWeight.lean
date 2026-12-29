import HilbertInverseWeightAlgebra
import HilbertUnclippedWeight
import HilbertOperatorRow
open Filter Set
open scoped Topology ENNReal InnerProductSpace
namespace HilbertTailInverseWeight
open HilbertUnclippedWeight HilbertBoundedDiagonal HilbertInverseWeightAlgebra HilbertOperatorRow
set_option maxHeartbeats 1000000

theorem matrix_ext (A B : HilbertSchurTest.Seq→L[ℝ] HilbertSchurTest.Seq)
    (H : ∀ i j,A (lp.single 2 j 1) i=B (lp.single 2 j 1) i) : A=B := by
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext i
  exact (row_hasSum A x i).unique (by simpa only [H] using row_hasSum B x i)

theorem trunc_inverse_law (w : ℕ→ℝ) (hw : ∀ j,1≤w j) (L : ℝ) (hL : 1≤L) :
    truncWeight w hw L hL*truncInverse w hw L hL=1 := by
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext i
  change truncWeight w hw L hL (truncInverse w hw L hL x) i=x i
  unfold truncWeight truncInverse inverseWeight
  rw [diagOp_apply,diagOp_apply]
  have hp : 0<min L (w i) := by linarith [le_min hL (hw i)]
  field_simp [hp.ne']

theorem trunc_inverse_norm (w : ℕ→ℝ) (hw : ∀ j,1≤w j) (L : ℝ) (hL : 1≤L) :
    ‖truncInverse w hw L hL‖≤1 := by
  unfold truncInverse inverseWeight
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  exact diagAct_bound (fun j=>(min L (w j))⁻¹) 1 (by norm_num) (by
    intro j
    have hp : 0<min L (w j) := by linarith [le_min hL (hw j)]
    rw [abs_of_pos (inv_pos.mpr hp)]
    exact (inv_le_one₀ hp).mpr (le_min hL (hw j))) x

theorem weighted_inverse_generic (A : HilbertSchurTest.Seq→L[ℝ] HilbertSchurTest.Seq)
    (w : ℕ→ℝ) (hw : ∀ j,1≤w j) (M C : ℝ) (hM : 0≤M) (hC : 0≤C)
    (hA : IsUnit A) (hV : ‖Ring.inverse A‖≤M)
    (H : ∀ L (hL : 1≤L),‖truncWeight w hw L hL*A-A*truncWeight w hw L hL‖≤C) :
    ∃ B : HilbertSchurTest.Seq→L[ℝ] HilbertSchurTest.Seq, ‖B‖≤M+M^2*C ∧
      ∀ x i,B x i=w i*Ring.inverse A (inverseWeight w hw x) i := by
  apply unclipped_exists _ _ hw _ (by positivity)
  intro L hL
  exact inverse_conjugate A (Ring.inverse A) (truncWeight w hw L hL) (truncInverse w hw L hL)
    (Ring.inverse_mul_cancel _ hA) (Ring.mul_inverse_cancel _ hA)
    (trunc_inverse_law w hw L hL) (trunc_inverse_norm w hw L hL) M C hM hC hV (H L hL)

#print axioms trunc_inverse_law
#print axioms weighted_inverse_generic
end HilbertTailInverseWeight
