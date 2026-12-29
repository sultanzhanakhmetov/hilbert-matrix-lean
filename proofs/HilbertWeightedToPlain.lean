import HilbertTailInverseWeight
import HilbertActualTailOperator
open Filter Set
open scoped Topology ENNReal InnerProductSpace
namespace HilbertWeightedToPlain
open HilbertUnclippedWeight HilbertBoundedDiagonal HilbertOperatorRow HilbertTailCompression
set_option maxHeartbeats 1000000

theorem plain_norm (w:ℕ→ℝ) (hw:∀ i,1≤w i) (x y:Seq) (H:∀ i,y i=w i*x i) :
    ‖x‖≤‖y‖ := by
  have HD : inverseWeight w hw y=x := by
    apply lp.ext
    funext i
    unfold inverseWeight
    rw [diagOp_apply,H]
    have hp:0<w i:=by linarith [hw i]
    field_simp [hp.ne']
  rw [← HD]
  unfold inverseWeight
  exact (diagAct_bound (fun j=>(w j)⁻¹) 1 (by norm_num) (by
    intro j
    have hp:0<w j:=by linarith [hw j]
    rw [abs_of_pos (inv_pos.mpr hp)]
    exact (inv_le_one₀ hp).mpr (hw j)) y).trans_eq (one_mul _)

theorem column_norm (A B:Seq→L[ℝ] Seq) (w:ℕ→ℝ) (hw:∀ i,1≤w i)
    (H:∀ i j,B (lp.single 2 j 1) i=(w i/w j)*A (lp.single 2 j 1) i) (j:ℕ) :
    ‖(shift 1).adjoint (A (lp.single 2 j 1))‖≤w j*‖B (lp.single 2 j 1)‖ := by
  have Hw : 0<w j := by linarith [hw j]
  have E (i:ℕ) : (w j • B (lp.single 2 j 1)) i=w i*A (lp.single 2 j 1) i := by
    rw [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,H]
    field_simp [Hw.ne']
  calc
    _ ≤ ‖(shift 1).adjoint‖*‖A (lp.single 2 j 1)‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1*‖A (lp.single 2 j 1)‖ := by rw [ContinuousLinearMap.adjoint.norm_map];gcongr;exact shift_norm _
    _ ≤ w j*‖B (lp.single 2 j 1)‖ := by
      rw [one_mul,← abs_of_pos Hw,← Real.norm_eq_abs,← norm_smul]
      exact plain_norm w hw _ _ E

#print axioms plain_norm
#print axioms column_norm
end HilbertWeightedToPlain
