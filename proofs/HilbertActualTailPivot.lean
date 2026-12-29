import HilbertTailPivot
import HilbertActualInverseWeight
open Filter Set
open scoped Topology ENNReal InnerProductSpace
namespace HilbertActualTailPivot
open HilbertTailPivot HilbertTailCompression HilbertActualTailOperator HilbertOperatorRow HilbertReciprocalCoercivity
 HilbertTailInverseWeight CoerciveCompression GreenSpectralCoercive
set_option maxHeartbeats 1000000

theorem tail_next (a α : ℝ) (hα : 1/2≤α) (n : ℕ) :
    tail 1 (Ktail a α hα n)=Ktail a α hα (n+1) := by
  apply matrix_ext
  intro i j
  unfold Ktail
  rw [tail_entry,tail_entry,tail_entry]
  rw [show n+(1+j)=n+1+j by omega,show n+(1+i)=n+1+i by omega]

theorem Ktail_adjoint (a α : ℝ) (ha : 0<a) (hα : 1/2≤α) (n : ℕ) :
    (Ktail a α hα n).adjoint=Ktail a α hα n := by
  unfold Ktail tail
  change (((shift n).adjoint.comp (full a α hα)).comp (shift n)).adjoint= ((shift n).adjoint.comp (full a α hα)).comp (shift n)
  rw [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_adjoint,
    full_smooth a α ha hα,smooth_adjoint α hα (m a) (m_smooth a ha)]
  rfl

theorem actual_pivot (a α : ℝ) (ha : 0<a) (hα : 1/2≤α) (n : ℕ) :
    let z:=(shift 1).adjoint (Ktail a α hα n e0)
    let d:=Ktail a α hα n e0 0-⟪z,Ring.inverse (Ktail a α hα (n+1)) z⟫_ℝ
    0<d ∧ Ring.inverse (Ktail a α hα n) e0 0=d⁻¹ := by
  obtain ⟨c,hc,hc1,Htail,Hhalf⟩:=common_coercivity a α ha hα
  have H:=pivot (Ktail a α hα n) c hc (Htail n) (Ktail_adjoint a α ha hα n)
  dsimp only at H ⊢
  rw [tail_next] at H
  exact H

#print axioms actual_pivot
end HilbertActualTailPivot
