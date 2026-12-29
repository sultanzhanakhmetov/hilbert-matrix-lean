import HilbertTailInverseWeight
import HilbertActualQuadrature
import HilbertReciprocalCoercivity
open Filter Set
open scoped Topology ENNReal InnerProductSpace
namespace HilbertInverseQuadratureStep
open HilbertTailInverseWeight HilbertActualQuadrature HilbertTailFinal HilbertReciprocalCoercivity
  HilbertActualTailOperator HilbertUnclippedWeight HilbertBoundedDiagonal HilbertOperatorRow
set_option maxHeartbeats 1000000

theorem error_transfer (K B : Seq→L[ℝ] Seq) (hK : IsUnit K)
    (w : ℕ→ℝ) (hw : ∀ j,1≤w j) (x y e : Seq)
    (HB : ∀ x i,B x i=w i*Ring.inverse K (inverseWeight w hw x) i)
    (he : ∀ i,e i=w i*(K x i-y i)) :
    ∀ i, B e i=w i*(x i-Ring.inverse K y i) := by
  have HE : inverseWeight w hw e=K x-y := by
    apply lp.ext
    funext i
    unfold inverseWeight
    rw [diagOp_apply,he,lp.coeFn_sub,Pi.sub_apply]
    have h : w i≠0 := by linarith [hw i]
    field_simp
  have HK := congrArg (fun T:Seq→L[ℝ] Seq=>T x) (Ring.inverse_mul_cancel K hK)
  change Ring.inverse K (K x)=x at HK
  intro i
  rw [HB,HE,map_sub,HK,lp.coeFn_sub,Pi.sub_apply]

theorem inverse_norm_bound (K B : Seq→L[ℝ] Seq) (hK : IsUnit K)
    (w : ℕ→ℝ) (hw : ∀ j,1≤w j) (x y e : Seq)
    (HB : ∀ x i,B x i=w i*Ring.inverse K (inverseWeight w hw x) i)
    (he : ∀ i,e i=w i*(K x i-y i))
    (M Q N : ℝ) (hM : 0≤M) (hQ : 0≤Q) (hN : 0<N)
    (hB : ‖B‖≤M) (hebound : ‖e‖≤Q/N^2) :
    ∃ z:Seq,(∀ i,z i=w i*(Ring.inverse K y i-x i)) ∧ ‖z‖≤M*Q/N^2 := by
  refine ⟨-(B e),fun i=>?_,?_⟩
  · rw [lp.coeFn_neg,Pi.neg_apply,error_transfer K B hK w hw x y e HB he i]
    ring
  · rw [norm_neg]
    exact ((B.le_opNorm e).trans (mul_le_mul hB hebound (norm_nonneg _) hM)).trans_eq (by ring)

#print axioms error_transfer
#print axioms inverse_norm_bound
end HilbertInverseQuadratureStep
