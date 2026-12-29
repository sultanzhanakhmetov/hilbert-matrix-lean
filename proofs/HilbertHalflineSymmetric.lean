import HilbertHalflineVector
import LogEmbeddingCorrectionTrace
open Filter Set
open scoped Topology ENNReal InnerProductSpace
namespace HilbertHalflineSymmetric
open HilbertReciprocalCoercivity LogEmbeddingHilbert LogEmbeddingAdjoint LogEmbeddingCorrectionTrace
  GreenSpectralCoercive CoerciveCompression
set_option maxHeartbeats 1000000

theorem halfline_adjoint (a α:ℝ) (ha:0<a) (hα:1/2≤α) :
    (Khalf a α hα).adjoint=Khalf a α hα := by
  unfold Khalf
  exact extended_adjoint _ _ posProj_adjoint (slim_adjoint α hα (m a) (m_smooth a ha))

theorem inverse_symmetric (a α:ℝ) (ha:0<a) (hα:1/2≤α) (x y:H) :
    ⟪x,Ring.inverse (Khalf a α hα) y⟫_ℝ=⟪Ring.inverse (Khalf a α hα) x,y⟫_ℝ := by
  let K:=Khalf a α hα
  let T:=Ring.inverse K
  obtain ⟨c,hc,_,_,Hhalf⟩:=common_coercivity a α ha hα
  have HU:=coercive_unit K c hc Hhalf
  have HK (v:H):K (T v)=v := congrArg (fun A:H→L[ℝ] H=>A v) (Ring.mul_inverse_cancel K HU)
  calc
    _ = ⟪K (T x),T y⟫_ℝ:=by rw [HK]
    _ = ⟪T x,K.adjoint (T y)⟫_ℝ:=by rw [ContinuousLinearMap.adjoint_inner_right]
    _ = _ := by rw [show K.adjoint=K from halfline_adjoint a α ha hα,HK]

#print axioms halfline_adjoint
#print axioms inverse_symmetric
end HilbertHalflineSymmetric
