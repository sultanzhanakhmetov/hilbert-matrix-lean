import HilbertWeightedToPlain
import HilbertLemma51Threshold
import HilbertMidpointPairing
open Filter Set MeasureTheory
open scoped Topology ENNReal InnerProductSpace
namespace HilbertPivotPairingError
open HilbertWeightedToPlain HilbertOperatorRow HilbertActualQuadrature HilbertLogCellPartition
set_option maxHeartbeats 1000000

theorem inner_difference (T:Seq→L[ℝ] Seq) (x y e:Seq) (M Y X E F:ℝ)
    (hM:‖T‖≤M) (hY:‖y‖≤Y) (hX:‖x‖≤X)
    (hE:‖e‖≤E) (hF:‖T y-x‖≤F) :
    |⟪y+e,T (y+e)⟫_ℝ-⟪y,x⟫_ℝ|≤Y*F+M*(2*Y*E+E^2) := by
  have E0 : 0≤E := (norm_nonneg _).trans hE
  have Y0 : 0≤Y := (norm_nonneg _).trans hY
  have M0 : 0≤M := (norm_nonneg _).trans hM
  have Hty : ‖T y‖≤M*Y := (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hM hY (norm_nonneg _) M0)
  have Hte : ‖T e‖≤M*E := (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hM hE (norm_nonneg _) M0)
  have P (v w:Seq) : |⟪v,w⟫_ℝ|≤‖v‖*‖w‖ := by simpa [Real.norm_eq_abs] using norm_inner_le_norm (𝕜:=ℝ) v w
  have A : |⟪y,T y-x⟫_ℝ|≤Y*F := (P _ _).trans (mul_le_mul hY hF (norm_nonneg _) Y0)
  have B : |⟪e,T y⟫_ℝ|≤E*(M*Y) := (P _ _).trans (mul_le_mul hE Hty (norm_nonneg _) E0)
  have C : |⟪y,T e⟫_ℝ|≤Y*(M*E) := (P _ _).trans (mul_le_mul hY Hte (norm_nonneg _) Y0)
  have D : |⟪e,T e⟫_ℝ|≤E*(M*E) := (P _ _).trans (mul_le_mul hE Hte (norm_nonneg _) E0)
  have eq : ⟪y+e,T (y+e)⟫_ℝ-⟪y,x⟫_ℝ=
      ⟪y,T y-x⟫_ℝ+⟪e,T y⟫_ℝ+⟪y,T e⟫_ℝ+⟪e,T e⟫_ℝ := by
    rw [map_add,inner_add_left,inner_add_right,inner_add_right,inner_sub_right]
    ring
  rw [eq]
  calc
    _ ≤ |⟪y,T y-x⟫_ℝ+⟪e,T y⟫_ℝ+⟪y,T e⟫_ℝ|+|⟪e,T e⟫_ℝ| := abs_add_le _ _
    _ ≤ (|⟪y,T y-x⟫_ℝ+⟪e,T y⟫_ℝ|+|⟪y,T e⟫_ℝ|)+|⟪e,T e⟫_ℝ| := by gcongr;apply abs_add_le
    _ ≤ ((|⟪y,T y-x⟫_ℝ|+|⟪e,T y⟫_ℝ|)+|⟪y,T e⟫_ℝ|)+|⟪e,T e⟫_ℝ| := by gcongr;apply abs_add_le
    _ ≤ ((Y*F+E*(M*Y))+Y*(M*E))+E*(M*E) := by gcongr
    _ = _ := by ring

theorem inner_samples (N:ℝ) (hN:1≤N) (u v:ℝ→ℝ) (x y:Seq)
    (hx:∀ j,x j=sample N u j) (hy:∀ j,y j=sample N v j) :
    ⟪x,y⟫_ℝ=∑' j:ℕ,u (t N j)*v (t N j)/X N j := by
  rw [lp.inner_eq_tsum]
  apply tsum_congr
  intro j
  rw [hx,hy]
  rw [real_inner_comm]
  change Real.sqrt (1/X N j)*u (t N j)*(Real.sqrt (1/X N j)*v (t N j))=_
  have H:0<X N j:=by unfold X;positivity
  rw [show Real.sqrt (1/X N j)*u (t N j)*(Real.sqrt (1/X N j)*v (t N j))=
      Real.sqrt (1/X N j)^2*(u (t N j)*v (t N j)) by ring,
      Real.sq_sqrt (by positivity : 0≤1/X N j)]
  ring

#print axioms inner_difference
#print axioms inner_samples
end HilbertPivotPairingError
