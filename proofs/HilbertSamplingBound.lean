import HilbertLogCellPartition
import HilbertLogRowSum
import HilbertPolyExpIntegrable
open Filter Set
open scoped Topology
namespace HilbertSamplingBound
open HilbertLogCellPartition HilbertMidpointGeometry
set_option maxHeartbeats 1000000

theorem sampling_bound (η : ℝ) (hη : 0<η) :
    ∃ C>0,∀ N≥1, Summable (fun j : ℕ=> (1/(X N j))*(1+t N j)^2*Real.exp (-2*η*t N j)) ∧
    (∑' j : ℕ,(1/(X N j))*(1+t N j)^2*Real.exp (-2*η*t N j))≤C := by
  obtain ⟨B,hB,HB⟩:=HilbertPolyExpIntegrable.major_bound 4 (2*η) (by positivity)
  refine ⟨B*(10*Real.pi),by positivity,?_⟩
  intro N hN
  have hn : 0<N := by linarith
  let f:=fun j:ℕ=>(1/(X N j))*(1+t N j)^2*Real.exp (-2*η*t N j)
  have Hr := HilbertLogRowSum.row_sum (N+1/2) (by linarith) (Real.log N) 2 (by omega)
  have Hbound (j:ℕ) : f j≤B*HilbertLogRowSum.term (N+1/2) (Real.log N) 2 j := by
    have ht := node_nonneg N hn j
    have hx : 0<X N j := by unfold X;positivity
    have E : HilbertLogRowSum.left (N+1/2) j-Real.log N=t N j := by
      unfold HilbertLogRowSum.left t node X
      rw [Real.log_div (by unfold X at hx;exact hx.ne') hn.ne']
    have H := HB (t N j)
    unfold HilbertPolyExpIntegrable.major at H
    rw [abs_of_nonneg ht] at H
    have HH := H.trans (mul_le_of_le_one_right hB.le (Real.exp_le_one_iff.mpr (by nlinarith)))
    rw [show -(2*η)*t N j = -2*η*t N j by ring] at HH
    unfold f HilbertLogRowSum.term
    rw [E,abs_of_nonneg ht]
    change 1/(X N j)*(1+t N j)^2*Real.exp (-2*η*t N j)≤ B*(1/(X N j)*((1+t N j)^2)⁻¹)
    -- clear the common positive power
    rw [← mul_assoc,← div_eq_mul_inv] 
    apply (le_div_iff₀ (show 0<(1+t N j)^2 by positivity)).mpr
    calc
      _ = (1/(X N j))*((1+t N j)^4*Real.exp (-2*η*t N j)) := by ring
      _ ≤ (1/(X N j))*B := mul_le_mul_of_nonneg_left HH (by positivity)
      _ = _ := by ring
  have HF : ∀ j,0≤f j := by intro j;unfold f X;positivity
  have HS := Summable.of_nonneg_of_le HF Hbound (Hr.1.mul_left B)
  refine ⟨HS,(HS.tsum_le_tsum Hbound (Hr.1.mul_left B)).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left Hr.2 hB.le

#print axioms sampling_bound
end HilbertSamplingBound
