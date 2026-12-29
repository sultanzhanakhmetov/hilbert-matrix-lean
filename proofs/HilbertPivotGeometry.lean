import HilbertMidpointLogCells
import HilbertMidpointGeometry
open Filter Set
open scoped Topology
namespace HilbertPivotGeometry
open HilbertMidpointLogCells HilbertMidpointGeometry
set_option maxHeartbeats 1000000
noncomputable def ell (N:ℝ):=Real.log ((N+1)/N)
noncomputable def d (N:ℝ):=Real.log ((N+1)/(N+1/2))
noncomputable def w (N:ℝ):=1/(N+1/2)

theorem geometry_pivot (N:ℝ) (hN:1≤N) :
    0≤d N ∧ d N≤1 ∧ |w N-ell N|≤1/N^3 ∧ |d N-ell N/2|≤1/N^2 := by
  have hp:0<N:=by linarith
  have hX:1≤N+1/2:=by linarith
  have hXp:0<N+1/2:=by linarith
  have Hgeo:=geometry N (N+1/2) hp hX
  have E1 : hi N (N+1/2)=ell N := by unfold hi ell;congr 2;ring
  have E2 : lo N (N+1/2)=0 := by unfold lo;rw [show N+1/2-1/2=N by ring,div_self hp.ne',Real.log_one]
  have E3 : hi N (N+1/2)-node N (N+1/2)=d N := by
    unfold hi node d
    rw [show N+1/2+1/2=N+1 by ring,Real.log_div (by positivity) hp.ne',Real.log_div hXp.ne' hp.ne',
      Real.log_div (by positivity) hXp.ne']
    ring
  have HB:=node_between N (N+1/2) hp hX
  have hd : 0≤d N := by rw [← E3];linarith [HB.2]
  have hdist:=node_distance N (N+1/2) (hi N (N+1/2)) hp hX ⟨HB.1.trans HB.2,le_rfl⟩
  rw [E3,abs_of_nonneg hd] at hdist
  have hsmall : d N≤1 := hdist.trans (by simpa using one_div_le_one_div_of_le (by norm_num : 0<(1:ℝ)) hX)
  refine ⟨hd,hsmall,?_,?_⟩
  · have H:=Hgeo.1
    rw [E1,E2,sub_zero] at H
    unfold w
    rw [abs_sub_comm]
    exact H.trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hp.le (by linarith) 3))
  · have H:=Hgeo.2
    rw [E1,E2,add_zero] at H
    have E : d N-ell N/2=ell N/2-node N (N+1/2) := by rw [← E3,E1];ring
    rw [E]
    exact H.trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hp.le (by linarith) 2))

#print axioms geometry_pivot
end HilbertPivotGeometry
