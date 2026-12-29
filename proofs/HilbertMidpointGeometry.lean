import HilbertMidpointLogCells
open Filter Set
open scoped Topology
namespace HilbertMidpointGeometry
open HilbertMidpointLogCells
set_option maxHeartbeats 1000000

noncomputable def lo (N X : ℝ) := Real.log ((X-1/2)/N)
noncomputable def hi (N X : ℝ) := Real.log ((X+1/2)/N)
noncomputable def node (N X : ℝ) := Real.log (X/N)

theorem node_between (N X : ℝ) (hN : 0<N) (hX : 1≤X) :
    lo N X≤node N X ∧ node N X≤hi N X := by
  unfold lo hi node
  exact ⟨Real.log_le_log (div_pos (by linarith) hN) (div_le_div_of_nonneg_right (by linarith) hN.le),
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by linarith) hN.le)⟩

theorem geometry (N X : ℝ) (hN : 0<N) (hX : 1≤X) :
    |hi N X-lo N X-1/X|≤1/X^3 ∧
    |(hi N X+lo N X)/2-node N X|≤1/X^2 := by
  unfold lo hi node
  rw [Real.log_div (by positivity : X+1/2≠0) hN.ne',
    Real.log_div (by linarith : X-1/2≠0) hN.ne',
    Real.log_div (by positivity : X≠0) hN.ne']
  constructor
  · rw [show Real.log (X+1/2)-Real.log N-(Real.log (X-1/2)-Real.log N)-1/X=
        Real.log (X+1/2)-Real.log (X-1/2)-1/X by ring]
    exact centered_length X hX
  · rw [show ((Real.log (X+1/2)-Real.log N)+(Real.log (X-1/2)-Real.log N))/2-(Real.log X-Real.log N)=
        (Real.log (X+1/2)+Real.log (X-1/2))/2-Real.log X by ring]
    exact centered_offset X hX

theorem node_distance (N X z : ℝ) (hN : 0<N) (hX : 1≤X) (hz : z∈Icc (lo N X) (hi N X)) :
    |z-node N X|≤1/X := by
  have hXp : 0<X := by linarith
  have hXm : 0<X-1/2 := by linarith
  have H1 : hi N X-node N X≤1/(2*X) := by
    unfold hi node
    rw [← Real.log_div (by positivity) (by positivity)]
    have E : ((X+1/2)/N)/(X/N)=(X+1/2)/X := by field_simp
    rw [E]
    have H := Real.log_le_sub_one_of_pos (show 0<(X+1/2)/X by positivity)
    refine H.trans_eq ?_
    field_simp
    <;> ring
  have H2 : node N X-lo N X≤1/X := by
    unfold lo node
    rw [← Real.log_div (by positivity) (by positivity)]
    have E : (X/N)/((X-1/2)/N)=X/(X-1/2) := by field_simp
    rw [E]
    have H := Real.log_le_sub_one_of_pos (div_pos hXp hXm)
    refine H.trans ?_
    have E' : X/(X-1/2)-1=1/(2*(X-1/2)) := by
      calc
        _ = (X-(X-1/2))/(X-1/2) := by rw [sub_div,div_self hXm.ne']
        _ = _ := by rw [show X-(X-1/2)=1/2 by ring];simp only [div_eq_mul_inv,mul_inv_rev];ring
    rw [E']
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have HH : 1/(2*X)≤1/X := one_div_le_one_div_of_le hXp (by linarith)
  exact abs_le.mpr ⟨by linarith [hz.1],by linarith [hz.2]⟩

theorem width_bound (N X : ℝ) (hN : 0<N) (hX : 1≤X) :
    0≤hi N X-lo N X ∧ hi N X-lo N X≤2/X := by
  have H := node_between N X hN hX
  have H1 := node_distance N X (lo N X) hN hX ⟨le_rfl,H.1.trans H.2⟩
  have H2 := node_distance N X (hi N X) hN hX ⟨H.1.trans H.2,le_rfl⟩
  refine ⟨sub_nonneg.mpr (H.1.trans H.2),?_⟩
  rw [abs_of_nonpos (sub_nonpos.mpr H.1)] at H1
  rw [abs_of_nonneg (sub_nonneg.mpr H.2)] at H2
  rw [show 2/X=1/X+1/X by ring]
  linarith

#print axioms geometry
#print axioms node_distance
#print axioms width_bound
end HilbertMidpointGeometry
