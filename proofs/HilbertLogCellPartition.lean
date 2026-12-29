import HilbertMidpointGeometry
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
open Filter Set MeasureTheory
open scoped Topology Interval
namespace HilbertLogCellPartition
open HilbertMidpointGeometry
set_option maxHeartbeats 1000000
noncomputable def X (N : ℝ) (j : ℕ) := N+1/2+j
noncomputable def edge (N : ℝ) (j : ℕ) := Real.log ((N+j)/N)
noncomputable def t (N : ℝ) (j : ℕ) := node N (X N j)

theorem edge_lo (N : ℝ) (j : ℕ) : lo N (X N j)=edge N j := by
  unfold lo X edge
  congr 2
  ring

theorem edge_hi (N : ℝ) (j : ℕ) : hi N (X N j)=edge N (j+1) := by
  unfold hi X edge
  push_cast
  congr 2
  ring

theorem edge_strict (N : ℝ) (hN : 0<N) : StrictMono (edge N) := by
  intro i j hij
  unfold edge
  apply Real.log_lt_log (by positivity)
  apply div_lt_div_of_pos_right _ hN
  exact add_lt_add_left (by exact_mod_cast hij) _

theorem edge_zero (N : ℝ) (hN : 0<N) : edge N 0=0 := by simp [edge,hN.ne']

theorem edge_unbounded (N : ℝ) (hN : 0<N) (z : ℝ) : ∃ j, z<edge N j := by
  obtain ⟨j,hj⟩:=exists_nat_gt (N*Real.exp z)
  refine ⟨j,?_⟩
  unfold edge
  rw [Real.lt_log_iff_exp_lt (by positivity)]
  apply (lt_div_iff₀ hN).mpr
  linarith

theorem cells_disjoint (N : ℝ) (hN : 0<N) :
    Pairwise (fun i j : ℕ => Disjoint (Ioc (edge N i) (edge N (i+1))) (Ioc (edge N j) (edge N (j+1)))) := by
  intro i j hij
  rcases lt_or_gt_of_ne hij with h|h
  · apply Set.disjoint_left.mpr
    intro z hi hj
    exact (not_lt_of_ge (hi.2.trans ((edge_strict N hN).monotone (Nat.succ_le_of_lt h)))) hj.1
  · apply Set.disjoint_left.mpr
    intro z hi hj
    exact (not_lt_of_ge (hj.2.trans ((edge_strict N hN).monotone (Nat.succ_le_of_lt h)))) hi.1

theorem cells_cover (N : ℝ) (hN : 0<N) :
    (⋃ j : ℕ,Ioc (edge N j) (edge N (j+1)))=Ioi 0 := by
  ext z
  constructor
  · intro hz
    obtain ⟨j,hj⟩:=mem_iUnion.mp hz
    exact (edge_zero N hN ▸ (edge_strict N hN).monotone (Nat.zero_le j)).trans_lt hj.1
  · intro hz
    have H : ∃ j : ℕ,z≤edge N j := by obtain ⟨j,hj⟩:=edge_unbounded N hN z;exact ⟨j,hj.le⟩
    let j:=Nat.find H
    have hj : z≤edge N j := Nat.find_spec H
    have h0 : j≠0 := by intro h;rw [h,edge_zero N hN] at hj;exact not_le_of_gt hz hj
    obtain ⟨i,hi⟩:=Nat.exists_eq_succ_of_ne_zero h0
    apply mem_iUnion.mpr
    refine ⟨i,?_⟩
    constructor
    · exact lt_of_not_ge (Nat.find_min H (by change i<j;rw [hi];omega))
    · simpa [hi,Nat.succ_eq_add_one] using hj

theorem node_nonneg (N : ℝ) (hN : 0<N) (j : ℕ) : 0≤t N j := by
  unfold t node X
  apply Real.log_nonneg
  apply (le_div_iff₀ hN).mpr
  simp
  linarith [Nat.cast_nonneg (α:=ℝ) j]

theorem off_cell (N : ℝ) (hN : 1≤N) (i j : ℕ) (z : ℝ)
    (hz : z∈Icc (lo N (X N j)) (hi N (X N j))) :
    (j < i → z ≤ t N i) ∧ (i < j → t N i ≤ z) := by
  have hp : 0<N := by linarith
  have H : ∀ l : ℕ,1≤X N l := by intro l;unfold X;linarith [Nat.cast_nonneg (α:=ℝ) l]
  have B := node_between N (X N i) hp (H i)
  constructor
  · intro h
    exact hz.2.trans ((by rw [edge_hi,edge_lo];exact (edge_strict N hp).monotone (Nat.succ_le_of_lt h) : hi N (X N j)≤lo N (X N i)).trans B.1)
  · intro h
    exact B.2.trans ((by rw [edge_hi,edge_lo];exact (edge_strict N hp).monotone (Nat.succ_le_of_lt h) : hi N (X N i)≤lo N (X N j)).trans hz.1)

theorem integral_cells (N : ℝ) (hN : 0<N) (f : ℝ→ℝ) (hf : IntegrableOn f (Ioi 0)) :
    (∫ z in Ioi (0:ℝ), f z) = ∑' j : ℕ, ∫ z:ℝ in lo N (X N j)..hi N (X N j), f z := by
  rw [← cells_cover N hN] at hf ⊢
  rw [integral_iUnion (fun _=>measurableSet_Ioc) (cells_disjoint N hN) hf]
  apply tsum_congr
  intro j
  rw [edge_lo,edge_hi,intervalIntegral.integral_of_le ((edge_strict N hN).monotone (Nat.le_succ j))]

#print axioms cells_cover
#print axioms off_cell
#print axioms integral_cells
end HilbertLogCellPartition
