import HilbertPivotGeometry
import HilbertPivotColumn
open Filter Set
open scoped Topology
namespace HilbertPivotLogBounds
open HilbertPivotGeometry HilbertTailFinal
set_option maxHeartbeats 1000000

theorem ell_bounds (N:ℝ) (hN:1≤N) :
    1/(2*N)≤ell N ∧ ell N≤1/N ∧ 0≤d N ∧ d N≤ell N := by
  have hp:0<N:=by linarith
  have hQ:0<(N+1)/N:=by positivity
  have H1:=Real.one_sub_inv_le_log_of_pos hQ
  have H2:=Real.log_le_sub_one_of_pos hQ
  have E1:1-((N+1)/N)⁻¹=1/(N+1):=by field_simp;ring
  have E2:(N+1)/N-1=1/N:=by field_simp <;> ring
  rw [E1] at H1
  rw [E2] at H2
  refine ⟨(one_div_le_one_div_of_le (by positivity) (by linarith : N+1≤2*N)).trans H1,H2,(geometry_pivot N hN).1,?_⟩
  unfold ell d
  exact Real.log_le_log (by positivity) (div_le_div_of_nonneg_left (by positivity) hp (by linarith))

theorem anchor_tendsto (α:ℝ) : Tendsto (anchor α) atTop atTop := by
  have H : anchor α=fun n:ℕ=>(n:ℝ)+(α/2-1/2) := by funext n;unfold anchor HilbertActualWaveError.X;ring
  rw [H]
  exact tendsto_atTop_add_const_right atTop _ tendsto_natCast_atTop_atTop

theorem ell_tendsto (α:ℝ) : Tendsto (fun n:ℕ=>ell (anchor α n)) atTop (𝓝 0) := by
  have H: Tendsto (fun n:ℕ=>1/anchor α n) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_inv_atTop_zero.comp (anchor_tendsto α)
  apply squeeze_zero' _ _ H
  · filter_upwards [(anchor_tendsto α).eventually_ge_atTop 1] with n hn
    have H1:0≤1/(2*anchor α n):=by positivity
    exact H1.trans (ell_bounds _ hn).1
  · filter_upwards [(anchor_tendsto α).eventually_ge_atTop 1] with n hn
    exact (ell_bounds _ hn).2.1

#print axioms ell_bounds
#print axioms anchor_tendsto
#print axioms ell_tendsto
end HilbertPivotLogBounds
