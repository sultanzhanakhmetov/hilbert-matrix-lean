import Hilbert18PhaseGrid
import HilbertPivotLogBounds
open Filter Set
open scoped Topology
namespace Hilbert18PhaseGridNat
open Hilbert18PhaseGrid Hilbert18PhaseRoots Hilbert18Statement

theorem phase_grid_eventual (α A a0 : ℝ) (ha : 1/2≤α) (hA : 0<A) (h0 : Real.pi*A<a0) :
    ∀ᶠ n:ℕ in atTop, ∀ k:ℕ, 1≤k → k≤⌊A*Real.log ((n:ℝ)+(α-1)/2)⌋₊ →
    ∃! x:ℝ, x ∈ Ioo 0 a0 ∧ phase α n x=((k:ℝ)-1/2)*Real.pi := by
  obtain ⟨L0,hL0,H⟩ := phase_grid_exists α A a0 ha hA h0
  have Hl : Tendsto (fun n:ℕ=>Real.log ((n:ℝ)+(α-1)/2)) atTop atTop := by
    exact Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right atTop _ tendsto_natCast_atTop_atTop)
  filter_upwards [Hl.eventually_ge_atTop L0] with n hn
  intro k hk hkL
  have hlog : 0≤Real.log ((n:ℝ)+(α-1)/2) := hL0.le.trans hn
  have hk' : (k:ℝ)≤A*Real.log ((n:ℝ)+(α-1)/2) :=
    (Nat.le_floor_iff (mul_nonneg hA.le hlog)).mp hkL
  exact H _ hn k hk hk'

#print axioms phase_grid_eventual
end Hilbert18PhaseGridNat
