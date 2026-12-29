import Hilbert18PhaseRoots
open Set Filter
namespace Hilbert18PhaseGrid
open Hilbert18Statement Hilbert18PhaseSlope Hilbert18PhaseRoots

theorem phase_grid_exists (α A a0 : ℝ) (ha : 1/2≤α) (hA : 0<A) (h0 : Real.pi*A<a0) :
    ∃ L0>0, ∀ L≥L0, ∀ k : ℕ, 1≤k → (k:ℝ)≤A*L →
      ∃! x : ℝ, x ∈ Ioo 0 a0 ∧ phaseL α L x=((k:ℝ)-1/2)*Real.pi := by
  obtain ⟨C,hC,Hc⟩ := theta_slope_bound α a0 ha
  let L0:= max (2*C+1) ((|theta α a0|+1)/(a0-Real.pi*A))
  have hL0:0<L0 := lt_of_lt_of_le (by linarith : 0<2*C+1) (le_max_left _ _)
  refine ⟨L0,hL0,?_⟩
  intro L hL k hk hkL
  have hLp := hL0.trans_le hL
  have hL2 : 2*C≤L := by
    have H := (le_max_left (2*C+1) ((|theta α a0|+1)/(a0-Real.pi*A))).trans hL
    linarith
  apply phase_root_unique α L a0 C _ ha (lt_trans (mul_pos Real.pi_pos hA) h0)
    hLp hL2 Hc
  · have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
    have Hτ : 0<((k:ℝ)-1/2)*Real.pi := mul_pos (by linarith) Real.pi_pos
    have Hθ : theta α 0≤0 := by
      rw [theta_zero]; split_ifs <;> linarith [Real.pi_pos]
    simp [phaseL]
    linarith
  · have hh := (le_max_right (2*C+1) ((|theta α a0|+1)/(a0-Real.pi*A))).trans hL
    have hgap := (div_le_iff₀ (sub_pos.mpr h0)).mp hh
    have Hk := mul_le_mul_of_nonneg_right hkL Real.pi_pos.le
    have Hθ := neg_abs_le (theta α a0)
    unfold phaseL
    nlinarith only [hgap,Hk,Hθ,Real.pi_pos]

#print axioms phase_grid_exists
end Hilbert18PhaseGrid
