import Hilbert18PhaseSlope
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
open Set Filter
namespace Hilbert18PhaseRoots
open Hilbert18Statement Hilbert18PhaseSlope

noncomputable def phaseL (α L x : ℝ) := L*x+theta α x

theorem phaseL_deriv (α L x : ℝ) (ha : 1/2≤α) :
    HasDerivAt (phaseL α L) (L+thetaSlope α x) x := by
  simpa [phaseL] using ((hasDerivAt_id x).const_mul L).add (theta_deriv α x ha)

theorem phaseL_continuous (α L : ℝ) (ha : 1/2≤α) : Continuous (phaseL α L) :=
  Differentiable.continuous (show Differentiable ℝ (phaseL α L) from fun x => (phaseL_deriv α L x ha).differentiableAt)

theorem theta_slope_bound (α B : ℝ) (ha : 1/2≤α) :
    ∃ C≥0, ∀ x ∈ Icc 0 B, |thetaSlope α x|≤C := by
  have HC : ContinuousOn (fun x:ℝ => |thetaSlope α x|) (Icc 0 B) := (theta_slope_continuous α ha).abs.continuousOn
  obtain ⟨C,hC⟩ := (isCompact_Icc (a:= (0:ℝ)) (b:=B)).bddAbove_image HC
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro x hx
  exact (hC (mem_image_of_mem (fun y => |thetaSlope α y|) hx)).trans (le_max_left _ _)

theorem phase_lower_lipschitz (α L B C : ℝ) (ha : 1/2≤α) (hL : 2*C≤L)
    (hC : ∀ x ∈ Icc 0 B, |thetaSlope α x|≤C)
    (x y : ℝ) (hx : x ∈ Icc 0 B) (hy : y ∈ Icc 0 B) (hxy : x≤y) :
    (L/2)*(y-x) ≤ phaseL α L y-phaseL α L x := by
  apply (convex_Icc 0 B).mul_sub_le_image_sub_of_le_deriv
    (phaseL_continuous α L ha).continuousOn
    (fun x _ => (phaseL_deriv α L x ha).differentiableAt.differentiableWithinAt)
    _ x hx y hy hxy
  intro t ht
  rw [(phaseL_deriv α L t ha).deriv]
  have hh := hC t (interior_subset ht)
  linarith [(abs_le.mp hh).1]

theorem phase_strict_mono (α L B C : ℝ) (ha : 1/2≤α) (hL0 : 0<L)
    (hL : 2*C≤L) (hC : ∀ x ∈ Icc 0 B, |thetaSlope α x|≤C) :
    StrictMonoOn (phaseL α L) (Icc 0 B) := by
  intro x hx y hy hxy
  have H := phase_lower_lipschitz α L B C ha hL hC x y hx hy hxy.le
  have hh : 0<(L/2)*(y-x) := mul_pos (by positivity) (sub_pos.mpr hxy)
  linarith

theorem phase_root_unique (α L B C τ : ℝ) (ha : 1/2≤α) (hB : 0<B) (hL0 : 0<L)
    (hL : 2*C≤L) (hC : ∀ x ∈ Icc 0 B, |thetaSlope α x|≤C)
    (hτ0 : phaseL α L 0<τ) (hτB : τ<phaseL α L B) :
    ∃! x : ℝ, x ∈ Ioo 0 B ∧ phaseL α L x=τ := by
  have H := intermediate_value_Icc hB.le (phaseL_continuous α L ha).continuousOn
  obtain ⟨x,hx,he⟩ := H (show τ ∈ Icc (phaseL α L 0) (phaseL α L B) from ⟨hτ0.le,hτB.le⟩)
  have hx' : x ∈ Ioo 0 B := by
    constructor
    · exact lt_of_le_of_ne hx.1 (Ne.symm (fun hh => by rw [hh] at he; linarith))
    · exact lt_of_le_of_ne hx.2 (fun hh => by rw [hh] at he; linarith)
  refine ⟨x,⟨hx',he⟩,?_⟩
  intro y hy
  exact (phase_strict_mono α L B C ha hL0 hL hC).injOn
    ⟨hy.1.1.le,hy.1.2.le⟩ hx (hy.2.trans he.symm)

#print axioms phaseL_deriv
#print axioms phaseL_continuous
#print axioms theta_slope_bound
#print axioms phase_lower_lipschitz
#print axioms phase_strict_mono
#print axioms phase_root_unique
end Hilbert18PhaseRoots
