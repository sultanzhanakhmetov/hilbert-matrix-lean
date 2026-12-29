import HilbertAmplitudeDerivatives
open Filter Set Finset Complex
open scoped Topology
namespace HilbertAmplitudeCommon
open HilbertAmplitudeDerivatives HilbertReflectedPole
set_option maxHeartbeats 1000000

theorem common_bound (f : ℝ→ℂ) (c : ℝ) (m : ℕ)
    (H : ∀ j : ℕ, ∃ C>0,∀ x:ℝ,‖iteratedDeriv j f x‖≤C*Real.exp (-c*|x|)) :
    ∃ D>0,∀ x:ℝ,∀ j≤m,‖iteratedDeriv j f x‖≤D*Real.exp (-c*|x|) := by
  choose C hC HC using H
  let D := 1+∑ j∈range (m+1),C j
  refine ⟨D,by dsimp [D]; linarith [Finset.sum_nonneg (s:=range (m+1)) (fun j _=>(hC j).le)],?_⟩
  intro x j hj
  have HH : C j≤∑ k∈range (m+1),C k :=
    single_le_sum (fun k _=>(hC k).le) (mem_range.mpr (by omega))
  exact (HC j x).trans (mul_le_mul_of_nonneg_right (show C j≤D by dsimp [D];linarith) (Real.exp_pos _).le)

theorem Wc_common (a : ℝ) :
    ∃ D>0,∀ x:ℝ,∀ j≤5, ‖iteratedDeriv j (fun x:ℝ=>Wc a (x:ℂ)) x‖≤D*Real.exp (-(Real.pi/2)*|x|) :=
  common_bound _ _ 5 (Wc_derivatives a)

theorem reflected_common (a b : ℝ) (hb : 0≤b) :
    ∃ D>0,∀ x:ℝ,∀ j≤5, ‖iteratedDeriv j (fun x:ℝ=>reflected a b (x:ℂ)) x‖≤D*Real.exp (-(Real.pi/2)*|x|) :=
  common_bound _ _ 5 (reflected_derivatives a b hb)

#print axioms Wc_common
#print axioms reflected_common
end HilbertAmplitudeCommon
