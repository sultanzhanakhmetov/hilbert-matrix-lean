import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Tactic
open Filter Set
open scoped Topology
namespace HilbertInverseWeightAlgebra
set_option maxHeartbeats 1000000
variable {A : Type*} [NormedRing A]

/-- Uniform conjugation bound on the inverse from the clipped commutator
bound. No finite-dimensional restriction. -/
theorem inverse_conjugate (K V W J : A) (hVK : V*K=1) (hKV : K*V=1)
    (hWJ : W*J=1) (hJ : ‖J‖≤1) (M C : ℝ) (hM : 0≤M) (hC : 0≤C)
    (hV : ‖V‖≤M) (hcomm : ‖W*K-K*W‖≤C) :
    ‖W*V*J‖≤M+M^2*C := by
  have E : W*V-V*W=-(V*(W*K-K*W)*V) := by
    have H : V*(W*K-K*W)*V=V*W*K*V-V*K*W*V := by noncomm_ring
    rw [H,mul_assoc (V*W) K V,hKV,mul_one,hVK,one_mul]
    abel
  have E' : W*V*J=V+(W*V-V*W)*J := by
    calc
      _ = V*(W*J)+(W*V-V*W)*J := by noncomm_ring
      _ = _ := by rw [hWJ,mul_one]
  have HC : ‖W*V-V*W‖≤M^2*C := by
    rw [E,norm_neg]
    calc
      _ ≤ ‖V*(W*K-K*W)‖*‖V‖ := norm_mul_le _ _
      _ ≤ (‖V‖*‖W*K-K*W‖)*‖V‖ :=
        mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (M*C)*M := mul_le_mul
        (mul_le_mul hV hcomm (norm_nonneg _) hM) hV (norm_nonneg _) (by positivity)
      _ = _ := by ring
  rw [E']
  calc
    _ ≤ ‖V‖+‖(W*V-V*W)*J‖ := norm_add_le _ _
    _ ≤ M+‖W*V-V*W‖*‖J‖ := add_le_add hV (norm_mul_le _ _)
    _ ≤ _ := add_le_add_left ((mul_le_of_le_one_right (norm_nonneg _) hJ).trans HC) _

#print axioms inverse_conjugate
end HilbertInverseWeightAlgebra
