import HilbertTransfer
import HilbertAnalytic
import Mathlib.Analysis.Calculus.Deriv.CompMul

open Filter Set
open scoped Topology
namespace HilbertReciprocalSinc
open HilbertTransfer HilbertAnalytic
set_option maxHeartbeats 1000000

theorem sinc_smooth : ContDiff ℝ (⊤ : ℕ∞) Real.sinc := by
  apply contDiff_of_differentiable_iteratedDeriv
  intro m hm
  have H := sinc_iteratedDeriv_integral 1 m
  simp only [one_mul,mul_one] at H
  rw [H]
  exact fun a => (cosMoment_hasDeriv 1 m a).differentiableAt

noncomputable def recipSinc (x : ℝ) := (Real.sinc x)⁻¹

theorem recip_smoothAt (x : ℝ) (hx : |x|≤1) : ContDiffAt ℝ (⊤ : ℕ∞) recipSinc x :=
  sinc_smooth.contDiffAt.inv (by have H := sinc_ge_half hx; linarith)

theorem recip_deriv_cont (m : ℕ) : ContinuousOn (iteratedDeriv m recipSinc) (Icc (-1) 1) := by
  intro x hx
  have H := recip_smoothAt x (abs_le.mpr hx)
  have H' : ContDiffAt ℝ 0 (iteratedFDeriv ℝ m recipSinc) x := H.iteratedFDeriv_right (by rw [zero_add]; exact_mod_cast (le_top : (m:ℕ∞)≤⊤))
  rw [iteratedDeriv_eq_equiv_comp]
  exact ((ContinuousMultilinearMap.piFieldEquiv ℝ (Fin m) ℝ).symm.continuous.continuousAt.comp H'.continuousAt).continuousWithinAt

theorem recip_deriv_bound (m : ℕ) : ∃ C : ℝ, 0≤C ∧ ∀ x, |x|≤1 → |iteratedDeriv m recipSinc x|≤C := by
  have HH : ContinuousOn (fun x => |iteratedDeriv m recipSinc x|) (Icc (-1) 1) :=
    continuous_abs.comp_continuousOn (recip_deriv_cont m)
  obtain ⟨C,hC⟩ := isCompact_Icc.bddAbove_image HH
  refine ⟨max C 0,le_max_right _ _,fun x hx => ?_⟩
  exact (hC (Set.mem_image_of_mem _ (abs_le.mp hx))).trans (le_max_left _ _)

theorem iterated_scale (f : ℝ→ℝ) (h : ℝ) (m : ℕ) (a : ℝ) :
    iteratedDeriv m (fun z => f (z*h)) a=h^m*iteratedDeriv m f (a*h) := by
  induction m generalizing a with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ,show iteratedDeriv m (fun z => f (z*h))=(fun z => h^m*iteratedDeriv m f (z*h)) from funext ih]
    rw [deriv_const_mul_field]
    have E : (fun z => iteratedDeriv m f (z*h)) = (fun z => iteratedDeriv m f (h*z)) := by funext z; rw [mul_comm]
    rw [E,deriv_comp_mul_left,smul_eq_mul,← iteratedDeriv_succ,pow_succ,mul_comm h a]
    ring

theorem scaled_recip_deriv_bound (m : ℕ) : ∃ C : ℝ, 0≤C ∧ ∀ h a : ℝ, |a*h|≤1 →
    |iteratedDeriv m (fun z => recipSinc (z*h)) a|≤C*|h|^m := by
  obtain ⟨C,hC,H⟩ := recip_deriv_bound m
  refine ⟨C,hC,fun h a ha => ?_⟩
  rw [iterated_scale, abs_mul,abs_pow]
  calc
    _ ≤ |h|^m*C := mul_le_mul_of_nonneg_left (H _ ha) (by positivity)
    _ = _ := by ring

#print axioms sinc_smooth
#print axioms recip_deriv_bound
#print axioms iterated_scale
#print axioms scaled_recip_deriv_bound
end HilbertReciprocalSinc
