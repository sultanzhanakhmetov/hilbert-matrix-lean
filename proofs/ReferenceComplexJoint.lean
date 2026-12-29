import DoubleSeriesComplex
import ReferenceFullMomentBound

open MeasureTheory Complex
open scoped Topology
namespace ReferenceComplexJoint
open DoubleSeriesShift DoubleSeriesComplex ReferenceCoefficientRecurrence ReferenceMomentRecurrence ReferenceFullMomentBound
set_option maxHeartbeats 1000000

noncomputable def B (t q : ℝ) : Array := fun mn =>
  moment t mn.1 mn.2*(q:ℂ)^mn.1*(q:ℂ)^mn.2

theorem B_norm (t q : ℝ) (hq : |q|<1) : Summable (fun mn => ‖B t q mn‖) := by
  have H := summable_geometric_of_lt_one (abs_nonneg q) hq
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (H.mul_of_nonneg H (fun _ => by positivity) (fun _ => by positivity))
  intro mn
  unfold B
  rw [norm_mul,norm_mul,norm_pow,norm_pow,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (by positivity) (full_moment_bound t mn.1 mn.2)) (by positivity)

noncomputable def R (t q : ℝ) : Array := fun mn =>
  C t*B t q mn-(C t*(q:ℂ)^2)*shiftX (shiftY (B t q)) mn-
  (J t*(q:ℂ))*shiftX (B t q) mn-(J t*(q:ℂ))*shiftY (B t q) mn-origin mn

theorem R_zero (t q : ℝ) (mn : ℕ×ℕ) : R t q mn=0 := by
  rcases mn with ⟨m,n⟩
  cases m with
  | zero =>
    cases n with
    | zero =>
      simp [R,B,shiftX,shiftY,swap,origin,moment_zero]
    | succ n =>
      simp [R,B,shiftX,shiftY,swap,origin,pow_succ]
      have H := moment_right t n
      linear_combination (q:ℂ)^(n+1)*H
  | succ m =>
    cases n with
    | zero =>
      simp [R,B,shiftX,shiftY,swap,origin,pow_succ]
      have H := moment_left t m
      linear_combination (q:ℂ)^(m+1)*H
    | succ n =>
      simp [R,B,shiftX,shiftY,swap,origin,pow_succ]
      have H := moment_recurrence t m n
      linear_combination ((q:ℂ)^(m+1)*(q:ℂ)^(n+1))*H

noncomputable def jointDen (t q : ℝ) (z u : ℂ) :=
  C t*(1-(q:ℂ)^2*z*u)-J t*(q:ℂ)*(z+u)

/-- The coefficient recurrence and the global matrix-element bound
extend the joint generating kernel to complex parameters on the whole
open bidisk, by rescaling to the unit disk. -/
theorem joint_eval (t q : ℝ) (hq : |q|<1) (z u : ℂ) (hz : ‖z‖≤1) (hu : ‖u‖≤1) :
    EvalC (B t q) z u=(jointDen t q z u)⁻¹ := by
  let A := B t q
  have hA : Summable (fun mn => ‖A mn‖) := B_norm t q hq
  let B0 := fun mn => C t*A mn
  let B1 := fun mn => (C t*(q:ℂ)^2)*shiftX (shiftY A) mn
  let B2 := fun mn => (J t*(q:ℂ))*shiftX A mn
  let B3 := fun mn => (J t*(q:ℂ))*shiftY A mn
  have H0 : Summable (fun mn => ‖B0 mn‖) := norm_scale _ hA _
  have H1 : Summable (fun mn => ‖B1 mn‖) := norm_scale _ (shiftX_norm _ (shiftY_norm _ hA)) _
  have H2 : Summable (fun mn => ‖B2 mn‖) := norm_scale _ (shiftX_norm _ hA) _
  have H3 : Summable (fun mn => ‖B3 mn‖) := norm_scale _ (shiftY_norm _ hA) _
  have H01 := norm_sub _ _ H0 H1
  have H012 := norm_sub _ _ H01 H2
  have H0123 := norm_sub _ _ H012 H3
  have H : EvalC (R t q) z u=0 := by unfold EvalC; simp [R_zero]
  change EvalC (fun mn => B0 mn-B1 mn-B2 mn-B3 mn-origin mn) z u=0 at H
  rw [eval_subC _ _ H0123 origin_norm z u hz hu,
    eval_subC _ _ H012 H3 z u hz hu,
    eval_subC _ _ H01 H2 z u hz hu,
    eval_subC _ _ H0 H1 z u hz hu,eval_originC] at H
  unfold B0 B1 B2 B3 at H
  rw [eval_scaleC,eval_scaleC,eval_scaleC,eval_scaleC,
    eval_shiftXC _ (shiftY_norm _ hA) z u hz hu,
    eval_shiftYC _ hA z u hz hu,eval_shiftXC _ hA z u hz hu] at H
  have HH : jointDen t q z u*EvalC A z u=1 := by
    unfold jointDen
    linear_combination H
  have hden : jointDen t q z u≠0 := by intro h; rw [h,zero_mul] at HH; norm_num at HH
  change EvalC A z u=_
  rw [← one_div]
  apply (eq_div_iff hden).mpr
  rw [mul_comm]
  exact HH

#print axioms B_norm
#print axioms R_zero
#print axioms joint_eval
end ReferenceComplexJoint
