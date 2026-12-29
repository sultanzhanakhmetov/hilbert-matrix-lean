import DualHahnCore
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-!
Reduction of scalar continuous dual Hahn moments to the classical
three-parameter Gamma integral. The Gamma integral's analytic evaluation
is deliberately an explicit hypothesis, not a proof or a new axiom.
-/
open MeasureTheory Finset
open scoped BigOperators
namespace DualHahnGamma

/-- All finite Gamma shifts in squared modulus, uniformly in the real
spectral variable x. -/
theorem complex_gamma_shift_sq (a x : ℝ) (ha : 0<a) (k : ℕ) :
    ‖Complex.Gamma (((a+(k:ℝ)):ℂ)+(x:ℂ)*Complex.I)‖^2 =
      (∏ m ∈ range k, ((a+(m:ℝ))^2+x^2)) *
        ‖Complex.Gamma ((a:ℂ)+(x:ℂ)*Complex.I)‖^2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hn : (((a+(k:ℝ)):ℂ)+(x:ℂ)*Complex.I) ≠ 0 := by
      intro hz
      have hr := congrArg Complex.re hz
      simp at hr
      linarith [show 0 ≤ (k:ℝ) by positivity]
    have hq : ‖(((a+(k:ℝ)):ℂ)+(x:ℂ)*Complex.I)‖^2 = (a+(k:ℝ))^2+x^2 := by
      rw [Complex.sq_norm,Complex.normSq_apply]
      simp [pow_two]
    rw [show (((a+((k+1:ℕ):ℝ)):ℂ)+(x:ℂ)*Complex.I) =
        (((a+(k:ℝ)):ℂ)+(x:ℂ)*Complex.I)+1 by push_cast; ring,
      Complex.Gamma_add_one _ hn, norm_mul, mul_pow, hq, ih, prod_range_succ]
    ring

/-- Real Gamma shift written with a rising product. -/
theorem real_gamma_shift (a : ℝ) (ha : 0<a) (k : ℕ) :
    Real.Gamma (a+(k:ℝ)) = (∏ m ∈ range k, (a+(m:ℝ)))*Real.Gamma a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show a+((k+1:ℕ):ℝ) = (a+(k:ℝ))+1 by push_cast; ring,
      Real.Gamma_add_one (ne_of_gt (by positivity)), ih, prod_range_succ]
    ring

/-- Standard unnormalized continuous dual Hahn weight. -/
noncomputable def weight (p b c x : ℝ) : ℝ :=
  (‖Complex.Gamma ((p:ℂ)+(x:ℂ)*Complex.I)‖^2 *
   ‖Complex.Gamma ((b:ℂ)+(x:ℂ)*Complex.I)‖^2 *
   ‖Complex.Gamma ((c:ℂ)+(x:ℂ)*Complex.I)‖^2) /
    ‖Complex.Gamma ((2*x:ℝ)*Complex.I)‖^2

/-- Shifting the first Gamma parameter multiplies the weight by the
unnormalized Newton basis. -/
theorem weight_shift (p b c x : ℝ) (hp : 0<p) (k : ℕ) :
    weight (p+(k:ℝ)) b c x =
      (∏ m ∈ range k, ((p+(m:ℝ))^2+x^2))*weight p b c x := by
  unfold weight
  push_cast
  have H := complex_gamma_shift_sq p x hp k
  push_cast at H
  rw [H]
  ring

noncomputable def density (α x : ℝ) : ℝ :=
  weight (1/2) (α-1/2) (1/2) x /
    (2*Real.pi*(Real.Gamma α)^2)

noncomputable def mass (p b c : ℝ) : ℝ :=
  ∫ x in Set.Ioi (0:ℝ), weight p b c x

/-- The proposed normalized basis moments reduce exactly to a single
shifted Gamma integral. This identity is valid independently of its value. -/
theorem basis_moment_mass (α : ℝ) (hα : 1/2≤α) (k : ℕ) :
    (∫ x in Set.Ioi (0:ℝ), DualHahnCore.basis α (x^2) k*density α x) =
      mass (1/2+k) (α-1/2) (1/2) /
        ((k.factorial:ℝ)*(∏ m ∈ range k, (α+(m:ℝ)))*(2*Real.pi*(Real.Gamma α)^2)) := by
  have ha : 0<α := by linarith
  have h : (fun x : ℝ => DualHahnCore.basis α (x^2) k*density α x) =
      (fun x : ℝ => weight (1/2+k) (α-1/2) (1/2) x /
        ((k.factorial:ℝ)*(∏ m ∈ range k, (α+(m:ℝ)))*(2*Real.pi*(Real.Gamma α)^2))) := by
    funext x
    rw [DualHahnCore.basis_product α (x^2) ha k, density, weight_shift (1/2) _ _ _ (by norm_num) k]
    have hp : (∏ m ∈ range k, (x^2+((m:ℝ)+1/2)^2)) =
      ∏ m ∈ range k, ((1/2+(m:ℝ))^2+x^2) := by
      apply prod_congr rfl
      intro m hm
      ring
    rw [hp]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  rw [h,integral_div,mass]

/-- If the classical three-Gamma integral is supplied at the shifted
parameters, its right-hand side gives the normalized moment exactly.
This local implication isolates the integral evaluation from the algebra. -/
theorem basis_moment_of_mass (α : ℝ) (hα : 1/2≤α) (k : ℕ)
    (hm : mass (1/2+k) (α-1/2) (1/2) =
      2*Real.pi*Real.Gamma (1+(k:ℝ))*Real.Gamma (α+(k:ℝ))*Real.Gamma α) :
    (∫ x in Set.Ioi (0:ℝ), DualHahnCore.basis α (x^2) k*density α x) = 1 := by
  have ha : 0<α := by linarith
  rw [basis_moment_mass α hα k, hm, real_gamma_shift α ha k,
      show 1+(k:ℝ) = (k:ℝ)+1 by ring, Real.Gamma_nat_eq_factorial]
  have hp : (∏ m ∈ range k, (α+(m:ℝ))) ≠ 0 :=
    ne_of_gt (prod_pos (fun m hm => by positivity))
  have hg : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hf : (k.factorial:ℝ) ≠ 0 := by positivity
  field_simp [hp,hg,hf,Real.pi_ne_zero]
  <;> ring

#print axioms complex_gamma_shift_sq
#print axioms real_gamma_shift
#print axioms weight_shift
#print axioms basis_moment_mass
#print axioms basis_moment_of_mass
end DualHahnGamma
