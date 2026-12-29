import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic

/-!
Verified auxiliary estimates toward §§4–5 of Sultan Zhanakhmetov's
Hilbert determinant paper, Hexagon 2612.09139v1.
These establish uniform small-frequency bounds, logarithmic mesh estimates,
and perturbative inequalities. The full operator-kernel estimates
and spectral reduction are treated in separate modules.
-/
open scoped BigOperators
namespace HilbertAnalytic

private theorem abs_sub_bound (x y : ℝ) : |x-y| ≤ |x|+|y| := by
  simpa [sub_eq_add_neg] using abs_add_le x (-y)

/-- Uniform lower bound for the removable sinc function, including frequency 0. -/
theorem sinc_ge_half {x : ℝ} (hx : |x| ≤ 1) :
    (1/2 : ℝ) ≤ Real.sinc x := by
  -- use positive |x| instead of a sign-dependent denominator
  have he : Real.sinc x = Real.sinc |x| := by
    rcases le_total 0 x with hp | hn
    · rw [abs_of_nonneg hp]
    · rw [abs_of_nonpos hn, Real.sinc_neg]
  rw [he]
  by_cases h : |x| = 0
  · norm_num [h]
  have hp : 0 < |x| := lt_of_le_of_ne (abs_nonneg x) (Ne.symm h)
  rw [Real.sinc_of_ne_zero h]
  apply (le_div_iff₀ hp).2
  have H := Real.sin_gt_sub_cube hp hx
  have hsq : |x|^2 ≤ 1 := by nlinarith [abs_nonneg x]
  nlinarith [mul_nonneg (abs_nonneg x) (sub_nonneg.mpr hsq)]

/-- The regularized divided sine is bounded by the logarithmic length;
its lower bound is uniform even at a=0. -/
theorem divided_sine_uniform (a L : ℝ) (hL : 0 ≤ L) (ha : |a*L| ≤ 1) :
    L/2 ≤ L * Real.sinc (a*L) ∧ L * Real.sinc (a*L) ≤ L := by
  constructor
  · simpa [div_eq_mul_inv, mul_comm] using mul_le_mul_of_nonneg_left (sinc_ge_half ha) hL
  · simpa using mul_le_mul_of_nonneg_left (Real.sinc_le_one (a*L)) hL

theorem divided_sine_eq (a L : ℝ) (ha : a ≠ 0) :
    L * Real.sinc (a*L) = Real.sin (a*L)/a := by
  by_cases hL : L = 0
  · simp [hL]
  rw [Real.sinc_of_ne_zero (mul_ne_zero ha hL)]
  field_simp

/-- Quantitative form of the near-zero limit, used to avoid any inverse
power of a in the elementary sinc bound. -/
theorem sinc_error {x : ℝ} (hx : |x| ≤ 1) :
    |Real.sinc x - 1| ≤ |x|^2 := by
  by_cases h : x = 0
  · simp [h]
  have ha : 0 < |x| := abs_pos.mpr h
  rw [Real.sinc_of_ne_zero h, show Real.sin x / x - 1 = (Real.sin x-x)/x by field_simp, abs_div]
  apply (div_le_iff₀ ha).2
  calc
    |Real.sin x - x| = |(Real.sin x - (x-x^3/6)) + (-x^3/6)| := by ring_nf
    _ ≤ |Real.sin x - (x-x^3/6)| + |-x^3/6| := abs_add_le _ _
    _ ≤ |x|^4 * (5/96) + |x|^3 / 6 := by
      rw [abs_div, abs_neg, abs_pow]
      norm_num
      exact Real.sin_bound hx
    _ ≤ |x|^2 * |x| := by
      have hc : |x|^4 ≤ |x|^3 := by
        simpa [pow_succ] using mul_le_of_le_one_right (pow_nonneg (abs_nonneg x) 3) hx
      nlinarith [pow_nonneg (abs_nonneg x) 3]

/-- A second-order Taylor bound for log(1+x), with a third-order remainder.
Valid throughout |x|≤1/2, rather than just pointwise at x=0. -/
theorem log_one_add_quadratic (x : ℝ) (hx : |x| ≤ 1/2) :
    |Real.log (1+x) - x + x^2/2| ≤ 2*|x|^3 := by
  have hh : |(-x)| < 1 := by rw [abs_neg]; linarith
  have h := Real.abs_log_sub_add_sum_range_le hh 2
  norm_num [Finset.sum_range_succ] at h
  have hden : 0 < 1 - |x| := by linarith
  calc
    |Real.log (1+x) - x + x^2/2| =
      |-x + (-x)^2/2 + Real.log (1+x)| := by ring_nf
    _ ≤ |x|^3 / (1-|x|) := by
      simpa using h
    _ ≤ 2*|x|^3 := by
      apply (div_le_iff₀ hden).2
      nlinarith [mul_nonneg (pow_nonneg (abs_nonneg x) 3) (show 0 ≤ 1-2*|x| by linarith)]

/-- Logarithmic midpoint cell length: cancellation of the quadratic terms
leaves a cubic residual. This is the local mesh estimate in Lemma 5.1. -/
theorem log_cell_length (h : ℝ) (hp : 0 ≤ h) (hh : h ≤ 1/2) :
    |Real.log (1+h) - Real.log (1-h) - 2*h| ≤ 4*h^3 := by
  have Hpos := log_one_add_quadratic h (by rwa [abs_of_nonneg hp])
  have Hneg := log_one_add_quadratic (-h) (by rw [abs_neg, abs_of_nonneg hp]; exact hh)
  rw [abs_of_nonneg hp] at Hpos
  rw [abs_neg, abs_of_nonneg hp] at Hneg
  have H : Real.log (1+h) - Real.log (1-h) - 2*h =
      (Real.log (1+h)-h+h^2/2) - (Real.log (1+(-h))-(-h)+(-h)^2/2) := by
    rw [show 1 + (-h) = 1-h by ring]
    ring
  rw [H]
  calc
    _ ≤ |Real.log (1+h)-h+h^2/2| + |Real.log (1+(-h))-(-h)+(-h)^2/2| :=
      abs_sub_bound _ _
    _ ≤ _ := by linarith

/-- Logarithmic center displacement bounded by a quadratic error. -/
theorem log_cell_center (h : ℝ) (hp : 0 ≤ h) (hh : h ≤ 1/2) :
    |(Real.log (1+h) + Real.log (1-h))/2| ≤ 2*h^2 := by
  have Hpos := log_one_add_quadratic h (by rwa [abs_of_nonneg hp])
  have Hneg := log_one_add_quadratic (-h) (by rw [abs_neg, abs_of_nonneg hp]; exact hh)
  rw [abs_of_nonneg hp] at Hpos
  rw [abs_neg, abs_of_nonneg hp] at Hneg
  have H : Real.log (1+h) + Real.log (1-h) =
      (Real.log (1+h)-h+h^2/2)+(Real.log (1+(-h))-(-h)+(-h)^2/2)-h^2 := by
    rw [show 1 + (-h) = 1-h by ring]
    ring
  rw [abs_div, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2), div_le_iff₀ (by norm_num : (0:ℝ)<2), H]
  calc
    _ ≤ |(Real.log (1+h)-h+h^2/2)+(Real.log (1+(-h))-(-h)+(-h)^2/2)|+|h^2| :=
      abs_sub_bound _ _
    _ ≤ |Real.log (1+h)-h+h^2/2|+|Real.log (1+(-h))-(-h)+(-h)^2/2|+|h^2| :=
      add_le_add_right (abs_add_le _ _) _
    _ ≤ _ := by
      rw [abs_of_nonneg (sq_nonneg h)]
      nlinarith [mul_nonneg (sq_nonneg h) (show 0 ≤ 1/2-h by linarith)]

section NormedRing
variable {A : Type*} [NormedRing A] [NormOneClass A]

/-- Ordered (not commutative) finite product control. Applies to the
submultiplicative transfer-matrix norm in the proof of Lemma 4.1,
once that normed algebra and the local defect estimate are instantiated. -/
theorem ordered_product_error (l : List A) :
    ‖(l.map (fun x => 1+x)).prod - 1‖ ≤ Real.exp ((l.map norm).sum)-1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    let P : A := (l.map (fun x => 1+x)).prod
    let q : ℝ := (l.map norm).sum
    change ‖(1+a)*P-1‖ ≤ Real.exp (‖a‖+q)-1
    have hq : 0 ≤ q := by
      exact List.sum_nonneg (by intro x hx; obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact norm_nonneg y)
    have ih' : ‖P-1‖ ≤ Real.exp q-1 := ih
    have hnorm : ‖1+a‖ ≤ 1+‖a‖ := by simpa using norm_add_le (1:A) a
    have heq : (1+a)*P-1 = a + (1+a)*(P-1) := by noncomm_ring
    rw [heq, Real.exp_add]
    calc
      _ ≤ ‖a‖+‖(1+a)*(P-1)‖ := norm_add_le _ _
      _ ≤ ‖a‖+‖1+a‖*‖P-1‖ := add_le_add_left (norm_mul_le _ _) _
      _ ≤ ‖a‖+(1+‖a‖)*(Real.exp q-1) := by
        exact add_le_add_left (mul_le_mul hnorm ih' (norm_nonneg _) (by positivity)) _
      _ = (1+‖a‖)*Real.exp q-1 := by ring
      _ ≤ _ := by
        apply sub_le_sub_right
        exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp ‖a‖]) (Real.exp_pos q).le

/-- Inverse commutator identity (operator algebra step in §5.1). -/
theorem inverse_commutator (K V X : A) (h₁ : V*K=1) (h₂ : K*V=1) :
    X*V-V*X = -(V*(X*K-K*X)*V) := by
  have h : V*(X*K-K*X)*V = V*X*K*V-V*K*X*V := by noncomm_ring
  rw [h, mul_assoc (V*X) K V, h₂, mul_one, h₁, one_mul]
  abel

/-- Inverse commutator norm bound. No finite-dimensional restriction. -/
theorem inverse_commutator_bound (K V X : A) (h₁ : V*K=1) (h₂ : K*V=1) :
    ‖X*V-V*X‖ ≤ ‖V‖^2 * ‖X*K-K*X‖ := by
  rw [inverse_commutator K V X h₁ h₂, norm_neg]
  calc
    _ ≤ ‖V*(X*K-K*X)‖*‖V‖ := norm_mul_le _ _
    _ ≤ ‖V‖*‖X*K-K*X‖*‖V‖ :=
      mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ = _ := by ring
end NormedRing

#print axioms sinc_ge_half
#print axioms divided_sine_uniform
#print axioms sinc_error
#print axioms log_one_add_quadratic
#print axioms log_cell_length
#print axioms log_cell_center
#print axioms ordered_product_error
#print axioms inverse_commutator_bound


/-- Exact divided-sine subtraction identity, including a=0. -/
theorem divided_sine_subtraction (a L h : ℝ) :
    Real.cos (a*(L+h)) * (L*Real.sinc (a*L)) -
      ((L+h)*Real.sinc (a*(L+h))) * Real.cos (a*L) =
      -(h*Real.sinc (a*h)) := by
  by_cases ha : a=0
  · subst a
    simp
  rw [divided_sine_eq a L ha, divided_sine_eq a (L+h) ha, divided_sine_eq a h ha]
  have hh : a*h = a*(L+h)-a*L := by ring
  rw [hh, Real.sin_sub]
  ring

/-- Exact determinant of the two-row regularized transfer basis in §4.1,
after scaling the rows by the inverse square-root weights. -/
theorem transfer_det (a L h X : ℝ) (hX : 0 < X) :
    ((Real.cos (a*(L+h)))/Real.sqrt (X+1)) *
      ((L*Real.sinc (a*L))/Real.sqrt X) -
    (((L+h)*Real.sinc (a*(L+h)))/Real.sqrt (X+1)) *
      (Real.cos (a*L)/Real.sqrt X) =
      -(h*Real.sinc (a*h))/Real.sqrt (X*(X+1)) := by
  rw [Real.sqrt_mul hX.le]
  have hp : Real.sqrt X ≠ 0 := (Real.sqrt_pos.2 hX).ne'
  have hq : Real.sqrt (X+1) ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
  field_simp [hp,hq]
  linear_combination divided_sine_subtraction a L h

/-- Bounds for the logarithmic step. These are uniform for X≥1. -/
theorem log_step_bounds (X : ℝ) (hX : 1 ≤ X) :
    1/(X+1) ≤ Real.log (1+1/X) ∧ Real.log (1+1/X) ≤ 1/X := by
  have hp : 0 < X := by linarith
  have hy : 0 < 1+1/X := by positivity
  constructor
  · have H := Real.one_sub_inv_le_log_of_pos hy
    have he : 1-(1+1/X)⁻¹ = 1/(X+1) := by
      field_simp [hp.ne', (show X+1 ≠ 0 by positivity)]
      <;> ring
    rwa [he] at H
  · have H := Real.log_le_sub_one_of_pos hy
    linarith

/-- The determinant remains bounded below at zero frequency and throughout
|a log(1+1/X)|≤1. This is the scalar nondegeneracy estimate in Lemma 4.1. -/
theorem transfer_det_size (a L X : ℝ) (hX : 1 ≤ X)
    (ha : |a*Real.log (1+1/X)| ≤ 1) :
    let h := Real.log (1+1/X)
    let d := (Real.cos (a*(L+h))/Real.sqrt (X+1)) *
      ((L*Real.sinc (a*L))/Real.sqrt X) -
      (((L+h)*Real.sinc (a*(L+h)))/Real.sqrt (X+1)) *
      (Real.cos (a*L)/Real.sqrt X)
    1/(2*(X+1)^2) ≤ |d| ∧ |d| ≤ 1/X^2 := by
  let h := Real.log (1+1/X)
  have xp : 0 < X := by linarith
  have x1p : 0 < X+1 := by linarith
  have hlow := (log_step_bounds X hX).1
  have hhigh := (log_step_bounds X hX).2
  have hp : 0 < h := lt_of_lt_of_le (by positivity : 0 < 1/(X+1)) hlow
  have hb := divided_sine_uniform a h hp.le ha
  have hh : 0 ≤ h*Real.sinc (a*h) := le_trans (by positivity : 0 ≤ h/2) hb.1
  let S := Real.sqrt (X*(X+1))
  have hS : 0 < S := Real.sqrt_pos.2 (mul_pos xp x1p)
  have hSX : X ≤ S := by
    dsimp [S]
    calc
      X = Real.sqrt (X^2) := (Real.sqrt_sq xp.le).symm
      _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith)
  have hS1 : S ≤ X+1 := by
    dsimp [S]
    calc
      _ ≤ Real.sqrt ((X+1)^2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = _ := Real.sqrt_sq x1p.le
  change 1/(2*(X+1)^2) ≤ |(Real.cos (a*(L+h))/Real.sqrt (X+1)) *
      ((L*Real.sinc (a*L))/Real.sqrt X) -
      (((L+h)*Real.sinc (a*(L+h)))/Real.sqrt (X+1)) * (Real.cos (a*L)/Real.sqrt X)| ∧
      |(Real.cos (a*(L+h))/Real.sqrt (X+1)) * ((L*Real.sinc (a*L))/Real.sqrt X) -
      (((L+h)*Real.sinc (a*(L+h)))/Real.sqrt (X+1)) * (Real.cos (a*L)/Real.sqrt X)| ≤ 1/X^2
  rw [transfer_det a L h X xp, abs_div, abs_neg, abs_of_nonneg hh, abs_of_pos hS]
  constructor
  · calc
      _ = (1/(X+1)/2)/(X+1) := by field_simp
      _ ≤ (h/2)/(X+1) := div_le_div_of_nonneg_right (by linarith [hlow]) x1p.le
      _ ≤ (h*Real.sinc (a*h))/(X+1) := div_le_div_of_nonneg_right hb.1 x1p.le
      _ ≤ _ := div_le_div_of_nonneg_left hh hS hS1
  · calc
      _ ≤ h/S := div_le_div_of_nonneg_right hb.2 hS.le
      _ ≤ (1/X)/S := div_le_div_of_nonneg_right hhigh hS.le
      _ ≤ (1/X)/X := div_le_div_of_nonneg_left (by positivity) xp hSX
      _ = _ := by ring

#print axioms divided_sine_subtraction
#print axioms transfer_det
#print axioms log_step_bounds
#print axioms transfer_det_size


/-- Centering the original recurrence coefficients at X=j+α/2. -/
theorem centered_coefficients (j α : ℝ) :
    let X := j+α/2
    let σ := (α-1)/2
    (j+1)*(j+α) = (X+1/2)^2-σ^2 ∧
      j*(j+α-1) = (X-1/2)^2-σ^2 := by
  dsimp
  constructor <;> ring

/-- Exact centered Taylor residual from the recurrence in (2.3) and in
Lemma 4.1. The two cubic Taylor formulas are explicit inputs. The
linear derivative term cancels exactly, not just asymptotically. -/
theorem centered_residual_identity (X σ : ℝ) (u up um d1 d2 d3 ep em : ℂ)
    (hp : up = u+d1+d2/2+d3/6+ep)
    (hm : um = u-d1+d2/2-d3/6+em) :
    let dp : ℝ := (X+1/2)^2-σ^2
    let dm : ℝ := (X-1/2)^2-σ^2
    (dp:ℂ)*(u-up)+(dm:ℂ)*(u-um)+(X^2:ℝ)*d2+(2*X:ℝ)*d1 =
      -((1/4-σ^2:ℝ):ℂ)*d2-(X/3:ℝ)*d3-(dp:ℂ)*ep-(dm:ℂ)*em := by
  dsimp
  subst up
  subst um
  push_cast
  ring

set_option maxHeartbeats 800000 in
/-- The exact cancellation yields a quantitative bound on the local
discrete-to-differential defect. This holds for arbitrary complex-valued
Taylor data when X≥1 and |σ|≤X-1. -/
theorem centered_residual_bound (X σ : ℝ) (hX : 1 ≤ X) (hσ : |σ| ≤ X-1)
    (u up um d1 d2 d3 ep em : ℂ)
    (hp : up = u+d1+d2/2+d3/6+ep)
    (hm : um = u-d1+d2/2-d3/6+em) :
    let dp : ℝ := (X+1/2)^2-σ^2
    let dm : ℝ := (X-1/2)^2-σ^2
    ‖(dp:ℂ)*(u-up)+(dm:ℂ)*(u-um)+(X^2:ℝ)*d2+(2*X:ℝ)*d1‖ ≤
      (1/4+σ^2)*‖d2‖+(X/3)*‖d3‖+3*X^2*(‖ep‖+‖em‖) := by
  dsimp
  rw [centered_residual_identity X σ u up um d1 d2 d3 ep em hp hm]
  let dp := (X+1/2)^2-σ^2
  let dm := (X-1/2)^2-σ^2
  have hs : σ^2 ≤ (X-1)^2 := by
    rw [← sq_abs σ]
    exact pow_le_pow_left₀ (abs_nonneg σ) hσ 2
  have hdpp : 0 ≤ dp := by dsimp [dp]; nlinarith
  have hdmp : 0 ≤ dm := by dsimp [dm]; nlinarith
  have hdp : dp ≤ 3*X^2 := by dsimp [dp]; nlinarith [sq_nonneg σ]
  have hdm : dm ≤ 3*X^2 := by dsimp [dm]; nlinarith [sq_nonneg σ]
  have hc : |(1/4-σ^2:ℝ)| ≤ 1/4+σ^2 := by
    calc
      _ ≤ |(1/4:ℝ)| + |σ^2| := abs_sub_bound _ _
      _ = _ := by rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/4), abs_of_nonneg (sq_nonneg σ)]
  have hx : 0 ≤ X/3 := by linarith
  change ‖-((1/4-σ^2:ℝ):ℂ)*d2-(X/3:ℝ)*d3-(dp:ℂ)*ep-(dm:ℂ)*em‖ ≤ _
  calc
    _ ≤ ‖-((1/4-σ^2:ℝ):ℂ)*d2-(X/3:ℝ)*d3-(dp:ℂ)*ep‖+‖(dm:ℂ)*em‖ := norm_sub_le _ _
    _ ≤ (‖-((1/4-σ^2:ℝ):ℂ)*d2-(X/3:ℝ)*d3‖+‖(dp:ℂ)*ep‖)+‖(dm:ℂ)*em‖ :=
      add_le_add_right (norm_sub_le _ _) _
    _ ≤ ‖-((1/4-σ^2:ℝ):ℂ)*d2‖+‖(X/3:ℝ)*d3‖+‖(dp:ℂ)*ep‖+‖(dm:ℂ)*em‖ := by
      gcongr
      exact norm_sub_le _ _
    _ ≤ _ := by
      simp only [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hdpp, abs_of_nonneg hdmp, abs_of_nonneg hx]
      nlinarith [mul_le_mul_of_nonneg_right hc (norm_nonneg d2),
        mul_le_mul_of_nonneg_right hdp (norm_nonneg ep),
        mul_le_mul_of_nonneg_right hdm (norm_nonneg em)]

#print axioms centered_coefficients
#print axioms centered_residual_identity
#print axioms centered_residual_bound


/-- Quantitative scalar log cancellation in §5.1. If the Schur complement
has the expansion 1+rℓ+(r²/2)ℓ²+e with a cubic error, its logarithm has no
quadratic term. The operator statement producing that expansion is separate. -/
theorem schur_log_cancellation (r ℓ e C : ℝ)
    (hl : 0 ≤ ℓ) (hl1 : ℓ ≤ 1) (hC : 0 ≤ C) (he : |e| ≤ C*ℓ^3)
    (hsmall : |r*ℓ+(r*ℓ)^2/2+e| ≤ 1/2) :
    let B := |r|+r^2/2+C
    |Real.log (1+r*ℓ+(r*ℓ)^2/2+e)-r*ℓ| ≤
      (C+(r^2/2+C)*(B+|r|)/2+2*B^3)*ℓ^3 := by
  let w := r*ℓ
  let δ := w+w^2/2+e
  let B := |r|+r^2/2+C
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hW : |w| ≤ |r| *ℓ := by dsimp [w]; rw [abs_mul, abs_of_nonneg hl]
  have hp2 : ℓ^2 ≤ ℓ := by nlinarith [mul_nonneg hl (sub_nonneg.mpr hl1)]
  have hp3 : ℓ^3 ≤ ℓ^2 := by nlinarith [mul_nonneg (sq_nonneg ℓ) (sub_nonneg.mpr hl1)]
  have hΔ : |δ-w| ≤ (r^2/2+C)*ℓ^2 := by
    dsimp [δ]
    rw [show w+w^2/2+e-w = w^2/2+e by ring]
    calc
      _ ≤ |w^2/2|+|e| := abs_add_le _ _
      _ ≤ w^2/2+C*ℓ^3 := by rw [abs_of_nonneg (by positivity : 0 ≤ w^2/2)]; exact add_le_add_left he _
      _ ≤ _ := by dsimp [w]; nlinarith [mul_le_mul_of_nonneg_left hp3 hC]
  have hd : |δ| ≤ B*ℓ := by
    rw [show δ = (δ-w)+w by ring]
    calc
      _ ≤ |δ-w|+|w| := abs_add_le _ _
      _ ≤ (r^2/2+C)*ℓ^2 + |r| *ℓ := add_le_add hΔ hW
      _ ≤ _ := by
        dsimp [B]
        nlinarith [mul_le_mul_of_nonneg_left hp2 (by positivity : 0 ≤ r^2/2+C)]
  have hsum : |δ+w| ≤ (B+|r|)*ℓ := by
    calc
      _ ≤ |δ|+|w| := abs_add_le _ _
      _ ≤ B*ℓ+|r| *ℓ := add_le_add hd hW
      _ = _ := by ring
  have hsq : |w^2-δ^2| ≤ ((r^2/2+C)*(B+|r|))*ℓ^3 := by
    rw [show w^2-δ^2 = -(δ-w)*(δ+w) by ring, abs_mul, abs_neg]
    calc
      _ ≤ ((r^2/2+C)*ℓ^2)*((B+|r|)*ℓ) :=
        mul_le_mul hΔ hsum (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have ht := log_one_add_quadratic δ hsmall
  have hcube := pow_le_pow_left₀ (abs_nonneg δ) hd 3
  have heq : Real.log (1+δ)-w = (Real.log (1+δ)-δ+δ^2/2) + e+(w^2-δ^2)/2 := by
    dsimp [δ]
    ring
  calc
    |Real.log (1+r*ℓ+(r*ℓ)^2/2+e)-r*ℓ| = |Real.log (1+δ)-w| := by
      dsimp [δ,w]
      ring_nf
    _ ≤ _ := by
      rw [heq]
      calc
        _ ≤ |(Real.log (1+δ)-δ+δ^2/2)+e|+|(w^2-δ^2)/2| := abs_add_le _ _
        _ ≤ |Real.log (1+δ)-δ+δ^2/2|+|e|+|(w^2-δ^2)/2| :=
          add_le_add_right (abs_add_le _ _) _
        _ ≤ _ := by
          rw [abs_div, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
          dsimp [B] at *
          nlinarith [ht, hcube, he, hsq]

#print axioms schur_log_cancellation

end HilbertAnalytic
