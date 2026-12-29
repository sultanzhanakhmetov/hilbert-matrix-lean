import HilbertAnalytic
import HilbertTransfer

/-!
Combination of the verified centered recurrence algebra with the
verified derivatives/Taylor remainders of the complex power ansatz.
This proves the zero-frequency-regular spatial residual estimate for
the complex power column, not the full C^5 transfer defect theorem.
-/
open HilbertTransfer HilbertAnalytic
namespace HilbertResidual

/-- Exact Euler differential equation for a complex power
with negative real exponent, on X>0. -/
theorem power_euler (s : ℂ) (hs : s.re < 0) (x : ℝ) (hx : 0 < x) :
    (x:ℂ)^2*iteratedDeriv 2 (fun y : ℝ => (y:ℂ)^s) x +
      2*(x:ℂ)*iteratedDeriv 1 (fun y : ℝ => (y:ℂ)^s) x =
        (s^2+s)*(x:ℂ)^s := by
  rw [cpow_iteratedDeriv s hs 2 x hx, cpow_iteratedDeriv s hs 1 x hx]
  norm_num [falling]
  have hz : (x:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have h1 : (x:ℂ)*(x:ℂ)^(s-1) = (x:ℂ)^s := by
    calc
      _ = (x:ℂ)^(1:ℂ)*(x:ℂ)^(s-1) := by rw [Complex.cpow_one]
      _ = _ := by rw [← Complex.cpow_add _ _ hz]; congr 1; ring
  have h2 : (x:ℂ)^2*(x:ℂ)^(s-2) = (x:ℂ)^s := by
    calc
      _ = (x:ℂ)^(2:ℂ)*(x:ℂ)^(s-2) := by rw [← Complex.cpow_natCast]; norm_num
      _ = _ := by rw [← Complex.cpow_add _ _ hz]; congr 1; ring
  calc
    _ = s*(s-1)*((x:ℂ)^2*(x:ℂ)^(s-2)) + 2*s*((x:ℂ)*(x:ℂ)^(s-1)) := by ring
    _ = _ := by rw [h1,h2]; ring

/-- The complex wave obeys the Euler differential equation in Lemma 4.1. -/
theorem wave_euler (a x : ℝ) (hx : 0 < x) :
    ((x:ℂ)^2)*iteratedDeriv 2 (wave a) x + 2*(x:ℂ)*iteratedDeriv 1 (wave a) x =
      -((a^2+1/4:ℝ):ℂ)*wave a x := by
  let s : ℂ := -1/2+(a:ℂ)*Complex.I
  have hs : s.re < 0 := by dsimp [s]; norm_num
  have H := power_euler s hs x hx
  change _ = -((a^2+1/4:ℝ):ℂ)*(x:ℂ)^s
  change (x:ℂ)^2*iteratedDeriv 2 (fun y : ℝ => (y:ℂ)^s) x +
      2*(x:ℂ)*iteratedDeriv 1 (fun y : ℝ => (y:ℂ)^s) x = _
  rw [H]
  have he : s^2+s = -((a^2+1/4:ℝ):ℂ) := by
    dsimp [s]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [he]

noncomputable def spatialDefect (a σ X : ℝ) : ℂ :=
  let dp : ℝ := (X+1/2)^2-σ^2
  let dm : ℝ := (X-1/2)^2-σ^2
  (dp:ℂ)*(wave a X-wave a (X+1)) +
  (dm:ℂ)*(wave a X-wave a (X-1)) -
  ((a^2+1/4:ℝ):ℂ)*wave a X

/-- Explicit bound, first in its centered finite-step form, for the
discrete residual of the complex power wave. -/
theorem spatial_defect_bound_raw (a σ X : ℝ) (hX : 1 < X) (hσ : |σ| ≤ X-1) :
    ‖spatialDefect a σ X‖ ≤
      (1/4+σ^2)*(3+|a|)^2*X^(-5/2:ℝ) +
      (X/3)*(4+|a|)^3*X^(-7/2:ℝ) +
      X^2*(5+|a|)^4*(X-1)^(-9/2:ℝ) := by
  let u := wave a X
  let up := wave a (X+1)
  let um := wave a (X-1)
  let d1 := iteratedDeriv 1 (wave a) X
  let d2 := iteratedDeriv 2 (wave a) X
  let d3 := iteratedDeriv 3 (wave a) X
  let ep := up-(u+d1+d2/2+d3/6)
  let em := um-(u-d1+d2/2-d3/6)
  have hp : up=u+d1+d2/2+d3/6+ep := by dsimp [ep]; ring
  have hm : um=u-d1+d2/2-d3/6+em := by dsimp [em]; ring
  have hB := wave_taylor_remainders a X hX
  have hres := centered_residual_bound X σ hX.le hσ u up um d1 d2 d3 ep em hp hm
  dsimp at hres
  have hODE := wave_euler a X (by linarith)
  have hODE' : (X^2:ℝ)*d2+(2*X:ℝ)*d1 = -((a^2+1/4:ℝ):ℂ)*u := by
    dsimp [d2,d1,u]
    push_cast at hODE ⊢
    exact hODE
  have heq : spatialDefect a σ X =
    (((X+1/2)^2-σ^2:ℝ):ℂ)*(u-up)+(((X-1/2)^2-σ^2:ℝ):ℂ)*(u-um)+
    (X^2:ℝ)*d2+(2*X:ℝ)*d1 := by
    unfold spatialDefect
    change (((X+1/2)^2-σ^2:ℝ):ℂ)*(u-up)+(((X-1/2)^2-σ^2:ℝ):ℂ)*(u-um)-
      ((a^2+1/4:ℝ):ℂ)*u = _
    linear_combination -hODE'
  rw [heq]
  have hd2 : ‖d2‖ ≤ (3+|a|)^2*X^(-5/2:ℝ) := by
    convert transfer_power_deriv_bound a X (by linarith) 2 using 1 <;> norm_num [d2,wave]
  have hd3 : ‖d3‖ ≤ (4+|a|)^3*X^(-7/2:ℝ) := by
    convert transfer_power_deriv_bound a X (by linarith) 3 using 1 <;> norm_num [d3,wave]
  have hEp : ‖ep‖ ≤ (5+|a|)^4*(X-1)^(-9/2:ℝ)/6 := hB.1
  have hEm : ‖em‖ ≤ (5+|a|)^4*(X-1)^(-9/2:ℝ)/6 := hB.2
  calc
    _ ≤ (1/4+σ^2)*‖d2‖+(X/3)*‖d3‖+3*X^2*(‖ep‖+‖em‖) := hres
    _ ≤ _ := by
      have H1 := mul_le_mul_of_nonneg_left hd2 (show 0 ≤ 1/4+σ^2 by positivity)
      have H2 := mul_le_mul_of_nonneg_left hd3 (show 0 ≤ X/3 by positivity)
      have H3 := mul_le_mul_of_nonneg_left (add_le_add hEp hEm) (show 0 ≤ 3*X^2 by positivity)
      nlinarith [H1,H2,H3]

/-- Uniform X^(-5/2) spatial defect for the complex wave, with an explicit
polynomial in |a| and σ and no inverse powers of frequency. -/
theorem spatial_defect_uniform (a σ X : ℝ) (hX : 2 ≤ X) (hσ : |σ| ≤ X-1) :
    ‖spatialDefect a σ X‖ ≤
      ((1/4+σ^2)*(3+|a|)^2 + (4+|a|)^3/3 +
        (5+|a|)^4 * 2^(9/2:ℝ))*X^(-5/2:ℝ) := by
  have hp : 0 < X := by linarith
  have hraw := spatial_defect_bound_raw a σ X (by linarith) hσ
  have hmid : X*X^(-7/2:ℝ) = X^(-5/2:ℝ) := by
    calc
      _ = X^(1:ℝ)*X^(-7/2:ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hp]; congr 1; norm_num
  have hh : (X-1)^(-9/2:ℝ) ≤ (X/2)^(-9/2:ℝ) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)
  have hxpow : X^2*(X/2)^(-9/2:ℝ) = 2^(9/2:ℝ)*X^(-5/2:ℝ) := by
    rw [Real.div_rpow hp.le (by norm_num : (0:ℝ) ≤ 2)]
    have htwo : (2:ℝ)^(-9/2:ℝ) = ((2:ℝ)^(9/2:ℝ))⁻¹ := by
      rw [show (-9/2:ℝ) = -(9/2) by ring]
      exact Real.rpow_neg (by norm_num) _
    rw [htwo, div_inv_eq_mul]
    have hXp : X^2 = X^(2:ℝ) := (Real.rpow_two X).symm
    calc
      _ = (X^(2:ℝ)*X^(-9/2:ℝ))*2^(9/2:ℝ) := by rw [hXp]; ring
      _ = _ := by rw [← Real.rpow_add hp]; norm_num; ring
  calc
    _ ≤ (1/4+σ^2)*(3+|a|)^2*X^(-5/2:ℝ) +
      (X/3)*(4+|a|)^3*X^(-7/2:ℝ) + X^2*(5+|a|)^4*(X-1)^(-9/2:ℝ) := hraw
    _ ≤ (1/4+σ^2)*(3+|a|)^2*X^(-5/2:ℝ) +
      (X/3)*(4+|a|)^3*X^(-7/2:ℝ) + X^2*(5+|a|)^4*(X/2)^(-9/2:ℝ) :=
      add_le_add_left (mul_le_mul_of_nonneg_left hh (by positivity)) _
    _ = _ := by
      rw [show (X/3)*(4+|a|)^3*X^(-7/2:ℝ) =
        (4+|a|)^3/3*(X*X^(-7/2:ℝ)) by ring, hmid,
        show X^2*(5+|a|)^4*(X/2)^(-9/2:ℝ) = (5+|a|)^4*(X^2*(X/2)^(-9/2:ℝ)) by ring,
        hxpow]
      ring

#print axioms power_euler
#print axioms wave_euler
#print axioms spatial_defect_bound_raw
#print axioms spatial_defect_uniform

end HilbertResidual
