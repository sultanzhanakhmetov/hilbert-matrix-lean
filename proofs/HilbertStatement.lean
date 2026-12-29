import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-!
The explicit definitions (1.3)–(1.8) and a Lean proposition specifying (1.1).
The proof is supplied downstream by HilbertTheorem11.theorem11.
For the constants, the integrability lemmas below prove absolute convergence
and avoid Lean's default value for nonintegrable functions.
-/
open MeasureTheory Matrix
open scoped Real

namespace HilbertStatement

noncomputable def frequency (β : ℝ) : ℝ :=
  Real.log (β + Real.sqrt (β^2-1)) / Real.pi

noncomputable def exponent (a : ℝ) : ℝ := a^2/2 - 3/8

noncomputable def v0 (a : ℝ) : ℝ := exponent a + 1/2

noncomputable def v (a t : ℝ) : ℝ :=
  if t = 0 then v0 a else
  let s := |t|
  (Real.exp (-3*s/2) / (1-Real.exp (-s)) -
    2*Real.cos (a*s)/(Real.exp (2*s)-1))/s

noncomputable def Qv (a : ℝ) : ℝ :=
  (1/2) * (∫ t in Set.Ioi (0 : ℝ), t * (v a t)^2)

noncomputable def J (a b : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), v a t * (Real.exp (-b*t)-1)/(1-Real.exp (-t))

noncomputable def Lstar (a β : ℝ) : ℝ :=
  v0 a * (Real.log 4 + Real.eulerMascheroniConstant) +
  (∫ t in Set.Ioi (0 : ℝ),
    v a t / (2*Real.sinh (t/2)) -
      (if t < 1 then v0 a/t else 0)) +
  (1/4)*Real.log ((β-1)/(4*a^2)) + Qv a

noncomputable def tanh (x : ℝ) : ℝ := Real.sinh x / Real.cosh x

noncomputable def Aref (a β : ℝ) : ℝ :=
  Real.sqrt (2*a*β / tanh (Real.pi*a)) / Real.pi *
  Real.exp (Lstar a β + ∫ t in Set.Ioi (0 : ℝ), v a t * Real.exp (-t/2))

noncomputable def thetaRef (a : ℝ) : ℝ :=
  a*Real.log 4 - Complex.arg (Complex.Gamma ((1/2 : ℂ) + (a : ℂ)*Complex.I)) +
  Real.arctan (2*a) + ∫ t in Set.Ioi (0 : ℝ), v a t * Real.sin (a*t)

noncomputable def complexAmplitude (α a β : ℝ) : ℂ :=
  let b := α-1/2
  (Aref a β : ℂ) * Complex.exp ((thetaRef a : ℂ)*Complex.I) *
    (Real.exp (J a b) : ℂ) *
    (Complex.Gamma (α : ℂ) * Complex.Gamma ((a : ℂ)*Complex.I)) /
    ((Real.sqrt Real.pi : ℂ) * Complex.Gamma ((b : ℂ) + (a : ℂ)*Complex.I))

noncomputable def A (α a β : ℝ) : ℝ := ‖complexAmplitude α a β‖
noncomputable def theta (α a β : ℝ) : ℝ := Complex.arg (complexAmplitude α a β)

noncomputable def hilbert (n : ℕ) (α : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => ((i : ℝ)+(j : ℝ)+α)⁻¹

noncomputable def detHilbert (n : ℕ) (α β : ℝ) : ℝ :=
  (1 - (β/Real.pi) • hilbert n α).det

/-- Explicit statement of the fixed-parameter estimate (1.1). -/
def Theorem11 : Prop :=
  ∀ α β : ℝ, (1/2 : ℝ) ≤ α → 1 < β →
    let a := frequency β
    let κ := exponent a
    0 < A α a β ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      let N : ℝ := (n : ℝ)+(α-1)/2
      0 < N ∧
      |N^(-κ)*detHilbert n α β -
        A α a β * Real.cos (a*Real.log N+theta α a β)| ≤ C/N^2

theorem frequency_pos {β : ℝ} (hβ : 1 < β) : 0 < frequency β := by
  unfold frequency
  have hx : 1 < β + Real.sqrt (β^2-1) := by
    linarith [Real.sqrt_nonneg (β^2-1)]
  exact div_pos (Real.log_pos hx) Real.pi_pos

/-- The frequency definition agrees with arcosh(β)/π on β>1. -/
theorem frequency_cosh {β : ℝ} (hβ : 1 < β) :
    Real.cosh (Real.pi * frequency β) = β := by
  let q := Real.sqrt (β^2-1)
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have hq2 : q^2 = β^2-1 := Real.sq_sqrt (by nlinarith)
  have hp : 0 < β+q := by linarith
  have hi : (β+q)⁻¹ = β-q := by
    symm
    rw [← one_div]
    apply (eq_div_iff hp.ne').mpr
    nlinarith
  have hl : Real.pi * frequency β = Real.log (β+q) := by
    unfold frequency
    change Real.pi * (Real.log (β+q)/Real.pi) = _
    field_simp [Real.pi_ne_zero]
  rw [hl, Real.cosh_log hp, hi]
  ring

/-- Hyperbolic form of v from §1.1, for t>0. -/
theorem v_hyperbolic (a t : ℝ) (ht : 0 < t) :
    v a t = Real.exp (-t)/t *
      (1/(2*Real.sinh (t/2))-Real.cos (a*t)/Real.sinh t) := by
  have hx : 1 < Real.exp (t/2) := Real.one_lt_exp_iff.mpr (by linarith)
  have hx0 : Real.exp (t/2) ≠ 0 := by positivity
  have he2 : Real.exp t = (Real.exp (t/2))^2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num; ring
  have he3 : Real.exp (3*t/2) = (Real.exp (t/2))^3 := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
    ring
  have he4 : Real.exp (2*t) = (Real.exp (t/2))^4 := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
    ring
  simp only [v, if_neg ht.ne', abs_of_pos ht]
  rw [show -3*t/2 = -(3*t/2) by ring,
    Real.exp_neg, Real.exp_neg, he2, he3, he4, Real.sinh_eq, Real.sinh_eq,
    Real.exp_neg, Real.exp_neg, he2]
  have h1 : (Real.exp (t/2))^2 - 1 ≠ 0 := by nlinarith
  have h2 : (Real.exp (t/2))^4 - 1 ≠ 0 := by
    have h : 1 < (Real.exp (t/2))^2 := by nlinarith
    nlinarith [sq_nonneg ((Real.exp (t/2))^2 - 1)]
  field_simp [ht.ne', hx0, h1, h2]

theorem Aref_pos {a β : ℝ} (ha : 0 < a) (hβ : 0 < β) : 0 < Aref a β := by
  have ht : 0 < tanh (Real.pi*a) := by
    unfold tanh
    exact div_pos (Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos ha)) (Real.cosh_pos _)
  unfold Aref
  exact mul_pos (div_pos (Real.sqrt_pos.2 (div_pos (by positivity) ht)) Real.pi_pos)
    (Real.exp_pos _)

private theorem gamma_nonreal {b a : ℝ} (ha : 0 < a) :
    Complex.Gamma ((b : ℂ)+(a : ℂ)*Complex.I) ≠ 0 := by
  apply Complex.Gamma_ne_zero
  intro m hm
  have hi := congrArg Complex.im hm
  simp at hi
  linarith

/-- The positivity of the specified amplitude in (1.1), independent of
the asymptotic bound. This does not prove convergence of the integrals. -/
theorem amplitude_pos {α a β : ℝ} (hα : 1/2 ≤ α) (ha : 0 < a) (hβ : 0 < β) :
    0 < A α a β := by
  have hαp : 0 < α := by linarith
  have hgα : Complex.Gamma (α : ℂ) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simpa using hαp)
  have hga : Complex.Gamma ((a : ℂ)*Complex.I) ≠ 0 := by
    simpa using gamma_nonreal (b := 0) ha
  have hgb := gamma_nonreal (b := α-1/2) ha
  unfold A
  apply norm_pos_iff.mpr
  unfold complexAmplitude
  apply div_ne_zero
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero
      (by exact_mod_cast (Aref_pos ha hβ).ne') (Complex.exp_ne_zero _))
      (by exact_mod_cast (Real.exp_pos _).ne')) (mul_ne_zero hgα hga)
  · exact mul_ne_zero (by exact_mod_cast (Real.sqrt_pos.2 Real.pi_pos).ne') hgb

#print axioms frequency_pos
#print axioms frequency_cosh
#print axioms v_hyperbolic
#print axioms Aref_pos
#print axioms amplitude_pos


/-- A cancellation-safe rewrite of the Fourier density. The two singular
terms are combined before taking the limit at the origin. -/
theorem v_stable (a t : ℝ) (ht : 0 < t) :
    v a t = Real.exp (-t) * (Real.cosh (t/2)-Real.cos (a*t))/(t*Real.sinh t) := by
  rw [v_hyperbolic a t ht]
  have h : Real.sinh t = 2*Real.sinh (t/2)*Real.cosh (t/2) := by
    nth_rw 1 [show t = 2*(t/2) by ring]
    exact Real.sinh_two_mul _
  have hs : Real.sinh (t/2) ≠ 0 := (Real.sinh_pos_iff.mpr (by linarith)).ne'
  have hs' : Real.sinh t ≠ 0 := (Real.sinh_pos_iff.mpr ht).ne'
  rw [h]
  field_simp [ht.ne', hs, (Real.cosh_pos (t/2)).ne']
  <;> ring

private theorem abs_sub_bound (x y : ℝ) : |x-y| ≤ |x|+|y| := by
  simpa [sub_eq_add_neg] using abs_add_le x (-y)

private theorem cosh_quadratic (x : ℝ) (hx : |x| ≤ 1) :
    |Real.cosh x-(1+x^2/2)| ≤ |x|^4 := by
  have hp := Real.exp_bound hx (n:=4) (by decide)
  have hn := Real.exp_bound (x := -x) (by simpa using hx) (n:=4) (by decide)
  norm_num [Finset.sum_range_succ] at hp hn
  rw [Real.cosh_eq]
  have he : (Real.exp x+Real.exp (-x))/2-(1+x^2/2) =
      ((Real.exp x-(1+x+x^2/2+x^3/6))+
        (Real.exp (-x)-(1-x+x^2/2-x^3/6)))/2 := by ring
  rw [he, abs_div, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
  have hp' : |Real.exp x-(1+x+x^2/2+x^3/6)| ≤ |x|^4*(5/96) := by
    convert hp using 1 <;> ring_nf
  have hn' : |Real.exp (-x)-(1-x+x^2/2-x^3/6)| ≤ |x|^4*(5/96) := by
    convert hn using 1 <;> ring_nf
  calc
    _ ≤ |Real.exp x-(1+x+x^2/2+x^3/6)|+
        |Real.exp (-x)-(1-x+x^2/2-x^3/6)| := abs_add_le _ _
    _ ≤ _ := by nlinarith [pow_nonneg (abs_nonneg x) 4]

private theorem sinh_linear (x : ℝ) (hx : |x| ≤ 1) :
    |Real.sinh x-x| ≤ |x|^3 := by
  have hp := Real.exp_bound hx (n:=3) (by decide)
  have hn := Real.exp_bound (x := -x) (by simpa using hx) (n:=3) (by decide)
  norm_num [Finset.sum_range_succ] at hp hn
  rw [Real.sinh_eq]
  have he : (Real.exp x-Real.exp (-x))/2-x =
      ((Real.exp x-(1+x+x^2/2))-(Real.exp (-x)-(1-x+x^2/2)))/2 := by ring
  rw [he, abs_div, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
  have hp' : |Real.exp x-(1+x+x^2/2)| ≤ |x|^3 * (2/9) := by
    convert hp using 1 <;> ring_nf
  have hn' : |Real.exp (-x)-(1-x+x^2/2)| ≤ |x|^3*(2/9) := by
    convert hn using 1 <;> ring_nf
  calc
    _ ≤ |Real.exp x-(1+x+x^2/2)|+|Real.exp (-x)-(1-x+x^2/2)| := abs_sub_bound _ _
    _ ≤ _ := by nlinarith [pow_nonneg (abs_nonneg x) 3]

/-- Explicit, uniform-in-a local expansion of v. Valid for t∈(0,1] and
|a*t|≤1; in particular no constant blows up as a tends to zero.
Establishes the local bound needed for convergence of constants in §1.1. -/
theorem v_local_expansion (a t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1)
    (ha : |a*t| ≤ 1) :
    |v a t-v0 a*(1-t)| ≤ (1+a^4+2*v0 a)*t^2 := by
  have hv0 : 0 ≤ v0 a := by unfold v0 exponent; nlinarith
  have ht2 : 0 < t^2 := by positivity
  have hs : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht
  have hden : 0 < t*Real.sinh t := mul_pos ht hs
  have hden2 : t^2 ≤ t*Real.sinh t := by
    simpa [pow_two] using mul_le_mul_of_nonneg_left (Real.self_le_sinh_iff.mpr ht.le) ht.le
  have hcos := Real.cos_bound ha
  have hcosh := cosh_quadratic (t/2) (by rw [abs_of_nonneg (by linarith)]; linarith)
  have hcosh' : |Real.cosh (t/2)-(1+t^2/8)| ≤ t^4 := by
    rw [abs_of_nonneg (show 0 ≤ t/2 by linarith)] at hcosh
    have he : Real.cosh (t/2)-(1+(t/2)^2/2) = Real.cosh (t/2)-(1+t^2/8) := by ring
    rw [he] at hcosh
    nlinarith [pow_nonneg ht.le 4]
  have hcos' : |Real.cos (a*t)-(1-(a*t)^2/2)| ≤ a^4*t^4 := by
    calc
      _ ≤ |a*t|^4*(5/96) := Real.cos_bound ha
      _ ≤ a^4*t^4 := by
        rw [← abs_pow, mul_pow, abs_of_nonneg (by positivity : 0 ≤ a^4*t^4)]
        nlinarith [show 0 ≤ a^4*t^4 by positivity]
  have hv0eq : v0 a = a^2/2+1/8 := by unfold v0 exponent; ring
  have hnum : |Real.cosh (t/2)-Real.cos (a*t)-v0 a*t^2| ≤ (1+a^4)*t^4 := by
    have he : Real.cosh (t/2)-Real.cos (a*t)-v0 a*t^2 =
      (Real.cosh (t/2)-(1+t^2/8))-(Real.cos (a*t)-(1-(a*t)^2/2)) := by
      rw [hv0eq]; ring
    rw [he]
    calc
      _ ≤ |Real.cosh (t/2)-(1+t^2/8)|+|Real.cos (a*t)-(1-(a*t)^2/2)| := abs_sub_bound _ _
      _ ≤ _ := by nlinarith
  have hsd := sinh_linear t (by rwa [abs_of_pos ht])
  rw [abs_of_pos ht] at hsd
  have hd : |t*Real.sinh t-t^2| ≤ t^4 := by
    rw [show t*Real.sinh t-t^2 = t*(Real.sinh t-t) by ring, abs_mul, abs_of_pos ht]
    calc
      _ ≤ t*t^3 := mul_le_mul_of_nonneg_left hsd ht.le
      _ = _ := by ring
  let q := (Real.cosh (t/2)-Real.cos (a*t))/(t*Real.sinh t)
  have hq : |q-v0 a| ≤ (1+a^4+v0 a)*t^2 := by
    dsimp [q]
    rw [show (Real.cosh (t/2)-Real.cos (a*t))/(t*Real.sinh t)-v0 a =
      (Real.cosh (t/2)-Real.cos (a*t)-v0 a*(t*Real.sinh t))/(t*Real.sinh t) by field_simp,
      abs_div, abs_of_pos hden]
    apply (div_le_iff₀ hden).mpr
    have he : Real.cosh (t/2)-Real.cos (a*t)-v0 a*(t*Real.sinh t) =
        (Real.cosh (t/2)-Real.cos (a*t)-v0 a*t^2)-
        v0 a*(t*Real.sinh t-t^2) := by ring
    rw [he]
    calc
      _ ≤ |Real.cosh (t/2)-Real.cos (a*t)-v0 a*t^2|+|v0 a*(t*Real.sinh t-t^2)| :=
        abs_sub_bound _ _
      _ ≤ (1+a^4)*t^4+v0 a*t^4 := by
        rw [abs_mul, abs_of_nonneg hv0]
        exact add_le_add hnum (mul_le_mul_of_nonneg_left hd hv0)
      _ = ((1+a^4+v0 a)*t^2)*t^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hden2 (by positivity)
  have hex := Real.exp_bound (x := -t) (by rw [abs_neg, abs_of_pos ht]; exact ht1) (n:=2) (by decide)
  norm_num [Finset.sum_range_succ, abs_of_pos ht] at hex
  have hex' : |Real.exp (-t)-(1-t)| ≤ t^2 := by
    have he : |Real.exp (-t)-(1-t)| ≤ t^2*(3/4) := by
      convert hex using 1 <;> ring_nf
    nlinarith
  have hb : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have he : v a t = Real.exp (-t)*q := by rw [v_stable a t ht]; unfold q; ring
  rw [he, show Real.exp (-t)*q-v0 a*(1-t) =
      Real.exp (-t)*(q-v0 a)+v0 a*(Real.exp (-t)-(1-t)) by ring]
  calc
    _ ≤ |Real.exp (-t)*(q-v0 a)|+|v0 a*(Real.exp (-t)-(1-t))| := abs_add_le _ _
    _ ≤ (1+a^4+v0 a)*t^2+v0 a*t^2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (Real.exp_nonneg _), abs_of_nonneg hv0]
      exact add_le_add (by simpa using mul_le_mul hb hq (abs_nonneg _) (by norm_num : (0:ℝ)≤1))
        (mul_le_mul_of_nonneg_left hex' hv0)
    _ = _ := by ring

#print axioms v_stable
#print axioms v_local_expansion


/-- Nonnegative Fourier density for positive t. -/
theorem v_nonneg (a t : ℝ) (ht : 0 < t) : 0 ≤ v a t := by
  rw [v_stable a t ht]
  have hn : 0 ≤ Real.cosh (t/2)-Real.cos (a*t) := by
    linarith [Real.one_le_cosh (t/2), Real.cos_le_one (a*t)]
  exact div_nonneg (mul_nonneg (Real.exp_nonneg _) hn)
    (mul_nonneg ht.le (Real.sinh_pos_iff.mpr ht).le)

/-- Uniform bound near zero without imposing |a*t|≤1. -/
theorem v_small_bound (a t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) :
    v a t ≤ 2+a^2 := by
  have hc := cosh_quadratic (t/2) (by rw [abs_of_nonneg (show 0 ≤ t/2 by linarith)]; linarith)
  have hcp : Real.cosh (t/2) ≤ 1+t^2/8+t^2 := by
    have h := le_of_abs_le hc
    rw [abs_of_nonneg (show 0 ≤ t/2 by linarith)] at h
    have ht4 : t^4 ≤ t^2 := by
      nlinarith [mul_nonneg (sq_nonneg t) (show 0 ≤ 1-t^2 by nlinarith)]
    nlinarith
  have hcos := Real.one_sub_sq_div_two_le_cos (x := a*t)
  have hnum : Real.cosh (t/2)-Real.cos (a*t) ≤ (2+a^2)*t^2 := by
    nlinarith [sq_nonneg t, mul_nonneg (sq_nonneg a) (sq_nonneg t)]
  have hn : 0 ≤ Real.cosh (t/2)-Real.cos (a*t) := by
    linarith [Real.one_le_cosh (t/2), Real.cos_le_one (a*t)]
  have hd : t^2 ≤ t*Real.sinh t := by
    simpa [pow_two] using mul_le_mul_of_nonneg_left (Real.self_le_sinh_iff.mpr ht.le) ht.le
  rw [v_stable a t ht]
  apply (div_le_iff₀ (mul_pos ht (Real.sinh_pos_iff.mpr ht))).mpr
  calc
    _ ≤ 1*(Real.cosh (t/2)-Real.cos (a*t)) :=
      mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (by linarith)) hn
    _ ≤ (2+a^2)*t^2 := by simpa using hnum
    _ ≤ _ := mul_le_mul_of_nonneg_left hd (by positivity)

/-- Uniform exponential majorant at infinity (independent of a). -/
theorem v_tail_bound (a t : ℝ) (ht : 1 ≤ t) :
    v a t ≤ 6*Real.exp (-t) := by
  have htp : 0 < t := by linarith
  have hE : 2 ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
  have hE2 : 2 ≤ Real.exp (2*t) := by linarith [Real.add_one_le_exp (2*t)]
  have hden : 1/2 ≤ 1-Real.exp (-t) := by
    rw [Real.exp_neg]
    have hh : (Real.exp t)⁻¹ ≤ 1/2 := by
      rw [← one_div]
      exact (div_le_div_iff₀ (Real.exp_pos t) (by norm_num : (0:ℝ)<2)).mpr (by linarith)
    linarith
  have hdenp : 0 < 1-Real.exp (-t) := by linarith
  have hd2 : Real.exp (2*t)/2 ≤ Real.exp (2*t)-1 := by linarith
  have hd2p : 0 < Real.exp (2*t)-1 := by linarith
  have hfirst : Real.exp (-3*t/2)/(1-Real.exp (-t)) ≤ 2*Real.exp (-t) := by
    apply (div_le_iff₀ hdenp).mpr
    calc
      _ ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by linarith)
      _ = (2*Real.exp (-t))*(1/2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hden (by positivity)
  have hsecond : -2*Real.cos (a*t)/(Real.exp (2*t)-1) ≤ 4*Real.exp (-t) := by
    apply (div_le_iff₀ hd2p).mpr
    calc
      _ ≤ 2 := by linarith [Real.neg_one_le_cos (a*t)]
      _ ≤ 2*Real.exp t := by nlinarith [Real.exp_pos t]
      _ = (4*Real.exp (-t))*(Real.exp (2*t)/2) := by
        rw [show 2*t = t+t by ring, Real.exp_add, Real.exp_neg]
        field_simp <;> norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left hd2 (by positivity)
  simp only [v, if_neg htp.ne', abs_of_pos htp]
  apply (div_le_iff₀ htp).mpr
  calc
    _ = Real.exp (-3*t/2)/(1-Real.exp (-t)) +
        (-2*Real.cos (a*t))/(Real.exp (2*t)-1) := by ring
    _ ≤ 6*Real.exp (-t) := by linarith
    _ ≤ _ := by nlinarith [mul_nonneg (Real.exp_nonneg (-t)) (show 0 ≤ t-1 by linarith)]

theorem v_measurable (a : ℝ) : Measurable (v a) := by
  unfold v
  apply Measurable.ite (measurableSet_singleton (0 : ℝ)) measurable_const
  fun_prop

/-- The inverse Fourier density is absolutely integrable on (0,∞). -/
theorem v_integrable (a : ℝ) : IntegrableOn (v a) (Set.Ioi 0) := by
  rw [← Set.Ioc_union_Ioi_eq_Ioi (show (0:ℝ) ≤ 1 by norm_num), integrableOn_union]
  constructor
  · have hg : IntegrableOn (fun _ : ℝ => 2+a^2) (Set.Ioc 0 1) := by
      exact integrableOn_const (by simp [Real.volume_Ioc]) (by finiteness)
    apply Integrable.mono' hg (v_measurable a).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (v_nonneg a t ht.1)]
    exact v_small_bound a t ht.1 ht.2
  · have hg : IntegrableOn (fun t : ℝ => 6*Real.exp (-t)) (Set.Ioi 1) :=
      (integrableOn_exp_neg_Ioi 1).const_mul 6
    apply Integrable.mono' hg (v_measurable a).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have htp : 0 < t := lt_trans (by norm_num) ht
    rw [Real.norm_eq_abs, abs_of_nonneg (v_nonneg a t htp)]
    exact v_tail_bound a t ht.le

/-- Absolute convergence of the integral defining Qv in (1.4). -/
theorem Qv_integrable (a : ℝ) : IntegrableOn (fun t => t*(v a t)^2) (Set.Ioi 0) := by
  have hm : Measurable (fun t : ℝ => t*(v a t)^2) :=
    measurable_id.mul ((v_measurable a).pow_const 2)
  rw [← Set.Ioc_union_Ioi_eq_Ioi (show (0:ℝ) ≤ 1 by norm_num), integrableOn_union]
  constructor
  · have hg : IntegrableOn (fun _ : ℝ => (2+a^2)^2) (Set.Ioc 0 1) := by
      exact integrableOn_const (by simp [Real.volume_Ioc]) (by finiteness)
    apply Integrable.mono' hg hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ht.1.le (sq_nonneg (v a t)))]
    have h := pow_le_pow_left₀ (v_nonneg a t ht.1) (v_small_bound a t ht.1 ht.2) 2
    exact (mul_le_of_le_one_left (sq_nonneg (v a t)) ht.2).trans h
  · have hg : IntegrableOn (fun t : ℝ => 36*Real.exp (-t)) (Set.Ioi 1) :=
      (integrableOn_exp_neg_Ioi 1).const_mul 36
    apply Integrable.mono' hg hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have htp : 0 < t := lt_trans (by norm_num) ht
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg htp.le (sq_nonneg (v a t)))]
    have hv := pow_le_pow_left₀ (v_nonneg a t htp) (v_tail_bound a t ht.le) 2
    calc
      _ ≤ t*(6*Real.exp (-t))^2 := mul_le_mul_of_nonneg_left hv htp.le
      _ = 36*(t*Real.exp (-t))*Real.exp (-t) := by ring
      _ ≤ _ := by
        have h : t*Real.exp (-t) ≤ 1 := by
          rw [Real.exp_neg, ← div_eq_mul_inv]
          exact (div_le_one (Real.exp_pos t)).mpr (by linarith [Real.add_one_le_exp t])
        nlinarith [mul_nonneg (Real.exp_nonneg (-t)) (show 0 ≤ 1-t*Real.exp (-t) by linarith)]

/-- Absolute convergence of the bounded phase-integral in (1.7). -/
theorem phase_integrable (a : ℝ) :
    IntegrableOn (fun t => v a t * Real.sin (a*t)) (Set.Ioi 0) := by
  have hm : Measurable (fun t : ℝ => v a t*Real.sin (a*t)) := by
    exact (v_measurable a).mul (by fun_prop)
  apply Integrable.mono' (v_integrable a) hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (v_nonneg a t ht)]
  simpa using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (a*t)) (v_nonneg a t ht)

/-- Absolute convergence of the exponentially damped reference amplitude integral. -/
theorem damping_integrable (a : ℝ) :
    IntegrableOn (fun t => v a t * Real.exp (-t/2)) (Set.Ioi 0) := by
  have hm : Measurable (fun t : ℝ => v a t*Real.exp (-t/2)) := by
    exact (v_measurable a).mul (by fun_prop)
  apply Integrable.mono' (v_integrable a) hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (v_nonneg a t ht),
    abs_of_nonneg (Real.exp_nonneg _)]
  have htp : 0 < t := ht
  simpa using mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by linarith))
    (v_nonneg a t ht)

#print axioms v_nonneg
#print axioms v_small_bound
#print axioms v_tail_bound
#print axioms v_integrable
#print axioms Qv_integrable
#print axioms phase_integrable
#print axioms damping_integrable


/-- The real shift kernel is uniformly bounded in t>0 for every b≥0. -/
theorem shift_kernel_bound (b t : ℝ) (hb : 0 ≤ b) (ht : 0 < t) :
    |(Real.exp (-b*t)-1)/(1-Real.exp (-t))| ≤ 2*(b+1) := by
  have hn : Real.exp (-b*t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hd : 0 < 1-Real.exp (-t) := by
    have h := Real.exp_lt_one_iff.mpr (show -t < 0 by linarith)
    linarith
  rw [abs_div, abs_of_nonpos (sub_nonpos.mpr hn), abs_of_pos hd]
  apply (div_le_iff₀ hd).mpr
  by_cases h : t ≤ 1
  · have hE : 1+t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
    have hinv : Real.exp (-t) ≤ (1+t)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ (by linarith) hE
    have hden : t/2 ≤ 1-Real.exp (-t) := by
      have h1 : t/2 ≤ 1-(1+t)⁻¹ := by
        rw [show 1-(1+t)⁻¹ = t/(1+t) by field_simp; ring]
        apply (le_div_iff₀ (by linarith : 0 < 1+t)).mpr
        nlinarith [mul_nonneg ht.le (show 0 ≤ 1-t by linarith)]
      linarith
    have hnum : -(Real.exp (-b*t)-1) ≤ b*t := by linarith [Real.add_one_le_exp (-b*t)]
    calc
      _ ≤ b*t := hnum
      _ ≤ (2*(b+1))*(t/2) := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hden (by positivity)
  · have hE : 2 ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
    have hinv : Real.exp (-t) ≤ (2:ℝ)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ (by norm_num) hE
    have hden : 1/2 ≤ 1-Real.exp (-t) := by norm_num at hinv; linarith
    calc
      _ ≤ 1 := by linarith [Real.exp_pos (-b*t)]
      _ ≤ (2*(b+1))*(1/2) := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hden (by positivity)

/-- Absolute convergence of J_b (1.4), for b≥0 as in Theorem 1.1. -/
theorem J_integrable (a b : ℝ) (hb : 0 ≤ b) :
    IntegrableOn (fun t => v a t*(Real.exp (-b*t)-1)/(1-Real.exp (-t))) (Set.Ioi 0) := by
  have hm : Measurable (fun t : ℝ => v a t*(Real.exp (-b*t)-1)/(1-Real.exp (-t))) :=
    ((v_measurable a).mul (by fun_prop)).div (by fun_prop)
  have hg : IntegrableOn (fun t : ℝ => v a t*(2*(b+1))) (Set.Ioi 0) :=
    (v_integrable a).mul_const _
  apply Integrable.mono' hg hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [show v a t*(Real.exp (-b*t)-1)/(1-Real.exp (-t)) =
    v a t*((Real.exp (-b*t)-1)/(1-Real.exp (-t))) by ring, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (v_nonneg a t ht)]
  exact mul_le_mul_of_nonneg_left (shift_kernel_bound b t hb ht) (v_nonneg a t ht)

noncomputable def LIntegrand (a t : ℝ) : ℝ :=
  v a t / (2*Real.sinh (t/2)) - (if t < 1 then v0 a/t else 0)

private theorem LIntegrand_measurable (a : ℝ) : Measurable (LIntegrand a) := by
  unfold LIntegrand
  have h : Measurable (fun t : ℝ => if t < 1 then v0 a/t else 0) := by
    apply Measurable.ite (measurableSet_Iio (a:=1)) (by fun_prop) measurable_const
  exact ((v_measurable a).div (by fun_prop)).sub h

private theorem integrableOn_bounded_Ioc {f : ℝ → ℝ} (hf : Measurable f) (c d M : ℝ)
    (hbound : ∀ t ∈ Set.Ioc c d, |f t| ≤ M) : IntegrableOn f (Set.Ioc c d) := by
  have hg : IntegrableOn (fun _ : ℝ => M) (Set.Ioc c d) :=
    integrableOn_const (by simp [Real.volume_Ioc]) (by finiteness)
  apply Integrable.mono' hg hf.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [Real.norm_eq_abs]
  exact hbound t ht

/-- Removal of the 1/t singularity in Lstar's integrand, with an explicit
bounded majorant throughout the small-frequency region. -/
theorem LIntegrand_small (a t : ℝ) (ht : 0 < t) (ht1 : t < 1) (ha : |a*t| ≤ 1) :
    |LIntegrand a t| ≤ 1+a^4+4*v0 a := by
  have hv0 : 0 ≤ v0 a := by unfold v0 exponent; nlinarith
  have hs : 0 < 2*Real.sinh (t/2) := by
    exact mul_pos (by norm_num) (Real.sinh_pos_iff.mpr (by linarith))
  have hds : t ≤ 2*Real.sinh (t/2) := by
    linarith [Real.self_le_sinh_iff.mpr (show 0 ≤ t/2 by linarith)]
  have hden : t^2 ≤ t*(2*Real.sinh (t/2)) := by
    simpa [pow_two] using mul_le_mul_of_nonneg_left hds ht.le
  have hdenp : 0 < t*(2*Real.sinh (t/2)) := mul_pos ht hs
  have hlocal := v_local_expansion a t ht ht1.le ha
  have hv : |v a t-v0 a| ≤ (1+a^4+3*v0 a)*t := by
    have he : v a t-v0 a = (v a t-v0 a*(1-t)) + (-v0 a*t) := by ring
    rw [he]
    calc
      _ ≤ |v a t-v0 a*(1-t)|+|-v0 a*t| := abs_add_le _ _
      _ ≤ (1+a^4+2*v0 a)*t^2+v0 a*t := by
        rw [abs_mul, abs_neg, abs_of_nonneg hv0, abs_of_pos ht]
        exact add_le_add_right hlocal _
      _ ≤ _ := by
        have hC : 0 ≤ 1+a^4+2*v0 a := by positivity
        have hh : t^2 ≤ t := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left hh hC]
  have hsin := sinh_linear (t/2) (by rw [abs_of_nonneg (show 0 ≤ t/2 by linarith)]; linarith)
  have hsin' : |2*Real.sinh (t/2)-t| ≤ t^3 := by
    rw [show 2*Real.sinh (t/2)-t = 2*(Real.sinh (t/2)-t/2) by ring, abs_mul,
      abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    rw [abs_of_nonneg (show 0 ≤ t/2 by linarith)] at hsin
    nlinarith [pow_nonneg ht.le 3]
  unfold LIntegrand
  rw [if_pos ht1, show v a t/(2*Real.sinh (t/2))-v0 a/t =
      (t*(v a t-v0 a)-v0 a*(2*Real.sinh (t/2)-t))/(t*(2*Real.sinh (t/2))) by
      field_simp [ht.ne', hs.ne'] <;> ring, abs_div, abs_of_pos hdenp]
  apply (div_le_iff₀ hdenp).mpr
  calc
    _ ≤ |t*(v a t-v0 a)|+|v0 a*(2*Real.sinh (t/2)-t)| := abs_sub_bound _ _
    _ ≤ t*((1+a^4+3*v0 a)*t)+v0 a*t^3 := by
      rw [abs_mul, abs_mul, abs_of_pos ht, abs_of_nonneg hv0]
      exact add_le_add (mul_le_mul_of_nonneg_left hv ht.le) (mul_le_mul_of_nonneg_left hsin' hv0)
    _ ≤ (1+a^4+4*v0 a)*t^2 := by
      have hh : t^3 ≤ t^2 := by nlinarith [mul_nonneg (sq_nonneg t) (show 0 ≤ 1-t by linarith)]
      nlinarith [mul_le_mul_of_nonneg_left hh hv0]
    _ ≤ _ := mul_le_mul_of_nonneg_left hden (by positivity)

/-- Absolute convergence of the subtracted integral in equation (1.5). -/
theorem LIntegrand_integrable (a : ℝ) :
    IntegrableOn (LIntegrand a) (Set.Ioi 0) := by
  let δ : ℝ := 1 / (2*(1+|a|))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ1 : δ ≤ 1/2 := by
    dsimp [δ]
    apply (div_le_iff₀ (by positivity : 0 < 2*(1+|a|))).mpr
    nlinarith [abs_nonneg a]
  have hv0 : 0 ≤ v0 a := by unfold v0 exponent; nlinarith
  have hL₁ : IntegrableOn (LIntegrand a) (Set.Ioc 0 δ) := by
    apply integrableOn_bounded_Ioc (LIntegrand_measurable a) _ _ (1+a^4+4*v0 a)
    intro t ht
    apply LIntegrand_small a t ht.1 (lt_of_le_of_lt ht.2 (by linarith))
    rw [abs_mul, abs_of_pos ht.1]
    calc
      _ ≤ |a| * δ := mul_le_mul_of_nonneg_left ht.2 (abs_nonneg a)
      _ ≤ 1 := by
        dsimp [δ]
        rw [← mul_div_assoc, mul_one]
        apply (div_le_one (by positivity : 0 < 2*(1+|a|))).mpr
        nlinarith [abs_nonneg a]
  have hL₂ : IntegrableOn (LIntegrand a) (Set.Ioc δ 1) := by
    apply integrableOn_bounded_Ioc (LIntegrand_measurable a) _ _ ((2+a^2+v0 a)/δ)
    intro t ht
    have htp : 0 < t := lt_trans hδ ht.1
    have hs : t ≤ 2*Real.sinh (t/2) := by
      linarith [Real.self_le_sinh_iff.mpr (show 0 ≤ t/2 by linarith)]
    have hsp : 0 < 2*Real.sinh (t/2) := lt_of_lt_of_le htp hs
    have hfirst : |v a t/(2*Real.sinh (t/2))| ≤ (2+a^2)/δ := by
      rw [abs_of_nonneg (div_nonneg (v_nonneg a t htp) hsp.le)]
      calc
        _ ≤ (2+a^2)/(2*Real.sinh (t/2)) := div_le_div_of_nonneg_right
          (v_small_bound a t htp ht.2) hsp.le
        _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hδ (le_trans ht.1.le hs)
    have hsecond : |(if t<1 then v0 a/t else 0)| ≤ v0 a/δ := by
      split
      · rw [abs_of_nonneg (div_nonneg hv0 htp.le)]
        exact div_le_div_of_nonneg_left hv0 hδ ht.1.le
      · simpa using div_nonneg hv0 hδ.le
    unfold LIntegrand
    calc
      _ ≤ |v a t/(2*Real.sinh (t/2))|+|(if t<1 then v0 a/t else 0)| := abs_sub_bound _ _
      _ ≤ (2+a^2)/δ+v0 a/δ := add_le_add hfirst hsecond
      _ = _ := by ring
  have hL₃ : IntegrableOn (LIntegrand a) (Set.Ioi 1) := by
    apply Integrable.mono' ((v_integrable a).mono_set (Set.Ioi_subset_Ioi (by norm_num))) (LIntegrand_measurable a).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change 1 < t at ht
    have htp : 0 < t := by linarith
    have hs : t ≤ 2*Real.sinh (t/2) := by
      linarith [Real.self_le_sinh_iff.mpr (show 0 ≤ t/2 by linarith)]
    simp only [LIntegrand, if_neg (not_lt_of_ge ht.le), sub_zero, Real.norm_eq_abs]
    rw [abs_of_nonneg (by exact div_nonneg (v_nonneg a t htp) (by linarith))]
    apply div_le_self (v_nonneg a t htp)
    linarith
  rw [← Set.Ioc_union_Ioi_eq_Ioi hδ.le, ← Set.Ioc_union_Ioi_eq_Ioi (show δ ≤ 1 by linarith),
    integrableOn_union, integrableOn_union]
  exact ⟨hL₁, hL₂, hL₃⟩

#print axioms shift_kernel_bound
#print axioms J_integrable
#print axioms LIntegrand_small
#print axioms LIntegrand_integrable

end HilbertStatement
