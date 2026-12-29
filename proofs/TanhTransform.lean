import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-! Classical half-integer tanh expansion and its sine-transform identity,
used in a direct proof of the unshifted continuous dual Hahn normalization. -/
open Complex Set Filter MeasureTheory Finset
open scoped BigOperators Topology
namespace TanhTransform

noncomputable def term (x : ℝ) (n : ℕ) : ℝ :=
    1/(((n:ℝ)+1/2)^2+x^2)

theorem term_summable (x : ℝ) : Summable (term x) := by
  have H := (Real.summable_one_div_nat_add_rpow (1/2) 2).mpr (by norm_num)
  have H' : Summable fun n : ℕ => 1/((n:ℝ)+1/2)^2 := H.congr (fun n => by
    rw [abs_of_nonneg (by positivity),Real.rpow_two])
  apply Summable.of_nonneg_of_le (fun n => by unfold term; positivity) _ H'
  intro n
  unfold term
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith [sq_nonneg x])

/-- Imaginary part of a reciprocal off the real axis. -/
theorem inv_im_formula (x r : ℝ) :
    (1/((r:ℂ)+(x:ℂ)*I)).im = -x/(r^2+x^2) := by
  rw [one_div,Complex.inv_im,Complex.normSq_apply]
  simp [pow_two]

/-- The half-integer partial fraction identity for tanh, derived directly
from mathlib's Mittag-Leffler expansion of the cotangent. -/
theorem tanh_half_integer_series (x : ℝ) (hx : 0<x) :
    Real.pi*(Real.sinh (Real.pi*x)/Real.cosh (Real.pi*x)) =
      2*x*∑' n : ℕ, term x n := by
  let z : ℂ := 1/2+(x:ℂ)*I
  have hz : z ∈ Complex.integerComplement := by
    rw [Complex.integerComplement.mem_iff]
    rintro ⟨n,hn⟩
    have H := congrArg Complex.im hn
    simp [z] at H
    linarith
  have H := cot_series_rep' hz
  have hi := congrArg Complex.im H
  rw [sub_im,Complex.im_tsum (Summable_cotTerm hz)] at hi
  have hcot : cos ((Real.pi:ℂ)*z) = -(Real.sinh (Real.pi*x):ℂ)*I := by
    dsimp [z]
    rw [show (Real.pi:ℂ)*(1/2+(x:ℂ)*I) = ((Real.pi*x:ℝ):ℂ)*I+(Real.pi:ℂ)/2 by push_cast; ring,
      cos_add_pi_div_two,sin_mul_I,← ofReal_sinh]
    ring
  have hsin : sin ((Real.pi:ℂ)*z) = (Real.cosh (Real.pi*x):ℂ) := by
    dsimp [z]
    rw [show (Real.pi:ℂ)*(1/2+(x:ℂ)*I) = ((Real.pi*x:ℝ):ℂ)*I+(Real.pi:ℂ)/2 by push_cast; ring,
      sin_add_pi_div_two,cos_mul_I,← ofReal_cosh]
  have hci : ((Real.pi:ℂ)*cot ((Real.pi:ℂ)*z)).im =
      -Real.pi*(Real.sinh (Real.pi*x)/Real.cosh (Real.pi*x)) := by
    rw [Complex.cot,hcot,hsin]
    have Hc : -(Real.sinh (Real.pi*x):ℂ)*I/(Real.cosh (Real.pi*x):ℂ) =
        ((-(Real.sinh (Real.pi*x)/Real.cosh (Real.pi*x)):ℝ):ℂ)*I := by
      simp only [ofReal_neg,ofReal_div]
      ring
    rw [Hc]
    simp only [Complex.mul_im,Complex.mul_re,ofReal_re,ofReal_im,I_im,I_re,zero_mul,mul_zero,add_zero,zero_add,sub_zero]
    ring
  rw [hci] at hi
  have h0 : (1/z).im = -x*term x 0 := by
    dsimp [z,term]
    rw [show (1/2:ℂ) = ((1/2:ℝ):ℂ) by norm_num,inv_im_formula]
    norm_num
    ring
  rw [h0] at hi
  have Hn (n : ℕ) :
      (1/(z-(n+1))+1/(z+(n+1))).im =
        -x*(term x n+term x (n+1)) := by
    rw [Complex.add_im]
    dsimp [z,term]
    rw [show (1/2:ℂ)+(x:ℂ)*I-((n:ℂ)+1)=
          (((1/2-((n:ℝ)+1)):ℝ):ℂ)+(x:ℂ)*I by push_cast; ring,
      show (1/2:ℂ)+(x:ℂ)*I+((n:ℂ)+1)=
          (((1/2+((n:ℝ)+1)):ℝ):ℂ)+(x:ℂ)*I by push_cast; ring,
      inv_im_formula,inv_im_formula]
    push_cast
    have h1 : (1/2-((n:ℝ)+1))^2 = ((n:ℝ)+1/2)^2 := by ring
    have h2 : (1/2+((n:ℝ)+1))^2 = ((n:ℝ)+1+1/2)^2 := by ring
    rw [h1,h2]
    ring
  simp_rw [Hn] at hi
  have hsum := term_summable x
  have htail : Summable (fun n => term x (n+1)) := (summable_nat_add_iff 1).mpr hsum
  rw [tsum_mul_left,hsum.tsum_add htail] at hi
  have hsplit := hsum.tsum_eq_zero_add
  -- the two half-integer sums differ only by the initial term
  nlinarith [congrArg (fun r : ℝ => x*r) hsplit]

/-- The Laplace integral of the sine, no conditional improper exchange. -/
theorem exp_sin_integral (x c : ℝ) (hc : 0<c) :
    (∫ t in Ioi (0:ℝ), Real.exp (-c*t)*Real.sin (x*t)) =
      x/(c^2+x^2) := by
  let a : ℂ := -(c:ℂ)+(x:ℂ)*I
  have ha : a.re<0 := by dsimp [a]; simp; linarith
  have H := integral_exp_mul_complex_Ioi ha 0
  simp only [ofReal_zero,mul_zero,exp_zero,neg_div] at H
  have Iint := integrableOn_exp_mul_complex_Ioi ha 0
  have Hr := integral_im Iint
  change (∫ t in Ioi (0:ℝ), (exp (a*t)).im) =
    (∫ t in Ioi (0:ℝ), exp (a*t)).im at Hr
  rw [H] at Hr
  have he (t : ℝ) : (exp (a*t)).im=Real.exp (-c*t)*Real.sin (x*t) := by
    rw [exp_im]
    dsimp [a]
    simp [mul_comm]
  simp_rw [he] at Hr
  rw [Hr, neg_im,one_div,inv_im]
  dsimp [a]
  simp [normSq_apply,pow_two,neg_div]

/-- Integral and integrability of t exp(-ct), by Gamma(2)=1 and scaling. -/
theorem linear_exp_integrable (c : ℝ) (hc : 0<c) :
    IntegrableOn (fun t : ℝ => t*Real.exp (-c*t)) (Ioi 0) := by
  have H : IntegrableOn (fun t : ℝ => Real.exp (-t)*t) (Ioi 0) := by
    have H := Real.GammaIntegral_convergent (s:=2) (by norm_num)
    simpa only [show (2:ℝ)-1=1 by norm_num,Real.rpow_one] using H
  have H' := (integrableOn_Ioi_comp_mul_left_iff (fun t : ℝ => Real.exp (-t)*t) 0 hc).mpr (by simpa using H)
  have He := H'.const_mul c⁻¹
  have heq : (fun t : ℝ => t*Real.exp (-c*t)) =
      (fun t => c⁻¹*(Real.exp (-(c*t))*(c*t))) := by
    funext t
    rw [show -(c*t)= -c*t by ring]
    field_simp [hc.ne']
    <;> ring
  rw [heq]
  exact He

theorem linear_exp_integral (c : ℝ) (hc : 0<c) :
    (∫ t in Ioi (0:ℝ), t*Real.exp (-c*t))=1/c^2 := by
  have H0 := Real.Gamma_eq_integral (s:=2) (by norm_num)
  have H1 : (∫ t in Ioi (0:ℝ), Real.exp (-t)*t)=1 := by
    norm_num [show Real.Gamma 2=Real.Gamma (1+1) by norm_num,Real.Gamma_nat_eq_factorial] at H0
    exact H0.symm
  have H := integral_comp_mul_left_Ioi (fun t : ℝ => Real.exp (-t)*t) 0 hc
  simp only [mul_zero,smul_eq_mul,H1,mul_one] at H
  have H' : (∫ t in Ioi (0:ℝ), Real.exp (-(c*t))*(c*t)) =
      c*(∫ t in Ioi (0:ℝ), t*Real.exp (-c*t)) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    dsimp only
    rw [show -(c*t)= -c*t by ring]
    ring
  rw [H'] at H
  apply (eq_div_iff (by positivity : c^2≠0)).mpr
  have H'' := congrArg (fun t : ℝ => c*t) H
  dsimp only at H''
  rw [mul_inv_cancel₀ hc.ne'] at H''
  nlinarith

/-- Absolute-integral bound for the geometric sine terms. -/
theorem exp_sin_abs_bound (x c : ℝ) (hc : 0<c) :
    (∫ t in Ioi (0:ℝ), |Real.exp (-c*t)*Real.sin (x*t)|) ≤ |x|/c^2 := by
  have hA := linear_exp_integrable c hc
  have hB : IntegrableOn (fun t : ℝ => (|x|)*(t*Real.exp (-c*t))) (Ioi 0) := hA.const_mul _
  have hM : IntegrableOn (fun t : ℝ => |Real.exp (-c*t)*Real.sin (x*t)|) (Ioi 0) := by
    apply Integrable.mono' hB ((by fun_prop : Continuous (fun t : ℝ => |Real.exp (-c*t)*Real.sin (x*t)|))).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0<t := ht
    rw [Real.norm_eq_abs,abs_abs,abs_mul,abs_of_nonneg (Real.exp_nonneg _)]
    calc
      _ ≤ Real.exp (-c*t)*|x*t| := mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (Real.exp_nonneg _)
      _ = _ := by rw [abs_mul,abs_of_pos ht']; ring
  have H := setIntegral_mono_on hM hB measurableSet_Ioi (fun t ht => by
    have ht' : 0<t := ht
    rw [abs_mul,abs_of_nonneg (Real.exp_nonneg _)]
    calc
      _ ≤ Real.exp (-c*t)*|x*t| := mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (Real.exp_nonneg _)
      _ = _ := by rw [abs_mul,abs_of_pos ht']; ring)
  rw [integral_const_mul,linear_exp_integral c hc] at H
  simpa [div_eq_mul_inv] using H

/-- Absolute summability legitimates the sine-transform of the geometric expansion. -/
theorem sine_over_sinh (x : ℝ) (hx : 0<x) :
    (∫ t in Ioi (0:ℝ), Real.sin (x*t)/Real.sinh (t/2)) =
      Real.pi*(Real.sinh (Real.pi*x)/Real.cosh (Real.pi*x)) := by
  let F : ℕ → ℝ → ℝ := fun n t => Real.exp (-((n:ℝ)+1/2)*t)*Real.sin (x*t)
  have hi (n : ℕ) : IntegrableOn (F n) (Ioi 0) := by
    have B := (linear_exp_integrable ((n:ℝ)+1/2) (by positivity)).const_mul |x|
    apply Integrable.mono' B ((by dsimp [F]; fun_prop : Continuous (F n))).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0<t := ht
    dsimp [F]
    rw [abs_mul,abs_of_nonneg (Real.exp_nonneg _)]
    calc
      _ ≤ Real.exp (-((n:ℝ)+1/2)*t)*|x*t| := mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (Real.exp_nonneg _)
      _ = _ := by rw [abs_mul,abs_of_pos ht']; ring
  have hs : Summable (fun n : ℕ => ∫ t in Ioi (0:ℝ), ‖F n t‖) := by
    have H := (Real.summable_one_div_nat_add_rpow (1/2) 2).mpr (by norm_num)
    have H' : Summable (fun n : ℕ => 1/((n:ℝ)+1/2)^2) := H.congr (fun n => by
      rw [abs_of_nonneg (by positivity),Real.rpow_two])
    apply Summable.of_nonneg_of_le (fun n => integral_nonneg (fun _ => norm_nonneg _)) _ (H'.mul_left |x|)
    intro n
    simp only [F,Real.norm_eq_abs]
    simpa [div_eq_mul_inv] using exp_sin_abs_bound x ((n:ℝ)+1/2) (by positivity)
  have H := integral_tsum_of_summable_integral_norm hi hs
  have He (t : ℝ) (ht : 0<t) :
      (∑' n : ℕ, F n t) = Real.sin (x*t)/(2*Real.sinh (t/2)) := by
    have hr : ‖Real.exp (-t)‖<1 := by
      rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_lt_one_iff]
      linarith
    have HF (n : ℕ) : F n t = (Real.exp (-t/2)*Real.sin (x*t))*(Real.exp (-t))^n := by
      dsimp [F]
      rw [← Real.exp_nat_mul, mul_comm _ (Real.exp ((n:ℝ)* -t)),← mul_assoc,← Real.exp_add]
      congr 2 <;> ring
    simp_rw [HF,tsum_mul_left,tsum_geometric_of_norm_lt_one hr]
    rw [Real.sinh_eq]
    have E := Real.exp_ne_zero (t/2)
    have Et : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have J : Real.exp (-t) = (Real.exp (-t/2))^2 := by rw [pow_two,← Real.exp_add]; congr 1 <;> ring
    rw [J,show -t/2= -(t/2) by ring,Real.exp_neg]
    have hlt : Real.exp (t/2) > 1 := Real.one_lt_exp_iff.mpr (by linarith)
    have hne : 1-(Real.exp (t/2))⁻¹^2 ≠ 0 := by
      rw [← show (Real.exp (-(t/2)))^2 = Real.exp (-t) by rw [pow_two,← Real.exp_add]; congr 1 <;> ring] at Et
      rw [← Real.exp_neg]
      linarith
    field_simp [E,hne,ne_of_gt (show 0 < Real.exp (t/2)- (Real.exp (t/2))⁻¹ by
      rw [← Real.exp_neg,sub_pos]; apply Real.exp_lt_exp.mpr; linarith)]
    <;> ring
  have Hleft : (∑' n : ℕ, ∫ t in Ioi (0:ℝ), F n t) = x*(∑' n, term x n) := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro n
    dsimp [F,term]
    rw [exp_sin_integral x _ (by positivity)]
    ring
  rw [Hleft] at H
  have Hr : (∫ t in Ioi (0:ℝ), ∑' n, F n t) =
      (1/2)*(∫ t in Ioi (0:ℝ), Real.sin (x*t)/Real.sinh (t/2)) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [He t ht]
    ring
  rw [Hr] at H
  linarith [tanh_half_integer_series x hx]

#print axioms sine_over_sinh

#print axioms term_summable
#print axioms tanh_half_integer_series
#print axioms exp_sin_integral
#print axioms exp_sin_abs_bound

end TanhTransform
