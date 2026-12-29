import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import HilbertReflectedSubtract
import HilbertReflectedDecay
open Filter Set Complex
open scoped Topology
namespace HilbertSubtractedDecay
open HilbertReflectedPole HilbertReflectedSubtract HilbertReflectedDecay
set_option maxHeartbeats 1000000

theorem poly_exp_eventual (C : ℝ) (n : ℕ) :
    ∃ R≥2, ∀ x≥R, C*(1+x)^n*Real.exp (-Real.pi*x)≤1/(1+x^2) := by
  have H := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((n+2:ℕ):ℝ) Real.pi Real.pi_pos
  have H' : Tendsto (fun x : ℝ => (C*Real.exp Real.pi)*((1+x)^(n+2)*Real.exp (-Real.pi*(1+x)))) atTop (𝓝 0) := by
    have J : Tendsto (fun x:ℝ=>1+x) atTop atTop := tendsto_const_nhds.add_atTop tendsto_id
    have HH : Tendsto (fun x : ℝ => x^(n+2)*Real.exp (-Real.pi*x)) atTop (𝓝 0) := by
      simpa only [Real.rpow_natCast] using H
    have K := HH.comp J
    have KK := tendsto_const_nhds (x:=C*Real.exp Real.pi) |>.mul K
    simpa only [Function.comp_apply,mul_zero] using KK
  have H'' := H'.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))
  obtain ⟨R,hR⟩ := eventually_atTop.1 H''
  refine ⟨max R 2,le_max_right _ _,?_⟩
  intro x hx
  have x0 : 0≤x := by linarith [(le_max_right R (2:ℝ)).trans hx]
  have Y := hR x ((le_max_left _ _).trans hx)
  have E : Real.exp Real.pi*Real.exp (-Real.pi*(1+x))=Real.exp (-Real.pi*x) := by rw [← Real.exp_add];congr 1;ring
  have Y' : C*(1+x)^(n+2)*Real.exp (-Real.pi*x)<1 := by
    rw [← E]
    convert Y using 1 <;> ring
  by_cases hC : 0≤C
  · apply (le_div_iff₀ (by positivity : 0<1+x^2)).2
    calc
      _ ≤ (C*(1+x)^n*Real.exp (-Real.pi*x))*(1+x)^2 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith
      _ = C*(1+x)^(n+2)*Real.exp (-Real.pi*x) := by rw [pow_add];ring
      _ ≤ 1 := Y'.le
  · have H0 : C*(1+x)^n*Real.exp (-Real.pi*x)≤0 := by
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hC) (by positivity)) (by positivity)
    exact H0.trans (by positivity)

theorem rational_decay (z : ℂ) (hz : 2≤|z.re|) :
    ‖(2*I)/(z^2+1)‖≤4/(1+z.re^2) := by
  have H := norm_sub_norm_le (z^2) (-(1:ℂ))
  rw [sub_neg_eq_add,norm_neg,norm_pow,norm_one] at H
  have H0 : z.re^2≤‖z‖^2 := by
    have E := pow_le_pow_left₀ (abs_nonneg z.re) (Complex.abs_re_le_norm z) 2
    norm_num [sq_abs] at E; exact E
  have H1 : 4≤z.re^2 := by
    have E := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) hz 2
    norm_num [sq_abs] at E; exact E
  have H2 : (1+z.re^2)/2≤‖z^2+1‖ := by linarith
  have HP : 0<‖z^2+1‖ := by linarith
  rw [norm_div,norm_mul,norm_I,mul_one]
  norm_num only [norm_ofNat]
  apply (div_le_div_iff₀ HP (by positivity)).2
  linarith

theorem subtracted_tail (a b : ℝ) :
    ∃ R≥2,∀ z : ℂ,R≤|z.re| → |z.im|≤2 →
      ‖subtracted a b z‖≤(1+4*‖residue a b‖)/(1+z.re^2) := by
  obtain ⟨R,hR,C,hC,n,H⟩:=reflected_exp_decay a b
  obtain ⟨S,hS,J⟩:=poly_exp_eventual C n
  refine ⟨max R S,(hS.trans (le_max_right _ _)),?_⟩
  intro z hz hi
  have hzR : R≤|z.re| := (le_max_left _ _).trans hz
  have hzS : S≤|z.re| := (le_max_right _ _).trans hz
  have hz2 : 2≤|z.re| := hS.trans hzS
  have hzI : z≠I := by intro E;norm_num [E] at hz2
  have hzNI : z≠-I := by intro E;norm_num [E] at hz2
  rw [subtracted_eq a b z hzI hzNI]
  have H0 := (H z hzR hi).trans (J |z.re| hzS)
  rw [sq_abs] at H0
  calc
    _ ≤ ‖reflected a b z‖ + ‖residue a b*(2*I)/(z^2+1)‖ := norm_sub_le _ _
    _ ≤ 1/(1+z.re^2)+‖residue a b‖*(4/(1+z.re^2)) := by
      rw [mul_div_assoc,norm_mul]
      exact add_le_add H0 (mul_le_mul_of_nonneg_left (rational_decay z hz2) (norm_nonneg _))
    _ = _ := by ring

#print axioms poly_exp_eventual
#print axioms rational_decay
#print axioms subtracted_tail
end HilbertSubtractedDecay
