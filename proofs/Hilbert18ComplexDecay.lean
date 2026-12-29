import Hilbert18UniformFlat
import HilbertReflectedDecay
open Filter Set Complex
open scoped Topology
namespace Hilbert18ComplexDecay
open HilbertReflectedDecay HilbertReflectedPole HilbertComplexWRegular HilbertReflectedGammaBound HilbertWFlat Hilbert18UniformFlat
set_option maxHeartbeats 1500000
theorem cosh_denom_lower_uniform (A : ℝ) (hA:0≤A) :
    ∃ R≥1, ∀ a∈Icc 0 A,∀ z : ℂ, R≤|z.re| →
      Real.exp (Real.pi*|z.re|)/4 ≤ ‖Complex.cosh ((Real.pi:ℂ)*z)-(beta a:ℂ)‖ := by
  let R := max 1 (Real.log (4*(1+|beta A|))/Real.pi)
  refine ⟨R,le_max_left _ _,?_⟩
  intro a ha z hz
  have hR : Real.log (4*(1+|beta A|))/Real.pi≤|z.re| :=
    (le_max_right _ _).trans hz
  have hE : 4*(1+|beta A|)≤Real.exp (Real.pi*|z.re|) := by
    rw [← Real.exp_log (by positivity : 0<4*(1+|beta A|))]
    apply Real.exp_le_exp.mpr
    have h := (div_le_iff₀ Real.pi_pos).mp hR
    linarith
  have hEm : Real.exp (-(Real.pi*|z.re|))≤1 := by
    apply Real.exp_le_one_iff.mpr
    exact neg_nonpos.mpr (mul_nonneg Real.pi_pos.le (abs_nonneg _))
  have H := cosh_norm_lower ((Real.pi:ℂ)*z)
  have E : |((Real.pi:ℂ)*z).re|=Real.pi*|z.re| := by
    simp [Complex.mul_re,abs_mul,abs_of_pos Real.pi_pos]
  rw [E] at H
  have HH := norm_sub_norm_le (Complex.cosh ((Real.pi:ℂ)*z)) (beta a:ℂ)
  rw [Complex.norm_real,Real.norm_eq_abs] at HH
  have Hbeta:=beta_bound A a hA ha
  rw [abs_of_pos (show 0<beta a from Real.cosh_pos _)] at HH
  have HBA:beta A≤|beta A|:=le_abs_self _
  linarith

theorem Wc_exp_decay_uniform (A : ℝ) (hA:0≤A) :
    ∃ R≥1, ∃ C>0, ∀ a∈Icc 0 A,∀ z : ℂ, R≤|z.re| →
     ‖Wc a z‖≤C*Real.exp (-Real.pi*|z.re|) := by
  obtain ⟨R,hR,H⟩ := cosh_denom_lower_uniform A hA
  let C := 8*(1+A^2)*(1+|beta A|)
  refine ⟨R,hR,C,by dsimp [C]; positivity,?_⟩
  intro a ha z hz
  have hnorm : 1≤‖z‖ := hR.trans (hz.trans (Complex.abs_re_le_norm z))
  obtain ⟨Q1,Q2⟩ := Wc_bound_aux a z hnorm
  have hc := H a ha z hz
  have hd : Complex.cosh ((Real.pi:ℂ)*z)≠(beta a:ℂ) := by
    intro e
    rw [e,sub_self,norm_zero] at hc
    linarith [Real.exp_pos (Real.pi*|z.re|)]
  unfold Wc
  rw [V_eq a z hd,norm_div,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have Hq : 0<‖z^2+1/4‖ := by nlinarith
  have Hc : 0<‖Complex.cosh ((Real.pi:ℂ)*z)-(beta a:ℂ)‖ := by
    linarith [Real.exp_pos (Real.pi*|z.re|)]
  calc
    _ = ‖z^2-(a:ℂ)^2‖/‖z^2+1/4‖*(|beta a|/‖Complex.cosh ((Real.pi:ℂ)*z)-(beta a:ℂ)‖) := by ring
    _ ≤ (2*(1+a^2))*(4*(1+|beta a|)/Real.exp (Real.pi*|z.re|)) := by
      apply mul_le_mul
      · apply (div_le_iff₀ Hq).2
        nlinarith [mul_le_mul_of_nonneg_left Q2 (show 0≤2*(1+a^2) by positivity)]
      · apply (div_le_div_iff₀ Hc (Real.exp_pos _)).2
        nlinarith [mul_le_mul_of_nonneg_left hc (show 0≤4*(1+|beta a|) by positivity),Real.exp_pos (Real.pi*|z.re|)]
      · positivity
      · positivity
    _ ≤ (2*(1+A^2))*(4*(1+|beta A|)/Real.exp (Real.pi*|z.re|)) := by
      have HA : a^2≤A^2 := pow_le_pow_left₀ ha.1 ha.2 2
      have HB : |beta a|≤|beta A| := by
        rw [abs_of_pos (show 0<beta a from Real.cosh_pos _),abs_of_pos (show 0<beta A from Real.cosh_pos _)]
        exact beta_bound A a hA ha
      gcongr
    _ = _ := by dsimp [C];rw [show -Real.pi*|z.re|=-(Real.pi*|z.re|) by ring,Real.exp_neg];ring

theorem reflected_exp_decay_uniform (A b : ℝ) (hA:0≤A) :
    ∃ R≥1, ∃ C>0, ∃ n : ℕ, ∀ a∈Icc 0 A,∀ z : ℂ, R≤|z.re| → |z.im|≤2 →
      ‖reflected a b z‖≤C*(1+|z.re|)^n*Real.exp (-Real.pi*|z.re|) := by
  obtain ⟨R,hR,C,hC,H⟩ := Wc_exp_decay_uniform A hA
  obtain ⟨D,hD,n,J⟩ := quotient_polynomial b
  refine ⟨R,hR,C*D,by positivity,n,?_⟩
  intro a ha z hz hi
  have hre : 1≤|z.re| := hR.trans hz
  have hne : z.re≠0 := by intro E; norm_num [E] at hre
  rw [reflected_eq a b z hne,norm_mul]
  exact (mul_le_mul (H a ha z hz) (J z hre hi) (norm_nonneg _) (by positivity)).trans_eq (by ring)


#print axioms cosh_denom_lower_uniform
#print axioms Wc_exp_decay_uniform
#print axioms reflected_exp_decay_uniform
end Hilbert18ComplexDecay
