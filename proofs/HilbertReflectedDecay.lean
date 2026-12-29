import HilbertReflectedPole
open Filter Set Complex
open scoped Topology
namespace HilbertReflectedDecay
open HilbertReflectedPole HilbertComplexWRegular HilbertReflectedGammaBound HilbertWFlat
set_option maxHeartbeats 1000000

theorem cosh_norm_lower (w : ℂ) :
    (Real.exp |w.re| - Real.exp (-|w.re|))/2 ≤ ‖Complex.cosh w‖ := by
  rw [Complex.cosh,norm_div]
  norm_num only [norm_ofNat]
  apply (div_le_div_iff_of_pos_right (by norm_num : (0:ℝ)<2)).2
  by_cases h : 0≤w.re
  · rw [abs_of_nonneg h]
    have H := norm_sub_norm_le (Complex.exp w) (-Complex.exp (-w))
    simpa [Complex.norm_exp,sub_neg_eq_add] using H
  · rw [abs_of_neg (lt_of_not_ge h),neg_neg]
    have H := norm_sub_norm_le (Complex.exp (-w)) (-Complex.exp w)
    simpa [Complex.norm_exp,sub_neg_eq_add,add_comm] using H

theorem cosh_denom_lower (a : ℝ) :
    ∃ R≥1, ∀ z : ℂ, R≤|z.re| →
      Real.exp (Real.pi*|z.re|)/4 ≤ ‖Complex.cosh ((Real.pi:ℂ)*z)-(beta a:ℂ)‖ := by
  let R := max 1 (Real.log (4*(1+|beta a|))/Real.pi)
  refine ⟨R,le_max_left _ _,?_⟩
  intro z hz
  have hR : Real.log (4*(1+|beta a|))/Real.pi≤|z.re| :=
    (le_max_right _ _).trans hz
  have hE : 4*(1+|beta a|)≤Real.exp (Real.pi*|z.re|) := by
    rw [← Real.exp_log (by positivity : 0<4*(1+|beta a|))]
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
  linarith

theorem Wc_bound_aux (a : ℝ) (z : ℂ) (hz : 1≤‖z‖) :
    ‖z^2-(a:ℂ)^2‖≤(1+a^2)*‖z‖^2 ∧
    ‖z‖^2/2≤‖z^2+1/4‖ := by
  constructor
  · have H := norm_sub_le (z^2) ((a:ℂ)^2)
    rw [norm_pow,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs] at H
    nlinarith [sq_nonneg a,show 1≤‖z‖^2 by nlinarith,
      mul_nonneg (sq_nonneg a) (show 0≤‖z‖^2-1 by nlinarith)]
  · have H := norm_sub_norm_le (z^2) (-(1/4:ℂ))
    rw [sub_neg_eq_add,norm_neg,norm_pow,norm_div] at H
    norm_num at H
    nlinarith

theorem Wc_exp_decay (a : ℝ) :
    ∃ R≥1, ∃ C>0, ∀ z : ℂ, R≤|z.re| →
     ‖Wc a z‖≤C*Real.exp (-Real.pi*|z.re|) := by
  obtain ⟨R,hR,H⟩ := cosh_denom_lower a
  let C := 8*(1+a^2)*(1+|beta a|)
  refine ⟨R,hR,C,by dsimp [C]; positivity,?_⟩
  intro z hz
  have hnorm : 1≤‖z‖ := hR.trans (hz.trans (Complex.abs_re_le_norm z))
  obtain ⟨Q1,Q2⟩ := Wc_bound_aux a z hnorm
  have hc := H z hz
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
    _ = _ := by dsimp [C];rw [show -Real.pi*|z.re|=-(Real.pi*|z.re|) by ring,Real.exp_neg];ring

theorem reflected_exp_decay (a b : ℝ) :
    ∃ R≥1, ∃ C>0, ∃ n : ℕ, ∀ z : ℂ, R≤|z.re| → |z.im|≤2 →
      ‖reflected a b z‖≤C*(1+|z.re|)^n*Real.exp (-Real.pi*|z.re|) := by
  obtain ⟨R,hR,C,hC,H⟩ := Wc_exp_decay a
  obtain ⟨D,hD,n,J⟩ := quotient_polynomial b
  refine ⟨R,hR,C*D,by positivity,n,?_⟩
  intro z hz hi
  have hre : 1≤|z.re| := hR.trans hz
  have hne : z.re≠0 := by intro E; norm_num [E] at hre
  rw [reflected_eq a b z hne,norm_mul]
  exact (mul_le_mul (H z hz) (J z hre hi) (norm_nonneg _) (by positivity)).trans_eq (by ring)

#print axioms cosh_norm_lower
#print axioms cosh_denom_lower
#print axioms Wc_bound_aux
#print axioms Wc_exp_decay
#print axioms reflected_exp_decay
end HilbertReflectedDecay
