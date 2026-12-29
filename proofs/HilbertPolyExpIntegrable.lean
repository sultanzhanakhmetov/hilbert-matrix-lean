import LogFourierKernel
open Filter Set MeasureTheory
open scoped Topology
namespace HilbertPolyExpIntegrable
set_option maxHeartbeats 1000000

noncomputable def major (p : ℕ) (c x : ℝ) : ℝ := (1+|x|)^p*Real.exp (-c*|x|)

theorem major_bound (p : ℕ) (c : ℝ) (hc : 0<c) :
    ∃ B>0,∀ x:ℝ,major p c x≤B*Real.exp (-(c/2)*|x|) := by
  let B := (p.factorial:ℝ)/(c/2)^p*Real.exp (c/2)
  refine ⟨B,by dsimp [B];positivity,?_⟩
  intro x
  have H := Real.pow_div_factorial_le_exp ((c/2)*(1+|x|)) (show 0≤(c/2)*(1+|x|) by positivity) p
  have hfac : 0<(p.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos p
  have hp : 0<(c/2)^p := by positivity
  rw [mul_pow] at H
  have HH : (1+|x|)^p≤(p.factorial:ℝ)/(c/2)^p*Real.exp ((c/2)*(1+|x|)) := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hp).2
    have H' := (div_le_iff₀ hfac).mp H
    linarith
  unfold major
  calc
    _ ≤ ((p.factorial:ℝ)/(c/2)^p*Real.exp ((c/2)*(1+|x|)))*Real.exp (-c*|x|) :=
      mul_le_mul_of_nonneg_right HH (Real.exp_pos _).le
    _ = B*Real.exp (-(c/2)*|x|) := by
      dsimp [B]
      rw [mul_assoc,← Real.exp_add,mul_assoc,← Real.exp_add]
      congr 2
      ring

theorem major_integrable (p : ℕ) (c : ℝ) (hc : 0<c) : Integrable (major p c) := by
  obtain ⟨B,hB,H⟩ := major_bound p c hc
  apply Integrable.mono' ((LogFourierKernel.exp_abs_integrable (c/2) (by positivity)).const_mul B)
    (by unfold major;fun_prop : Continuous (major p c)).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (by unfold major;positivity)]
  exact H x

theorem norm_integral_bound (f : ℝ→ℂ) (p : ℕ) (c K : ℝ) (hc : 0<c) (hK : 0≤K)
    (hf : AEStronglyMeasurable f) (H : ∀ x, ‖f x‖≤K*major p c x) :
    Integrable f ∧ (∫ x:ℝ,‖f x‖)≤K*(∫ x:ℝ,major p c x) := by
  have I := (major_integrable p c hc).const_mul K
  have J := I.mono' hf (ae_of_all _ H)
  refine ⟨J,?_⟩
  rw [← integral_const_mul]
  exact integral_mono J.norm I H

#print axioms major_integrable
#print axioms norm_integral_bound
end HilbertPolyExpIntegrable
