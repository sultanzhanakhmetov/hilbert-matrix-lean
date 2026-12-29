import FourierC3
open MeasureTheory Filter Set Complex
open scoped Topology ENNReal NNReal Real BigOperators
namespace FourierC5
set_option maxHeartbeats 1500000
open FourierC3
local instance : Fact (0<P) := ⟨P_pos⟩

theorem coeff_fifth (f : ℝ → ℂ) (hf : ContDiff ℝ 5 f) (hp : Function.Periodic f P)
    (n : ℤ) (hn : n≠0) :
    coeff (deriv (deriv (deriv (deriv (deriv f))))) n=(Complex.I*(n:ℂ))^5*coeff f n := by
  have h1 : ContDiff ℝ 4 (deriv f) := hf.deriv'
  have h2 : ContDiff ℝ 3 (deriv (deriv f)) := h1.deriv'
  have hp1 := deriv_periodic hp
  have hp2 := deriv_periodic hp1
  have E0 : f 0=f P := by simpa using (hp 0).symm
  have E1 : deriv f 0=deriv f P := by simpa using (hp1 0).symm
  rw [coeff_third _ h2 hp2 n hn,
    coeff_deriv _ _ h1.continuous h2.continuous
      (fun x => (h1.differentiable (by norm_num) x).hasDerivAt) E1 n hn,
    coeff_deriv _ _ hf.continuous h1.continuous
      (fun x => (hf.differentiable (by norm_num) x).hasDerivAt) E0 n hn]
  ring
theorem coeff_weighted_sq5 (f : ℝ → ℂ) (hf : ContDiff ℝ 5 f) (hp : Function.Periodic f P) :
    Summable (fun n : ℤ => ‖coeff f n‖^2*(n:ℝ)^10) := by
  have h1 : ContDiff ℝ 4 (deriv f) := hf.deriv'
  have h2 : ContDiff ℝ 3 (deriv (deriv f)) := h1.deriv'
  have h3 : ContDiff ℝ 2 (deriv (deriv (deriv f))) := h2.deriv'
  have h4 : ContDiff ℝ 1 (deriv (deriv (deriv (deriv f)))) := h3.deriv'
  have h5 : ContDiff ℝ 0 (deriv (deriv (deriv (deriv (deriv f))))) := h4.deriv'
  have hp5 := deriv_periodic (deriv_periodic (deriv_periodic (deriv_periodic (deriv_periodic hp))))
  have E5 : deriv (deriv (deriv (deriv (deriv f)))) 0=deriv (deriv (deriv (deriv (deriv f)))) P := by
    simpa using (hp5 0).symm
  apply Summable.of_nonneg_of_le (fun n => mul_nonneg (sq_nonneg _) (by positivity)) _
    (coeff_sq_summable _ h5.continuous E5)
  intro n
  by_cases hn : n=0
  · subst n
    simp
  · rw [coeff_fifth f hf hp n hn,norm_mul,norm_pow,norm_mul,Complex.norm_I,one_mul,
      Complex.norm_intCast]
    rw [mul_pow]
    have E : (|(n:ℝ)|^5)^2=(n:ℝ)^10 := by
      calc
        _ = (|(n:ℝ)|^2)^5 := by ring
        _ = _ := by rw [sq_abs]; ring
    rw [E]
    exact le_of_eq (by ring)


/-- Elementary ℓ²-to-weighted-ℓ¹ conversion. -/
theorem weighted_norm_summable5 (a : ℕ → ℂ)
    (h : Summable (fun n => ‖a n‖^2*((n:ℝ)+1)^10)) :
    Summable (fun n => ‖a n‖*((n:ℝ)+1)^4) := by
  let b : ℕ→ℂ := fun n=>a n * ((((n:ℝ)+1)^2:ℝ):ℂ)
  have E (n:ℕ): ‖b n‖=‖a n‖*((n:ℝ)+1)^2 := by
    unfold b
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  have HS : Summable (fun n=>‖b n‖^2*((n:ℝ)+1)^6) := h.congr (fun n=>by rw [E];ring)
  exact (weighted_norm_summable b HS).congr (fun n=>by rw [E];ring)

theorem coeff_pos_weighted5 (f : ℝ → ℂ) (hf : ContDiff ℝ 5 f) (hp : Function.Periodic f P) :
    Summable (fun n : ℕ => ‖coeff f ((n:ℤ)+1)‖*((n:ℝ)+1)^4) := by
  apply weighted_norm_summable5
  have H := (coeff_weighted_sq5 f hf hp).comp_injective
    (show Function.Injective (fun n : ℕ => (n:ℤ)+1) by intro a b h; change (a:ℤ)+1=(b:ℤ)+1 at h; omega)
  simpa only [Function.comp_def,Int.cast_add,Int.cast_natCast,Int.cast_one] using H

theorem coeff_neg_weighted5 (f : ℝ → ℂ) (hf : ContDiff ℝ 5 f) (hp : Function.Periodic f P) :
    Summable (fun n : ℕ => ‖coeff f (-((n:ℤ)+1))‖*((n:ℝ)+1)^4) := by
  apply weighted_norm_summable5
  have H := (coeff_weighted_sq5 f hf hp).comp_injective
    (show Function.Injective (fun n : ℕ => -((n:ℤ)+1)) by intro a b h; change -((a:ℤ)+1)=-((b:ℤ)+1) at h; omega)
  simpa only [Function.comp_def,Int.cast_add,Int.cast_neg,Int.cast_natCast,Int.cast_one,show ∀ x : ℝ, (-x)^10=x^10 by intro x; ring] using H

theorem cosineCoeff_weighted5 (f : ℝ → ℂ) (hf : ContDiff ℝ 5 f) (hp : Function.Periodic f P) :
    Summable (fun n => |cosineCoeff f n| *((n:ℝ)+1)^4) := by
  have H1 := coeff_pos_weighted5 f hf hp
  have H2 := coeff_neg_weighted5 f hf hp
  apply Summable.of_nonneg_of_le (fun n => mul_nonneg (abs_nonneg _) (by positivity)) _ (H1.add H2)
  intro n
  have H := (abs_add_le (coeff f ((n:ℤ)+1)).re (coeff f (-((n:ℤ)+1))).re).trans
    (add_le_add (Complex.abs_re_le_norm (coeff f ((n:ℤ)+1))) (Complex.abs_re_le_norm (coeff f (-((n:ℤ)+1)))))
  unfold cosineCoeff
  exact (mul_le_mul_of_nonneg_right H (by positivity)).trans_eq (by ring)


#print axioms coeff_fifth
#print axioms coeff_weighted_sq5
#print axioms weighted_norm_summable5
#print axioms coeff_pos_weighted5
#print axioms coeff_neg_weighted5
#print axioms cosineCoeff_weighted5
end FourierC5
