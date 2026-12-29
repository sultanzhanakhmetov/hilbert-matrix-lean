import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Tactic

open MeasureTheory Filter Set Complex
open scoped Topology ENNReal NNReal Real BigOperators
namespace FourierC3

noncomputable def P : ℝ := 2*Real.pi
theorem P_pos : 0<P := by unfold P; positivity
local instance : Fact (0<P) := ⟨P_pos⟩

noncomputable def coeff (f : ℝ → ℂ) (n : ℤ) : ℂ :=
  fourierCoeffOn P_pos f n

noncomputable def circleMap (f : ℝ → ℂ) (hf : Continuous f) (hper : f 0=f P) :
    C(AddCircle P, ℂ) :=
  ⟨AddCircle.liftIoc P 0 f,AddCircle.liftIoc_zero_continuous hper hf.continuousOn⟩

theorem coeff_circle (f : ℝ → ℂ) (hf : Continuous f) (hp : f 0=f P) (n : ℤ) :
    fourierCoeff (circleMap f hf hp) n=coeff f n := by
  unfold circleMap coeff
  have H := @fourierCoeff_liftIoc_eq P ⟨P_pos⟩ 0 f n
  simpa using H

/-- Parseval supplies square summability directly from the Hilbert basis. -/
theorem coeff_sq_summable (f : ℝ → ℂ) (hf : Continuous f) (hp : f 0=f P) :
    Summable (fun n : ℤ => ‖coeff f n‖^2) := by
  let F : C(AddCircle P, ℂ) := circleMap f hf hp
  let v := ContinuousMap.toLp (E:=ℂ) 2 AddCircle.haarAddCircle ℂ F
  have H := (lp.memℓp (fourierBasis.repr v)).summable (by norm_num : 0<(2:ℝ≥0∞).toReal)
  have E (n : ℤ) : fourierBasis.repr v n = coeff f n := by
    rw [fourierBasis_repr]
    change fourierCoeff (ContinuousMap.toLp (E:=ℂ) 2 AddCircle.haarAddCircle ℂ F) n = _
    rw [fourierCoeff_toLp]
    exact coeff_circle f hf hp n
  simpa only [E,ENNReal.toReal_ofNat,Real.rpow_two] using H

/-- On a periodic interval of angular length 2π, differentiating
multiplies the Fourier coefficient by i n. -/
theorem coeff_deriv (f g : ℝ → ℂ) (hf : Continuous f) (hg : Continuous g)
    (hfg : ∀ x, HasDerivAt f (g x) x) (hp : f 0=f P)
    (n : ℤ) (hn : n≠0) :
    coeff g n=(Complex.I*(n:ℂ))*coeff f n := by
  have H := fourierCoeffOn_of_hasDeriv_right P_pos hn hf.continuousOn
    (fun x _ => (hfg x).hasDerivWithinAt) (hg.intervalIntegrable 0 P)
  change coeff f n = 1/(-2*Real.pi*Complex.I*(n:ℂ))*
    (fourier (-n) ((0:ℝ):AddCircle (P-0))*(f P-f 0) -
      ((P:ℂ)-0)*coeff g n) at H
  rw [← hp,sub_self,mul_zero,zero_sub,sub_zero] at H
  unfold P at H
  push_cast at H
  have Hn : (n:ℂ)≠0 := by exact_mod_cast hn
  have Hp : (Real.pi:ℂ)≠0 := by exact_mod_cast Real.pi_ne_zero
  field_simp [Hn,Hp,Complex.I_ne_zero] at H
  rw [← H]
  ring

theorem deriv_periodic {f : ℝ → ℂ} (hp : Function.Periodic f P) :
    Function.Periodic (deriv f) P := by
  intro x
  rw [← deriv_comp_add_const]
  congr 1
  funext y
  exact hp y

theorem coeff_third (f : ℝ → ℂ) (hf : ContDiff ℝ 3 f) (hp : Function.Periodic f P)
    (n : ℤ) (hn : n≠0) :
    coeff (deriv (deriv (deriv f))) n=(Complex.I*(n:ℂ))^3*coeff f n := by
  have h1 : ContDiff ℝ 2 (deriv f) := hf.deriv'
  have h2 : ContDiff ℝ 1 (deriv (deriv f)) := h1.deriv'
  have h3 : ContDiff ℝ 0 (deriv (deriv (deriv f))) := h2.deriv'
  have hp1 := deriv_periodic hp
  have hp2 := deriv_periodic hp1
  have E0 : f 0=f P := by simpa using (hp 0).symm
  have E1 : deriv f 0=deriv f P := by simpa using (hp1 0).symm
  have E2 : deriv (deriv f) 0=deriv (deriv f) P := by simpa using (hp2 0).symm
  rw [coeff_deriv _ _ h2.continuous h3.continuous
    (fun x => (h2.differentiable (by norm_num) x).hasDerivAt) E2 n hn,
    coeff_deriv _ _ h1.continuous h2.continuous
    (fun x => (h1.differentiable (by norm_num) x).hasDerivAt) E1 n hn,
    coeff_deriv _ _ hf.continuous h1.continuous
    (fun x => (hf.differentiable (by norm_num) x).hasDerivAt) E0 n hn]
  ring

theorem coeff_weighted_sq (f : ℝ → ℂ) (hf : ContDiff ℝ 3 f) (hp : Function.Periodic f P) :
    Summable (fun n : ℤ => ‖coeff f n‖^2*(n:ℝ)^6) := by
  have h1 : ContDiff ℝ 2 (deriv f) := hf.deriv'
  have h2 : ContDiff ℝ 1 (deriv (deriv f)) := h1.deriv'
  have h3 : ContDiff ℝ 0 (deriv (deriv (deriv f))) := h2.deriv'
  have hp3 := deriv_periodic (deriv_periodic (deriv_periodic hp))
  have E3 : deriv (deriv (deriv f)) 0=deriv (deriv (deriv f)) P := by
    simpa using (hp3 0).symm
  apply Summable.of_nonneg_of_le (fun n => mul_nonneg (sq_nonneg _) (by positivity)) _
    (coeff_sq_summable _ h3.continuous E3)
  intro n
  by_cases hn : n=0
  · subst n
    simp
  · rw [coeff_third f hf hp n hn,norm_mul,norm_pow,norm_mul,Complex.norm_I,one_mul,
      Complex.norm_intCast]
    rw [mul_pow]
    have E : (|(n:ℝ)|^3)^2=(n:ℝ)^6 := by
      calc
        _ = (|(n:ℝ)|^2)^3 := by ring
        _ = _ := by rw [sq_abs]; ring
    rw [E]
    exact le_of_eq (by ring)


/-- Elementary ℓ²-to-weighted-ℓ¹ conversion. -/
theorem weighted_norm_summable (a : ℕ → ℂ)
    (h : Summable (fun n => ‖a n‖^2*((n:ℝ)+1)^6)) :
    Summable (fun n => ‖a n‖*((n:ℝ)+1)^2) := by
  have H := (Real.summable_one_div_nat_add_rpow 1 2).mpr (by norm_num)
  have H' : Summable (fun n : ℕ => 1/((n:ℝ)+1)^2) := H.congr (fun n => by
    rw [abs_of_nonneg (by positivity),Real.rpow_two])
  apply Summable.of_nonneg_of_le (fun n => mul_nonneg (norm_nonneg _) (sq_nonneg _)) _
    ((h.add H').mul_left (1/2:ℝ))
  intro n
  have hn : 0<(n:ℝ)+1 := by positivity
  have HE : ‖a n‖*((n:ℝ)+1)^2 = (‖a n‖*((n:ℝ)+1)^3)*((n:ℝ)+1)⁻¹ := by
    field_simp [hn.ne']
    <;> ring
  rw [HE]
  have HS : 0≤(‖a n‖*((n:ℝ)+1)^3-((n:ℝ)+1)⁻¹)^2 := sq_nonneg _
  have Hsq : (‖a n‖*((n:ℝ)+1)^3)^2=‖a n‖^2*((n:ℝ)+1)^6 := by ring
  have Hinv : (((n:ℝ)+1)⁻¹)^2=1/((n:ℝ)+1)^2 := by rw [inv_pow,one_div]
  nlinarith only [HS,Hsq,Hinv]

theorem coeff_pos_weighted (f : ℝ → ℂ) (hf : ContDiff ℝ 3 f) (hp : Function.Periodic f P) :
    Summable (fun n : ℕ => ‖coeff f ((n:ℤ)+1)‖*((n:ℝ)+1)^2) := by
  apply weighted_norm_summable
  have H := (coeff_weighted_sq f hf hp).comp_injective
    (show Function.Injective (fun n : ℕ => (n:ℤ)+1) by intro a b h; change (a:ℤ)+1=(b:ℤ)+1 at h; omega)
  simpa only [Function.comp_def,Int.cast_add,Int.cast_natCast,Int.cast_one] using H

theorem coeff_neg_weighted (f : ℝ → ℂ) (hf : ContDiff ℝ 3 f) (hp : Function.Periodic f P) :
    Summable (fun n : ℕ => ‖coeff f (-((n:ℤ)+1))‖*((n:ℝ)+1)^2) := by
  apply weighted_norm_summable
  have H := (coeff_weighted_sq f hf hp).comp_injective
    (show Function.Injective (fun n : ℕ => -((n:ℤ)+1)) by intro a b h; change -((a:ℤ)+1)=-((b:ℤ)+1) at h; omega)
  simpa only [Function.comp_def,Int.cast_add,Int.cast_neg,Int.cast_natCast,Int.cast_one,show ∀ x : ℝ, (-x)^6=x^6 by intro x; ring] using H

theorem norm_summable_of_weighted (a : ℕ → ℂ)
    (ha : Summable (fun n => ‖a n‖*((n:ℝ)+1)^2)) : Summable a := by
  apply Summable.of_norm_bounded ha
  intro n
  have H : (1:ℝ)≤((n:ℝ)+1)^2 := by nlinarith [show 0≤(n:ℝ) by positivity]
  simpa using mul_le_mul_of_nonneg_left H (norm_nonneg (a n))

theorem coeff_summable (f : ℝ → ℂ) (hf : ContDiff ℝ 3 f) (hp : Function.Periodic f P) :
    Summable (coeff f) := by
  apply Summable.of_add_one_of_neg_add_one
  · exact norm_summable_of_weighted _ (coeff_pos_weighted f hf hp)
  · exact norm_summable_of_weighted _ (coeff_neg_weighted f hf hp)

/-- Sum of the real parts of the positive and negative frequencies. This
is the cosine coefficient of the symmetrized periodic function. -/
noncomputable def cosineCoeff (f : ℝ → ℂ) (n : ℕ) : ℝ :=
  (coeff f ((n:ℤ)+1)).re+(coeff f (-((n:ℤ)+1))).re

theorem cosineCoeff_weighted (f : ℝ → ℂ) (hf : ContDiff ℝ 3 f) (hp : Function.Periodic f P) :
    Summable (fun n => |cosineCoeff f n| *((n:ℝ)+1)^2) := by
  have H1 := coeff_pos_weighted f hf hp
  have H2 := coeff_neg_weighted f hf hp
  apply Summable.of_nonneg_of_le (fun n => mul_nonneg (abs_nonneg _) (sq_nonneg _)) _ (H1.add H2)
  intro n
  have H := (abs_add_le (coeff f ((n:ℤ)+1)).re (coeff f (-((n:ℤ)+1))).re).trans
    (add_le_add (Complex.abs_re_le_norm (coeff f ((n:ℤ)+1))) (Complex.abs_re_le_norm (coeff f (-((n:ℤ)+1)))))
  unfold cosineCoeff
  exact (mul_le_mul_of_nonneg_right H (sq_nonneg _)).trans_eq (by ring)

theorem circleMap_apply (f : ℝ → ℂ) (hf : Continuous f) (hp : f 0=f P)
    {θ : ℝ} (hθ : θ∈Icc 0 P) : circleMap f hf hp (θ:AddCircle P)=f θ := by
  by_cases hz : θ=0
  · subst θ
    change AddCircle.liftIoc P 0 f ((0:ℝ):AddCircle P)=f 0
    rw [show ((0:ℝ):AddCircle P)=(P:AddCircle P) by simp [AddCircle.coe_period],
      AddCircle.liftIoc_zero_coe_apply ⟨P_pos,le_rfl⟩,hp]
  · exact AddCircle.liftIoc_zero_coe_apply ⟨lt_of_le_of_ne hθ.1 (Ne.symm hz),hθ.2⟩

theorem fourier_angular (n : ℤ) (θ : ℝ) :
    fourier n (θ:AddCircle P)=Complex.exp (Complex.I*(n:ℂ)*(θ:ℂ)) := by
  rw [fourier_coe_apply]
  unfold P
  congr 1
  push_cast
  field_simp [Real.pi_ne_zero]
  <;> ring

theorem fourier_reflect (n : ℤ) (θ : ℝ) :
    fourier n ((P-θ):AddCircle P)=Complex.exp (-(Complex.I*(n:ℂ)*(θ:ℂ))) := by
  rw [← AddCircle.coe_sub,show P-θ=(-θ)+P by ring,AddCircle.coe_add_period,fourier_angular]
  push_cast
  congr 1
  ring

theorem pointwise_cosine_series (f : ℝ → ℂ) (hf : ContDiff ℝ 3 f)
    (hp : Function.Periodic f P) (θ : ℝ) (hθ : θ∈Icc 0 P)
    (href : f (P-θ)=f θ) :
    HasSum (fun n : ℤ => (coeff f n).re*Real.cos ((n:ℝ)*θ)) (f θ).re := by
  have h0 : f 0=f P := by simpa using (hp 0).symm
  let F := circleMap f hf.continuous h0
  have Hs : Summable (fourierCoeff F) := by
    have H := coeff_summable f hf hp
    have E (n : ℤ) : fourierCoeff F n=coeff f n := coeff_circle f hf.continuous h0 n
    rw [show fourierCoeff F=coeff f by funext n; exact E n]
    exact H
  have H1 := has_pointwise_sum_fourier_series_of_summable Hs (θ:AddCircle P)
  have H2 := has_pointwise_sum_fourier_series_of_summable Hs ((P-θ):AddCircle P)
  have E (n : ℤ) : fourierCoeff F n=coeff f n := coeff_circle f hf.continuous h0 n
  have Hθ2 : P-θ∈Icc 0 P := ⟨by linarith [hθ.2],by linarith [hθ.1]⟩
  have E1 : F (θ:AddCircle P)=f θ := circleMap_apply f hf.continuous h0 hθ
  have E2 : F ((P-θ):AddCircle P)=f θ := (circleMap_apply f hf.continuous h0 Hθ2).trans href
  rw [E1] at H1
  rw [E2] at H2
  simp_rw [E,smul_eq_mul,fourier_angular] at H1
  simp_rw [E,smul_eq_mul,fourier_reflect] at H2
  have H := (H1.add H2).mul_left (1/2:ℂ)
  have HR := Complex.reCLM.hasSum H
  have EL : Complex.re ((1/2:ℂ)*(f θ+f θ))=(f θ).re := by
    rw [show (1/2:ℂ)*(f θ+f θ)=f θ by ring]
  change HasSum _ (Complex.re ((1/2:ℂ)*(f θ+f θ))) at HR
  rw [EL] at HR
  have EF : (fun n : ℤ => Complex.re ((1/2:ℂ)*
      (coeff f n*Complex.exp (Complex.I*(n:ℂ)*(θ:ℂ))+
       coeff f n*Complex.exp (-(Complex.I*(n:ℂ)*(θ:ℂ)))))) =
      fun n => (coeff f n).re*Real.cos ((n:ℝ)*θ) := by
    funext n
    let z : ℝ := (n:ℝ)*θ
    have Epos : Complex.I*(n:ℂ)*(θ:ℂ)=(z:ℂ)*Complex.I := by dsimp [z]; push_cast; ring
    have Eneg : -(Complex.I*(n:ℂ)*(θ:ℂ))=(-(z:ℂ))*Complex.I := by rw [Epos]; ring
    rw [Eneg,Epos,Complex.exp_mul_I,Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg]
    have E : (1/2:ℂ)*(coeff f n*(Complex.cos (z:ℂ)+Complex.sin (z:ℂ)*Complex.I)+
        coeff f n*(Complex.cos (z:ℂ)+(-Complex.sin (z:ℂ))*Complex.I)) =
        coeff f n*Complex.cos (z:ℂ) := by ring
    rw [E,← Complex.ofReal_cos,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]

  change HasSum (fun n : ℤ => Complex.re ((1/2:ℂ)*
      (coeff f n*Complex.exp (Complex.I*(n:ℂ)*(θ:ℂ))+
       coeff f n*Complex.exp (-(Complex.I*(n:ℂ)*(θ:ℂ)))))) _ at HR
  rw [EF] at HR
  exact HR

theorem cosine_expansion (f : ℝ → ℂ) (hf : ContDiff ℝ 3 f)
    (hp : Function.Periodic f P) (θ : ℝ) (hθ : θ∈Icc 0 P)
    (href : f (P-θ)=f θ) :
    (f θ).re=(coeff f 0).re+∑' n : ℕ, cosineCoeff f n * Real.cos (((n:ℝ)+1)*θ) := by
  let F : ℤ → ℝ := fun n => (coeff f n).re * Real.cos ((n:ℝ)*θ)
  have H := pointwise_cosine_series f hf hp θ hθ href
  change HasSum F (f θ).re at H
  have H1 := H.summable.comp_injective (show Function.Injective (fun n : ℕ => (n:ℤ)+1) by intro a b h; change (a:ℤ)+1=(b:ℤ)+1 at h; omega)
  have H2 := H.summable.comp_injective (show Function.Injective (fun n : ℕ => -((n:ℤ)+1)) by intro a b h; change -((a:ℤ)+1)=-((b:ℤ)+1) at h; omega)
  rw [← H.tsum_eq,tsum_of_add_one_of_neg_add_one H1 H2]
  have HE (n : ℕ) : F ((n:ℤ)+1)+F (-((n:ℤ)+1)) =
      cosineCoeff f n*Real.cos (((n:ℝ)+1)*θ) := by
    unfold F cosineCoeff
    push_cast
    rw [neg_mul,Real.cos_neg]
    ring
  change Summable (fun n : ℕ => F ((n:ℤ)+1)) at H1
  change Summable (fun n : ℕ => F (-((n:ℤ)+1))) at H2
  rw [← tsum_congr HE,H1.tsum_add H2]
  simp [F]
  ring

#print axioms cosineCoeff_weighted
#print axioms cosine_expansion
#print axioms coeff_sq_summable
#print axioms coeff_deriv
#print axioms coeff_third
#print axioms coeff_weighted_sq
end FourierC3
