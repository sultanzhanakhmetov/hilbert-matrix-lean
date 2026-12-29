import FourierC3
import Mathlib.Analysis.MeanInequalities

open MeasureTheory Filter Set Complex
open scoped Topology ENNReal NNReal Real
namespace FourierC3Bound
open FourierC3
local instance : Fact (0<P) := ⟨P_pos⟩

theorem coeff_sq_bound (f : ℝ → ℂ) (hf : Continuous f) (hp : f 0=f P)
    (M : ℝ) (hM : 0≤M) (hb : ∀ x∈Icc 0 P, ‖f x‖≤M) :
    (∑' n : ℤ, ‖coeff f n‖^2)≤M^2 := by
  let F : C(AddCircle P, ℂ) := circleMap f hf hp
  let v := ContinuousMap.toLp (E:=ℂ) 2 AddCircle.haarAddCircle ℂ F
  have Hpoint (x : AddCircle P) : ‖F x‖≤M := by
    change ‖f (AddCircle.equivIoc P 0 x).val‖≤M
    have hx := (AddCircle.equivIoc P 0 x).property
    exact hb _ ⟨hx.1.le,by simpa using hx.2⟩
  have hv : ‖v‖≤M := by
    have H := Lp.norm_le_of_ae_bound (f:=v) hM (by
      filter_upwards [ContinuousMap.coeFn_toAEEqFun AddCircle.haarAddCircle F] with x hx
      change v x=F x at hx
      rw [hx]
      exact Hpoint x)
    simpa [measureUnivNNReal] using H
  have E (n : ℤ) : fourierBasis.repr v n=coeff f n := by
    rw [fourierBasis_repr]
    change fourierCoeff (ContinuousMap.toLp (E:=ℂ) 2 AddCircle.haarAddCircle ℂ F) n=_
    rw [fourierCoeff_toLp]
    exact coeff_circle f hf hp n
  have H := lp.norm_rpow_eq_tsum (by norm_num : 0<(2:ℝ≥0∞).toReal) (fourierBasis.repr v)
  simp only [ENNReal.toReal_ofNat,Real.rpow_two,E,LinearIsometryEquiv.norm_map] at H
  rw [← H]
  exact pow_le_pow_left₀ (norm_nonneg _) hv 2

theorem coeff_weighted_square_bound (f : ℝ → ℂ) (hf : ContDiff ℝ 3 f)
    (hp : Function.Periodic f P) (M : ℝ) (hM : 0≤M)
    (hb : ∀ x∈Icc 0 P, ‖deriv (deriv (deriv f)) x‖≤M) :
    (∑' n : ℤ, ‖coeff f n‖^2*(n:ℝ)^6)≤M^2 := by
  have h1 : ContDiff ℝ 2 (deriv f) := hf.deriv'
  have h2 : ContDiff ℝ 1 (deriv (deriv f)) := h1.deriv'
  have h3 : ContDiff ℝ 0 (deriv (deriv (deriv f))) := h2.deriv'
  have hp3 := deriv_periodic (deriv_periodic (deriv_periodic hp))
  have E3 : deriv (deriv (deriv f)) 0=deriv (deriv (deriv f)) P := by
    simpa using (hp3 0).symm
  apply le_trans _ (coeff_sq_bound _ h3.continuous E3 M hM hb)
  apply Summable.tsum_le_tsum _ (coeff_weighted_sq f hf hp) (coeff_sq_summable _ h3.continuous E3)
  intro n
  by_cases hn : n=0
  · subst n
    simp
  · rw [coeff_third f hf hp n hn,norm_mul,norm_pow,norm_mul,Complex.norm_I,one_mul,
      Complex.norm_intCast,mul_pow]
    have E : (|(n:ℝ)|^3)^2=(n:ℝ)^6 := by
      calc
        _ = (|(n:ℝ)|^2)^3 := by ring
        _ = _ := by rw [sq_abs]; ring
    rw [E]
    exact le_of_eq (by ring)

noncomputable def reciprocalSquareSum : ℝ := ∑' n : ℕ, 1/((n:ℝ)+1)^2

theorem reciprocalSquare_summable : Summable (fun n : ℕ => 1/((n:ℝ)+1)^2) := by
  have H := (Real.summable_one_div_nat_add_rpow 1 2).mpr (by norm_num)
  exact H.congr (fun n => by rw [abs_of_nonneg (by positivity),Real.rpow_two])

theorem weighted_norm_bound (a : ℕ → ℂ)
    (hs : Summable (fun n => ‖a n‖^2*((n:ℝ)+1)^6))
    (M : ℝ) (hM : 0≤M) (h : (∑' n, ‖a n‖^2*((n:ℝ)+1)^6)≤M^2) :
    (∑' n, ‖a n‖*((n:ℝ)+1)^2)≤M*Real.sqrt reciprocalSquareSum := by
  let f := fun n : ℕ => ‖a n‖*((n:ℝ)+1)^3
  let g := fun n : ℕ => ((n:ℝ)+1)⁻¹
  have Ef (n : ℕ) : f n^(2:ℝ)=‖a n‖^2*((n:ℝ)+1)^6 := by
    rw [Real.rpow_two]; unfold f; ring
  have Eg (n : ℕ) : g n^(2:ℝ)=1/((n:ℝ)+1)^2 := by
    rw [Real.rpow_two]; unfold g; rw [inv_pow,one_div]
  have HF : Summable (fun n => f n^(2:ℝ)) := by simpa only [Ef] using hs
  have HG : Summable (fun n => g n^(2:ℝ)) := by simpa only [Eg] using reciprocalSquare_summable
  have H := Real.inner_le_Lp_mul_Lq_tsum_of_nonneg' Real.HolderConjugate.two_two
    (fun n => by unfold f; positivity) (fun n => by unfold g; positivity) HF HG
  have E (n : ℕ) : f n*g n=‖a n‖*((n:ℝ)+1)^2 := by
    unfold f g
    field_simp [show (n:ℝ)+1≠0 by positivity]
    <;> ring
  simp_rw [E,Ef,Eg,← Real.sqrt_eq_rpow] at H
  exact H.trans (mul_le_mul_of_nonneg_right
    ((Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq hM)) (Real.sqrt_nonneg _))

theorem cosineCoeff_bound (f : ℝ → ℂ) (hf : ContDiff ℝ 3 f) (hp : Function.Periodic f P)
    (M : ℝ) (hM : 0≤M) (hb : ∀ x∈Icc 0 P, ‖deriv (deriv (deriv f)) x‖≤M) :
    (∑' n, |cosineCoeff f n| *((n:ℝ)+1)^2)≤2*M*Real.sqrt reciprocalSquareSum := by
  let F : ℤ → ℝ := fun n => ‖coeff f n‖^2*(n:ℝ)^6
  have HS : Summable F := coeff_weighted_sq f hf hp
  have HB : (∑' n, F n)≤M^2 := coeff_weighted_square_bound f hf hp M hM hb
  have Hpos : Function.Injective (fun n : ℕ => (n:ℤ)+1) := by
    intro a b h; change (a:ℤ)+1=(b:ℤ)+1 at h; omega
  have Hneg : Function.Injective (fun n : ℕ => -((n:ℤ)+1)) := by
    intro a b h; change -((a:ℤ)+1)=-((b:ℤ)+1) at h; omega
  have Hsp := HS.comp_injective Hpos
  have Hsn := HS.comp_injective Hneg
  have Hp := (Summable.tsum_le_tsum_of_inj (fun n : ℕ => (n:ℤ)+1) Hpos
    (fun n _ => by unfold F; positivity) (fun _ => le_rfl) Hsp HS).trans HB
  have Hn := (Summable.tsum_le_tsum_of_inj (fun n : ℕ => -((n:ℤ)+1)) Hneg
    (fun n _ => by unfold F; positivity) (fun _ => le_rfl) Hsn HS).trans HB
  have Epos (n : ℕ) : F ((n:ℤ)+1)=‖coeff f ((n:ℤ)+1)‖^2*((n:ℝ)+1)^6 := by simp [F]
  have Eneg (n : ℕ) : F (-((n:ℤ)+1))=‖coeff f (-((n:ℤ)+1))‖^2*((n:ℝ)+1)^6 := by
    unfold F
    push_cast
    ring
  change Summable (fun n : ℕ => F ((n:ℤ)+1)) at Hsp
  change Summable (fun n : ℕ => F (-((n:ℤ)+1))) at Hsn
  simp_rw [Epos] at Hsp Hp
  simp_rw [Eneg] at Hsn Hn
  have H1 := weighted_norm_bound _ Hsp M hM Hp
  have H2 := weighted_norm_bound _ Hsn M hM Hn
  calc
    _ ≤ ∑' n : ℕ, (‖coeff f ((n:ℤ)+1)‖*((n:ℝ)+1)^2+
        ‖coeff f (-((n:ℤ)+1))‖*((n:ℝ)+1)^2) := by
      apply Summable.tsum_le_tsum _ (cosineCoeff_weighted f hf hp)
        ((coeff_pos_weighted f hf hp).add (coeff_neg_weighted f hf hp))
      intro n
      have H := (abs_add_le (coeff f ((n:ℤ)+1)).re (coeff f (-((n:ℤ)+1))).re).trans
        (add_le_add (Complex.abs_re_le_norm _) (Complex.abs_re_le_norm _))
      unfold cosineCoeff
      exact (mul_le_mul_of_nonneg_right H (sq_nonneg _)).trans_eq (by ring)
    _ = _ + _ := (coeff_pos_weighted f hf hp).tsum_add (coeff_neg_weighted f hf hp)
    _ ≤ _ := by linarith

#print axioms coeff_sq_bound
#print axioms coeff_weighted_square_bound
#print axioms cosineCoeff_bound
end FourierC3Bound
