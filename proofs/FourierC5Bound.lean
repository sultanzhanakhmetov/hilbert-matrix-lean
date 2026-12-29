import FourierC3Bound
import FourierC5
open MeasureTheory Filter Set Complex
open scoped Topology ENNReal NNReal Real
namespace FourierC5Bound
set_option maxHeartbeats 1500000
open FourierC3 FourierC3Bound FourierC5
local instance : Fact (0<P) := ⟨P_pos⟩

theorem coeff_weighted_square_bound5 (f : ℝ → ℂ) (hf : ContDiff ℝ 5 f)
    (hp : Function.Periodic f P) (M : ℝ) (hM : 0≤M)
    (hb : ∀ x∈Icc 0 P, ‖deriv (deriv (deriv (deriv (deriv f)))) x‖≤M) :
    (∑' n : ℤ, ‖coeff f n‖^2*(n:ℝ)^10)≤M^2 := by
  have h1 : ContDiff ℝ 4 (deriv f) := hf.deriv'
  have h2 : ContDiff ℝ 3 (deriv (deriv f)) := h1.deriv'
  have h3 : ContDiff ℝ 2 (deriv (deriv (deriv f))) := h2.deriv'
  have h4 : ContDiff ℝ 1 (deriv (deriv (deriv (deriv f)))) := h3.deriv'
  have h5 : ContDiff ℝ 0 (deriv (deriv (deriv (deriv (deriv f))))) := h4.deriv'
  have hp5 := deriv_periodic (deriv_periodic (deriv_periodic (deriv_periodic (deriv_periodic hp))))
  have E5 : deriv (deriv (deriv (deriv (deriv f)))) 0=deriv (deriv (deriv (deriv (deriv f)))) P := by
    simpa using (hp5 0).symm
  apply le_trans _ (coeff_sq_bound _ h5.continuous E5 M hM hb)
  apply Summable.tsum_le_tsum _ (coeff_weighted_sq5 f hf hp) (coeff_sq_summable _ h5.continuous E5)
  intro n
  by_cases hn : n=0
  · subst n
    simp
  · rw [coeff_fifth f hf hp n hn,norm_mul,norm_pow,norm_mul,Complex.norm_I,one_mul,
      Complex.norm_intCast,mul_pow]
    have E : (|(n:ℝ)|^5)^2=(n:ℝ)^10 := by
      calc
        _ = (|(n:ℝ)|^2)^5 := by ring
        _ = _ := by rw [sq_abs]; ring
    rw [E]
    exact le_of_eq (by ring)

theorem weighted_norm_bound5 (a : ℕ → ℂ)
    (hs : Summable (fun n => ‖a n‖^2*((n:ℝ)+1)^10))
    (M : ℝ) (hM : 0≤M) (h : (∑' n, ‖a n‖^2*((n:ℝ)+1)^10)≤M^2) :
    (∑' n, ‖a n‖*((n:ℝ)+1)^4)≤M*Real.sqrt reciprocalSquareSum := by
  let b : ℕ→ℂ := fun n=>a n * ((((n:ℝ)+1)^2:ℝ):ℂ)
  have E (n:ℕ): ‖b n‖=‖a n‖*((n:ℝ)+1)^2 := by
    unfold b
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  have F (n:ℕ): ‖b n‖^2*((n:ℝ)+1)^6=‖a n‖^2*((n:ℝ)+1)^10 := by rw [E];ring
  have G (n:ℕ): ‖b n‖*((n:ℝ)+1)^2=‖a n‖*((n:ℝ)+1)^4 := by rw [E];ring
  have HS : Summable (fun n=>‖b n‖^2*((n:ℝ)+1)^6) := hs.congr (fun n=>(F n).symm)
  have Hb := weighted_norm_bound b HS M hM (by simp_rw [F];exact h)
  simpa only [G] using Hb

theorem cosineCoeff_bound5 (f : ℝ → ℂ) (hf : ContDiff ℝ 5 f) (hp : Function.Periodic f P)
    (M : ℝ) (hM : 0≤M) (hb : ∀ x∈Icc 0 P, ‖deriv (deriv (deriv (deriv (deriv f)))) x‖≤M) :
    (∑' n, |cosineCoeff f n| *((n:ℝ)+1)^4)≤2*M*Real.sqrt reciprocalSquareSum := by
  let F : ℤ → ℝ := fun n => ‖coeff f n‖^2*(n:ℝ)^10
  have HS : Summable F := coeff_weighted_sq5 f hf hp
  have HB : (∑' n, F n)≤M^2 := coeff_weighted_square_bound5 f hf hp M hM hb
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
  have Epos (n : ℕ) : F ((n:ℤ)+1)=‖coeff f ((n:ℤ)+1)‖^2*((n:ℝ)+1)^10 := by simp [F]
  have Eneg (n : ℕ) : F (-((n:ℤ)+1))=‖coeff f (-((n:ℤ)+1))‖^2*((n:ℝ)+1)^10 := by
    unfold F
    push_cast
    ring
  change Summable (fun n : ℕ => F ((n:ℤ)+1)) at Hsp
  change Summable (fun n : ℕ => F (-((n:ℤ)+1))) at Hsn
  simp_rw [Epos] at Hsp Hp
  simp_rw [Eneg] at Hsn Hn
  have H1 := weighted_norm_bound5 _ Hsp M hM Hp
  have H2 := weighted_norm_bound5 _ Hsn M hM Hn
  calc
    _ ≤ ∑' n : ℕ, (‖coeff f ((n:ℤ)+1)‖*((n:ℝ)+1)^4+
        ‖coeff f (-((n:ℤ)+1))‖*((n:ℝ)+1)^4) := by
      apply Summable.tsum_le_tsum _ (cosineCoeff_weighted5 f hf hp)
        ((coeff_pos_weighted5 f hf hp).add (coeff_neg_weighted5 f hf hp))
      intro n
      have H := (abs_add_le (coeff f ((n:ℤ)+1)).re (coeff f (-((n:ℤ)+1))).re).trans
        (add_le_add (Complex.abs_re_le_norm _) (Complex.abs_re_le_norm _))
      unfold cosineCoeff
      exact (mul_le_mul_of_nonneg_right H (by positivity)).trans_eq (by ring)
    _ = _ + _ := (coeff_pos_weighted5 f hf hp).tsum_add (coeff_neg_weighted5 f hf hp)
    _ ≤ _ := by linarith


#print axioms coeff_weighted_square_bound5
#print axioms weighted_norm_bound5
#print axioms cosineCoeff_bound5
end FourierC5Bound
