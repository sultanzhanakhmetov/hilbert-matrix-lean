import PowerSeriesUniqueness
import Mathlib.Analysis.Complex.Basic

open Filter Finset
open scoped Topology
namespace ComplexSeriesUniqueness
set_option maxHeartbeats 1000000

theorem weighted_norm_summable (a : ℕ → ℂ) (ha : Summable fun n => ‖a n‖) (r : ℝ) (hr : |r|≤1) :
    Summable (fun n => ‖a n*(r:ℂ)^n‖) := by
  apply Summable.of_nonneg_of_le (fun n => norm_nonneg _) _ ha
  intro n
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (abs_nonneg _) hr)

theorem complex_zero (a : ℕ → ℂ) (ha : Summable fun n => ‖a n‖)
    (heq : ∀ r : ℝ, 0<r → r<1 → (∑' n, a n*(r:ℂ)^n)=0) :
    ∀ n, a n=0 := by
  let C := ∑' k, ‖a k‖
  have hC (n : ℕ) : ‖a n‖≤C := by
    simpa [C] using ha.sum_le_tsum {n} (fun _ _ => norm_nonneg _)
  have hRe : ∀ n, (a n).re=0 := by
    apply PowerSeriesUniqueness.zero_coefficients (fun n => (a n).re) C 1
      (fun n => (Complex.abs_re_le_norm _).trans (hC n)) (by norm_num)
    intro r hr hrδ hr1
    have H := Complex.reCLM.hasSum (weighted_norm_summable a ha r
      (by rw [abs_of_pos hr]; exact hr1.le)).of_norm.hasSum
    rw [heq r hr hr1] at H
    have H' : HasSum (fun n => (a n).re*r^n) 0 := by
      convert H using 1
      funext n
      simp [Complex.mul_re,← Complex.ofReal_pow]
    exact H'.tsum_eq
  have hIm : ∀ n, (a n).im=0 := by
    apply PowerSeriesUniqueness.zero_coefficients (fun n => (a n).im) C 1
      (fun n => (Complex.abs_im_le_norm _).trans (hC n)) (by norm_num)
    intro r hr hrδ hr1
    have H := Complex.imCLM.hasSum (weighted_norm_summable a ha r
      (by rw [abs_of_pos hr]; exact hr1.le)).of_norm.hasSum
    rw [heq r hr hr1] at H
    have H' : HasSum (fun n => (a n).im*r^n) 0 := by
      convert H using 1
      funext n
      simp [Complex.mul_im,← Complex.ofReal_pow]
    exact H'.tsum_eq
  intro n
  exact Complex.ext (hRe n) (hIm n)

noncomputable def row (A : ℕ×ℕ → ℂ) (s : ℝ) (m : ℕ) := ∑' n : ℕ, A (m,n)*(s:ℂ)^n

theorem row_norm_summable (A : ℕ×ℕ → ℂ) (hA : Summable fun mn => ‖A mn‖) (s : ℝ) (hs : |s|≤1) :
    Summable (fun m => ‖row A s m‖) := by
  apply Summable.of_nonneg_of_le (fun m => norm_nonneg _) _ hA.prod
  intro m
  have H := weighted_norm_summable (fun n => A (m,n)) (hA.prod_factor m) s hs
  refine (norm_tsum_le_tsum_norm H).trans ?_
  exact H.tsum_le_tsum (fun n => by
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (abs_nonneg _) hs)) (hA.prod_factor m)

theorem double_zero (A : ℕ×ℕ → ℂ) (hA : Summable fun mn => ‖A mn‖)
    (heq : ∀ r s : ℝ, 0<r → r<1 → 0<s → s<1 →
      (∑' mn : ℕ×ℕ, A mn*(r:ℂ)^mn.1*(s:ℂ)^mn.2)=0) :
    ∀ mn, A mn=0 := by
  have Hrow (s : ℝ) (hs : 0<s) (hs1 : s<1) : ∀ m, row A s m=0 := by
    apply complex_zero _ (row_norm_summable A hA s (by rw [abs_of_pos hs]; exact hs1.le))
    intro r hr hr1
    have HS : Summable (fun mn : ℕ×ℕ => A mn*(r:ℂ)^mn.1*(s:ℂ)^mn.2) := by
      apply Summable.of_norm_bounded hA
      intro mn
      rw [norm_mul,norm_mul,norm_pow,norm_pow,Complex.norm_real,Complex.norm_real,
        Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hr,abs_of_pos hs]
      exact (mul_le_of_le_one_right (by positivity : 0≤‖A mn‖*r^mn.1) (pow_le_one₀ hs.le hs1.le)).trans
        (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hr.le hr1.le))
    have H := heq r s hr hr1 hs hs1
    rw [HS.tsum_prod] at H
    have E (m n : ℕ) : A (m,n)*(r:ℂ)^m*(s:ℂ)^n = (A (m,n)*(s:ℂ)^n)*(r:ℂ)^m := by ring
    simp_rw [E,tsum_mul_right] at H
    exact H
  intro mn
  have H := complex_zero (fun n => A (mn.1,n)) (hA.prod_factor mn.1)
    (fun s hs hs1 => Hrow s hs hs1 mn.1)
  exact H mn.2

#print axioms complex_zero
#print axioms row_norm_summable
#print axioms double_zero
end ComplexSeriesUniqueness
