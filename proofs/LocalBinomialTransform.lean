import LocalBinomialColumns
import HilbertGeneratingBasis
import HilbertPochhammer
import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric

open Filter Finset
open scoped Topology
namespace LocalBinomialTransform
open LocalBinomialGenerating LocalBinomialColumns HilbertGeneratingBasis HilbertPochhammer
set_option maxHeartbeats 1000000

theorem binomial_transform (f : ℕ→ℂ) (z : ℂ) (K : ℝ) (hK : 0≤K) (hf : ∀ k,‖f k‖≤K^k)
    (hz : (1+K)*‖z‖<1) :
    (∑' n : ℕ,binomial f n*z^n)=(1-z)⁻¹*(∑' k : ℕ,f k*(z/(1-z))^k) := by
  have hz1 : ‖z‖<1 := by nlinarith [mul_nonneg hK (norm_nonneg z)]
  have HS := (term_summable f z K hK hf hz).of_norm
  let Y := fun kn : ℕ×ℕ => term f z kn.swap
  have HY : Summable Y := HS.comp_injective (Equiv.prodComm ℕ ℕ).injective
  calc
    _ = ∑' n : ℕ,∑' k : ℕ,term f z (n,k) := by simp_rw [term_row f z]
    _ = ∑' nk : ℕ×ℕ,term f z nk := HS.tsum_prod.symm
    _ = ∑' kn : ℕ×ℕ,Y kn := (Equiv.prodComm ℕ ℕ).tsum_eq (term f z) |>.symm
    _ = ∑' k : ℕ,∑' n : ℕ,term f z (n,k) := HY.tsum_prod
    _ = _ := by simp_rw [term_column f z hz1,tsum_mul_left]

theorem q_binomial (α x : ℝ) (n : ℕ) :
    (DualHahnCore.q α (x^2) n:ℂ)=binomial (fun k=> (-1:ℂ)^k*(DualHahnCore.basis α (x^2) k:ℂ)) n := by
  unfold DualHahnCore.q DualHahnCore.coeff binomial
  push_cast
  apply sum_congr rfl
  intro k hk
  push_cast
  ring

theorem hyper_coefficient_basis (α x : ℝ) (ha : 0<α) (n : ℕ) :
    ordinaryHypergeometricCoefficient (1/2+(x:ℂ)*Complex.I) (1/2-(x:ℂ)*Complex.I) (α:ℂ) n =
      (DualHahnCore.basis α (x^2) n:ℂ) := by
  rw [HilbertPochhammer.basis_complex α x ha n]
  unfold ordinaryHypergeometricCoefficient
  simp only [rising_eval]
  ring

theorem local_q_generating (α x : ℝ) (ha : 1/2≤α) (z : ℂ) (hz : (1+boundK x)*‖z‖<1) :
    (∑' n : ℕ,(DualHahnCore.q α (x^2) n:ℂ)*z^n)=(1-z)⁻¹*
      ordinaryHypergeometric (1/2+(x:ℂ)*Complex.I) (1/2-(x:ℂ)*Complex.I) (α:ℂ) (-z/(1-z)) := by
  simp_rw [q_binomial α x]
  rw [binomial_transform _ z (boundK x) (boundK_pos x).le (signed_basis_bound α x ha) hz]
  congr 1
  rw [ordinaryHypergeometric_eq_tsum]
  apply tsum_congr
  intro n
  change (-1:ℂ)^n*(DualHahnCore.basis α (x^2) n:ℂ)*(z/(1-z))^n =
    ordinaryHypergeometricCoefficient (1/2+(x:ℂ)*Complex.I) (1/2-(x:ℂ)*Complex.I) (α:ℂ) n • (-z/(1-z))^n
  rw [hyper_coefficient_basis α x (by linarith) n,smul_eq_mul]
  rw [neg_div,neg_pow]
  ring

#print axioms binomial_transform
#print axioms local_q_generating
end LocalBinomialTransform
