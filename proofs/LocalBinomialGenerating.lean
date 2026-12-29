import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

open Filter Finset
open scoped Topology
namespace LocalBinomialGenerating
set_option maxHeartbeats 1000000

noncomputable def binomial (f : ℕ→ℂ) (n : ℕ) : ℂ :=
  ∑ k∈range (n+1),(n.choose k:ℂ)*f k

noncomputable def term (f : ℕ→ℂ) (z : ℂ) (nk : ℕ×ℕ) : ℂ :=
  (nk.1.choose nk.2:ℂ)*f nk.2*z^nk.1

theorem term_row (f : ℕ→ℂ) (z : ℂ) (n : ℕ) :
    (∑' k : ℕ,term f z (n,k))=binomial f n*z^n := by
  rw [tsum_eq_sum (s:=range (n+1))]
  · unfold binomial
    rw [sum_mul]
    rfl
  · intro k hk
    have hkn : n<k := by simpa [mem_range] using hk
    simp [term,Nat.choose_eq_zero_of_lt hkn]

theorem term_norm_row (f : ℕ→ℂ) (z : ℂ) (K : ℝ) (hK : 0≤K) (hf : ∀ k,‖f k‖≤K^k) (n : ℕ) :
    (∑' k : ℕ,‖term f z (n,k)‖)≤((1+K)*‖z‖)^n := by
  rw [tsum_eq_sum (s:=range (n+1))]
  · calc
      _ ≤ ∑ k∈range (n+1),(n.choose k:ℝ)*K^k*‖z‖^n := by
        apply sum_le_sum
        intro k hk
        simp only [term,norm_mul,norm_pow,Complex.norm_natCast]
        gcongr
        exact hf k
      _ = ((1+K)*‖z‖)^n := by
        rw [← sum_mul,mul_pow]
        congr 1
        rw [add_comm 1 K,add_pow]
        simp only [one_pow,one_mul]
        apply sum_congr rfl
        intro k hk
        ring
  · intro k hk
    have hkn : n<k := by simpa [mem_range] using hk
    simp [term,Nat.choose_eq_zero_of_lt hkn]

#print axioms term_row
#print axioms term_norm_row
end LocalBinomialGenerating
