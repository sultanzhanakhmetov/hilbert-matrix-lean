import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

open Filter Finset
open scoped Topology
namespace PowerSeriesUniqueness

theorem series_summable (a : ℕ → ℝ) (C : ℝ) (hC : ∀ n, |a n|≤C)
    (r : ℝ) (hr : 0≤r) (hr1 : r<1) :
    Summable (fun n => a n*r^n) := by
  apply Summable.of_norm_bounded ((summable_geometric_of_lt_one hr hr1).mul_left C)
  intro n
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg hr _)]
  exact mul_le_mul_of_nonneg_right (hC n) (pow_nonneg hr _)

/-- Elementary one-sided uniqueness of real power series with bounded
coefficients on a small positive interval; no holomorphic continuation. -/
theorem zero_coefficients (a : ℕ → ℝ) (C δ : ℝ) (hC : ∀ n, |a n|≤C)
    (hδ : 0<δ) (heq : ∀ r, 0<r → r<δ → r<1 → (∑' n, a n*r^n)=0) :
    ∀ n, a n=0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hC0 : 0≤C := (abs_nonneg (a 0)).trans (hC 0)
    have H (r : ℝ) (hr : 0<r) (hrδ : r<δ) (hr1 : r<1) :
        |a n|≤C*r/(1-r) := by
      have HS := series_summable a C hC r hr.le hr1
      have Hprefix : ∑ k ∈ range n, a k*r^k=0 := by
        apply Finset.sum_eq_zero
        intro k hk
        rw [ih k (mem_range.mp hk),zero_mul]
      have Hsplit := HS.sum_add_tsum_nat_add n
      rw [Hprefix,zero_add,heq r hr hrδ hr1] at Hsplit
      have HT := series_summable (fun k => a (n+k)) C (fun k => hC _) r hr.le hr1
      have E (k : ℕ) : a (k+n)*r^(k+n)=r^n*(a (n+k)*r^k) := by
        rw [Nat.add_comm k n,pow_add]
        ring
      simp_rw [E,tsum_mul_left] at Hsplit
      have Hzero : (∑' k : ℕ, a (n+k)*r^k)=0 :=
        (mul_eq_zero.mp Hsplit).resolve_left (pow_ne_zero _ hr.ne')
      have Htail := HT.sum_add_tsum_nat_add 1
      simp only [sum_range_one,Nat.add_zero,pow_zero,mul_one,Hzero] at Htail
      have HT' := series_summable (fun k => a (n+(k+1))) C (fun k => hC _) r hr.le hr1
      have E' (k : ℕ) : a (n+(k+1))*r^(k+1)=r*(a (n+(k+1))*r^k) := by rw [pow_succ]; ring
      simp_rw [E',tsum_mul_left] at Htail
      have HA : |a n|=r*|(∑' k : ℕ, a (n+(k+1))*r^k)| := by
        have HE : a n= -(r*∑' k : ℕ, a (n+(k+1))*r^k) := by linarith [Htail]
        rw [HE,abs_neg,abs_mul,abs_of_pos hr]
      have HM := ((summable_geometric_of_lt_one hr.le hr1).mul_left C).of_nonneg_of_le
        (fun k => norm_nonneg (a (n+(k+1))*r^k)) (fun k => by
          rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg hr.le _)]
          exact mul_le_mul_of_nonneg_right (hC _) (pow_nonneg hr.le _))
      have HB : |∑' k : ℕ, a (n+(k+1))*r^k|≤C/(1-r) := by
        rw [← Real.norm_eq_abs]
        calc
          _ ≤ ∑' k, ‖a (n+(k+1))*r^k‖ := norm_tsum_le_tsum_norm HM
          _ ≤ ∑' k : ℕ, C*r^k := by
            apply Summable.tsum_le_tsum _ HM ((summable_geometric_of_lt_one hr.le hr1).mul_left C)
            intro k
            rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg hr.le _)]
            exact mul_le_mul_of_nonneg_right (hC _) (pow_nonneg hr.le _)
          _ = _ := by rw [tsum_mul_left,tsum_geometric_of_lt_one hr.le hr1]; ring
      rw [HA]
      exact (mul_le_mul_of_nonneg_left HB hr.le).trans_eq (by ring)
    by_contra hn
    have hA : 0 < |a n| := abs_pos.mpr hn
    let r : ℝ := min (δ/2) (|a n| / (2*(C+|a n|)))
    have hr : 0<r := lt_min (by positivity) (by positivity)
    have hrδ : r<δ := (min_le_left _ _).trans_lt (by linarith)
    have hrle : r≤|a n|/(2*(C+|a n|)) := min_le_right _ _
    have hden : 0<2*(C+|a n|) := by positivity
    have HR := (le_div_iff₀ hden).mp hrle
    have hr1 : r<1 := by
      nlinarith [mul_nonneg hC0 hr.le, mul_pos hr hA]
    have HH := (le_div_iff₀ (sub_pos.mpr hr1)).mp (H r hr hrδ hr1)
    nlinarith

#print axioms zero_coefficients
end PowerSeriesUniqueness
