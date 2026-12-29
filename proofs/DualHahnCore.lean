import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
Algebraic continuous dual Hahn core for the spectral recurrence (2.3),
without assuming orthogonality or spectral diagonalization.
-/
open Finset
open scoped BigOperators
namespace DualHahnCore

noncomputable def basis (α y : ℝ) : ℕ → ℝ
  | 0 => 1
  | k+1 => ((y+((k:ℝ)+1/2)^2)/(((k:ℝ)+1)*(α+k)))*basis α y k

noncomputable def coeff (n k : ℕ) : ℝ := (-1:ℝ)^k * (n.choose k : ℝ)

noncomputable def q (α y : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ range (n+1), coeff n k * basis α y k

/-- Newton basis multiplication rule, after normalization by (α)_k k!. -/
theorem basis_step (α y : ℝ) (k : ℕ) (hα : 0 < α) :
    (y+1/4)*basis α y k =
      ((k:ℝ)+1)*(α+k)*basis α y (k+1) -
        (k:ℝ)*((k:ℝ)+1)*basis α y k := by
  have hd : ((k:ℝ)+1)*(α+k) ≠ 0 := by positivity
  rw [basis]
  field_simp [hd]
  <;> ring

theorem coeff_zero (n : ℕ) : coeff n 0 = 1 := by simp [coeff]

theorem coeff_vanish {n k : ℕ} (h : n < k) : coeff n k = 0 := by
  rw [coeff, Nat.choose_eq_zero_of_lt h]
  simp

/-- Signed Pascal rule for the terminating hypergeometric coefficient. -/
theorem coeff_pascal (n k : ℕ) :
    coeff n (k+1) - coeff (n+1) (k+1) = coeff n k := by
  simp only [coeff, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
  ring

/-- Binomial identity needed to compare the B_{k+1} coefficient of the
tridiagonal recurrence. This is valid for all k≤j, including k=j. -/
theorem recurrence_binomial (j k : ℕ) (hj : 0 < j) (hk : k ≤ j) (α : ℝ) :
    ((j:ℝ)+1)*((j:ℝ)+α)*(j.choose k:ℝ) -
      (j:ℝ)*((j:ℝ)+α-1)*((j-1).choose k:ℝ) =
    ((k:ℝ)+1)*(α+k)*(j.choose k:ℝ) +
      ((k:ℝ)+1)*((k:ℝ)+2)*(j.choose (k+1):ℝ) := by
  have h1n : (j-1).choose k*j = j.choose k*(j-k) := by
    have h := Nat.choose_mul_succ_eq (j-1) k
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ j)] at h
  have h1 : ((j-1).choose k:ℝ)*(j:ℝ) =
      (j.choose k:ℝ)*((j:ℝ)-(k:ℝ)) := by
    exact_mod_cast h1n
  have h2n := Nat.choose_succ_right_eq j k
  have h2 : (j.choose (k+1):ℝ)*((k:ℝ)+1) =
    (j.choose k:ℝ)*((j:ℝ)-(k:ℝ)) := by
    exact_mod_cast h2n
  linear_combination -((j:ℝ)+α-1)*h1 - ((k:ℝ)+2)*h2

/-- Increasing degree by one corresponds to a signed binomial shift. -/
theorem q_succ_diff (α y : ℝ) (n : ℕ) :
    q α y n - q α y (n+1) = ∑ k ∈ range (n+1), coeff n k * basis α y (k+1) := by
  unfold q
  have hpad : ∑ k ∈ range (n+1+1), coeff n k * basis α y k =
      ∑ k ∈ range (n+1), coeff n k * basis α y k := by
    rw [sum_range_succ, coeff_vanish (by omega : n < n+1), zero_mul, add_zero]
  rw [← hpad]
  have h1 : ∑ k ∈ range (n+1+1), coeff n k*basis α y k =
      (∑ k ∈ range (n+1), coeff n (k+1)*basis α y (k+1)) + coeff n 0*basis α y 0 :=
    sum_range_succ' _ _
  have h2 : ∑ k ∈ range (n+1+1), coeff (n+1) k*basis α y k =
      (∑ k ∈ range (n+1), coeff (n+1) (k+1)*basis α y (k+1)) + coeff (n+1) 0*basis α y 0 :=
    sum_range_succ' _ _
  rw [h1,h2,coeff_zero,coeff_zero,one_mul,add_sub_add_right_eq_sub,← sum_sub_distrib]
  apply sum_congr rfl
  intro k hk
  rw [← sub_mul, coeff_pascal]

/-- Weighted coefficient identity in the normalized Newton basis. -/
theorem recurrence_signed_coeff (j k : ℕ) (hj : 0 < j) (hk : k ≤ j) (α : ℝ) :
    ((j:ℝ)+1)*((j:ℝ)+α)*coeff j k -
      (j:ℝ)*((j:ℝ)+α-1)*coeff (j-1) k =
    ((k:ℝ)+1)*(α+k)*coeff j k -
      ((k:ℝ)+1)*((k:ℝ)+2)*coeff j (k+1) := by
  unfold coeff
  rw [pow_succ]
  have h := recurrence_binomial j k hj hk α
  linear_combination (-1:ℝ)^k*h

/-- Multiplication of the terminating dual Hahn polynomial by the spectral
variable, expressed in the shifted Newton basis. -/
theorem q_spectral_mul (α y : ℝ) (j : ℕ) (hα : 0 < α) :
    (y+1/4)*q α y j = ∑ k ∈ range (j+1),
      (((k:ℝ)+1)*(α+k)*coeff j k -
        ((k:ℝ)+1)*((k:ℝ)+2)*coeff j (k+1))*basis α y (k+1) := by
  unfold q
  rw [mul_sum]
  have h : ∑ k ∈ range (j+1), (y+1/4)*(coeff j k*basis α y k) =
      ∑ k ∈ range (j+1), (((k:ℝ)+1)*(α+k)*coeff j k*basis α y (k+1) -
        (k:ℝ)*((k:ℝ)+1)*coeff j k*basis α y k) := by
    apply sum_congr rfl
    intro k hk
    rw [show (y+1/4)*(coeff j k*basis α y k)=coeff j k*((y+1/4)*basis α y k) by ring,
      basis_step α y k hα]
    ring
  rw [h, sum_sub_distrib]
  have hz : ∑ k ∈ range (j+1), (k:ℝ)*((k:ℝ)+1)*coeff j k*basis α y k =
      ∑ k ∈ range (j+1), ((k:ℝ)+1)*((k:ℝ)+2)*coeff j (k+1)*basis α y (k+1) := by
    rw [sum_range_succ', sum_range_succ]
    simp [coeff_vanish (by omega : j < j+1)]
    apply sum_congr rfl
    intro k hk
    push_cast
    ring
  rw [hz, ← sum_sub_distrib]
  apply sum_congr rfl
  intro k hk
  ring

/-- The continuous dual Hahn three-term recurrence (2.3), for all j≥1.
This verifies its algebraic part from the terminating binomial/Newton sum,
not the measure's spectral or orthogonality assertions. -/
theorem dual_hahn_recurrence (α y : ℝ) (j : ℕ) (hj : 0 < j) (hα : 0 < α) :
    ((j:ℝ)+1)*((j:ℝ)+α)*(q α y j-q α y (j+1)) +
    (j:ℝ)*((j:ℝ)+α-1)*(q α y j-q α y (j-1)) =
      (y+1/4)*q α y j := by
  have hj' : j-1+1 = j := by omega
  have hprev : q α y j - q α y (j-1) =
      -(∑ k ∈ range j, coeff (j-1) k*basis α y (k+1)) := by
    have h := q_succ_diff α y (j-1)
    rw [hj'] at h
    linarith
  rw [q_succ_diff, hprev, q_spectral_mul α y j hα]
  have hpad : ∑ k ∈ range (j+1), coeff (j-1) k*basis α y (k+1) =
      ∑ k ∈ range j, coeff (j-1) k*basis α y (k+1) := by
    rw [sum_range_succ, coeff_vanish (by omega : j-1<j), zero_mul, add_zero]
  rw [← hpad, mul_neg, ← sub_eq_add_neg, mul_sum, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro k hk
  have hk' := Finset.mem_range.mp hk
  have h := recurrence_signed_coeff j k hj (by omega : k ≤ j) α
  linear_combination basis α y (k+1)*h

/-- Initial j=0 case, including the left boundary of the recurrence. -/
theorem dual_hahn_zero (α y : ℝ) (hα : 0 < α) :
    α*(q α y 0-q α y 1) = (y+1/4)*q α y 0 := by
  rw [q_succ_diff, q_spectral_mul α y 0 hα]
  simp [coeff_zero, coeff_vanish (by decide : 0<1)]

#print axioms basis_step
#print axioms recurrence_binomial
#print axioms recurrence_signed_coeff
#print axioms q_succ_diff
#print axioms q_spectral_mul
#print axioms dual_hahn_recurrence
#print axioms dual_hahn_zero


/-- The recursive normalized Newton basis is precisely the product quotient
in the terminating continuous dual Hahn hypergeometric expansion. -/
theorem basis_product (α y : ℝ) (hα : 0 < α) (k : ℕ) :
    basis α y k =
      (∏ m ∈ range k, (y+((m:ℝ)+1/2)^2)) /
        ((k.factorial:ℝ)*(∏ m ∈ range k, (α+(m:ℝ)))) := by
  induction k with
  | zero => simp [basis]
  | succ k ih =>
    have hprod : (∏ m ∈ range k, (α+(m:ℝ))) ≠ 0 := by
      exact ne_of_gt (Finset.prod_pos (fun m hm => by positivity))
    have hfact : (k.factorial:ℝ) ≠ 0 := by positivity
    have hk : ((k:ℝ)+1) ≠ 0 := by positivity
    have ha : α+(k:ℝ) ≠ 0 := by positivity
    rw [basis, ih, Finset.prod_range_succ, Finset.prod_range_succ, Nat.factorial_succ]
    push_cast
    field_simp [hprod,hfact,hk,ha]
    <;> ring

/-- Exact terminating formula for q_j as used in the manuscript. -/
theorem q_terminating (α y : ℝ) (hα : 0 < α) (j : ℕ) :
    q α y j =
      ∑ k ∈ range (j+1), (-1:ℝ)^k*(j.choose k:ℝ)*
        ((∏ m ∈ range k, (y+((m:ℝ)+1/2)^2)) /
        ((k.factorial:ℝ)*(∏ m ∈ range k, (α+(m:ℝ))))) := by
  unfold q
  apply sum_congr rfl
  intro k _
  rw [basis_product α y hα k, coeff]

#print axioms basis_product
#print axioms q_terminating

end DualHahnCore
