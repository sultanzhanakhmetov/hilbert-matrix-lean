import CenteredGreenWeighted

open Filter Set Finset
open scoped Topology
namespace CenteredGreenWeightedRow
open CenteredGreenTail CenteredGreenKernel CenteredGreenRowBound CenteredGreenErrorRow CenteredGreenWeighted LogEmbeddingScalar
set_option maxHeartbeats 1000000

theorem X_mono (α : ℝ) : Monotone (X α) := by
  intro j l h
  unfold X
  exact add_le_add_right (by exact_mod_cast h) _

theorem X_add (α : ℝ) (n k : ℕ) : X α (n+k)=X α n+k := by
  unfold X
  push_cast
  ring

theorem X_max (α : ℝ) (j l : ℕ) : X α (max j l)=max (X α j) (X α l) := by
  rcases le_total j l with h|h
  · rw [max_eq_right h,max_eq_right (X_mono α h)]
  · rw [max_eq_left h,max_eq_left (X_mono α h)]

theorem error_symm (α : ℝ) (ha : 1/2≤α) (j l : ℕ) :
    error α ha j l=error α ha l j := by rw [error_eq,error_eq,max_comm]

theorem weighted_row_col (α : ℝ) (ha : 1/2≤α) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,∀ j ≥ n,
      let N := X α n-1/2
      let w := fun k : ℕ => weight N (X α k)
      let r := fun l : ℕ => (w j/w (n+l))*|error α ha j (n+l)|
      let c := fun l : ℕ => (w (n+l)/w j)*|error α ha (n+l) j|
      Summable r ∧ Summable c ∧ (∑' l : ℕ,r l)≤32*|δ α|/(X α n)^2 ∧
      (∑' l : ℕ,c l)≤32*|δ α|/(X α n)^2 := by
  have H := (centered_G_eventually α ha).and ((X_atTop α).eventually_ge_atTop 1)
  obtain ⟨n₀,Hn⟩ := eventually_atTop.mp H
  refine ⟨n₀, ?_⟩
  intro n hn j hj
  let b := X α n
  let N := b-1/2
  let w := fun k : ℕ => weight N (X α k)
  let r := fun l : ℕ => (w j/w (n+l))*|error α ha j (n+l)|
  let c := fun l : ℕ => (w (n+l)/w j)*|error α ha (n+l) j|
  change Summable r ∧ Summable c ∧ (∑' l : ℕ,r l)≤_ ∧ (∑' l : ℕ,c l)≤_
  have hb : 1≤b := (Hn n hn).2
  have hN : 0<N := by dsimp [N]; linarith
  have hNb : N≤b := by dsimp [N]; linarith
  have hjb : b≤X α j := X_mono α hj
  have hkb (l : ℕ) : b≤X α (n+l) := X_mono α (Nat.le_add_right n l)
  have hw (k : ℕ) (hk : n≤k) : 0<w k := weight_pos hN (hNb.trans (X_mono α hk))
  have HE (l : ℕ) : |error α ha j (n+l)|≤(16*|δ α|)*(1/(max (X α j) (X α (n+l)))^3) := by
    rw [error_eq,← X_max,← div_eq_mul_one_div]
    exact (Hn _ (hn.trans (hj.trans (le_max_left j (n+l))))).1
  let s := fun l : ℕ => (16*|δ α|/b)*(1/(b+l)^2)
  have HS := inv_square_sum_bound b hb
  have Hs : Summable s := HS.1.mul_left _
  have HB (l : ℕ) : r l≤s l := by
    have hr : 0≤w j/w (n+l) := div_nonneg (hw j hj).le (hw _ (Nat.le_add_right n l)).le
    calc
      _ ≤ (w j/w (n+l))*((16*|δ α|)*(1/(max (X α j) (X α (n+l)))^3)) := mul_le_mul_of_nonneg_left (HE l) hr
      _ = (16*|δ α|)*((w j/w (n+l))*(1/(max (X α j) (X α (n+l)))^3)) := by ring
      _ ≤ (16*|δ α|)*(1/(b*(X α (n+l))^2)) :=
        mul_le_mul_of_nonneg_left (weighted_majorant hN hNb hjb (hkb l)) (by positivity)
      _ = s l := by rw [X_add]; dsimp [s,b]; simp only [div_eq_mul_inv, mul_inv_rev, one_mul]; ring
  have HC (l : ℕ) : c l≤s l := by
    have hr : 0≤w (n+l)/w j := div_nonneg (hw _ (Nat.le_add_right n l)).le (hw j hj).le
    calc
      _ ≤ (w (n+l)/w j)*((16*|δ α|)*(1/(max (X α j) (X α (n+l)))^3)) := by
        dsimp [c]; rw [error_symm α ha (n+l) j]
        exact mul_le_mul_of_nonneg_left (HE l) hr
      _ = (16*|δ α|)*((w (n+l)/w j)*(1/(max (X α j) (X α (n+l)))^3)) := by ring
      _ ≤ (16*|δ α|)*(1/(b*(X α (n+l))^2)) :=
        mul_le_mul_of_nonneg_left (weighted_majorant_reverse hN hNb hjb (hkb l)) (by positivity)
      _ = s l := by rw [X_add]; dsimp [s,b]; simp only [div_eq_mul_inv, mul_inv_rev, one_mul]; ring
  have Hr := Summable.of_nonneg_of_le (fun l => mul_nonneg (div_nonneg (hw j hj).le (hw _ (Nat.le_add_right n l)).le) (abs_nonneg _)) HB Hs
  have Hc := Summable.of_nonneg_of_le (fun l => mul_nonneg (div_nonneg (hw _ (Nat.le_add_right n l)).le (hw j hj).le) (abs_nonneg _)) HC Hs
  have Hsum : (∑' l : ℕ,s l)≤32*|δ α|/b^2 := by
    dsimp [s]
    rw [tsum_mul_left]
    calc
      _ ≤ (16*|δ α|/b)*(2/b) := mul_le_mul_of_nonneg_left HS.2 (by positivity)
      _ = _ := by ring
  exact ⟨Hr,Hc,(Hr.tsum_le_tsum HB Hs).trans Hsum,(Hc.tsum_le_tsum HC Hs).trans Hsum⟩

#print axioms error_symm
#print axioms weighted_row_col
end CenteredGreenWeightedRow
