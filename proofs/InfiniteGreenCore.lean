import DualHahnGram
import Mathlib.Analysis.PSeries

open Filter Finset
open scoped Topology BigOperators
namespace InfiniteGreenCore
open DualHahnGram

noncomputable def c (α : ℝ) (i : ℕ) : ℝ := ((i:ℝ)+1)*((i:ℝ)+α)

noncomputable def flux (α : ℝ) (v : ℕ → ℝ) (i : ℕ) : ℝ :=
  c α i*(v i-v (i+1))

theorem jacobi_flux (α : ℝ) (v : ℕ → ℝ) (i : ℕ) :
    J (edge α) (DualHahnGram.diag α) v i = flux α v i - (if i=0 then 0 else flux α v (i-1)) := by
  by_cases hi : i=0
  · subst i; simp [J,edge,DualHahnGram.diag,flux,c]; ring
  · have h : i-1+1=i := by omega
    simp only [J,edge,DualHahnGram.diag,flux,c,if_neg hi,h]
    ring

theorem flux_of_source (α : ℝ) (v : ℕ → ℝ) (j : ℕ)
    (h : ∀ i, J (edge α) (DualHahnGram.diag α) v i=delta i j) :
    ∀ i, flux α v i = if j ≤ i then 1 else 0 := by
  intro i
  induction i with
  | zero =>
    have H := h 0
    rw [jacobi_flux,if_pos rfl,sub_zero] at H
    rcases eq_or_ne j 0 with rfl | hj
    · simpa [delta] using H
    · simp [delta,hj,Ne.symm hj] at H ⊢
      exact H
  | succ i ih =>
    have H := h (i+1)
    rw [jacobi_flux,if_neg (by omega),Nat.add_sub_cancel,ih] at H
    by_cases hj : j ≤ i
    · have hn : i+1≠j := by omega
      simp [delta,hj,hn] at H
      simp [show j ≤ i+1 by omega]; linarith
    · by_cases he : i+1=j
      · simp [delta,hj,he] at H
        simpa [he] using H
      · have hn : ¬ j ≤ i+1 := by omega
        simpa [delta,hj,he,hn] using H

theorem difference_of_source (α : ℝ) (ha : 0<α) (v : ℕ → ℝ) (j i : ℕ)
    (h : ∀ i, J (edge α) (DualHahnGram.diag α) v i=delta i j) :
    v i-v (i+1) = if j ≤ i then 1/c α i else 0 := by
  have hc : 0<c α i := by unfold c; positivity
  have H := flux_of_source α v j h i
  unfold flux at H
  by_cases hij : j ≤ i
  · rw [if_pos hij] at H ⊢
    exact (eq_div_iff hc.ne').mpr (by nlinarith)
  · rw [if_neg hij] at H ⊢
    exact (mul_eq_zero.mp H).resolve_left hc.ne'

theorem resistance_summable (α : ℝ) (ha : 1/2 ≤ α) :
    Summable (fun k : ℕ => 1/c α k) := by
  have H := (Real.summable_one_div_nat_add_rpow 1 2).mpr (by norm_num)
  have H' : Summable (fun k : ℕ => 1/((k:ℝ)+1)^2) := H.congr (fun k => by
    rw [abs_of_nonneg (by positivity),Real.rpow_two])
  apply Summable.of_nonneg_of_le (fun k => by unfold c; positivity) _ (H'.mul_left 2)
  intro k
  unfold c
  have hk : (0:ℝ) ≤ k := by positivity
  have hα : 0<α := by linarith
  field_simp [show (k:ℝ)+1≠0 by positivity,show (k:ℝ)+α≠0 by positivity]
  nlinarith [mul_nonneg (show 0 ≤ 2*α-1 by linarith) (show 0 ≤ (k:ℝ)+1 by positivity)]

theorem shifted_resistance_summable (α : ℝ) (ha : 1/2 ≤ α) (m : ℕ) :
    Summable (fun k : ℕ => 1/c α (m+k)) :=
  (resistance_summable α ha).comp_injective (by intro a b h; omega)

theorem telescope_source (α : ℝ) (ha : 0<α) (v : ℕ → ℝ) (j m : ℕ)
    (h : ∀ i, J (edge α) (DualHahnGram.diag α) v i=delta i j) (hm : j ≤ m) (n : ℕ) :
    v m-v (m+n)=∑ k ∈ range n, 1/c α (m+k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,← ih]
    have H := difference_of_source α ha v j (m+n) h
    rw [if_pos (by omega)] at H
    rw [show m+(n+1)=m+n+1 by omega]
    linarith

theorem const_before_source (α : ℝ) (ha : 0<α) (v : ℕ → ℝ) (j i : ℕ)
    (h : ∀ i, J (edge α) (DualHahnGram.diag α) v i=delta i j) (hij : i ≤ j) :
    v i=v j := by
  have H (n : ℕ) (hn : i+n ≤ j) : v (i+n)=v i := by
    induction n with
    | zero => simp
    | succ n ih =>
      have H := difference_of_source α ha v j (i+n) h
      rw [if_neg (by omega)] at H
      rw [show i+(n+1)=i+n+1 by omega]
      linarith [ih (by omega)]
  have h' := H (j-i) (by omega)
  rwa [show i+(j-i)=j by omega,eq_comm] at h'

/-- Unique decaying Green column of the infinite Jacobi matrix. -/
theorem infinite_green_column (α : ℝ) (ha : 1/2 ≤ α) (v : ℕ → ℝ) (j i : ℕ)
    (h : ∀ n, J (edge α) (DualHahnGram.diag α) v n=delta n j)
    (hdecay : Tendsto v atTop (𝓝 0)) :
    v i = ∑' k : ℕ, 1/c α (max i j+k) := by
  have hα : 0<α := by linarith
  let m := max i j
  have hm : j ≤ m := le_max_right _ _
  have hEq : v i=v m := by
    by_cases hij : i ≤ j
    · rw [show m=j from max_eq_right hij]
      exact const_before_source α hα v j i h hij
    · rw [show m=i from max_eq_left (le_of_not_ge hij)]
  have HT := (shifted_resistance_summable α ha m).hasSum.tendsto_sum_nat
  have HD : Tendsto (fun n => v m-v (m+n)) atTop (𝓝 (v m)) := by
    simpa using tendsto_const_nhds.sub (hdecay.comp ((by simpa [add_comm] using tendsto_add_atTop_nat m : Tendsto (fun n : ℕ => m+n) atTop atTop)))
  have E : (fun n => v m-v (m+n))=fun n => ∑ k ∈ range n, 1/c α (m+k) :=
    funext (telescope_source α hα v j m h hm)
  rw [E] at HD
  rw [hEq]
  exact tendsto_nhds_unique HD HT

#print axioms flux_of_source
#print axioms infinite_green_column
end InfiniteGreenCore
