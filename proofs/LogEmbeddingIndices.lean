import LogEmbeddingScalar
import Mathlib.Analysis.SpecialFunctions.Exp

open Filter Set
open scoped Topology
namespace LogEmbeddingIndices
open LogEmbeddingScalar
set_option maxHeartbeats 1000000

noncomputable def posIndex (n : ℕ) (t : ℝ) : ℕ := ⌊((n:ℝ)+1)*Real.exp t⌋₊
noncomputable def idx (n : ℕ) (t : ℝ) : ℕ := posIndex n t-1

theorem scale_atTop (t : ℝ) : Tendsto (fun n : ℕ => ((n:ℝ)+1)*Real.exp t) atTop atTop := by
  exact (tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop).atTop_mul_const (Real.exp_pos t)

theorem posIndex_atTop (t : ℝ) : Tendsto (fun n => posIndex n t) atTop atTop := by
  apply tendsto_atTop.2
  intro k
  filter_upwards [(scale_atTop t).eventually_ge_atTop (k:ℝ)] with n hn
  unfold posIndex
  exact Nat.le_floor hn

theorem idx_atTop (t : ℝ) : Tendsto (fun n => idx n t) atTop atTop := by
  apply tendsto_atTop.2
  intro k
  filter_upwards [(posIndex_atTop t).eventually_ge_atTop (k+1)] with n hn
  unfold idx
  omega

theorem idx_eventually_succ (t : ℝ) : ∀ᶠ n in atTop, idx n t+1=posIndex n t := by
  filter_upwards [(posIndex_atTop t).eventually_ge_atTop 1] with n hn
  unfold idx
  omega

theorem posIndex_scaled (t : ℝ) :
    Tendsto (fun n : ℕ => (posIndex n t:ℝ)/((n:ℝ)+1)) atTop (𝓝 (Real.exp t)) := by
  have H := (tendsto_const_nhds (x:=Real.exp t)).sub tendsto_one_div_add_atTop_nhds_zero_nat
  simp only [sub_zero] at H
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' H tendsto_const_nhds
  · filter_upwards with n
    have HH := Nat.lt_floor_add_one (((n:ℝ)+1)*Real.exp t)
    unfold posIndex
    rw [sub_le_iff_le_add,← add_div,le_div_iff₀ (by positivity)]
    linarith
  · filter_upwards with n
    have HH := Nat.floor_le (show 0≤((n:ℝ)+1)*Real.exp t by positivity)
    unfold posIndex
    rw [div_le_iff₀ (by positivity)]
    linarith

theorem idx_scaled (t : ℝ) :
    Tendsto (fun n : ℕ => ((idx n t:ℝ)+1)/((n:ℝ)+1)) atTop (𝓝 (Real.exp t)) := by
  apply (posIndex_scaled t).congr'
  filter_upwards [idx_eventually_succ t] with n hn
  have H : (idx n t:ℝ)+1=(posIndex n t:ℝ) := by exact_mod_cast hn
  rw [H]

theorem idx_len_scaled (t : ℝ) :
    Tendsto (fun n : ℕ => ((n:ℝ)+1)*len (idx n t)) atTop (𝓝 (Real.exp (-t))) := by
  have H1 := len_normalized.comp (idx_atTop t)
  have H2 := idx_scaled t
  have H := H1.div H2 (Real.exp_pos t).ne'
  rw [one_div,← Real.exp_neg] at H
  apply H.congr
  intro n
  simp only [Pi.div_apply,Function.comp_apply]
  field_simp

theorem max_scaled (t u : ℝ) :
    Tendsto (fun n : ℕ => ((max (idx n t) (idx n u):ℝ)+1)/((n:ℝ)+1))
      atTop (𝓝 (max (Real.exp t) (Real.exp u))) := by
  have H := (idx_scaled t).max (idx_scaled u)
  apply H.congr
  intro n
  rcases le_total (idx n t) (idx n u) with h|h
  · rw [max_eq_right (show (idx n t:ℝ)≤(idx n u:ℝ) by exact_mod_cast h),max_eq_right]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (Nat.succ_le_succ h)) (by positivity)
  · rw [max_eq_left (show (idx n u:ℝ)≤(idx n t:ℝ) by exact_mod_cast h),max_eq_left]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (Nat.succ_le_succ h)) (by positivity)

theorem G_scaled (α : ℝ) (ha : 1/2≤α) (t u : ℝ) :
    Tendsto (fun n : ℕ => ((n:ℝ)+1)*G α (max (idx n t) (idx n u))) atTop
      (𝓝 ((max (Real.exp t) (Real.exp u))⁻¹)) := by
  have Hm : Tendsto (fun n => max (idx n t) (idx n u)) atTop atTop :=
    tendsto_atTop_mono (fun n => le_max_left _ _) (idx_atTop t)
  have H1 := (G_normalized α ha).comp Hm
  have H2 := max_scaled t u
  have H := H1.div H2 (ne_of_gt ((Real.exp_pos t).trans_le (le_max_left _ _)))
  rw [one_div] at H
  apply H.congr
  intro n
  simp only [Pi.div_apply,Function.comp_apply]
  rw [Nat.cast_max]
  field_simp

noncomputable def kernel (α : ℝ) (n : ℕ) (t u : ℝ) : ℝ :=
  G α (max (idx n t) (idx n u))/Real.sqrt (len (idx n t)*len (idx n u))

theorem kernel_tendsto (α : ℝ) (ha : 1/2≤α) (t u : ℝ) :
    Tendsto (fun n => kernel α n t u) atTop (𝓝 (Real.exp (-|t-u|/2))) := by
  have H1 := G_scaled α ha t u
  have H2 := (idx_len_scaled t).mul (idx_len_scaled u)
  have H3 := (Real.continuous_sqrt.continuousAt (x:=Real.exp (-t)*Real.exp (-u))).tendsto.comp H2
  have H4 := H1.div H3 (Real.sqrt_pos_of_pos (by positivity)).ne'
  have E : (max (Real.exp t) (Real.exp u))⁻¹/Real.sqrt (Real.exp (-t)*Real.exp (-u))=Real.exp (-|t-u|/2) := by
    rw [← Real.exp_add,← Real.exp_half]
    rcases le_total t u with h|h
    · rw [max_eq_right (Real.exp_le_exp.mpr h),abs_of_nonpos (sub_nonpos.mpr h),← Real.exp_neg,← Real.exp_sub]
      congr 1
      ring
    · rw [max_eq_left (Real.exp_le_exp.mpr h),abs_of_nonneg (sub_nonneg.mpr h),← Real.exp_neg,← Real.exp_sub]
      congr 1
      ring
  rw [E] at H4
  apply H4.congr
  intro n
  unfold kernel
  change ((n:ℝ)+1)*G α (max (idx n t) (idx n u))/Real.sqrt (((n:ℝ)+1)*len (idx n t)*(((n:ℝ)+1)*len (idx n u)))= _
  rw [show ((n:ℝ)+1)*len (idx n t)*(((n:ℝ)+1)*len (idx n u))=((n:ℝ)+1)^2*(len (idx n t)*len (idx n u)) by ring,
    Real.sqrt_mul (by positivity),Real.sqrt_sq_eq_abs,abs_of_nonneg (by positivity : 0≤(n:ℝ)+1)]
  field_simp [show (n:ℝ)+1≠0 by positivity, (Real.sqrt_pos_of_pos (mul_pos (len_pos _) (len_pos _))).ne']

#print axioms idx_scaled
#print axioms idx_len_scaled
#print axioms G_scaled
#print axioms kernel_tendsto
end LogEmbeddingIndices
