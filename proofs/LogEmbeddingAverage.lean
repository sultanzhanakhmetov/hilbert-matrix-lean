import LogEmbeddingProjection
import Mathlib.MeasureTheory.Integral.Bochner.Set

open Filter Set MeasureTheory
open scoped Topology ENNReal InnerProductSpace
namespace LogEmbeddingAverage
open LogEmbeddingScalar LogEmbeddingIndices LogEmbeddingHilbert LogEmbeddingPointwise LogEmbeddingProjection
set_option maxHeartbeats 1000000

theorem cell_dist (n j : ℕ) {t s : ℝ} (ht : t∈cell n j) (hs : s∈cell n j) :
    |s-t|≤len j := by
  rw [abs_le,← cell_length n j]
  exact ⟨by linarith [ht.1,ht.2,hs.1,hs.2],by linarith [ht.1,ht.2,hs.1,hs.2]⟩

theorem len_idx_zero (t : ℝ) : Tendsto (fun n => len (idx n t)) atTop (𝓝 0) := by
  apply squeeze_zero (fun n => (len_pos _).le) (fun n => (len_bounds _).2)
  exact tendsto_one_div_add_atTop_nhds_zero_nat.comp (idx_atTop t)

theorem avg_bound (f : ℝ→ℝ) (M : ℝ) (n j : ℕ) (h : ∀ t∈cell n j, |f t|≤M) :
    |avg n j f|≤M := by
  have H' := norm_setIntegral_le_of_norm_le_const (μ:=volume) (s:=cell n j)
    (f:=f) (lt_top_iff_ne_top.mpr (cell_finite n j)) (fun t ht => by simpa [Real.norm_eq_abs] using h t ht)
  rw [Real.norm_eq_abs,cell_real] at H'
  unfold avg
  rw [abs_div,abs_of_pos (len_pos j),div_le_iff₀ (len_pos j)]
  exact H'

theorem avg_sub_constant (f : ℝ→ℝ) (hf : Continuous f) (n j : ℕ) (c : ℝ) :
    avg n j f-c=avg n j (fun x => f x-c) := by
  have HI : IntegrableOn f (cell n j) :=
    hf.integrableOn_Icc.mono_set Ico_subset_Icc_self
  have HC : IntegrableOn (fun t : ℝ => c) (cell n j) :=
    integrableOn_const (C:=c) (hs:=cell_finite n j)
  unfold avg
  rw [integral_sub HI HC,integral_const,show (volume.restrict (cell n j)).real univ=volume.real (cell n j) by simp [Measure.real],cell_real,smul_eq_mul]
  rw [sub_div]
  field_simp [(len_pos j).ne']
  <;> ring

theorem avPiece_limit (f : ℝ→ℝ) (hf : Continuous f) (t : ℝ) :
    Tendsto (fun n => avPiece n f t) atTop (𝓝 (f t)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ,hδ,Hδ⟩ := Metric.continuousAt_iff.mp hf.continuousAt (ε/2) (by positivity)
  have Hlen := len_idx_zero t
  filter_upwards [(posIndex_atTop t).eventually_ge_atTop 1,Hlen.eventually_lt_const hδ] with n hn hl
  unfold avPiece
  rw [if_pos hn,Real.dist_eq,avg_sub_constant f hf]
  have H := avg_bound (fun s => f s-f t) (ε/2) n (idx n t) (fun s hs => by
    have HH := cell_dist n (idx n t) (idx_cell n t hn) hs
    have H' := Hδ (show dist s t<δ by rw [Real.dist_eq]; exact HH.trans_lt hl)
    simpa [Real.dist_eq] using H'.le)
  linarith

theorem avPiece_bound (f : ℝ→ℝ) (M : ℝ) (hM : 0≤M) (hf : ∀ t, |f t|≤M) (n : ℕ) (t : ℝ) :
    |avPiece n f t|≤M := by
  unfold avPiece
  split_ifs with h
  · exact avg_bound f M _ _ (fun t _ => hf t)
  · simpa using hM

theorem avPiece_support (f : ℝ→ℝ) (R : ℝ) (hR : ∀ t, R < |t|→f t=0) (n : ℕ) (t : ℝ)
    (ht : R+1 < |t|) : avPiece n f t=0 := by
  unfold avPiece avg
  split_ifs with h
  · have HH : (∫ s in cell n (idx n t),f s)=0 := by
      rw [← integral_zero]
      apply setIntegral_congr_fun (cell_measurable n (idx n t))
      intro s hs
      apply hR
      have Hdist := cell_dist n (idx n t) (idx_cell n t h) hs
      have H1 := (len_bounds (idx n t)).2
      have H2 : 1/((idx n t:ℝ)+1)≤1 := by rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α:=ℝ) (idx n t)]
      have HT := abs_sub_le t s 0
      simp only [sub_zero,abs_sub_comm t s] at HT
      linarith
    rw [HH,zero_div]
  · rfl

theorem compact_bounds (f : ℝ→ℝ) (hf : Continuous f) (hc : HasCompactSupport f) :
    ∃ R≥0, ∃ M≥0, (∀ t, R < |t|→f t=0) ∧ (∀ t, |f t|≤M) := by
  obtain ⟨R,HR⟩ := hc.isBounded.exists_norm_le
  obtain ⟨M,HM⟩ := hc.exists_bound_of_continuous hf
  refine ⟨max R 0,le_max_right _ _,max M 0,le_max_right _ _,?_,?_⟩
  · intro t ht
    by_contra Hn
    have H := HR t (subset_tsupport f Hn)
    rw [Real.norm_eq_abs] at H
    exact (not_lt_of_ge (H.trans (le_max_left _ _))) ht
  · intro t
    exact (by simpa [Real.norm_eq_abs] using HM t : |f t|≤M).trans (le_max_left _ _)

#print axioms avPiece_limit
#print axioms avPiece_support
#print axioms compact_bounds
end LogEmbeddingAverage
