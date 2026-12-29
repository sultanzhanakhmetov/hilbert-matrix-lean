import LogEmbeddingHilbert
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

open Filter Set MeasureTheory
open scoped Topology InnerProductSpace ENNReal
namespace LogEmbeddingPointwise
open LogEmbeddingScalar LogEmbeddingIndices LogEmbeddingHilbert GreenTraceShift
set_option maxHeartbeats 1000000

theorem mem_cell_iff (n j : ℕ) (t : ℝ) :
    t∈cell n j ↔ posIndex n t=j+1 := by
  unfold cell left posIndex
  rw [Set.mem_Ico,Nat.floor_eq_iff (by positivity)]
  push_cast
  rw [Real.log_le_iff_le_exp (by positivity),Real.lt_log_iff_exp_lt (by positivity),
    div_le_iff₀ (by positivity : 0<(n:ℝ)+1),lt_div_iff₀ (by positivity : 0<(n:ℝ)+1)]
  rw [mul_comm (Real.exp t)]

theorem idx_cell (n : ℕ) (t : ℝ) (h : 1≤posIndex n t) : t∈cell n (idx n t) := by
  rw [mem_cell_iff]
  unfold idx
  omega

theorem idx_of_mem (n j : ℕ) (t : ℝ) (h : t∈cell n j) : idx n t=j := by
  unfold idx
  rw [(mem_cell_iff n j t).mp h]
  omega

theorem cell_range (n j : ℕ) (t : ℝ) (h : t∈cell n j) : 1≤posIndex n t := by
  rw [(mem_cell_iff n j t).mp h]
  omega

noncomputable def piece (n : ℕ) (f : Seq) (t : ℝ) : ℝ :=
  if 1≤posIndex n t then f (idx n t)/(Real.sqrt (len (idx n t))) else 0

theorem finite_ae (n : ℕ) (f : Seq) (m : ℕ) :
    (⇑(∑ j∈Finset.range m, f j • e n j : H))=ᵐ[volume]
      fun t => ∑ j∈Finset.range m, f j * (cell n j).indicator (fun _ => (Real.sqrt (len j))⁻¹) t := by
  induction m with
  | zero =>
    simp only [Finset.range_zero,Finset.sum_empty]
    exact Lp.coeFn_zero ℝ 2 volume
  | succ m ih =>
    simp only [Finset.sum_range_succ]
    filter_upwards [Lp.coeFn_add (∑ j∈Finset.range m, f j • e n j : H) (f m • e n m),
      Lp.coeFn_smul (f m) (e n m),e_ae n m,ih] with t h1 h2 h3 h4
    rw [h1]
    change _ + (f m • e n m : H) t = _
    rw [h2,h4]
    change _ + f m*e n m t=_
    rw [h3]

theorem finite_piece (n : ℕ) (f : Seq) (m : ℕ) (t : ℝ) (hm : idx n t<m) :
    (∑ j∈Finset.range m, f j * (cell n j).indicator (fun _ => (Real.sqrt (len j))⁻¹) t)=piece n f t := by
  by_cases H : 1≤posIndex n t
  · have hmem := idx_cell n t H
    unfold piece
    rw [if_pos H,Finset.sum_eq_single (idx n t),Set.indicator_of_mem hmem,div_eq_mul_inv]
    · intro j hj hjne
      have Hn : t∉cell n j := fun h => hjne ((idx_of_mem n j t h).symm)
      simp [Set.indicator_of_notMem Hn]
    · intro hn
      exact (hn (Finset.mem_range.mpr hm)).elim
  · unfold piece
    rw [if_neg H]
    apply Finset.sum_eq_zero
    intro j hj
    have Hn : t∉cell n j := fun h => H (cell_range n j t h)
    simp [Set.indicator_of_notMem Hn]

theorem embed_ae (n : ℕ) (f : Seq) : ⇑(embed n f)=ᵐ[volume] piece n f := by
  have HT := (embed_series n f).tendsto_sum_nat
  obtain ⟨m,hm,Hm⟩ := (tendstoInMeasure_of_tendsto_Lp HT).exists_seq_tendsto_ae
  have Hae := ae_all_iff.mpr (finite_ae n f)
  filter_upwards [Hm,Hae] with t ht hall
  have Hlim : Tendsto (fun i : ℕ => (∑ j∈Finset.range (m i), f j • e n j : H) t) atTop (𝓝 (piece n f t)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hm.tendsto_atTop.eventually_gt_atTop (idx n t)] with i hi
    rw [hall (m i),finite_piece n f (m i) t hi]
  exact tendsto_nhds_unique ht Hlim

theorem left_idx_tendsto (t : ℝ) : Tendsto (fun n => left n (idx n t)) atTop (𝓝 t) := by
  unfold left
  have H := (idx_scaled t).log (Real.exp_pos t).ne'
  simpa only [Real.log_exp] using H

theorem cell_diam (n j : ℕ) (t : ℝ) (h : t∈cell n j) :
    0≤t-left n j ∧ t-left n j≤1 := by
  have H := cell_length n j
  have H1 := (len_bounds j).2
  have H2 : (1:ℝ)/((j:ℝ)+1)≤1 := by
    rw [div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α:=ℝ) j]
  exact ⟨sub_nonneg.mpr h.1,by linarith [h.2]⟩

#print axioms mem_cell_iff
#print axioms embed_ae
#print axioms left_idx_tendsto
end LogEmbeddingPointwise
