import LogEmbeddingVIdentify

open Filter Set MeasureTheory
open scoped Topology ENNReal InnerProductSpace
namespace LogEmbeddingVAll
open LogEmbeddingVIdentify LogEmbeddingVBound LogEmbeddingVPair LogEmbeddingHilbert
open LogEmbeddingLimit LogEmbeddingFunctional ReferenceSymbolAnalytic
set_option maxHeartbeats 1000000

noncomputable def row (a t : ℝ) : H := (v_row_memLp a t).toLp (fun u => HilbertStatement.v a (t-u))

theorem convV_inner (a t : ℝ) (x : H) :
    convV a (⇑x) t=⟪x,row a t⟫_ℝ := by
  rw [row,inner_toLp_ae]
  unfold convV
  have H := integral_sub_left_eq_self (fun u => HilbertStatement.v a u*x (t-u)) volume t
  rw [← H]
  apply integral_congr_ae
  filter_upwards with u
  rw [show t-(t-u)=u by ring]

theorem convV_continuous_input (a t : ℝ) : Continuous (fun x : H => convV a (⇑x) t) := by
  simp_rw [convV_inner]
  exact continuous_id.inner continuous_const

theorem exists_L1_approx (x : H) : ∃ z : ℕ→H, (∀ n, Integrable (⇑(z n))) ∧ Tendsto z atTop (𝓝 x) := by
  have H (n : ℕ) := exists_compact_close x (1/((n:ℝ)+1)) (by positivity)
  choose g hg hgcont hgc hdist using H
  refine ⟨fun n => (hg n).toLp (g n),fun n => ?_,?_⟩
  · exact ((hgcont n).integrable_of_hasCompactSupport (hgc n)).congr (hg n).coeFn_toLp.symm
  · rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => by rw [dist_comm]; exact hdist n) tendsto_one_div_add_atTop_nhds_zero_nat

/-- The actual limiting spectral multiplier is exactly convolution by v on real L². -/
theorem slim_v_ae (a α : ℝ) (ha : 0<a) (hα : 1/2≤α) (x : H) :
    ⇑(slim α hα (U a) x)=ᵐ[volume]convV a (⇑x) := by
  obtain ⟨z,hz,H⟩ := exists_L1_approx x
  have HT : Tendsto (fun n => slim α hα (U a) (z n)) atTop (𝓝 (slim α hα (U a) x)) :=
    (slim α hα (U a)).continuous.continuousAt.tendsto.comp H
  obtain ⟨m,hm,Hm⟩ := (tendstoInMeasure_of_tendsto_Lp HT).exists_seq_tendsto_ae
  have Hae := ae_all_iff.mpr (fun n => slim_v_L1 a α ha hα (z n) (hz n))
  filter_upwards [Hm,Hae] with t ht hall
  have H' := ((convV_continuous_input a t).continuousAt.tendsto.comp H).comp hm.tendsto_atTop
  have HE : (fun i => slim α hα (U a) (z (m i)) t)=(fun i => convV a (⇑(z (m i))) t) := by
    funext i
    exact hall (m i)
  rw [HE] at ht
  exact tendsto_nhds_unique ht H'

theorem convV_memLp_all (a α : ℝ) (ha : 0<a) (hα : 1/2≤α) (x : H) :
    MemLp (convV a (⇑x)) 2 volume := (memLp_congr_ae (slim_v_ae a α ha hα x)).mp (Lp.memLp (slim α hα (U a) x))

#print axioms convV_inner
#print axioms exists_L1_approx
#print axioms slim_v_ae
#print axioms convV_memLp_all
end LogEmbeddingVAll
