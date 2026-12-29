import LogEmbeddingConv

open Filter Set MeasureTheory
open scoped Topology ENNReal InnerProductSpace
namespace LogEmbeddingLimit
open LogEmbeddingHilbert LogEmbeddingProjection LogEmbeddingStrong LogEmbeddingOperator LogEmbeddingConv
set_option maxHeartbeats 1000000

theorem K_lipschitz (α : ℝ) (ha : 1/2≤α) (n : ℕ) (f g : H) :
    dist (K α ha n f) (K α ha n g)≤4*dist f g := by
  rw [dist_eq_norm,dist_eq_norm,← map_sub]
  exact ((K α ha n).le_opNorm _).trans (mul_le_mul_of_nonneg_right (K_norm α ha n) (norm_nonneg _))

theorem exists_compact_close (f : H) (ε : ℝ) (hε : 0<ε) :
    ∃ g : ℝ→ℝ, ∃ hg : MemLp g 2 volume, Continuous g ∧ HasCompactSupport g ∧ dist f (hg.toLp g)≤ε := by
  obtain ⟨g,hgc,hgerr,hgcont,hgLp⟩ := (Lp.memLp f).exists_hasCompactSupport_eLpNorm_sub_le (by norm_num)
    (ε:=ENNReal.ofReal ε) (ENNReal.ofReal_ne_zero_iff.mpr hε)
  refine ⟨g,hgLp,hgcont,hgc,?_⟩
  rw [Lp.dist_def]
  have Hae : (⇑f-⇑(hgLp.toLp g))=ᵐ[volume] (fun x => f x-g x) := by
    filter_upwards [hgLp.coeFn_toLp] with t ht
    simp [ht]
  rw [eLpNorm_congr_ae Hae]
  simpa [ENNReal.toReal_ofReal hε.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hgerr

theorem K_cauchy (α : ℝ) (ha : 1/2≤α) (f : H) : CauchySeq (fun n => K α ha n f) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨g,hg,hgcont,hgc,Hclose⟩ := exists_compact_close f (ε/32) (by positivity)
  let q := hg.toLp g
  obtain ⟨hC,HK⟩ := K_compact α ha g hgcont hgc hg
  have HC := HK.cauchySeq
  rw [Metric.cauchySeq_iff] at HC
  obtain ⟨N,HN⟩ := HC (ε/2) (by positivity)
  refine ⟨N,fun m hm n hn => ?_⟩
  have H1 := K_lipschitz α ha m f q
  have H2 := K_lipschitz α ha n q f
  have H3 := HN m hm n hn
  have H4 := dist_triangle (K α ha m f) (K α ha m q) (K α ha n f)
  have H5 := dist_triangle (K α ha m q) (K α ha n q) (K α ha n f)
  rw [dist_comm q f] at H2
  change dist (K α ha m q) (K α ha n q)<ε/2 at H3
  change dist f q≤ε/32 at Hclose
  linarith

noncomputable def limitFun (α : ℝ) (ha : 1/2≤α) (f : H) : H :=
  limUnder atTop (fun n => K α ha n f)

theorem limitFun_tendsto (α : ℝ) (ha : 1/2≤α) (f : H) :
    Tendsto (fun n => K α ha n f) atTop (𝓝 (limitFun α ha f)) :=
  (K_cauchy α ha f).tendsto_limUnder

noncomputable def limOp (α : ℝ) (ha : 1/2≤α) : H →L[ℝ] H :=
  LinearMap.mkContinuous
    { toFun := limitFun α ha
      map_add' := fun f g => by
        have H1 := (limitFun_tendsto α ha f).add (limitFun_tendsto α ha g)
        simp_rw [← map_add] at H1
        exact tendsto_nhds_unique (limitFun_tendsto α ha (f+g)) H1
      map_smul' := fun c f => by
        have H1 := (limitFun_tendsto α ha f).const_smul c
        simp_rw [← map_smul] at H1
        exact tendsto_nhds_unique (limitFun_tendsto α ha (c • f)) H1 }
    4 (fun f => by
      apply le_of_tendsto (limitFun_tendsto α ha f).norm
      filter_upwards with n
      exact ((K α ha n).le_opNorm f).trans (mul_le_mul_of_nonneg_right (K_norm α ha n) (norm_nonneg _)))

theorem K_strong (α : ℝ) (ha : 1/2≤α) (f : H) :
    Tendsto (fun n => K α ha n f) atTop (𝓝 (limOp α ha f)) := limitFun_tendsto α ha f

theorem limOp_compact (α : ℝ) (ha : 1/2≤α) (f : ℝ→ℝ) (hf : Continuous f) (hc : HasCompactSupport f)
    (hLp : MemLp f 2 volume) :
    ∃ hC : MemLp (conv f) 2 volume, limOp α ha (hLp.toLp f)=hC.toLp (conv f) := by
  obtain ⟨hC,HK⟩ := K_compact α ha f hf hc hLp
  exact ⟨hC,tendsto_nhds_unique (K_strong α ha _) HK⟩

theorem limOp_norm (α : ℝ) (ha : 1/2≤α) : ‖limOp α ha‖≤4 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro f
  apply le_of_tendsto (K_strong α ha f).norm
  filter_upwards with n
  exact ((K α ha n).le_opNorm f).trans (mul_le_mul_of_nonneg_right (K_norm α ha n) (norm_nonneg _))

#print axioms K_cauchy
#print axioms K_strong
#print axioms limOp_compact
#print axioms limOp_norm
end LogEmbeddingLimit
