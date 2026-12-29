import LogEmbeddingAverage

open Filter Set MeasureTheory
open scoped Topology ENNReal InnerProductSpace
namespace LogEmbeddingStrong
open LogEmbeddingHilbert LogEmbeddingProjection LogEmbeddingAverage
set_option maxHeartbeats 1000000

theorem L2_norm_sq (f : H) : ‖f‖^2=∫ t : ℝ, (f t)^2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards with t
  simp [pow_two]

theorem P_compact (f : ℝ→ℝ) (hf : Continuous f) (hc : HasCompactSupport f) (hLp : MemLp f 2 volume) :
    Tendsto (fun n => P n (hLp.toLp f)) atTop (𝓝 (hLp.toLp f)) := by
  let q := hLp.toLp f
  obtain ⟨R,hR,M,hM,Hsupport,HB⟩ := compact_bounds f hf hc
  let S := Icc (-(R+1)) (R+1)
  let bound := S.indicator (fun _ : ℝ => (2*M)^2)
  have HBI : Integrable bound := by
    unfold bound S
    rw [integrable_indicator_iff measurableSet_Icc]
    exact integrableOn_const (C:=(2*M)^2) (hs:=by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  have Hae : ∀ᵐ t : ℝ ∂volume, ∀ n, (P n q-q : H) t=avPiece n f t-f t := by
    apply ae_all_iff.mpr
    intro n
    filter_upwards [Lp.coeFn_sub (P n q) q,P_toLp_ae n f hLp,hLp.coeFn_toLp] with t h1 h2 h3
    rw [h1]
    change (P n q) t - q t=_
    rw [h2,h3]
  have HM (n : ℕ) : AEStronglyMeasurable (fun t : ℝ => ((P n q-q : H) t)^2) volume :=
    ((Lp.aestronglyMeasurable (P n q-q : H)).aemeasurable.pow_const _).aestronglyMeasurable
  have HDb (n : ℕ) : ∀ᵐ t : ℝ ∂volume, ‖((P n q-q : H) t)^2‖≤bound t := by
    filter_upwards [Hae] with t ht
    rw [ht n,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    by_cases h : t∈S
    · unfold bound
      rw [Set.indicator_of_mem h]
      have H1 := avPiece_bound f M hM HB n t
      have H2 := HB t
      have HH : |avPiece n f t-f t|≤2*M := (abs_sub _ _).trans (by linarith)
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg (avPiece n f t-f t)) HH 2
    · have hh : R+1 < |t| := by
        by_contra! HH
        exact h (abs_le.mp HH)
      unfold bound
      rw [avPiece_support f R Hsupport n t hh,Hsupport t (by linarith),sub_self,zero_pow (by norm_num),
        Set.indicator_of_notMem h]
  have HDL : ∀ᵐ t : ℝ ∂volume, Tendsto (fun n => ((P n q-q : H) t)^2) atTop (𝓝 0) := by
    filter_upwards [Hae] with t ht
    simp_rw [ht]
    simpa using ((avPiece_limit f hf t).sub_const (f t)).pow 2
  have HH := tendsto_integral_filter_of_dominated_convergence (l:=atTop)
    (F:=fun n t => ((P n q-q : H) t)^2) (f:=fun _ => (0:ℝ)) bound
      (Eventually.of_forall HM) (Eventually.of_forall HDb) HBI HDL
  simp only [integral_zero] at HH
  simp_rw [← L2_norm_sq] at HH
  have Hsqrt := (Real.continuous_sqrt.continuousAt (x:=0)).tendsto.comp HH
  rw [tendsto_iff_norm_sub_tendsto_zero]
  change Tendsto (fun n => Real.sqrt (‖P n q-q‖^2)) atTop (𝓝 (Real.sqrt 0)) at Hsqrt
  simpa [Real.sqrt_sq_eq_abs,q] using Hsqrt

theorem P_contraction (n : ℕ) (f g : H) : dist (P n f) (P n g)≤dist f g := by
  rw [dist_eq_norm,dist_eq_norm,← map_sub]
  exact ((P n).le_opNorm _).trans (by
    simpa using mul_le_mul_of_nonneg_right (P_norm n) (norm_nonneg (f-g)))

/-- The range projections of the logarithmic isometries tend strongly to the identity. -/
theorem P_strong (f : H) : Tendsto (fun n => P n f) atTop (𝓝 f) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε4 : 0<ε/4 := by positivity
  obtain ⟨g,hgc,hgerr,hgcont,hgLp⟩ := (Lp.memLp f).exists_hasCompactSupport_eLpNorm_sub_le (by norm_num)
    (ε:=ENNReal.ofReal (ε/4)) (ENNReal.ofReal_ne_zero_iff.mpr hε4)
  let q := hgLp.toLp g
  have HQ : dist f q≤ε/4 := by
    rw [Lp.dist_def]
    have Hae : (⇑f-⇑q)=ᵐ[volume] (fun x => f x-g x) := by
      filter_upwards [hgLp.coeFn_toLp] with t ht
      simp [q,ht]
    rw [eLpNorm_congr_ae Hae]
    have HH := ENNReal.toReal_mono ENNReal.ofReal_ne_top hgerr
    simpa [ENNReal.toReal_ofReal hε4.le] using HH
  have HP := P_compact g hgcont hgc hgLp
  change Tendsto (fun n => P n q) atTop (𝓝 q) at HP
  rw [Metric.tendsto_nhds] at HP
  filter_upwards [HP (ε/4) hε4] with n hn
  calc
    dist (P n f) f ≤ dist (P n f) (P n q)+dist (P n q) f := dist_triangle _ _ _
    _ ≤ dist f q+(dist (P n q) q+dist q f) := add_le_add (P_contraction n f q) (dist_triangle _ _ _)
    _ < ε := by rw [dist_comm q f]; linarith

#print axioms P_compact
#print axioms P_strong
end LogEmbeddingStrong
