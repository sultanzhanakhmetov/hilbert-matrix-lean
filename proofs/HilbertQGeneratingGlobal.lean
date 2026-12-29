import HilbertQGlobalBounds
import HilbertPfaff
import Mathlib.Analysis.Analytic.IsolatedZeros

open Filter Set Complex
open scoped Topology
namespace HilbertQGeneratingGlobal
open HilbertQGlobalBounds HilbertBinomialPower HilbertPfaff HilbertGeneratingBasis
set_option maxHeartbeats 1000000

noncomputable def qseries (α a : ℝ) : FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ (fun n => (DualHahnCore.q α (a^2) n:ℂ))

theorem qseries_radius (α a : ℝ) (hα : 0<α) (ha : 0<a) :
    1≤(qseries α a).radius := by
  obtain ⟨C,hC,H⟩ := q_bound α a hα ha
  have H' := (qseries α a).le_radius_of_bound C (r:=1) (fun n=>by
    simp only [qseries,FormalMultilinearSeries.ofScalars_norm,NNReal.coe_one,one_pow,mul_one,norm_real,Real.norm_eq_abs]
    exact H n)
  simpa using H'

theorem qseries_hassum (α a : ℝ) (hα : 0<α) (ha : 0<a) (z : ℂ) (hz : ‖z‖<1) :
    HasSum (fun n => (DualHahnCore.q α (a^2) n:ℂ)*z^n) ((qseries α a).sum z) := by
  have H := (qseries α a).hasSum (show z∈EMetric.ball 0 (qseries α a).radius from
    EMetric.ball_subset_ball (qseries_radius α a hα ha) (by simpa [unit_ball_eq,Metric.mem_ball,dist_zero_right] using hz))
  simpa [qseries,FormalMultilinearSeries.ofScalars_apply_eq,smul_eq_mul,mul_comm] using H

theorem hypergeom_analyticOn (s u v : ℂ) (hs : 0<s.re) (hu : 0<u.re) (hv : 0<v.re) :
    AnalyticOnNhd ℂ (ordinaryHypergeometric s u v : ℂ→ℂ) (Metric.ball 0 1) := by
  have hr : (ordinaryHypergeometricSeries ℂ s u v).radius=1 := by
    apply ordinaryHypergeometricSeries_radius_eq_one
    intro k
    refine ⟨?_,?_,?_⟩ <;> intro E <;>
      have HH := congrArg Complex.re E <;> simp at HH <;> linarith [Nat.cast_nonneg (α:=ℝ) k]
  have H := ((ordinaryHypergeometricSeries ℂ s u v).hasFPowerSeriesOnBall (by rw [hr]; norm_num)).analyticOnNhd
  rw [hr,unit_ball_eq] at H
  simpa [ordinaryHypergeometric] using H

theorem q_generating_global (α a : ℝ) (hα : 1/2<α) (ha : 0<a) (z : ℂ) (hz : ‖z‖<1) :
    (∑' n : ℕ,(DualHahnCore.q α (a^2) n:ℂ)*z^n)=
      (1-z)^(-1/2+(a:ℂ)*I)*ordinaryHypergeometric (1/2+(a:ℂ)*I) ((α-1/2:ℝ)+(a:ℂ)*I) (α:ℂ) z := by
  let F := (qseries α a).sum
  let G := fun z : ℂ => (1-z)^(-1/2+(a:ℂ)*I)*
    ordinaryHypergeometric (1/2+(a:ℂ)*I) ((α-1/2:ℝ)+(a:ℂ)*I) (α:ℂ) z
  have hα0 : 0<α := by linarith
  have hF : AnalyticOnNhd ℂ F (Metric.ball 0 1) := by
    have H := ((qseries α a).hasFPowerSeriesOnBall (lt_of_lt_of_le (by norm_num) (qseries_radius α a hα0 ha))).analyticOnNhd
    apply H.mono
    rw [← unit_ball_eq]
    exact EMetric.ball_subset_ball (qseries_radius α a hα0 ha)
  have hG : AnalyticOnNhd ℂ G (Metric.ball 0 1) := by
    apply AnalyticOnNhd.mul
    · intro w hw
      exact (analyticAt_const.sub analyticAt_id).cpow analyticAt_const
        (powF_slit w (by simpa [Metric.mem_ball,dist_zero_right] using hw))
    · apply hypergeom_analyticOn
      · simp
      · simp; linarith
      · simpa
  have hEq : ∃ᶠ w in 𝓝[≠] (0:ℂ), F w=G w := by
    rw [frequently_iff_seq_forall]
    let c := 1/(2*(1+boundK a))
    have hKa := boundK_pos a
    have hc : 0<c := by dsimp [c]; positivity
    let y := fun n : ℕ => c/((n:ℝ)+1)
    refine ⟨fun n => (y n:ℂ),?_,fun n=>?_⟩
    · rw [tendsto_nhdsWithin_iff]
      constructor
      · rw [← ofReal_zero,tendsto_ofReal_iff]
        have H := tendsto_inv_atTop_zero.comp
          (tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop)
        simpa [y,div_eq_mul_inv] using H.const_mul c
      · exact Eventually.of_forall (fun n=>by
          simp only [mem_compl_iff,mem_singleton_iff,ofReal_eq_zero,y]
          positivity)
    · have hy : 0<y n := by dsimp [y]; positivity
      have hyc : y n≤c := by dsimp [y]; apply div_le_self hc.le; linarith [Nat.cast_nonneg (α:=ℝ) n]
      have hK : (1+boundK a)*y n<1 := by
        have H : (1+boundK a)*c=1/2 := by dsimp [c]; field_simp [show 1+boundK a≠0 by positivity]
        have H' := mul_le_mul_of_nonneg_left hyc (show 0≤1+boundK a by positivity)
        linarith
      have hynorm : ‖(y n:ℂ)‖<1 := by
        rw [norm_real,Real.norm_eq_abs,abs_of_pos hy]
        nlinarith [boundK_pos a]
      have H := (qseries_hassum α a hα0 ha (y n) hynorm).tsum_eq
      have H' := local_q_generating_pfaff α a (y n) hα hy.le hK
      rw [H] at H'
      simpa only [F,G,ofReal_sub,ofReal_one] using H'
  have hFG := hF.eqOn_of_preconnected_of_frequently_eq hG ((convex_ball (0:ℂ) 1).isPreconnected) (by simp) hEq
    (by simpa [Metric.mem_ball,dist_zero_right] using hz : z∈Metric.ball 0 1)
  exact (qseries_hassum α a hα0 ha z hz).tsum_eq.trans hFG

#print axioms qseries_radius
#print axioms qseries_hassum
#print axioms hypergeom_analyticOn
#print axioms q_generating_global
end HilbertQGeneratingGlobal
