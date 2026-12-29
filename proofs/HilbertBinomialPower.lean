import HilbertPochhammer
import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

open Filter Set Complex
open scoped Topology
namespace HilbertBinomialPower
open HilbertPochhammer
set_option maxHeartbeats 1000000

noncomputable def powF (s z : ℂ) : ℂ := (1-z)^(-s)
noncomputable def series (s : ℂ) : FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ (coeff s)

theorem series_eq_hyper (s : ℂ) :
    series s=ordinaryHypergeometricSeries ℂ s 1 1 := by
  unfold series ordinaryHypergeometricSeries
  congr 1
  funext n
  unfold ordinaryHypergeometricCoefficient coeff
  rw [rising_eval,ascPochhammer_eval_one]
  have hn : (n.factorial:ℂ)≠0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hn]

theorem series_radius (s : ℂ) (hs : 0<s.re) : (series s).radius=1 := by
  rw [series_eq_hyper]
  apply ordinaryHypergeometricSeries_radius_eq_one
  intro k
  have H : (k:ℂ)≠-s := by
    intro H
    have H' := congrArg Complex.re H
    simp at H'
    linarith [Nat.cast_nonneg (α:=ℝ) k]
  refine ⟨H, ?_, ?_⟩ <;> intro E <;> have H' := congrArg Complex.re E <;> simp at H' <;> linarith [Nat.cast_nonneg (α:=ℝ) k]

theorem powF_slit (z : ℂ) (hz : ‖z‖<1) : 1-z∈slitPlane := by
  simpa [sub_eq_add_neg] using mem_slitPlane_of_norm_lt_one (by simpa using hz : ‖-z‖<1)

theorem powF_analytic (s z : ℂ) (hz : ‖z‖<1) : AnalyticAt ℂ (powF s) z :=
  (analyticAt_const.sub analyticAt_id).cpow analyticAt_const (powF_slit z hz)

theorem powF_iterated (s : ℂ) (n : ℕ) (z : ℂ) (hz : ‖z‖<1) :
    iteratedDeriv n (powF s) z=rising s n*(1-z)^(-s-n) := by
  induction n generalizing z with
  | zero => simp [powF,rising]
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have H : iteratedDeriv n (powF s)=ᶠ[𝓝 z] (fun w : ℂ => rising s n*(1-w)^(-s-n)) := by
      filter_upwards [(continuous_norm.continuousAt.eventually_lt continuousAt_const hz)] with w hw
      exact ih w hw
    rw [H.deriv_eq]
    have Hd := (((hasDerivAt_id z).const_sub 1).cpow_const (c:=-s-(n:ℂ)) (powF_slit z hz)).const_mul (rising s n)
    have Hd' : HasDerivAt (fun w : ℂ => rising s n*(1-w)^(-s-n)) (rising s n*((-s-(n:ℂ))*(1-z)^(-s-(n:ℂ)-1)*(-1))) z := by simpa only [id_eq] using Hd
    rw [Hd'.deriv,rising_succ]
    push_cast
    rw [show -s-(n:ℂ)-1=-s-((n:ℂ)+1) by ring]
    ring

theorem powF_hasSeries (s : ℂ) : HasFPowerSeriesAt (powF s) (series s) 0 := by
  have H := (powF_analytic s 0 (by simp)).hasFPowerSeriesAt
  have E : (fun n : ℕ => iteratedDeriv n (powF s) 0/(n.factorial:ℂ))=coeff s := by
    funext n
    rw [powF_iterated s n 0 (by simp)]
    simp [coeff]
  simpa [series,E] using H

theorem unit_ball_eq : EMetric.ball (0:ℂ) 1=Metric.ball 0 1 := by
  convert (Metric.emetric_ball (x:=(0:ℂ)) (ε:=1)) using 1 <;> norm_num

theorem powF_eq_sum (s z : ℂ) (hs : 0<s.re) (hz : ‖z‖<1) :
    powF s z=(series s).sum z := by
  let S := series s
  have hr : 0<S.radius := by rw [show S.radius=1 from series_radius s hs]; norm_num
  have hseries := S.hasFPowerSeriesOnBall hr
  have hsum : AnalyticOnNhd ℂ S.sum (Metric.ball 0 1) := by
    have H := hseries.analyticOnNhd
    change AnalyticOnNhd ℂ S.sum (EMetric.ball 0 S.radius) at H
    rw [show S.radius=1 from series_radius s hs] at H
    simpa only [unit_ball_eq] using H
  have hF : AnalyticOnNhd ℂ (powF s) (Metric.ball 0 1) :=
    fun w hw => powF_analytic s w (by simpa [Metric.mem_ball,dist_zero_right] using hw)
  obtain ⟨r,Hr⟩ := powF_hasSeries s
  have heq : powF s=ᶠ[𝓝 (0:ℂ)] S.sum := by
    filter_upwards [EMetric.ball_mem_nhds 0 Hr.r_pos] with w hw
    simpa using Hr.sum hw
  exact (hF.eqOn_of_preconnected_of_eventuallyEq hsum ((convex_ball (0:ℂ) 1).isPreconnected)
    (by simp) heq) (by simpa [Metric.mem_ball,dist_zero_right] using hz)

theorem powF_hasSum (s z : ℂ) (hs : 0<s.re) (hz : ‖z‖<1) :
    HasSum (fun n=>coeff s n*z^n) (powF s z) := by
  rw [powF_eq_sum s z hs hz]
  have H := (series s).hasSum (show z∈EMetric.ball (0:ℂ) (series s).radius from by
    rw [series_radius s hs]
    simpa [unit_ball_eq,Metric.mem_ball,dist_zero_right] using hz)
  simpa [series,FormalMultilinearSeries.ofScalars_apply_eq,smul_eq_mul,mul_comm] using H

#print axioms series_radius
#print axioms powF_iterated
#print axioms powF_hasSum
end HilbertBinomialPower
