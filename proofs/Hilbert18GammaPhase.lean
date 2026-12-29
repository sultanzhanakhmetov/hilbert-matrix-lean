import Hilbert18Statement
import HilbertCriticalRegularAmplitude
import Mathlib.Analysis.Calculus.FDeriv.Analytic
open Complex Set MeasureTheory Filter
open scoped Topology
namespace Hilbert18GammaPhase
open Hilbert18Statement

theorem gamma_analytic (z : ℂ) (hz : 0<z.re) : AnalyticAt ℂ Gamma z := by
  have H : DifferentiableOn ℂ Gamma {w:ℂ | 0<w.re} := by
    intro w hw
    apply DifferentiableAt.differentiableWithinAt
    apply Complex.differentiableAt_Gamma w
    intro m hm
    have HH := congrArg Complex.re hm
    simp at HH
    change 0<w.re at hw
    linarith [Nat.cast_nonneg (α:=ℝ) m]
  exact H.analyticAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz)

noncomputable def gammaLogDeriv (u t : ℝ) : ℂ :=
    deriv Complex.Gamma ((u:ℂ)+(t:ℂ)*I) / Complex.Gamma ((u:ℂ)+(t:ℂ)*I)

theorem gamma_log_deriv_continuous (u : ℝ) (hu : 0<u) :
    Continuous (gammaLogDeriv u) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have H : AnalyticAt ℂ Gamma ((u:ℂ)+(t:ℂ)*I) := gamma_analytic _ (by simpa)
  have HL : ContinuousAt (fun t:ℝ => (u:ℂ)+(t:ℂ)*I) t := by fun_prop
  have Hd : ContinuousAt (fun s:ℝ => deriv Gamma ((u:ℂ)+(s:ℂ)*I)) t :=
    ContinuousAt.comp (g := deriv Gamma) (f := fun s:ℝ => (u:ℂ)+(s:ℂ)*I) H.deriv.continuousAt HL
  have Hg : ContinuousAt (fun s:ℝ => Gamma ((u:ℂ)+(s:ℂ)*I)) t :=
    ContinuousAt.comp (g := Gamma) (f := fun s:ℝ => (u:ℂ)+(s:ℂ)*I) H.continuousAt HL
  exact Hd.div Hg (Gamma_ne_zero_of_re_pos (by simpa))

theorem phase_deriv (u a : ℝ) (hu : 0<u) :
    HasDerivAt (gammaPhase u) (gammaLogDeriv u a).re a := by
  have HC : Continuous (fun t => (gammaLogDeriv u t).re) :=
    Complex.continuous_re.comp (gamma_log_deriv_continuous u hu)
  exact intervalIntegral.integral_hasDerivAt_right (HC.intervalIntegrable _ _)
    HC.aestronglyMeasurable.stronglyMeasurableAtFilter HC.continuousAt

theorem phase_continuous (u : ℝ) (hu : 0<u) : Continuous (gammaPhase u) :=
  Differentiable.continuous (show Differentiable ℝ (gammaPhase u) from fun a => (phase_deriv u a hu).differentiableAt)

noncomputable def continuousLogLine (u a : ℝ) : ℂ :=
  (Real.log (Real.Gamma u):ℂ) + ∫ t in (0:ℝ)..a, I*gammaLogDeriv u t

theorem log_line_deriv (u a : ℝ) (hu : 0<u) :
    HasDerivAt (continuousLogLine u) (I*gammaLogDeriv u a) a := by
  have HC : Continuous (fun t => I*gammaLogDeriv u t) :=
    continuous_const.mul (gamma_log_deriv_continuous u hu)
  exact (intervalIntegral.integral_hasDerivAt_right (HC.intervalIntegrable _ _)
    HC.aestronglyMeasurable.stronglyMeasurableAtFilter HC.continuousAt).const_add _

#print axioms gamma_analytic
#print axioms gamma_log_deriv_continuous
#print axioms phase_deriv
#print axioms phase_continuous
#print axioms log_line_deriv
end Hilbert18GammaPhase
