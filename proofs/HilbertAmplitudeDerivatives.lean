import HilbertStripDerivatives
import HilbertAnalyticAmplitude
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
open Filter Set Complex
open scoped Topology
namespace HilbertAmplitudeDerivatives
open HilbertStripDerivatives HilbertAnalyticAmplitude HilbertReflectedPole
set_option maxHeartbeats 1000000

theorem restrict_smooth (f : ℂ→ℂ) (A : ∀ x:ℝ, AnalyticAt ℂ f (x:ℂ)) :
    ContDiff ℝ ⊤ (fun x:ℝ=>f (x:ℂ)) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  exact ((A x).restrictScalars.comp (Complex.ofRealCLM.analyticAt x)).contDiffAt

theorem reflected_derivatives (a b : ℝ) (hb : 0≤b) (n : ℕ) :
    ∃ C>0,∀ x:ℝ,‖iteratedDeriv n (fun t:ℝ=>reflected a b (t:ℂ)) x‖≤
      C*Real.exp (-(Real.pi/2)*|x|) := by
  have hd := stripWidth_pos b hb
  obtain ⟨C,hC,H⟩ := strip_deriv_exp (reflected a b) (stripWidth b) (Real.pi/2) hd (by positivity)
    (reflected_strip_analytic a b hb) (fun r hr hr' => reflected_closed_strip a b r hb hr hr') n
    (stripWidth b/2) (by positivity) (by linarith)
  refine ⟨C,hC,?_⟩
  intro x
  rw [iterated_real_restrict _ (fun x=>reflected_strip_analytic a b hb (x:ℂ) (by simpa using hd))]
  simpa using H (x:ℂ) (by simp;positivity)

theorem Wc_derivatives (a : ℝ) (n : ℕ) :
    ∃ C>0,∀ x:ℝ,‖iteratedDeriv n (fun t:ℝ=>Wc a (t:ℂ)) x‖≤
      C*Real.exp (-(Real.pi/2)*|x|) := by
  obtain ⟨C,hC,H⟩ := strip_deriv_exp (Wc a) (1/2) (Real.pi/2) (by norm_num) (by positivity)
    (Wc_analytic a) (Wc_closed_strip a) n (1/4) (by norm_num) (by norm_num)
  refine ⟨C,hC,?_⟩
  intro x
  rw [iterated_real_restrict _ (fun x=>Wc_analytic a (x:ℂ) (by norm_num))]
  simpa using H (x:ℂ) (by norm_num)

theorem reflected_smooth (a b : ℝ) (hb : 0≤b) :
    ContDiff ℝ ⊤ (fun x:ℝ=>reflected a b (x:ℂ)) :=
  restrict_smooth _ (fun x=>reflected_strip_analytic a b hb (x:ℂ) (by simpa using stripWidth_pos b hb))

theorem Wc_smooth (a : ℝ) : ContDiff ℝ ⊤ (fun x:ℝ=>Wc a (x:ℂ)) :=
  restrict_smooth _ (fun x=>Wc_analytic a (x:ℂ) (by norm_num))

#print axioms reflected_derivatives
#print axioms Wc_derivatives
#print axioms reflected_smooth
#print axioms Wc_smooth
end HilbertAmplitudeDerivatives
