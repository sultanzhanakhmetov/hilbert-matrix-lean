import GreenLogDet
import TraceGammaIntegral

open MeasureTheory Set Filter NuclearTrace NuclearSeries GreenTraceShift GreenTruncation GreenFiniteTrace
open scoped Topology InnerProductSpace ENNReal
namespace GreenLogTraceShift
local instance : Nontrivial Seq := ⟨⟨w 0,0,by
  intro H
  have HH := congrArg (fun x : Seq => x 0) H
  simpa [w_apply] using HH⟩⟩

noncomputable def logShift (α : ℝ) (ha : 1/2≤α) (s : ℝ) (hs : 0<s) (hs' : s<1/2) :
    NuclearSeries Seq (ℕ×(ℕ×ℕ)) :=
  (diffSeries α ha).logDifference (greenOp α ha) (greenOp (1/2) (by norm_num))
    4 (by norm_num) (green_norm_bound α ha) (green_norm_bound (1/2) (by norm_num))
      (1/4-s^2) (by nlinarith) (by nlinarith [sq_pos_of_pos hs])

theorem log_shift_gamma (α : ℝ) (ha : 1/2≤α) (s : ℝ) (hs : 0<s) (hs' : s<1/2) :
    (logShift α ha s hs hs').trace =
      Real.log (Real.Gamma α*Real.Gamma s/(Real.Gamma (1/2)*Real.Gamma (α-1/2+s))) := by
  have H := GreenLogDet.q_log_trace_limit α ha (1/4-s^2) (by nlinarith) (by nlinarith [sq_pos_of_pos hs])
  rw [show 1/4-s^2-1/4= -s^2 by ring] at H
  exact tendsto_nhds_unique H (DualHahnBetaRatio.q_log_ratio_limit α s ha hs hs')

/-- The complete logarithmic test-function case of Lemma 3.2, with the
explicit Fourier kernel (e^{-t/2}-e^{-st})/t. -/
theorem logarithmic_trace_shift (α : ℝ) (ha : 1/2≤α) (s : ℝ) (hs : 0<s) (hs' : s<1/2) :
    (logShift α ha s hs hs').trace =
      ∫ t in Ioi (0:ℝ), ((Real.exp (-t/2)-Real.exp (-s*t))/t)*
        ((Real.exp (-(α-1/2)*t)-1)/(1-Real.exp (-t))) := by
  rw [log_shift_gamma]
  have H := TraceGammaIntegral.gamma_shift_integral s (1/2) (α-1/2) hs hs'.le (by linarith)
  rw [show 1/2+(α-1/2)=α by ring,show s+(α-1/2)=α-1/2+s by ring] at H
  rw [← H]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  unfold TraceGammaIntegral.positiveKernel TraceGammaIntegral.frullani
  rw [show -(1/2:ℝ)*t= -t/2 by ring]
  ring

#print axioms log_shift_gamma
#print axioms logarithmic_trace_shift
end GreenLogTraceShift
