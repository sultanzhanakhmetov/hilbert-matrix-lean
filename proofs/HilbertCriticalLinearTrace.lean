import HilbertCriticalReferenceTrace
import HilbertCriticalSymbol
import ReferenceLinearTrace
open Filter Set MeasureTheory NuclearTrace NuclearSeries GreenTraceShift
open scoped Topology InnerProductSpace ENNReal
namespace HilbertCriticalLinearTrace
open ReferenceLinearTrace ReferenceSymbolAnalytic ReferenceSymbolSmooth GreenSmoothFunctional GreenSmoothSymbol
open FourierIdentity ReferencePollaczek ReferenceFullMomentBound ReferenceFourierMoments
open ReferenceCoefficientDecay ReferenceDiagonal DualHahnHilbertBasis DualHahnOrthogonality InfiniteGreenSpectral
open HilbertStatement HilbertCriticalConstants HilbertCriticalSymbol HilbertCriticalFourier HilbertCriticalReferenceTrace
set_option maxHeartbeats 1000000
theorem B_reference_crit  (j : ℕ) :
    ⟪canonicalBasis j,B 0 (1/2) (by norm_num) (canonicalBasis j)⟫_ℝ=b 0 (2*j) := by
  unfold B
  rw [reference_diagonal _ (U_smooth_zero) j]
  change _=∫ x,g 0 (2*j) x
  rw [g_half]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  unfold g ReferenceJointSeries.w
  simp only [id_eq]
  change U 0 (res x)*p x (2*j)^2/Real.cosh (Real.pi*x)=_
  rw [U_res_zero x,div_eq_mul_inv]

theorem v_match_crit (t : ℝ) : GreenTraceLemma.realV (U 0) t=HilbertStatement.v 0 t := by
  unfold GreenTraceLemma.realV FourierShiftFunctional.v
  have E : sym (U 0)=fun x => (f 0 x:ℂ) := by
    funext x
    unfold sym
    rw [U_res_zero x]
  rw [E,← inverse_fourier_v_zero t,Complex.ofReal_re]

theorem B_trace_shift_crit (α : ℝ) (hα : 1/2≤α) :
    Tendsto (fun n : ℕ =>
      (∑ j∈Finset.range n, ⟪canonicalBasis j,B 0 α hα (canonicalBasis j)⟫_ℝ)-
      (∑ j∈Finset.range n, b 0 (2*j))) atTop (𝓝 (J 0 (α-1/2))) := by
  have H := GreenTraceLemma.finite_trace_shift α hα (U 0) (U_smooth_zero) (U_zero 0)
  change Tendsto (fun n : ℕ =>
      (∑ j∈Finset.range n, ⟪canonicalBasis j,B 0 α hα (canonicalBasis j)⟫_ℝ)-
      (∑ j∈Finset.range n, ⟪canonicalBasis j,B 0 (1/2) (by norm_num) (canonicalBasis j)⟫_ℝ)) atTop _ at H
  simp_rw [B_reference_crit,v_match_crit _] at H
  unfold J
  unfold FourierShiftFunctional.shift at H
  convert H using 2
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  ring

/-- Equation (lin), §3.2, with the actual spectral multiplier, all
α≥1/2, exact constants and ordinary finite traces. -/
theorem linear_trace_crit (α : ℝ) (hα : 1/2≤α) :
    Tendsto (fun n : ℕ =>
      (∑ j∈Finset.range n, ⟪canonicalBasis j,B 0 α hα (canonicalBasis j)⟫_ℝ)-v0 0*Real.log (n:ℝ))
      atTop (𝓝 (Lcrit-Qv 0+J 0 (α-1/2))) := by
  have H := (reference_trace_crit).add (B_trace_shift_crit α hα)
  apply H.congr
  intro n
  ring


#print axioms B_reference_crit
#print axioms v_match_crit
#print axioms B_trace_shift_crit
#print axioms linear_trace_crit
end HilbertCriticalLinearTrace
