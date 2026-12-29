import GreenSmoothFunctional
import GreenSmoothSymbol
import FourierShiftSeries
import GreenLogCoefficient

open MeasureTheory Set Filter NuclearTrace NuclearSeries GreenTraceShift GreenTruncation
open scoped Topology InnerProductSpace ENNReal FourierTransform
namespace GreenSmoothTraceReduction
open GreenSmoothFunctional GreenSmoothSymbol FourierShiftSeries FourierShiftFunctional
open GreenLogCoefficient GreenLogFunctional DualHahnHilbertBasis DualHahnOrthogonality InfiniteGreenSpectral
local instance : Nontrivial Seq := ⟨⟨w 0,0,by
  intro H
  have HH := congrArg (fun x : Seq => x 0) H
  simpa [w_apply] using HH⟩⟩

theorem smooth_phi_integral (b : ℝ) (hb : 0<b) (U : ℝ → ℝ)
    (hU : ContDiffOn ℝ 3 U (Icc 0 4)) (h0 : U 0=0) :
    Phi b (sym U)=∫ t in Ioi (0:ℝ), (shift b t:ℂ)*FourierShiftFunctional.v (sym U) t := by
  apply Phi_eq b hb
  · exact (sym_integrable_derivatives U hU h0).1
  · exact (sym_regularity U hU).continuous
  · exact sym_even U
  · exact v_integrable _ (sym_fourier_integrable U hU h0)

noncomputable def powU (n : ℕ) (u : ℝ) : ℝ := u^(n+1)

theorem powU_C3 (n : ℕ) : ContDiffOn ℝ 3 (powU n) (Icc 0 4) :=
  (show ContDiff ℝ 3 (powU n) by unfold powU; fun_prop).contDiffOn

theorem smoothOp_pow (α : ℝ) (ha : 1/2≤α) (n : ℕ) :
    smoothOp α ha (powU n)=greenOp α ha^(n+1) := by
  apply ContinuousLinearMap.ext
  intro x
  apply (hilbertBasis α ha).repr.symm.injective
  apply Lp.ext
  have H1 := smoothOp_spectral α ha (powU n) (powU_C3 n) x
  have H2 := greenMult_power_ae α (n+1) ((hilbertBasis α ha).repr.symm x)
  rw [green_power_conj,LinearIsometryEquiv.symm_apply_apply]
  filter_upwards [H1,H2] with y hy hz
  rw [hy,hz]
  rfl

theorem smoothTrace_pow (α : ℝ) (ha : 1/2≤α) (n : ℕ) :
    (smoothDiff α ha (powU n) (powU_C3 n)).trace=pTrace α ha n := by
  unfold pTrace
  apply NuclearSeries.trace_congr _ _ canonicalBasis
  rw [smoothDiff_op,smoothOp_pow,smoothOp_pow,powerDifference_op _ _ _ (green_diff_eq α ha).symm]

/-- The final integral evaluation for every monomial of positive degree. -/
theorem smoothTrace_monomial (α : ℝ) (ha : 1/2<α) (n : ℕ) :
    (smoothDiff α ha.le (powU n) (powU_C3 n)).trace =
      (∫ t in Ioi (0:ℝ), (shift (α-1/2) t:ℂ)*FourierShiftFunctional.v (sym (powU n)) t).re := by
  rw [smoothTrace_pow,monomial_trace_phi α ha n]
  have E : pSymbol n=sym (powU n) := by funext x; rfl
  rw [E,smooth_phi_integral (α-1/2) (by linarith) _ (powU_C3 n) (by simp [powU])]

theorem reference_trace_zero (U : ℝ → ℝ) (hU : ContDiffOn ℝ 3 U (Icc 0 4)) :
    (smoothDiff (1/2) (by norm_num) U hU).trace=0 := by
  rw [NuclearSeries.trace_eq_diagonal _ canonicalBasis,smoothDiff_op,sub_self]
  simp

#print axioms smooth_phi_integral
#print axioms smoothOp_pow
#print axioms smoothTrace_monomial
#print axioms reference_trace_zero
end GreenSmoothTraceReduction
