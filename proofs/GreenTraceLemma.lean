import GreenSmoothTrace

open MeasureTheory Set Filter NuclearTrace NuclearSeries GreenTraceShift GreenTruncation
open scoped Topology InnerProductSpace ENNReal ComplexConjugate
namespace GreenTraceLemma
open GreenSmoothFunctional GreenSmoothSymbol GreenSmoothTraceReduction GreenSmoothTrace
open FourierShiftSeries FourierShiftFunctional
set_option maxHeartbeats 1000000

theorem inverse_real (U : ℝ → ℝ) (t : ℝ) :
    (FourierShiftFunctional.v (sym U) t).im=0 := by
  apply Complex.conj_eq_iff_im.mp
  trans FourierShiftFunctional.v (sym U) (-t)
  · unfold FourierShiftFunctional.v
    simp only [Complex.real_smul, map_mul,Complex.conj_ofReal,← integral_conj]
    congr 1
    apply integral_congr_ae
    filter_upwards with x
    rw [← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,sym,Complex.conj_ofReal]
    congr 2
    push_cast
    ring
  · exact v_even _ (sym_even U) t

theorem shift_symbol_integrable (α : ℝ) (ha : 1/2≤α) (U : ℝ → ℝ)
    (hU : ContDiffOn ℝ 3 U (Icc 0 4)) (h0 : U 0=0) :
    IntegrableOn (fun t => (shift (α-1/2) t:ℂ)*FourierShiftFunctional.v (sym U) t) (Ioi (0:ℝ)) := by
  have hv := v_integrable _ (sym_fourier_integrable U hU h0)
  obtain ⟨m,hm⟩ := exists_nat_ge (α-1/2)
  apply Integrable.mono' (hv.integrableOn.norm.const_mul (m:ℝ))
  · apply AEStronglyMeasurable.mul
    · exact (by unfold shift; fun_prop : Measurable (fun t => (shift (α-1/2) t:ℂ))).aestronglyMeasurable
    · exact (v_continuous _ (sym_integrable_derivatives U hU h0).1).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (shift_bound _ (by linarith) m hm ht) (norm_nonneg _)

noncomputable def realV (U : ℝ → ℝ) (t : ℝ) : ℝ := (FourierShiftFunctional.v (sym U) t).re

theorem trace_integral_real (α : ℝ) (ha : 1/2≤α) (U : ℝ → ℝ)
    (hU : ContDiffOn ℝ 3 U (Icc 0 4)) (h0 : U 0=0) :
    (smoothDiff α ha U hU).trace =
      ∫ t in Ioi (0:ℝ), realV U t * shift (α-1/2) t := by
  rcases eq_or_lt_of_le ha with h | h
  · subst α
    rw [reference_trace_zero]
    simp [shift]
  · rw [smooth_trace_integral α h U hU h0]
    have H := Complex.reCLM.integral_comp_comm (shift_symbol_integrable α ha U hU h0)
    change (∫ t in Ioi (0:ℝ), ((shift (α-1/2) t:ℂ)*FourierShiftFunctional.v (sym U) t).re) =
      (∫ t in Ioi (0:ℝ), (shift (α-1/2) t:ℂ)*FourierShiftFunctional.v (sym U) t).re at H
    rw [← H]
    apply integral_congr_ae
    filter_upwards with t
    simp [realV,Complex.mul_re]
    ring

/-- The difference of the finite diagonal sums converges to the
explicit trace integral, for the actual functional calculus. -/
theorem finite_trace_shift (α : ℝ) (ha : 1/2≤α) (U : ℝ → ℝ)
    (hU : ContDiffOn ℝ 3 U (Icc 0 4)) (h0 : U 0=0) :
    Tendsto (fun n : ℕ =>
      (∑ j ∈ Finset.range n, ⟪canonicalBasis j,smoothOp α ha U (canonicalBasis j)⟫_ℝ) -
      (∑ j ∈ Finset.range n, ⟪canonicalBasis j,smoothOp (1/2) (by norm_num) U (canonicalBasis j)⟫_ℝ))
      atTop (𝓝 (∫ t in Ioi (0:ℝ), realV U t * shift (α-1/2) t)) := by
  let S := smoothDiff α ha U hU
  have hS : Summable (fun j => ⟪canonicalBasis j,S.op (canonicalBasis j)⟫_ℝ) := by
    apply Summable.of_norm
    simpa only [Real.norm_eq_abs] using S.diag_abs_summable canonicalBasis
  have H := hS.hasSum.tendsto_sum_nat
  have E : (∑' j, ⟪canonicalBasis j,S.op (canonicalBasis j)⟫_ℝ) =
      ∫ t in Ioi (0:ℝ), realV U t * shift (α-1/2) t := by
    rw [← S.trace_eq_diagonal canonicalBasis]
    exact trace_integral_real α ha U hU h0
  rw [E] at H
  apply H.congr
  intro n
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  rw [show S.op = _ from smoothDiff_op α ha U hU,ContinuousLinearMap.sub_apply,inner_sub_right]

#print axioms inverse_real
#print axioms shift_symbol_integrable
#print axioms trace_integral_real
#print axioms finite_trace_shift
end GreenTraceLemma
