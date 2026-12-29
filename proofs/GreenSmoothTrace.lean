import GreenChebTrace

open MeasureTheory Set Filter NuclearTrace NuclearSeries GreenTraceShift GreenTruncation
open scoped Topology InnerProductSpace ENNReal
namespace GreenSmoothTrace
open GreenSmoothFunctional GreenSmoothSymbol GreenSmoothTraceReduction GreenSmoothLinearity
open FourierShiftSeries FourierShiftFunctional GreenPolynomialTrace GreenChebTrace
open GreenChebyshev ChebyshevDifference ChebyshevScalar ChebyshevLipschitz
open DualHahnHilbertBasis DualHahnOrthogonality InfiniteGreenSpectral
set_option maxHeartbeats 1000000

theorem scalar_series_summable (U : ℝ → ℝ) (hU : ContDiffOn ℝ 3 U (Icc 0 4))
    (u : ℝ) (hu : u∈Icc 0 4) : Summable (fun n => a U n*T (u/2-1) (n+1)) := by
  apply Summable.of_norm_bounded (coeff_summable _ (a_weighted U hU))
  intro n
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (T_bound _ ⟨by linarith [hu.1],by linarith [hu.2]⟩ _)

theorem centered_expansion (U : ℝ → ℝ) (hU : ContDiffOn ℝ 3 U (Icc 0 4))
    (h0 : U 0=0) (u : ℝ) (hu : u∈Icc 0 4) :
    HasSum (fun n => a U n*centered (chebPoly n) u) (U u) := by
  have H := (scalar_series_summable U hU u hu).hasSum.sub
    (scalar_series_summable U hU 0 (by norm_num)).hasSum
  have H1 := U_expansion U hU u hu
  have H0 := U_expansion U hU 0 (by norm_num)
  rw [h0] at H0
  have E : U u=(∑' n, a U n*T (u/2-1) (n+1))-(∑' n, a U n*T ((0:ℝ)/2-1) (n+1)) := by
    linarith only [H0,H1]
  rw [E]
  convert H using 1
  funext n
  simp only [centered_cheb,zero_div,zero_sub]
  ring

noncomputable def F (U : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℂ :=
  (a U n:ℂ)*sym (centered (chebPoly n)) x

theorem F_integrable (U : ℝ → ℝ) (n : ℕ) : Integrable (F U n) :=
  ((sym_integrable_derivatives _ (centered_C3 (chebPoly n)) (centered_zero (chebPoly n))).1).const_mul _

theorem F_bound (U : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    ‖F U n x‖≤(|a U n| * ((n:ℝ)+1)^2)*(res x/2) := by
  rw [F,norm_mul,Complex.norm_real,Real.norm_eq_abs,sym,Complex.norm_real,Real.norm_eq_abs,centered_cheb]
  have H := mul_le_mul_of_nonneg_left (T_shifted_bound n (res x) (res_mem x)) (abs_nonneg (a U n))
  simpa only [mul_assoc] using H

theorem F_L1_summable (U : ℝ → ℝ) (hU : ContDiffOn ℝ 3 U (Icc 0 4)) :
    Summable (fun n => ∫ x, ‖F U n x‖) := by
  have H (n : ℕ) : (∫ x, ‖F U n x‖)≤
      (|a U n| * ((n:ℝ)+1)^2)*(∫ x, res x/2) := by
    rw [← integral_const_mul]
    exact integral_mono (F_integrable U n).norm ((res_integrable.div_const 2).const_mul _) (F_bound U n)
  exact Summable.of_nonneg_of_le (fun n => integral_nonneg (fun _ => norm_nonneg _)) H
    ((a_weighted U hU).mul_right _)

theorem F_zero_summable (U : ℝ → ℝ) (hU : ContDiffOn ℝ 3 U (Icc 0 4)) :
    Summable (fun n => ‖F U n 0‖) :=
  by
  apply Summable.of_nonneg_of_le (fun n => norm_nonneg (F U n 0)) (fun n => F_bound U n 0)
  exact (a_weighted U hU).mul_right _

theorem F_sum (U : ℝ → ℝ) (hU : ContDiffOn ℝ 3 U (Icc 0 4)) (h0 : U 0=0) :
    (fun x => ∑' n, F U n x)=sym U := by
  funext x
  have H := Complex.ofRealCLM.hasSum (centered_expansion U hU h0 (res x) (res_mem x))
  have H' : HasSum (fun n => F U n x) (sym U x) := by
    convert H using 1
    funext n
    simp [F,sym]
  exact H'.tsum_eq

theorem Phi_F_summable (b : ℝ) (hb : 0<b) (U : ℝ → ℝ) (hU : ContDiffOn ℝ 3 U (Icc 0 4)) :
    Summable (fun n => Phi b (F U n)) := by
  apply Summable.of_norm_bounded
    (((F_zero_summable U hU).mul_left (1/2)).add
      (((F_L1_summable U hU).mul_left ((2*Real.pi)⁻¹)).mul_right
        (∫ t in Ioi (0:ℝ), ‖rest b t‖)))
  intro n
  exact Phi_norm_bound b hb _ (F_integrable U n)

theorem tr_cheb_series (α : ℝ) (ha : 1/2<α) (U : ℝ → ℝ)
    (hU : ContDiffOn ℝ 3 U (Icc 0 4)) :
    tr α ha.le U hU=∑' n, a U n*(Phi (α-1/2) (sym (centered (chebPoly n)))).re := by
  unfold tr smoothDiff greenChebSeries chebSeriesDifference
  rw [combine_trace]
  apply tsum_congr
  intro n
  rw [scale_trace,cheb_trace α ha]

theorem smooth_trace_phi (α : ℝ) (ha : 1/2<α) (U : ℝ → ℝ)
    (hU : ContDiffOn ℝ 3 U (Icc 0 4)) (h0 : U 0=0) :
    tr α ha.le U hU=(Phi (α-1/2) (sym U)).re := by
  have H := Phi_series (α-1/2) (by linarith) (F U) (F_integrable U)
    (F_L1_summable U hU) (F_zero_summable U hU)
  rw [F_sum U hU h0] at H
  rw [H,tr_cheb_series α ha U hU]
  have HR := Complex.reCLM.hasSum (Phi_F_summable (α-1/2) (by linarith) U hU).hasSum
  change HasSum (fun n => (Phi (α-1/2) (F U n)).re) _ at HR
  have E (n : ℕ) : Phi (α-1/2) (F U n) = (a U n:ℂ)*Phi (α-1/2) (sym (centered (chebPoly n))) := by
    unfold F
    rw [Phi_const_mul]
  simp only [E,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at HR
  simp only [E]
  exact HR.tsum_eq

/-- Lemma 3.2: the trace of the actual nuclear difference equals
the Fourier integral for every C³ symbol vanishing at zero. -/
theorem smooth_trace_integral (α : ℝ) (ha : 1/2<α) (U : ℝ → ℝ)
    (hU : ContDiffOn ℝ 3 U (Icc 0 4)) (h0 : U 0=0) :
    (smoothDiff α ha.le U hU).trace =
      (∫ t in Ioi (0:ℝ), (shift (α-1/2) t:ℂ)*FourierShiftFunctional.v (sym U) t).re := by
  change tr α ha.le U hU=_
  rw [smooth_trace_phi α ha U hU h0,smooth_phi_integral _ (by linarith) U hU h0]

#print axioms centered_expansion
#print axioms F_L1_summable
#print axioms F_sum
#print axioms smooth_trace_phi
#print axioms smooth_trace_integral
end GreenSmoothTrace
