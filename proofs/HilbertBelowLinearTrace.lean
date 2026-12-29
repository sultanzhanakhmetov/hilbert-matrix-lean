import ReferenceLinearTrace
import HilbertBelowReferenceTrace
import HilbertBelowFourierPair

open Filter Set MeasureTheory NuclearTrace NuclearSeries GreenTraceShift
open scoped Topology InnerProductSpace ENNReal
namespace HilbertBelowLinearTrace
open HilbertBelowSymbol HilbertBelowSymbolDerivative HilbertBelowFourierPair HilbertBelowCoefficientDecay HilbertBelowReferenceTrace HilbertBelowAbelNormalized GreenSmoothFunctional GreenSmoothSymbol
open ReferencePollaczek ReferenceFullMomentBound HilbertBelowReferenceMoments
open ReferenceCoefficientDecay ReferenceDiagonal DualHahnHilbertBasis DualHahnOrthogonality InfiniteGreenSpectral
open HilbertBelowKernel
set_option maxHeartbeats 1000000

noncomputable def J (a b:ℝ):ℝ:=∫ t in Ioi (0:ℝ),w a t*(Real.exp (-b*t)-1)/(1-Real.exp (-t))

noncomputable def B (a α : ℝ) (hα : 1/2≤α) : Seq →L[ℝ] Seq := smoothOp α hα (U (Real.cos (Real.pi*a)))

theorem B_spectral (a α : ℝ) (ha : 0<a) (ha1:a<1) (hα : 1/2≤α) (x : Seq) :
    (hilbertBasis α hα).repr.symm (B a α hα x)=ᵐ[spectralY α]
      fun y => f (Real.cos (Real.pi*a)) (Real.sqrt (max y 0))*((hilbertBasis α hα).repr.symm x) y := by
  have H := smoothOp_spectral α hα (U (Real.cos (Real.pi*a))) (U_smooth _ (cos_pi_lt_one a ha ha1)) x
  filter_upwards [H] with y hy
  have E : R y=res (Real.sqrt (max y 0)) := by
    unfold R res
    rw [Real.sq_sqrt (le_max_right _ _),one_div]
  unfold B
  rw [hy,E,U_res _ _]

noncomputable def g (a : ℝ) (n : ℕ) (x : ℝ) := f (Real.cos (Real.pi*a)) x*(p x n)^2*ReferenceJointSeries.w x

theorem g_integrable (a : ℝ) (ha:0<a) (ha1:a<1) (n : ℕ) : Integrable (g a n) := by
  obtain ⟨C,hC,HC⟩ := f_res_bound a ha ha1
  apply Integrable.mono' ((d_integrable n).const_mul C)
  · have HW : Continuous ReferenceJointSeries.w := by
      unfold ReferenceJointSeries.w
      exact Continuous.inv₀ (by fun_prop) (fun x => (Real.cosh_pos _).ne')
    exact (((HilbertBelowFourierIdentity.f_continuous _ (cos_pi_lt_one a ha ha1)).mul ((ReferenceJointSeries.p_continuous n).pow 2)).mul HW).aestronglyMeasurable
  · filter_upwards with x
    unfold g d
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg (p x n)),abs_of_nonneg (ReferenceJointSeries.w_nonneg x)]
    have H := mul_le_mul_of_nonneg_right (HC x) (mul_nonneg (sq_nonneg (p x n)) (ReferenceJointSeries.w_nonneg x))
    convert H using 1 <;> ring

theorem g_even (a : ℝ) (n : ℕ) (x : ℝ) : g a n (-x)=g a n x := by
  have H : ((-1:ℝ)^n)^2=1 := by rw [← pow_mul,show n*2=2*n by omega,pow_mul]; norm_num
  unfold g ReferenceJointSeries.w
  rw [f_even,p_parity,mul_pow,H,one_mul,show Real.pi*(-x)= -(Real.pi*x) by ring,Real.cosh_neg]

theorem g_half (a : ℝ) (ha:0<a) (ha1:a<1) (n : ℕ) : (∫ x,g a n x)=2*(∫ x in Ioi (0:ℝ),g a n x) := by
  have H := integral_add_compl (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ))) (g_integrable a ha ha1 n)
  rw [compl_Ioi,← neg_zero,← integral_comp_neg_Ioi,neg_zero] at H
  simp_rw [g_even] at H
  linarith

theorem B_reference (a : ℝ) (ha : 0<a) (ha1:a<1) (j : ℕ) :
    ⟪canonicalBasis j,B a (1/2) (by norm_num) (canonicalBasis j)⟫_ℝ=b a (2*j) := by
  unfold B
  rw [reference_diagonal _ (U_smooth _ (cos_pi_lt_one a ha ha1)) j]
  change _=∫ x,g a (2*j) x
  rw [g_half a ha ha1]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  unfold g ReferenceJointSeries.w
  simp only [id_eq]
  change U (Real.cos (Real.pi*a)) (res x)*p x (2*j)^2/Real.cosh (Real.pi*x)=_
  rw [U_res _ x,div_eq_mul_inv]

theorem v_match (a t : ℝ) (ha : 0<a) (ha1:a<1) : GreenTraceLemma.realV (U (Real.cos (Real.pi*a))) t=w a t := by
  unfold GreenTraceLemma.realV FourierShiftFunctional.v
  have E : sym (U (Real.cos (Real.pi*a)))=fun x => (f (Real.cos (Real.pi*a)) x:ℂ) := by
    funext x
    unfold sym
    rw [U_res _ x]
  rw [E,← inverse_fourier_w a t ha ha1,Complex.ofReal_re]

theorem B_trace_shift (a α : ℝ) (ha : 0<a) (ha1:a<1) (hα : 1/2≤α) :
    Tendsto (fun n : ℕ =>
      (∑ j∈Finset.range n, ⟪canonicalBasis j,B a α hα (canonicalBasis j)⟫_ℝ)-
      (∑ j∈Finset.range n, b a (2*j))) atTop (𝓝 (J a (α-1/2))) := by
  have H := GreenTraceLemma.finite_trace_shift α hα (U (Real.cos (Real.pi*a))) (U_smooth _ (cos_pi_lt_one a ha ha1)) (U_zero _)
  change Tendsto (fun n : ℕ =>
      (∑ j∈Finset.range n, ⟪canonicalBasis j,B a α hα (canonicalBasis j)⟫_ℝ)-
      (∑ j∈Finset.range n, ⟪canonicalBasis j,B a (1/2) (by norm_num) (canonicalBasis j)⟫_ℝ)) atTop _ at H
  simp_rw [B_reference a ha ha1,v_match a _ ha ha1] at H
  unfold J
  unfold FourierShiftFunctional.shift at H
  convert H using 2
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  ring

/-- Equation (lin), §3.2, with the actual spectral multiplier, all
α≥1/2, exact constants and ordinary finite traces. -/
theorem linear_trace (a α : ℝ) (ha : 0<a) (ha1:a<1) (hα : 1/2≤α) :
    Tendsto (fun n : ℕ =>
      (∑ j∈Finset.range n, ⟪canonicalBasis j,B a α hα (canonicalBasis j)⟫_ℝ)-w0 a*Real.log (n:ℝ))
      atTop (𝓝 (L a+J a (α-1/2))) := by
  have H := (HilbertBelowReferenceTrace.reference_trace a ha ha1).add (B_trace_shift a α ha ha1 hα)
  apply H.congr
  intro n
  ring

#print axioms B_spectral
#print axioms B_reference
#print axioms v_match
#print axioms B_trace_shift
#print axioms linear_trace
end HilbertBelowLinearTrace
