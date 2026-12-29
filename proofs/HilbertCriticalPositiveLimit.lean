import HilbertCriticalLinearTrace
import HilbertCriticalNonlinear
import PositiveDeterminantAsymptotic
open Filter Set MeasureTheory Complex
open scoped Topology FourierTransform InnerProductSpace ENNReal
namespace HilbertCriticalPositiveLimit
open HilbertStatement ReferenceLinearTrace ReferenceSymbolAnalytic ReferenceSymbolSmooth GreenTraceShift GreenSmoothFunctional GreenSpectralExp InfiniteGreenSpectral GreenSmoothSymbol DualHahnCore DualHahnOrthogonality DualHahnHilbertBasis PositiveHilbertFactor LogEmbeddingHilbert LogEmbeddingFiniteDerivative LogEmbeddingNonlinearLimit FiniteExpDerivative PositiveDeterminantAsymptotic HilbertCriticalLinearTrace HilbertCriticalConstants HilbertCriticalSymbol HilbertCriticalNonlinear
set_option maxHeartbeats 1500000

theorem exp_U_R_crit (y : ℝ) (hy : 0≤y) :
    Real.exp (U 0 (R y))=hY 0 y := by
  have H : R y=res (Real.sqrt y) := by
    unfold R res
    rw [max_eq_left hy,Real.sq_sqrt hy,one_div]
  rw [H,U_res_zero _,FourierIdentity.f,Real.exp_log (hX_pos _ _)]
  rfl


theorem exp_compression_gram_crit (α : ℝ) (hα : 1/2≤α) (n : ℕ) :
    expCompression (sb n) (B 0 α hα) 1=positiveGram 0 α n := by
  unfold expCompression B
  rw [one_smul,← one_smul ℝ (smoothOp α hα (U 0)),smooth_exp_scaled α hα (U 0) (U_smooth_zero) 1]
  ext i j
  unfold compression positiveGram
  rw [← (hilbertBasis α hα).repr.symm.inner_map_map,L2.inner_def]
  apply integral_congr_ae
  have hU : ContDiffOn ℝ 3 (fun u => Real.exp ((1:ℝ)*U 0 u)) (Icc 0 4) :=
    LogEmbeddingExpCorrection.expSym_smooth 1 (U 0) (U_smooth_zero)
  have H := smoothOp_spectral α hα _ hU (sb n j)
  filter_upwards [H,qVec_ae α hα i.val,qVec_ae α hα j.val,spectral_nonneg α] with y hy hi hj hny
  rw [hy,repr_sb,repr_sb,hi,hj]
  simp only [one_mul]
  rw [exp_U_R_crit y hny]
  simp [mul_comm,mul_left_comm,mul_assoc]


theorem positive_logdet_limit_crit (α : ℝ) (hα : 1/2≤α) :
    Tendsto (fun n : ℕ => Real.log ((positiveGram 0 α n).det) -
      v0 0 * Real.log (n:ℝ)) atTop
      (𝓝 (Lcrit+J 0 (α-1/2))) := by
  obtain ⟨w,d,hd⟩ := exists_hilbertBasis (𝕜:=ℝ) (E:=H)
  have H := (nonlinear_limit_crit α hα d).add (linear_trace_crit α hα)
  have EE : Qv 0+(Lcrit-Qv 0+J 0 (α-1/2))=
    Lcrit+J 0 (α-1/2) := by ring
  rw [EE] at H
  apply H.congr
  intro n
  unfold finiteCorrection
  change Real.log ((expCompression (sb n) (B 0 α hα) 1).det)-
    1*(compression (sb n) (B 0 α hα)).trace +
    ((∑ j∈Finset.range n,⟪canonicalBasis j,B 0 α hα (canonicalBasis j)⟫_ℝ)-v0 0*Real.log (n:ℝ))=_
  rw [exp_compression_gram_crit α hα,trace_compression_B]
  ring

#print axioms exp_U_R_crit
#print axioms exp_compression_gram_crit
#print axioms positive_logdet_limit_crit
end HilbertCriticalPositiveLimit
