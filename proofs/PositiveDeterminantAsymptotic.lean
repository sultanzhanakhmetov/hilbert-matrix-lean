import LogEmbeddingNonlinearLimit

open Filter Set MeasureTheory Finset NuclearTrace
open scoped Topology InnerProductSpace ENNReal
namespace PositiveDeterminantAsymptotic
open HilbertStatement ReferenceLinearTrace ReferenceSymbolAnalytic ReferenceSymbolSmooth
open GreenTraceShift GreenSmoothFunctional GreenSpectralExp InfiniteGreenSpectral GreenSmoothSymbol
open DualHahnCore DualHahnOrthogonality DualHahnHilbertBasis
open PositiveHilbertFactor
open LogEmbeddingHilbert LogEmbeddingFiniteDerivative LogEmbeddingNonlinearLimit
open FiniteExpDerivative
set_option maxHeartbeats 1400000
local instance : Nontrivial Seq := ⟨⟨w 0,0,by
  intro H'
  have HH := congrArg (fun x : Seq => x 0) H'
  simpa [w_apply] using HH⟩⟩

theorem repr_sb (α : ℝ) (hα : 1/2≤α) (n : ℕ) (j : Fin n) :
    (hilbertBasis α hα).repr.symm (sb n j)=qVec α hα j.val := by
  unfold sb
  rw [(hilbertBasis α hα).repr_symm_single,hilbertBasis_apply]

theorem exp_U_R (a y : ℝ) (ha : 0<a) (hy : 0≤y) :
    Real.exp (U a (R y))=hY a y := by
  have H : R y=res (Real.sqrt y) := by
    unfold R res
    rw [max_eq_left hy,Real.sq_sqrt hy,one_div]
  rw [H,U_res a _ ha,FourierIdentity.f,Real.exp_log (hX_pos _ _)]
  rfl

noncomputable def positiveGram (a α : ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => ∫ y, q α y i.val*q α y j.val*hY a y ∂spectralY α

theorem exp_compression_gram (a α : ℝ) (ha : 0<a) (hα : 1/2≤α) (n : ℕ) :
    expCompression (sb n) (B a α hα) 1=positiveGram a α n := by
  unfold expCompression B
  rw [one_smul,← one_smul ℝ (smoothOp α hα (U a)),smooth_exp_scaled α hα (U a) (U_smooth a ha) 1]
  ext i j
  unfold compression positiveGram
  rw [← (hilbertBasis α hα).repr.symm.inner_map_map,L2.inner_def]
  apply integral_congr_ae
  have hU : ContDiffOn ℝ 3 (fun u => Real.exp ((1:ℝ)*U a u)) (Icc 0 4) :=
    LogEmbeddingExpCorrection.expSym_smooth 1 (U a) (U_smooth a ha)
  have H := smoothOp_spectral α hα _ hU (sb n j)
  filter_upwards [H,qVec_ae α hα i.val,qVec_ae α hα j.val,spectral_nonneg α] with y hy hi hj hny
  rw [hy,repr_sb,repr_sb,hi,hj]
  simp only [one_mul]
  rw [exp_U_R a y ha hny]
  simp [mul_comm,mul_left_comm,mul_assoc]

theorem trace_compression_B (a α : ℝ) (hα : 1/2≤α) (n : ℕ) :
    (compression (sb n) (B a α hα)).trace=
      ∑ j∈Finset.range n, ⟪canonicalBasis j,B a α hα (canonicalBasis j)⟫_ℝ := by
  unfold Matrix.trace compression sb
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j hj
  rw [canonicalBasis_apply]
  rfl

/-- Theorem 3.1 (positive-factor strong Szegő constant) of the article. -/
theorem positive_logdet_limit (a α : ℝ) (ha : 0<a) (hα : 1/2≤α) :
    Tendsto (fun n : ℕ => Real.log ((positiveGram a α n).det) -
      v0 a * Real.log (n:ℝ)) atTop
      (𝓝 (Lstar a (Real.cosh (Real.pi*a))+J a (α-1/2))) := by
  obtain ⟨w,d,hd⟩ := exists_hilbertBasis (𝕜:=ℝ) (E:=H)
  have H := (nonlinear_limit a α ha hα d).add (linear_trace a α ha hα)
  have EE : Qv a+(Lstar a (Real.cosh (Real.pi*a))-Qv a+J a (α-1/2))=
    Lstar a (Real.cosh (Real.pi*a))+J a (α-1/2) := by ring
  rw [EE] at H
  apply H.congr
  intro n
  unfold finiteCorrection
  change Real.log ((expCompression (sb n) (B a α hα) 1).det)-
    1*(compression (sb n) (B a α hα)).trace +
    ((∑ j∈Finset.range n,⟪canonicalBasis j,B a α hα (canonicalBasis j)⟫_ℝ)-v0 a*Real.log (n:ℝ))=_
  rw [exp_compression_gram a α ha hα,trace_compression_B]
  ring

#print axioms exp_compression_gram
#print axioms positive_logdet_limit
end PositiveDeterminantAsymptotic
