import HilbertBelowSymbol
open Filter Set MeasureTheory Complex
open scoped Topology FourierTransform InnerProductSpace ENNReal
namespace HilbertBelowGram
open HilbertBelowSymbol GreenSmoothSymbol GreenSmoothFunctional GreenSpectralExp InfiniteGreenSpectral DualHahnCore DualHahnOrthogonality DualHahnHilbertBasis LogEmbeddingHilbert LogEmbeddingFiniteDerivative FiniteExpDerivative PositiveDeterminantAsymptotic ProjectedHilbertFactor HilbertMatrixElements GramBasisChange
set_option maxHeartbeats 1500000

theorem symbol_exp (β y:ℝ) (hβ:β<1) (hy:0≤y):Real.exp (U β (R y))=1-(β/Real.pi)*κ y:=by
  have H : R y=res (Real.sqrt y) := by
    unfold R res
    rw [max_eq_left hy,Real.sq_sqrt hy,one_div]
  rw [H,U_res,f,Real.exp_log (g_pos β (Real.sqrt y) hβ)]
  unfold g κ HilbertWilsonMass.multiplier
  field_simp [Real.pi_ne_zero,(Real.cosh_pos _).ne']

theorem exp_compression_det (β α:ℝ) (hβ:β<1) (hα:1/2≤α) (n:ℕ) :
    (expCompression (sb n) (smoothOp α hα (U β)) 1).det=HilbertStatement.detHilbert n α β:=by
  have Hmat : expCompression (sb n) (smoothOp α hα (U β)) 1=Qgram (spectralY α) α (fun y=>1-(β/Real.pi)*κ y) n := by
    unfold expCompression
    rw [one_smul,← one_smul ℝ (smoothOp α hα (U β)),smooth_exp_scaled α hα (U β) (U_smooth β hβ) 1]
    ext i j
    unfold compression Qgram
    rw [← (hilbertBasis α hα).repr.symm.inner_map_map,L2.inner_def]
    apply integral_congr_ae
    have hU : ContDiffOn ℝ 3 (fun u => Real.exp ((1:ℝ)*U β u)) (Icc 0 4) :=
      LogEmbeddingExpCorrection.expSym_smooth 1 (U β) (U_smooth β hβ)
    have H := smoothOp_spectral α hα _ hU (sb n j)
    filter_upwards [H,qVec_ae α hα i.val,qVec_ae α hα j.val,spectral_nonneg α] with y hy hi hj hny
    rw [hy,repr_sb,repr_sb,hi,hj]
    simp only [one_mul]
    rw [symbol_exp β y hβ hny]
    simp [mul_comm,mul_left_comm,mul_assoc]
  rw [Hmat,Qgram_hilbert α β hα]
  rfl

#print axioms symbol_exp
#print axioms exp_compression_det
end HilbertBelowGram
