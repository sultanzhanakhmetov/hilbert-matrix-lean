import HilbertCriticalPositiveLimit
import PositiveGramPosDef
open Filter Set Complex MeasureTheory
open scoped Topology ENNReal ComplexConjugate InnerProductSpace
namespace HilbertCriticalGramPos
open PositiveDeterminantAsymptotic LogEmbeddingFiniteDerivative GreenTraceShift ReferenceLinearTrace ReferenceSymbolAnalytic ReferenceSymbolSmooth GreenSpectralExp GreenSpectralCoercive GreenSmoothFunctional LogEmbeddingExpCorrection FiniteCompressionPositive FiniteExpDerivative PositiveGramPosDef HilbertCriticalPositiveLimit HilbertCriticalSymbol
set_option maxHeartbeats 1500000
local instance : Nontrivial Seq := ⟨⟨w 0,0,by
  intro H'
  have HH := congrArg (fun x : Seq => x 0) H'
  simpa [w_apply] using HH⟩⟩
theorem positiveGram_posdef_crit (α : ℝ)  (hα : 1/2≤α) (n : ℕ) :
    (positiveGram 0 α n).PosDef := by
  rw [← exp_compression_gram_crit α hα]
  unfold expCompression B
  rw [smooth_exp_scaled α hα (U 0) (U_smooth_zero) 1]
  have hW := expSym_smooth 1 (U 0) (U_smooth_zero)
  obtain ⟨m,hm0,hm1,hm⟩ := expSym_lower 1 (U 0) (U_smooth_zero)
  exact compression_posDef (sb n) (sb_orthonormal n) _
    (smooth_adjoint α hα _ hW) m hm0 (smooth_lower α hα _ hW m hm)


theorem positiveGram_det_pos_crit (α : ℝ)  (hα : 1/2≤α) (n : ℕ) :
    0<(positiveGram 0 α n).det := (positiveGram_posdef_crit α hα n).det_pos

#print axioms positiveGram_posdef_crit
#print axioms positiveGram_det_pos_crit
end HilbertCriticalGramPos
