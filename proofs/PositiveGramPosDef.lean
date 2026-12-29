import PositiveDeterminantAsymptotic
import FiniteCompressionPositive

open Filter Set MeasureTheory Matrix
open scoped Topology InnerProductSpace ENNReal
namespace PositiveGramPosDef
open PositiveDeterminantAsymptotic LogEmbeddingFiniteDerivative
open GreenTraceShift ReferenceLinearTrace ReferenceSymbolAnalytic ReferenceSymbolSmooth
open GreenSpectralExp GreenSpectralCoercive GreenSmoothFunctional LogEmbeddingExpCorrection
open FiniteCompressionPositive FiniteExpDerivative
set_option maxHeartbeats 1000000
local instance : Nontrivial Seq := ⟨⟨w 0,0,by
  intro H'
  have HH := congrArg (fun x : Seq => x 0) H'
  simpa [w_apply] using HH⟩⟩
theorem sb_orthonormal (n : ℕ) : Orthonormal ℝ (sb n) := by
  have H := canonicalBasis.orthonormal.comp (Fin.val : Fin n→ℕ) Fin.val_injective
  simpa [sb,Function.comp_def,canonicalBasis_apply] using H

theorem positiveGram_posdef (a α : ℝ) (ha : 0<a) (hα : 1/2≤α) (n : ℕ) :
    (positiveGram a α n).PosDef := by
  rw [← exp_compression_gram a α ha hα]
  unfold expCompression B
  rw [smooth_exp_scaled α hα (U a) (U_smooth a ha) 1]
  have hW := expSym_smooth 1 (U a) (U_smooth a ha)
  obtain ⟨m,hm0,hm1,hm⟩ := expSym_lower 1 (U a) (U_smooth a ha)
  exact compression_posDef (sb n) (sb_orthonormal n) _
    (smooth_adjoint α hα _ hW) m hm0 (smooth_lower α hα _ hW m hm)

theorem positiveGram_det_pos (a α : ℝ) (ha : 0<a) (hα : 1/2≤α) (n : ℕ) :
    0<(positiveGram a α n).det := (positiveGram_posdef a α ha hα n).det_pos

#print axioms positiveGram_det_pos
end PositiveGramPosDef
