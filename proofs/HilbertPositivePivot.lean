import HilbertJacobiTail
import PositiveDeterminantAsymptotic
open Filter Set
open scoped Topology ENNReal InnerProductSpace
namespace HilbertPositivePivot
open HilbertJacobiTail HilbertFinitePivot HilbertSpectralInverse HilbertActualTailPivot
  HilbertActualTailOperator HilbertTailPivot PositiveDeterminantAsymptotic
  LogEmbeddingFiniteDerivative FiniteExpDerivative LogEmbeddingHilbert 
  GreenSpectralExp ReferenceLinearTrace GreenSmoothFunctional ReferenceSymbolAnalytic ReferenceSymbolSmooth
set_option maxHeartbeats 1000000

theorem prefix_gram (a α:ℝ) (ha:0<a) (hα:1/2≤α) (n:ℕ) :
    prefixMat (h a α hα) n=positiveGram a α n := by
  rw [← exp_compression_gram a α ha hα]
  unfold expCompression B
  rw [one_smul,← one_smul ℝ (smoothOp α hα (U a)),smooth_exp_scaled α hα (U a) (U_smooth a ha) 1]
  ext i j
  change h a α hα (lp.single 2 j.val 1) i.val =
    ⟪lp.single 2 i.val (1:ℝ),smoothOp α hα (fun u=>Real.exp (1*U a u)) (lp.single 2 j.val 1)⟫_ℝ
  simp [h,lp.inner_single_left]

theorem positive_gram_step (a α:ℝ) (ha:0<a) (hα:1/2≤α) (n:ℕ) :
    (positiveGram a α (n+1)).det=(positiveGram a α n).det*
      (Ring.inverse (Ktail a α hα n) e0) 0 := by
  simpa only [prefix_gram a α ha hα] using actual_det_tail a α ha hα n

theorem positive_det_pos (a α:ℝ) (ha:0<a) (hα:1/2≤α) (n:ℕ) :
    0<(positiveGram a α n).det := by
  induction n with
  | zero=>simp
  | succ n ih=>
    rw [positive_gram_step a α ha hα n,(actual_pivot a α ha hα n).2]
    exact mul_pos ih (inv_pos.mpr (actual_pivot a α ha hα n).1)

theorem positive_ratio (a α:ℝ) (ha:0<a) (hα:1/2≤α) (n:ℕ) :
    (positiveGram a α (n+1)).det/(positiveGram a α n).det =
      (Ring.inverse (Ktail a α hα n) e0) 0 := by
  rw [positive_gram_step a α ha hα n]
  field_simp [(positive_det_pos a α ha hα n).ne']

#print axioms positive_ratio
#print axioms positive_det_pos
end HilbertPositivePivot
