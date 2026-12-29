import LogEmbeddingCorrectionTrace

open Filter Set MeasureTheory
open scoped Topology InnerProductSpace ENNReal
namespace LogEmbeddingExpCorrection
open LogEmbeddingCorrectionTrace LogEmbeddingCompressionInverse LogEmbeddingFunctional LogEmbeddingHilbert
open GreenTraceShift GreenSmoothFunctional GreenSpectralExp LogEmbeddingExpStrong
set_option maxHeartbeats 1200000

noncomputable def expSym (s : ℝ) (U : ℝ→ℝ) (u : ℝ) : ℝ := Real.exp (s*U u)

theorem expSym_smooth (s : ℝ) (U : ℝ→ℝ) (hU : ContDiffOn ℝ 3 U (Icc 0 4)) :
    ContDiffOn ℝ 3 (expSym s U) (Icc 0 4) := Real.contDiff_exp.comp_contDiffOn (contDiffOn_const.mul hU)

theorem expSym_lower (s : ℝ) (U : ℝ→ℝ) (hU : ContDiffOn ℝ 3 U (Icc 0 4)) :
    ∃ m : ℝ, 0<m ∧ m≤1 ∧ ∀ y∈Icc 0 4,m≤expSym s U y := by
  obtain ⟨u,hu,hmin⟩ := isCompact_Icc.exists_isMinOn
    (show (Icc (0:ℝ) 4).Nonempty from ⟨0,by norm_num⟩) (expSym_smooth s U hU).continuousOn
  exact ⟨min 1 (expSym s U u),lt_min one_pos (Real.exp_pos _),min_le_left _ _,
    fun y hy => (min_le_right _ _).trans (hmin hy)⟩

theorem actual_exp_compression (α : ℝ) (ha : 1/2≤α) (U : ℝ→ℝ)
    (hU : ContDiffOn ℝ 3 U (Icc 0 4)) (s : ℝ) (n : ℕ) :
    extendedN α ha (expSym s U) n =
      CoerciveCompression.extended (LogEmbeddingHalfline.negEmbedded n)
       (lift n (NormedSpace.exp ℝ (s • smoothOp α ha U))) := by
  unfold extendedN
  rw [smooth_exp_scaled α ha U hU s]
  rfl

theorem actual_expLim_compression (α : ℝ) (ha : 1/2≤α) (U : ℝ→ℝ)
    (hU : ContDiffOn ℝ 3 U (Icc 0 4)) (s : ℝ) :
    extendedLim α ha (expSym s U) =
      CoerciveCompression.extended LogEmbeddingHalfline.negProj (NormedSpace.exp ℝ (s • slim α ha U)) := by
  unfold extendedLim
  rw [slim_exp_scaled α ha U hU s]
  rfl

theorem exp_crossTrace_limit (α : ℝ) (ha : 1/2≤α) (U : ℝ→ℝ)
    (hU : ContDiffOn ℝ 3 U (Icc 0 4)) (s : ℝ) {ι : Type} (b : HilbertBasis ι ℝ H) :
    Tendsto (fun n => crossTrace b (offN α ha U n) (offNInv α ha (expSym s U) n)) atTop
      (𝓝 (crossTrace b (offLim α ha U) (offLimInv α ha (expSym s U)))) := by
  obtain ⟨m,hm0,hm1,hm⟩ := expSym_lower s U hU
  exact corrTrace_tendsto α ha U (expSym s U) hU (expSym_smooth s U hU) m hm hm0 hm1 b

#print axioms expSym_lower
#print axioms actual_exp_compression
#print axioms actual_expLim_compression
#print axioms exp_crossTrace_limit
end LogEmbeddingExpCorrection
