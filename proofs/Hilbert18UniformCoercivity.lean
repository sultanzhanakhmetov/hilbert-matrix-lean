import Hilbert18UniformSymbol
import HilbertCriticalCoercivity
open Filter Set MeasureTheory
open scoped Topology ENNReal InnerProductSpace
namespace Hilbert18UniformCoercivity
open Hilbert18UniformSymbol PositiveHilbertFactor ReferenceSymbolAnalytic ReferenceSymbolSmooth HilbertCriticalSymbol
open HilbertActualTailOperator HilbertTailCompression HilbertWFlat GreenTraceShift GreenSmoothFunctional
open DualHahnHilbertBasis InfiniteGreenSpectral DualHahnOrthogonality GreenSpectralCoercive CoerciveCompression
open LogEmbeddingHilbert LogEmbeddingFunctional LogEmbeddingHalfline LogEmbeddingAdjoint
open HilbertReciprocalCoercivity HilbertCriticalCoercivity

theorem m_uniform_lower (A : ℝ) (hA : 0≤A) :
    ∃ c>0,c≤1 ∧ ∀ a∈Icc 0 A, ∀ v∈Icc 0 4,c≤m a v := by
  obtain ⟨l,u,hl,H⟩ := hY_uniform_bounds A hA
  have hu : 0<u := hl.trans_le ((H 0 ⟨le_rfl,hA⟩ 0).1.trans (H 0 ⟨le_rfl,hA⟩ 0).2)
  refine ⟨min 1 u⁻¹,lt_min one_pos (inv_pos.mpr hu),min_le_left _ _,?_⟩
  intro a ha v hv
  rcases eq_or_lt_of_le hv.1 with h | h
  · subst v
    simp [m,U_zero,min_le_left]
  · have HY : HY a (yOf v)=hY a (yOf v) := by
      rcases eq_or_lt_of_le ha.1 with h0|h0
      · rw [← h0]
        exact HY_eq_zero _ (yOf_nonneg v h hv.2)
      · exact HY_eq a _ h0 (yOf_nonneg v h hv.2)
    unfold m U
    have hp : 0<hY a (yOf v) := hX_pos _ _
    rw [if_neg (not_le_of_gt h),HY,Real.exp_neg,Real.exp_log hp]
    exact (min_le_right _ _).trans ((inv_le_inv₀ hu hp).mpr (H a ha (yOf v)).2)

theorem m_smooth_nonnegative (a : ℝ) (ha : 0≤a) : ContDiffOn ℝ 3 (m a) (Icc 0 4) := by
  rcases eq_or_lt_of_le ha with rfl|h
  · exact m_smooth_crit
  · exact m_smooth a h

theorem full_smooth_nonnegative (a α : ℝ) (ha : 0≤a) (hα : 1/2≤α) :
    full a α hα=smoothOp α hα (m a) := by
  rcases eq_or_lt_of_le ha with rfl|h
  · exact full_smooth_crit α hα
  · exact full_smooth a α h hα

theorem coercivity_frequency_uniform (A α : ℝ) (hA : 0≤A) (hα : 1/2≤α) :
    ∃ c>0,c≤1 ∧ ∀ a∈Icc 0 A,
      (∀ n (x:Seq),c*‖x‖^2≤⟪Ktail a α hα n x,x⟫_ℝ) ∧
      ∀ x:H,c*‖x‖^2≤⟪Khalf a α hα x,x⟫_ℝ := by
  obtain ⟨c,hc,hc1,Hc⟩:=m_uniform_lower A hA
  refine ⟨c,hc,hc1,?_⟩
  intro a ha
  have hs := m_smooth_nonnegative a ha.1
  refine ⟨?_,?_⟩
  · intro n x
    have H := smooth_lower α hα (m a) hs c (Hc a ha) (shift n x)
    rw [← full_smooth_nonnegative a α ha.1 hα] at H
    have Hnorm : ‖shift n x‖=‖x‖ := (shiftIso n).norm_map x
    rw [Hnorm] at H
    unfold Ktail HilbertTailCompression.tail
    rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,ContinuousLinearMap.adjoint_inner_left]
    exact H
  · intro x
    exact extended_coercive _ _ posProj_adjoint pos_idem c hc1 hc.le
      (fun f=>slim_lower α hα (m a) hs c (Hc a ha) (posProj f)) x

#print axioms m_uniform_lower
#print axioms m_smooth_nonnegative
#print axioms full_smooth_nonnegative
#print axioms coercivity_frequency_uniform
end Hilbert18UniformCoercivity
