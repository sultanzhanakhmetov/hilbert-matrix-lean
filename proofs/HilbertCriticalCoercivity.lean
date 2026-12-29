import HilbertCriticalWFlat
import HilbertReciprocalCoercivity
open Filter Set MeasureTheory Complex
open scoped Topology FourierTransform InnerProductSpace ENNReal
namespace HilbertCriticalCoercivity
open HilbertActualTailOperator HilbertTailCompression HilbertWFlat GreenTraceShift GreenSmoothFunctional DualHahnHilbertBasis InfiniteGreenSpectral DualHahnOrthogonality ReferenceSymbolAnalytic ReferenceSymbolSmooth GreenSpectralCoercive CoerciveCompression LogEmbeddingHilbert LogEmbeddingFunctional LogEmbeddingHalfline LogEmbeddingAdjoint HilbertReciprocalCoercivity HilbertCriticalSymbol HilbertCriticalWFlat
set_option maxHeartbeats 1500000

theorem m_smooth_crit : ContDiffOn ℝ 3 (m 0) (Icc 0 4) :=
  Real.contDiff_exp.comp_contDiffOn (U_smooth_zero).neg


theorem m_lower_crit : ∃ c>0,c≤1 ∧ ∀ v∈Icc 0 4,c≤m 0 v := by
  obtain ⟨u,hu,hmin⟩ := isCompact_Icc.exists_isMinOn
    (show (Icc (0:ℝ) 4).Nonempty from ⟨0,by norm_num⟩) (m_smooth_crit).continuousOn
  exact ⟨min 1 (m 0 u),lt_min one_pos (Real.exp_pos _),min_le_left _ _,fun y hy=>(min_le_right _ _).trans (hmin hy)⟩


theorem full_smooth_crit (α : ℝ) (hα : 1/2≤α) :
    full 0 α hα=smoothOp α hα (m 0) := by
  apply ContinuousLinearMap.ext
  intro x
  let E:=(hilbertBasis α hα).repr.symm
  apply E.injective
  apply Lp.ext
  rw [full,ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,ContinuousLinearMap.smul_apply,map_add,map_sub,map_smul]
  filter_upwards [Lp.coeFn_add (E x-C0 0 • E (greenOp α hα x)) (E (smoothOp α hα (Wspec 0) x)),
    Lp.coeFn_sub (E x) (C0 0 • E (greenOp α hα x)),Lp.coeFn_smul (C0 0) (E (greenOp α hα x)),
    green_ae α hα x,smoothOp_spectral α hα (Wspec 0) (Wspec_C3_crit) x,
    smoothOp_spectral α hα (m 0) (m_smooth_crit) x] with y h1 h2 h3 h4 h5 h6
  rw [h1]
  change (E x-C0 0 • E (greenOp α hα x)) y+E (smoothOp α hα (Wspec 0) x) y=_
  rw [h2,h5,h6]
  change E x y-(C0 0 • E (greenOp α hα x)) y+Wspec 0 (R y)*E x y=m 0 (R y)*E x y
  rw [h3]
  change E x y-C0 0*E (greenOp α hα x) y+Wspec 0 (R y)*E x y=m 0 (R y)*E x y
  rw [h4,m_split 0 (R y) (R_bounds y).1]
  ring


theorem common_coercivity_crit (α : ℝ) (hα : 1/2≤α) :
    ∃ c>0,c≤1 ∧ (∀ n (x:Seq),c*‖x‖^2≤⟪Ktail 0 α hα n x,x⟫_ℝ) ∧
      ∀ x:H,c*‖x‖^2≤⟪Khalf 0 α hα x,x⟫_ℝ := by
  obtain ⟨c,hc,hc1,Hc⟩:=m_lower_crit
  refine ⟨c,hc,hc1,?_,?_⟩
  · intro n x
    have H := smooth_lower α hα (m 0) (m_smooth_crit) c Hc (shift n x)
    rw [← full_smooth_crit α hα] at H
    have Hnorm : ‖shift n x‖=‖x‖ := (shiftIso n).norm_map x
    rw [Hnorm] at H
    unfold Ktail HilbertTailCompression.tail
    rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,ContinuousLinearMap.adjoint_inner_left]
    exact H
  · intro x
    exact extended_coercive _ _ posProj_adjoint pos_idem c hc1 hc.le
      (fun f=>slim_lower α hα (m 0) (m_smooth_crit) c Hc (posProj f)) x

#print axioms m_smooth_crit
#print axioms m_lower_crit
#print axioms full_smooth_crit
#print axioms common_coercivity_crit
end HilbertCriticalCoercivity
