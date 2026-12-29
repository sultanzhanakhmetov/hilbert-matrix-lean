import HilbertActualTailOperator
import GreenSpectralCoercive
import CoerciveCompression
import LogEmbeddingAdjoint
open Filter Set MeasureTheory
open scoped Topology ENNReal InnerProductSpace
namespace HilbertReciprocalCoercivity
open HilbertActualTailOperator HilbertTailCompression HilbertWFlat GreenTraceShift GreenSmoothFunctional
  DualHahnHilbertBasis InfiniteGreenSpectral DualHahnOrthogonality
  ReferenceSymbolAnalytic ReferenceSymbolSmooth GreenSpectralCoercive CoerciveCompression
  LogEmbeddingHilbert LogEmbeddingFunctional LogEmbeddingHalfline LogEmbeddingAdjoint
set_option maxHeartbeats 1000000

noncomputable def m (a v : ℝ) := Real.exp (-U a v)

theorem m_smooth (a : ℝ) (ha : 0<a) : ContDiffOn ℝ 3 (m a) (Icc 0 4) :=
  Real.contDiff_exp.comp_contDiffOn (U_smooth a ha).neg

theorem m_lower (a : ℝ) (ha : 0<a) : ∃ c>0,c≤1 ∧ ∀ v∈Icc 0 4,c≤m a v := by
  obtain ⟨u,hu,hmin⟩ := isCompact_Icc.exists_isMinOn
    (show (Icc (0:ℝ) 4).Nonempty from ⟨0,by norm_num⟩) (m_smooth a ha).continuousOn
  exact ⟨min 1 (m a u),lt_min one_pos (Real.exp_pos _),min_le_left _ _,fun y hy=>(min_le_right _ _).trans (hmin hy)⟩

theorem m_split (a v : ℝ) (hv : 0≤v) : m a v=1-C0 a*v+Wspec a v := by
  rcases eq_or_lt_of_le hv with rfl|hv
  · simp [m,Wspec,U_zero]
  · simp only [m,Wspec,if_neg (not_le_of_gt hv)]
    ring

theorem green_ae (α : ℝ) (hα : 1/2≤α) (x : Seq) :
    (hilbertBasis α hα).repr.symm (greenOp α hα x)=ᵐ[spectralY α]
      fun y=> R y*((hilbertBasis α hα).repr.symm x) y := by
  let E:=(hilbertBasis α hα).repr.symm
  change E (E.symm (greenMult α (E x)))=ᵐ[spectralY α] _
  rw [LinearIsometryEquiv.apply_symm_apply]
  change (RLp α • E x : SpectralSpace α)=ᵐ[spectralY α] _
  filter_upwards [Lp.coeFn_lpSMul (r:=2) (RLp α) (E x),(R_memLp α).coeFn_toLp] with y h1 h2
  rw [h1]
  change RLp α y=R y at h2
  simp [h2,E,smul_eq_mul]

theorem full_smooth (a α : ℝ) (ha : 0<a) (hα : 1/2≤α) :
    full a α hα=smoothOp α hα (m a) := by
  apply ContinuousLinearMap.ext
  intro x
  let E:=(hilbertBasis α hα).repr.symm
  apply E.injective
  apply Lp.ext
  rw [full,ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,ContinuousLinearMap.smul_apply,map_add,map_sub,map_smul]
  filter_upwards [Lp.coeFn_add (E x-C0 a • E (greenOp α hα x)) (E (smoothOp α hα (Wspec a) x)),
    Lp.coeFn_sub (E x) (C0 a • E (greenOp α hα x)),Lp.coeFn_smul (C0 a) (E (greenOp α hα x)),
    green_ae α hα x,smoothOp_spectral α hα (Wspec a) (Wspec_C3 a ha) x,
    smoothOp_spectral α hα (m a) (m_smooth a ha) x] with y h1 h2 h3 h4 h5 h6
  rw [h1]
  change (E x-C0 a • E (greenOp α hα x)) y+E (smoothOp α hα (Wspec a) x) y=_
  rw [h2,h5,h6]
  change E x y-(C0 a • E (greenOp α hα x)) y+Wspec a (R y)*E x y=m a (R y)*E x y
  rw [h3]
  change E x y-C0 a*E (greenOp α hα x) y+Wspec a (R y)*E x y=m a (R y)*E x y
  rw [h4,m_split a (R y) (R_bounds y).1]
  ring

noncomputable def Khalf (a α : ℝ) (hα : 1/2≤α) : H→L[ℝ] H :=
  extended posProj (slim α hα (m a))

theorem pos_idem : posProj*posProj=posProj := by
  apply ContinuousLinearMap.ext
  intro x
  apply Lp.ext
  change ⇑(posProj (posProj x))=ᵐ[volume]⇑(posProj x)
  filter_upwards [posProj_ae (posProj x),posProj_ae x] with t h1 h2
  rw [h1]
  by_cases ht:t∈Ici (0:ℝ)
  · simp [Set.indicator_of_mem ht]
  · simp [Set.indicator_of_notMem ht,h2]

theorem common_coercivity (a α : ℝ) (ha : 0<a) (hα : 1/2≤α) :
    ∃ c>0,c≤1 ∧ (∀ n (x:Seq),c*‖x‖^2≤⟪Ktail a α hα n x,x⟫_ℝ) ∧
      ∀ x:H,c*‖x‖^2≤⟪Khalf a α hα x,x⟫_ℝ := by
  obtain ⟨c,hc,hc1,Hc⟩:=m_lower a ha
  refine ⟨c,hc,hc1,?_,?_⟩
  · intro n x
    have H := smooth_lower α hα (m a) (m_smooth a ha) c Hc (shift n x)
    rw [← full_smooth a α ha hα] at H
    have Hnorm : ‖shift n x‖=‖x‖ := (shiftIso n).norm_map x
    rw [Hnorm] at H
    unfold Ktail HilbertTailCompression.tail
    rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,ContinuousLinearMap.adjoint_inner_left]
    exact H
  · intro x
    exact extended_coercive _ _ posProj_adjoint pos_idem c hc1 hc.le
      (fun f=>slim_lower α hα (m a) (m_smooth a ha) c Hc (posProj f)) x

#print axioms m_lower
#print axioms full_smooth
#print axioms common_coercivity
end HilbertReciprocalCoercivity
