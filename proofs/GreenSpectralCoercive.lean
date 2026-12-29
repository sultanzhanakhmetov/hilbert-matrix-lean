import GreenSpectralExp
import LogEmbeddingExpStrong

open Filter Set MeasureTheory
open scoped Topology InnerProductSpace ENNReal
namespace GreenSpectralCoercive
open GreenTraceShift GreenSmoothFunctional InfiniteGreenSpectral DualHahnHilbertBasis DualHahnOrthogonality
open LogEmbeddingHilbert LogEmbeddingFunctional LogEmbeddingProjection LogEmbeddingStrong
set_option maxHeartbeats 1000000

theorem smooth_lower (α : ℝ) (ha : 1/2≤α) (U : ℝ→ℝ)
    (hU : ContDiffOn ℝ 3 U (Icc 0 4)) (m : ℝ) (hm : ∀ y∈Icc 0 4,m≤U y) (x : Seq) :
    m*‖x‖^2≤⟪smoothOp α ha U x,x⟫_ℝ := by
  let F := (hilbertBasis α ha).repr.symm
  rw [← F.inner_map_map,L2.inner_def,← F.norm_map x,← real_inner_self_eq_norm_sq,L2.inner_def,← integral_const_mul]
  apply integral_mono_ae
  · exact (L2.integrable_inner (F x) (F x)).const_mul _
  · exact L2.integrable_inner (F (smoothOp α ha U x)) (F x)
  · filter_upwards [smoothOp_spectral α ha U hU x] with y hy
    change m*⟪F x y,F x y⟫_ℝ≤⟪F (smoothOp α ha U x) y,F x y⟫_ℝ
    rw [hy]
    simp only [RCLike.inner_apply,conj_trivial,real_inner_comm]
    have H := mul_le_mul_of_nonneg_right (hm (R y) (R_bounds y)) (sq_nonneg (F x y))
    simp [pow_two] at H ⊢
    nlinarith

theorem smooth_adjoint (α : ℝ) (ha : 1/2≤α) (U : ℝ→ℝ)
    (hU : ContDiffOn ℝ 3 U (Icc 0 4)) :
    (smoothOp α ha U).adjoint=smoothOp α ha U := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℝ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_right,← (hilbertBasis α ha).repr.symm.inner_map_map,
    ← (hilbertBasis α ha).repr.symm.inner_map_map,L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [smoothOp_spectral α ha U hU x,smoothOp_spectral α ha U hU y] with z hx hy
  rw [hx,hy]
  simp [real_inner_comm,mul_assoc,mul_left_comm]

theorem lift_adjoint (n : ℕ) (A : Seq→L[ℝ] Seq) :
    (lift n A).adjoint=lift n A.adjoint := by
  unfold lift
  rw [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_adjoint,
    ContinuousLinearMap.comp_assoc]

theorem slim_adjoint (α : ℝ) (ha : 1/2≤α) (U : ℝ→ℝ)
    (hU : ContDiffOn ℝ 3 U (Icc 0 4)) :
    (slim α ha U).adjoint=slim α ha U := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℝ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_right]
  have H1 : Tendsto (fun n => ⟪lift n (smoothOp α ha U) y,x⟫_ℝ) atTop (𝓝 ⟪slim α ha U y,x⟫_ℝ) := (U_strong α ha U hU y).inner (tendsto_const_nhds (x:=x))
  have H2 : Tendsto (fun n => ⟪y,lift n (smoothOp α ha U) x⟫_ℝ) atTop (𝓝 ⟪y,slim α ha U x⟫_ℝ) := (tendsto_const_nhds (x:=y)).inner (U_strong α ha U hU x)
  have HE (n : ℕ) : ⟪lift n (smoothOp α ha U) y,x⟫_ℝ=⟪y,lift n (smoothOp α ha U) x⟫_ℝ := by
    rw [← ContinuousLinearMap.adjoint_inner_right,lift_adjoint,smooth_adjoint α ha U hU]
  simp_rw [HE] at H1
  exact tendsto_nhds_unique H1 H2

theorem lift_lower (α : ℝ) (ha : 1/2≤α) (U : ℝ→ℝ)
    (hU : ContDiffOn ℝ 3 U (Icc 0 4)) (m : ℝ) (hm : ∀ y∈Icc 0 4,m≤U y) (n : ℕ) (x : H) :
    m*‖P n x‖^2≤⟪lift n (smoothOp α ha U) x,x⟫_ℝ := by
  change m*‖E n ((E n).adjoint x)‖^2≤⟪E n (smoothOp α ha U ((E n).adjoint x)),x⟫_ℝ
  rw [show ‖E n ((E n).adjoint x)‖=‖(E n).adjoint x‖ from (embed n).norm_map _,
    ← ContinuousLinearMap.adjoint_inner_right]
  exact smooth_lower α ha U hU m hm ((E n).adjoint x)

theorem slim_lower (α : ℝ) (ha : 1/2≤α) (U : ℝ→ℝ)
    (hU : ContDiffOn ℝ 3 U (Icc 0 4)) (m : ℝ) (hm : ∀ y∈Icc 0 4,m≤U y) (x : H) :
    m*‖x‖^2≤⟪slim α ha U x,x⟫_ℝ := by
  apply le_of_tendsto_of_tendsto ((P_strong x).norm.pow 2 |>.const_mul m)
    ((U_strong α ha U hU x).inner (tendsto_const_nhds (x:=x)))
  exact Eventually.of_forall (fun n => lift_lower α ha U hU m hm n x)

#print axioms smooth_lower
#print axioms smooth_adjoint
#print axioms slim_adjoint
#print axioms slim_lower
end GreenSpectralCoercive
