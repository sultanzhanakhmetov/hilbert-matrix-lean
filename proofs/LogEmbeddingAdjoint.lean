import LogEmbeddingHS
import HilbertSchmidtAdjoint

open Filter Set MeasureTheory
open scoped Topology InnerProductSpace ENNReal
namespace LogEmbeddingAdjoint
open LogEmbeddingHilbert LogEmbeddingProjection LogEmbeddingOperator LogEmbeddingLimit LogEmbeddingHalfline LogEmbeddingHS GreenTraceShift
open HilbertSchmidtCore HilbertSchmidtAdjoint
set_option maxHeartbeats 1000000

theorem green_adjoint (α : ℝ) (ha : 1/2≤α) : (greenOp α ha).adjoint=greenOp α ha := by
  apply ContinuousLinearMap.ext
  intro f
  apply lp.ext
  funext j
  have HH := (greenOp α ha).adjoint_inner_right (lp.single 2 j (1:ℝ)) f
  rw [lp.inner_single_left,green_row_inner α ha j f] at HH
  simpa using HH

theorem K_adjoint (α : ℝ) (ha : 1/2≤α) (n : ℕ) : (K α ha n).adjoint=K α ha n := by
  unfold K
  rw [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_adjoint,
    green_adjoint,ContinuousLinearMap.comp_assoc]

theorem limOp_adjoint (α : ℝ) (ha : 1/2≤α) : (limOp α ha).adjoint=limOp α ha := by
  apply ContinuousLinearMap.ext
  intro f
  apply ext_inner_left ℝ
  intro g
  rw [ContinuousLinearMap.adjoint_inner_right]
  have H1 : Tendsto (fun n => ⟪K α ha n g,f⟫_ℝ) atTop (𝓝 ⟪limOp α ha g,f⟫_ℝ) := (K_strong α ha g).inner (tendsto_const_nhds (x:=f))
  have H2 : Tendsto (fun n => ⟪g,K α ha n f⟫_ℝ) atTop (𝓝 ⟪g,limOp α ha f⟫_ℝ) := (tendsto_const_nhds (x:=g)).inner (K_strong α ha f)
  have HE (n : ℕ) : ⟪K α ha n g,f⟫_ℝ=⟪g,K α ha n f⟫_ℝ := by
    rw [← (K α ha n).adjoint_inner_right,K_adjoint]
  simp_rw [HE] at H1
  exact tendsto_nhds_unique H1 H2

theorem cutOp_adjoint (s : Set ℝ) (hs : MeasurableSet s) : (cutOp s hs).adjoint=cutOp s hs := by
  apply ContinuousLinearMap.ext
  intro f
  apply ext_inner_left ℝ
  intro g
  rw [ContinuousLinearMap.adjoint_inner_right,L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [cut_ae s hs f,cut_ae s hs g] with t hf hg
  change ⟪cut s hs g t,f t⟫_ℝ=⟪g t,cut s hs f t⟫_ℝ
  rw [hf,hg]
  by_cases h : t∈s
  · simp [Set.indicator_of_mem h]
  · simp [Set.indicator_of_notMem h]

theorem negProj_adjoint : negProj.adjoint=negProj := cutOp_adjoint _ _
theorem posProj_adjoint : posProj.adjoint=posProj := cutOp_adjoint _ _

theorem offErr_reverse (α : ℝ) (ha : 1/2≤α) (n : ℕ) :
    (offErr α ha n).adjoint=posProj.comp ((K α ha n-limOp α ha).comp negProj) := by
  unfold offErr
  rw [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_comp,map_sub,
    negProj_adjoint,posProj_adjoint,K_adjoint,limOp_adjoint,ContinuousLinearMap.comp_assoc]

theorem reverse_HS_error_summable (α : ℝ) (ha : 1/2≤α) (n : ℕ) {ι : Type*} (b : HilbertBasis ι ℝ H) :
    IsHS b (posProj.comp ((K α ha n-limOp α ha).comp negProj)) := by
  rw [← offErr_reverse]
  exact hs_adjoint b _ (HS_error_summable α ha n b b.orthonormal)

theorem reverse_HS_error_tendsto (α : ℝ) (ha : 1/2≤α) {ι : Type*} (b : HilbertBasis ι ℝ H) :
    Tendsto (fun n => hsSq b (posProj.comp ((K α ha n-limOp α ha).comp negProj))) atTop (𝓝 0) := by
  simp_rw [← offErr_reverse α ha,hsSq_adjoint b _ (HS_error_summable α ha _ b b.orthonormal)]
  exact HS_error_tendsto α ha b b.orthonormal

theorem negProj_K_zero (α : ℝ) (ha : 1/2≤α) : negProj.comp (K α ha 0)=0 := by
  apply ContinuousLinearMap.ext
  intro f
  change negProj (embed 0 (greenOp α ha ((E 0).adjoint f)))=0
  rw [← embed_prefix]
  have H : prefixOp 0 (greenOp α ha ((E 0).adjoint f))=0 := by simp [prefixOp]
  rw [H,map_zero]

theorem limit_offdiag_HS (α : ℝ) (ha : 1/2≤α) {ι : Type*} (b : HilbertBasis ι ℝ H) :
    IsHS b (negProj.comp ((limOp α ha).comp posProj)) := by
  have HX : offErr α ha 0= -(negProj.comp ((limOp α ha).comp posProj)) := by
    unfold offErr
    rw [ContinuousLinearMap.sub_comp,ContinuousLinearMap.comp_sub,← ContinuousLinearMap.comp_assoc negProj (K α ha 0) posProj,
      negProj_K_zero,ContinuousLinearMap.zero_comp,zero_sub]
  have HS := HS_error_summable α ha 0 b b.orthonormal
  rw [HX] at HS
  unfold IsHS
  simpa using HS

#print axioms green_adjoint
#print axioms limOp_adjoint
#print axioms offErr_reverse
#print axioms reverse_HS_error_tendsto
#print axioms limit_offdiag_HS
end LogEmbeddingAdjoint
