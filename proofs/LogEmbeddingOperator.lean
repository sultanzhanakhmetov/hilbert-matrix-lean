import LogEmbeddingStrong
import GreenTruncation

open Filter Set MeasureTheory
open scoped Topology ENNReal InnerProductSpace
namespace LogEmbeddingOperator
open LogEmbeddingScalar LogEmbeddingIndices LogEmbeddingDominated LogEmbeddingHilbert LogEmbeddingPointwise
open LogEmbeddingProjection GreenTraceShift GreenTruncation
set_option maxHeartbeats 1000000

noncomputable def K (α : ℝ) (ha : 1/2≤α) (n : ℕ) : H →L[ℝ] H :=
  (E n).comp ((greenOp α ha).comp (E n).adjoint)

theorem K_norm (α : ℝ) (ha : 1/2≤α) (n : ℕ) : ‖K α ha n‖≤4 := by
  unfold K
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have H1 := ContinuousLinearMap.opNorm_comp_le (greenOp α ha) (E n).adjoint
  rw [ContinuousLinearMap.adjoint.norm_map] at H1
  have H2 := green_norm_bound α ha
  have H3 := E_norm n
  have H4 : ‖(greenOp α ha).comp (E n).adjoint‖≤4 :=
    H1.trans (mul_le_of_le_one_right (norm_nonneg _) H3) |>.trans H2
  exact (mul_le_of_le_one_left (norm_nonneg _) H3).trans H4

theorem green_row_inner (α : ℝ) (ha : 1/2≤α) (j : ℕ) (x : Seq) :
    ⟪greenOp α ha (lp.single 2 j (1:ℝ)),x⟫_ℝ=greenOp α ha x j := by
  rw [lp.inner_eq_tsum]
  have H := (op_entry_hasSum (greenOp α ha) x j).tsum_eq
  rw [← H]
  apply tsum_congr
  intro i
  rw [greenOp_single α ha i j,greenOp_single α ha j i,max_comm]
  simp [RCLike.inner_apply']

theorem green_embed_inner (α : ℝ) (ha : 1/2≤α) (n j : ℕ) (f : H) :
    ⟪embed n (greenOp α ha (lp.single 2 j (1:ℝ))),f⟫_ℝ =
      greenOp α ha ((E n).adjoint f) j := by
  rw [← green_row_inner]
  exact ((E n).adjoint_inner_right _ _).symm

theorem kernel_row_ae (α : ℝ) (ha : 1/2≤α) (n : ℕ) (t : ℝ) (ht : 1≤posIndex n t) :
    (fun u => embedded α n t u)=ᵐ[volume]
      fun u => (embed n (greenOp α ha (lp.single 2 (idx n t) (1:ℝ)))) u/Real.sqrt (len (idx n t)) := by
  have H' := embed_ae n (greenOp α ha (lp.single 2 (idx n t) (1:ℝ)))
  filter_upwards [H'] with u hu
  rw [hu]
  unfold embedded piece
  by_cases H : 1≤posIndex n u
  · rw [if_pos ⟨ht,H⟩,if_pos H]
    unfold kernel
    rw [greenOp_single,Real.sqrt_mul (len_pos _).le]
    change G α (max (idx n t) (idx n u))/(Real.sqrt (len (idx n t))*Real.sqrt (len (idx n u)))=
        G α (max (idx n u) (idx n t))/Real.sqrt (len (idx n u))/Real.sqrt (len (idx n t))
    rw [max_comm]
    ring
  · rw [if_neg (fun h => H h.2),if_neg H,zero_div]

theorem kernel_apply_ae (α : ℝ) (ha : 1/2≤α) (n : ℕ) (f : H) :
    ⇑(K α ha n f)=ᵐ[volume] fun t => ∫ u : ℝ, embedded α n t u*f u := by
  have H' := embed_ae n (greenOp α ha ((E n).adjoint f))
  filter_upwards [H'] with t htEq
  change embed n (greenOp α ha ((E n).adjoint f)) t=_
  rw [htEq]
  unfold piece
  by_cases ht : 1≤posIndex n t
  · rw [if_pos ht]
    have HU := kernel_row_ae α ha n t ht
    have HE : (∫ u : ℝ, embedded α n t u*f u)=
        (∫ u : ℝ, (embed n (greenOp α ha (lp.single 2 (idx n t) (1:ℝ)))) u*f u)/Real.sqrt (len (idx n t)) := by
      rw [← integral_div]
      apply integral_congr_ae
      filter_upwards [HU] with u hu
      rw [hu]
      ring
    rw [HE,← green_embed_inner α ha n (idx n t) f,L2.inner_def]
    congr 1
    apply integral_congr_ae
    filter_upwards with u
    simp [mul_comm]
  · rw [if_neg ht]
    have Hzero : (fun u => embedded α n t u*f u)=fun _ => (0:ℝ) := by
      funext u
      unfold embedded
      rw [if_neg (fun h => ht h.1),zero_mul]
    rw [Hzero,integral_zero]

#print axioms K_norm
#print axioms green_row_inner
#print axioms kernel_row_ae
#print axioms kernel_apply_ae
end LogEmbeddingOperator
