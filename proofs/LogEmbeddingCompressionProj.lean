import LogEmbeddingExpStrong

open Filter Set MeasureTheory
open scoped Topology ENNReal InnerProductSpace
namespace LogEmbeddingCompressionProj
open LogEmbeddingHilbert LogEmbeddingProjection LogEmbeddingHalfline LogEmbeddingAdjoint
open LogEmbeddingFunctional GreenTraceShift NuclearTrace
set_option maxHeartbeats 1000000

theorem prefix_idem (n : ℕ) : prefixOp n*prefixOp n=prefixOp n := by
  ext1 x
  apply lp.ext
  funext j
  rw [ContinuousLinearMap.mul_apply,prefix_apply,prefix_apply]
  split_ifs <;> simp [*]

theorem rankOne_self_adjoint (u : Seq) : (rankOne u u).adjoint=rankOne u u := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℝ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_right,rankOne_apply,rankOne_apply,
    real_inner_smul_left,real_inner_smul_right,real_inner_comm y u]
  ring

theorem prefix_adjoint (n : ℕ) : (prefixOp n).adjoint=prefixOp n := by
  unfold prefixOp
  rw [map_sum]
  simp_rw [rankOne_self_adjoint]

theorem embedded_eq_lift (n : ℕ) : negEmbedded n=lift n (prefixOp n) := rfl

theorem embedded_norm (n : ℕ) : ‖negEmbedded n‖≤1 := by
  rw [negEmbedded_eq]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_one₀ (cutOp_norm _ _) (norm_nonneg _) (P_norm n))

theorem embedded_idem (n : ℕ) : negEmbedded n*negEmbedded n=negEmbedded n := by
  rw [embedded_eq_lift,← lift_mul,prefix_idem]

theorem embedded_adjoint (n : ℕ) : (negEmbedded n).adjoint=negEmbedded n := by
  unfold negEmbedded
  rw [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint,prefix_adjoint,ContinuousLinearMap.comp_assoc]

theorem negProj_idem : negProj*negProj=negProj := by
  apply ContinuousLinearMap.ext
  intro x
  apply Lp.ext
  filter_upwards [negProj_ae (negProj x),negProj_ae x] with t ht hx
  change negProj (negProj x) t=negProj x t
  rw [ht,hx]
  by_cases H : t∈Iio (0:ℝ)
  · simp [Set.indicator_of_mem H,hx]
  · simp [Set.indicator_of_notMem H]

theorem range_fixed (n : ℕ) (x : H) : P n (negEmbedded n x)=negEmbedded n x := by
  exact P_embed n (prefixOp n ((E n).adjoint x))

#print axioms prefix_idem
#print axioms prefix_adjoint
#print axioms embedded_idem
#print axioms embedded_adjoint
#print axioms negProj_idem
#print axioms range_fixed
end LogEmbeddingCompressionProj
