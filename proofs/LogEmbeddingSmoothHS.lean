import LogEmbeddingChebHS
import HilbertSchmidtSeries

open Filter Set MeasureTheory
open scoped Topology InnerProductSpace ENNReal
namespace LogEmbeddingSmoothHS
open LogEmbeddingHilbert LogEmbeddingProjection LogEmbeddingFunctional LogEmbeddingCommutator LogEmbeddingAdjoint
open LogEmbeddingChebFull LogEmbeddingChebHS LogEmbeddingHalfline GreenTraceShift GreenChebyshev GreenSmoothFunctional ChebyshevDifference
open HilbertSchmidtCore HilbertSchmidtNorm HilbertSchmidtConvergence HilbertSchmidtSeries
set_option maxHeartbeats 1000000

noncomputable def liftMap (n : ℕ) : (Seq→L[ℝ] Seq)→L[ℝ] (H→L[ℝ] H) :=
  LinearMap.mkContinuous
    { toFun := lift n
      map_add' := lift_add n
      map_smul' := lift_smul n }
    1 (fun A => by simpa using lift_norm n A)

noncomputable def commMap : (H→L[ℝ] H)→L[ℝ] (H→L[ℝ] H) :=
  LinearMap.mkContinuous
    { toFun := LogEmbeddingCommutator.comm
      map_add' := comm_add
      map_smul' := fun c A => comm_smul A c }
    (2*‖negProj‖) (fun A => by
      unfold LogEmbeddingCommutator.comm
      have H1 := norm_sub_le (negProj*A) (A*negProj)
      refine H1.trans ?_
      have H2 := norm_mul_le negProj A
      have H3 := norm_mul_le A negProj
      nlinarith)

theorem comm_smooth_term (α : ℝ) (ha : 1/2≤α) (U : ℝ→ℝ) (hU : ContDiffOn ℝ 3 U (Icc 0 4)) (n : ℕ) :
    LogEmbeddingCommutator.comm (lift n (smoothOp α ha U))=
      ∑' m : ℕ, a U m • LogEmbeddingCommutator.comm (lift n (T (X α ha) (m+1))) := by
  rw [smoothOp,lift_add,lift_smul,lift_one,comm_add,comm_smul,comm_P,smul_zero,zero_add]
  unfold chebOp
  have H := ((commMap.comp (liftMap n)).hasSum
      (chebOp_summable α ha (a U) (a_weighted U hU)).hasSum).tsum_eq
  change (∑' m, LogEmbeddingCommutator.comm (lift n (a U m • T (X α ha) (m+1)))) =
      LogEmbeddingCommutator.comm (lift n (∑' m, a U m • T (X α ha) (m+1))) at H
  rw [← H]
  simp_rw [lift_smul,comm_smul]

theorem comm_smooth_limit (α : ℝ) (ha : 1/2≤α) (U : ℝ→ℝ) (hU : ContDiffOn ℝ 3 U (Icc 0 4)) :
    LogEmbeddingCommutator.comm (slim α ha U)=
      ∑' m : ℕ, a U m • LogEmbeddingCommutator.comm (T (Xlim α ha) (m+1)) := by
  rw [slim,comm_add,comm_smul,comm_one,smul_zero,zero_add]
  have H := (commMap.hasSum (slim_sum α ha U hU).hasSum).tsum_eq
  change (∑' m,LogEmbeddingCommutator.comm (a U m • T (Xlim α ha) (m+1))) =
    LogEmbeddingCommutator.comm (∑' m,a U m • T (Xlim α ha) (m+1)) at H
  rw [← H]
  simp_rw [comm_smul]

theorem comm_smooth_HSConv (α : ℝ) (ha : 1/2≤α) (U : ℝ→ℝ) (hU : ContDiffOn ℝ 3 U (Icc 0 4))
    {ι : Type*} (b : HilbertBasis ι ℝ H) :
    HSConv b (fun n => LogEmbeddingCommutator.comm (lift n (smoothOp α ha U)))
      (LogEmbeddingCommutator.comm (slim α ha U)) := by
  simp_rw [comm_smooth_term α ha U hU,comm_smooth_limit α ha U hU]
  obtain ⟨C,hC,HC⟩ := comm_T_bound α ha b
  let D := fun m : ℕ => C*(|a U m| *((m:ℝ)+1)^2)
  have HD : Summable D := (a_weighted U hU).mul_left C
  apply HilbertSchmidtSeries.HSConv.series (D:=D)
  · intro n
    have H := ((commMap.comp (liftMap n)).hasSum
      (chebOp_summable α ha (a U) (a_weighted U hU)).hasSum).summable
    change Summable (fun m => LogEmbeddingCommutator.comm (lift n (a U m • T (X α ha) (m+1)))) at H
    simpa only [lift_smul,comm_smul] using H
  · have H := (commMap.hasSum (slim_sum α ha U hU).hasSum).summable
    change Summable (fun m => LogEmbeddingCommutator.comm (a U m • T (Xlim α ha) (m+1))) at H
    simpa only [comm_smul] using H
  · intro m
    exact (comm_T_HSConv α ha b (m+1)).smul (a U m)
  · exact HD
  · intro n m
    rw [hsNorm_smul _ _ ((comm_T_HSConv α ha b (m+1)).term n)]
    unfold D
    exact (mul_le_mul_of_nonneg_left (HC n m) (abs_nonneg _)).trans_eq (by ring)

theorem negProj_idem : negProj*negProj=negProj := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [negProj_ae (negProj f),negProj_ae f] with t h1 h2
  change negProj (negProj f) t=negProj f t
  rw [h1]
  by_cases ht : t∈Iio (0:ℝ)
  · simp [Set.indicator_of_mem ht]
  · rw [Set.indicator_of_notMem ht,h2,Set.indicator_of_notMem ht]

theorem neg_pos_zero : negProj*posProj=0 := by
  have H' : posProj=1-negProj := by rw [← proj_add]; abel
  rw [H',mul_sub,mul_one,negProj_idem,sub_self]

theorem offdiag_comm (A : H→L[ℝ] H) :
    negProj*(LogEmbeddingCommutator.comm A*posProj)=negProj*(A*posProj) := by
  unfold LogEmbeddingCommutator.comm
  rw [show negProj*((negProj*A-A*negProj)*posProj)=
    (negProj*negProj)*A*posProj-negProj*A*(negProj*posProj) by noncomm_ring,negProj_idem,neg_pos_zero,mul_zero,sub_zero,mul_assoc]

theorem offdiag_smooth_HSConv (α : ℝ) (ha : 1/2≤α) (U : ℝ→ℝ) (hU : ContDiffOn ℝ 3 U (Icc 0 4))
    {ι : Type*} (b : HilbertBasis ι ℝ H) :
    HSConv b (fun n => negProj*(lift n (smoothOp α ha U)*posProj))
      (negProj*(slim α ha U*posProj)) := by
  have H := comm_smooth_HSConv α ha U hU b
  have H1 := H.mul_right (C:=fun _ => posProj) 1 (by norm_num)
    (fun _ => cutOp_norm _ _) (fun _ => tendsto_const_nhds)
  have H2 := H1.mul_left (C:=fun _ => negProj) 1 (by norm_num)
    (fun _ => cutOp_norm _ _) (fun _ => tendsto_const_nhds)
  simpa only [offdiag_comm] using H2

#print axioms comm_smooth_HSConv
#print axioms negProj_idem
#print axioms offdiag_smooth_HSConv
end LogEmbeddingSmoothHS
