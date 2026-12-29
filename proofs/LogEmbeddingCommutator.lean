import LogEmbeddingAdjoint
import LogEmbeddingFunctional
import HilbertSchmidtConvergence

open Filter Set MeasureTheory
open scoped Topology InnerProductSpace ENNReal
namespace LogEmbeddingCommutator
open LogEmbeddingHilbert LogEmbeddingProjection LogEmbeddingOperator LogEmbeddingLimit LogEmbeddingHalfline LogEmbeddingAdjoint
open LogEmbeddingHS LogEmbeddingFunctional GreenTraceShift GreenChebyshev
open HilbertSchmidtCore HilbertSchmidtAdjoint HilbertSchmidtNorm HilbertSchmidtConvergence
open NuclearTrace
set_option maxHeartbeats 1000000

theorem rankOne_self_adjoint {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (v : V) : (rankOne v v).adjoint=rankOne v v := by
  apply ContinuousLinearMap.ext
  intro f
  apply ext_inner_left ℝ
  intro g
  rw [ContinuousLinearMap.adjoint_inner_right,rankOne_apply,rankOne_apply,real_inner_smul_left,real_inner_smul_right]
  rw [real_inner_comm v g]
  exact mul_comm _ _

theorem prefix_adjoint (n : ℕ) : (prefixOp n).adjoint=prefixOp n := by
  unfold prefixOp
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  exact rankOne_self_adjoint _

theorem P_adjoint (n : ℕ) : (P n).adjoint=P n := by
  unfold P
  rw [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_adjoint]

theorem negEmbedded_adjoint (n : ℕ) : (negEmbedded n).adjoint=negEmbedded n := by
  unfold negEmbedded
  rw [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_adjoint,prefix_adjoint,
    ContinuousLinearMap.comp_assoc]

theorem P_comm (n : ℕ) : negProj*P n=P n*negProj := by
  have H' := negEmbedded_adjoint n
  rw [negEmbedded_eq,ContinuousLinearMap.adjoint_comp,P_adjoint,negProj_adjoint] at H'
  exact H'.symm

noncomputable def comm (A : H→L[ℝ] H) : H→L[ℝ] H := negProj*A-A*negProj

theorem comm_add (A C : H→L[ℝ] H) : comm (A+C)=comm A+comm C := by unfold comm; noncomm_ring
theorem comm_sub (A C : H→L[ℝ] H) : comm (A-C)=comm A-comm C := by unfold comm; noncomm_ring
theorem comm_smul (A : H→L[ℝ] H) (r : ℝ) : comm (r•A)=r•comm A := by
  apply ContinuousLinearMap.ext
  intro f
  simp [comm,ContinuousLinearMap.mul_apply,map_smul,smul_sub]
theorem comm_one : comm (1:H→L[ℝ] H)=0 := by simp [comm]
theorem comm_P (n : ℕ) : comm (P n)=0 := by simp [comm,P_comm]

theorem comm_split (A : H→L[ℝ] H) :
    comm A=negProj*(A*posProj)-posProj*(A*negProj) := by
  have H' : posProj=1-negProj := by rw [← proj_add]; abel
  rw [H']
  unfold comm
  noncomm_ring

theorem comm_K_error (α : ℝ) (ha : 1/2≤α) (n : ℕ) :
    comm (K α ha n)-comm (limOp α ha)=offErr α ha n-(offErr α ha n).adjoint := by
  rw [← comm_sub,comm_split,offErr_reverse]
  rfl

theorem comm_lim_HS (α : ℝ) (ha : 1/2≤α) {ι : Type*} (b : HilbertBasis ι ℝ H) :
    IsHS b (comm (limOp α ha)) := by
  have H := limit_offdiag_HS α ha b
  have HH := hs_adjoint b _ H
  rw [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_comp,
    negProj_adjoint,posProj_adjoint,limOp_adjoint,ContinuousLinearMap.comp_assoc] at HH
  rw [comm_split]
  exact hs_sub b _ _ H HH

theorem comm_K_HSConv (α : ℝ) (ha : 1/2≤α) {ι : Type*} (b : HilbertBasis ι ℝ H) :
    HSConv b (fun n => comm (K α ha n)) (comm (limOp α ha)) := by
  have HC := comm_lim_HS α ha b
  have HE (n : ℕ) : IsHS b (offErr α ha n) := HS_error_summable α ha n b b.orthonormal
  refine ⟨?_,HC,?_⟩
  · intro n
    rw [show comm (K α ha n)=(comm (K α ha n)-comm (limOp α ha))+comm (limOp α ha) by abel,comm_K_error]
    exact hs_add b _ _ (hs_sub b _ _ (HE n) (hs_adjoint b _ (HE n))) HC
  · have H := (Real.continuous_sqrt.continuousAt (x:=0)).tendsto.comp (HS_error_tendsto α ha b b.orthonormal)
    have HH : Tendsto (fun n => hsNorm b (offErr α ha n)) atTop (𝓝 0) := by
      simpa [hsNorm,hsSq,Function.comp_def] using H
    apply squeeze_zero' (Eventually.of_forall (fun _ => hsNorm_nonneg _ _)) ?_ (by simpa using HH.add HH)
    filter_upwards with n
    rw [comm_K_error]
    exact (hsNorm_sub b _ _ (HE n) (hs_adjoint b _ (HE n))).trans_eq
      (by rw [hsNorm_adjoint b _ (HE n)])

theorem comm_X_lift (α : ℝ) (ha : 1/2≤α) (n : ℕ) :
    comm (lift n (X α ha))=(1/2:ℝ) • comm (K α ha n) := by
  rw [X,lift_sub,lift_smul,lift_one,comm_sub,comm_smul,comm_P,sub_zero]
  rfl

theorem comm_Xlim (α : ℝ) (ha : 1/2≤α) : comm (Xlim α ha)=(1/2:ℝ) • comm (limOp α ha) := by
  rw [Xlim,comm_sub,comm_smul,comm_one,sub_zero]

theorem comm_X_HSConv (α : ℝ) (ha : 1/2≤α) {ι : Type*} (b : HilbertBasis ι ℝ H) :
    HSConv b (fun n => comm (lift n (X α ha))) (comm (Xlim α ha)) := by
  simp_rw [comm_X_lift,comm_Xlim]
  exact (comm_K_HSConv α ha b).smul (1/2)

#print axioms P_comm
#print axioms comm_split
#print axioms comm_K_HSConv
#print axioms comm_X_HSConv
end LogEmbeddingCommutator
