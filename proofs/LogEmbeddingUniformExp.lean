import HilbertSchmidtCommExp
import LogEmbeddingFiniteDerivative

open Filter Set MeasureTheory
open scoped Topology InnerProductSpace ENNReal
namespace LogEmbeddingUniformExp
open LogEmbeddingHilbert LogEmbeddingProjection LogEmbeddingFunctional LogEmbeddingHalfline
open LogEmbeddingCommutator LogEmbeddingSmoothHS LogEmbeddingCorrectionTrace
open GreenTraceShift GreenSmoothFunctional GreenSpectralExp
open HilbertSchmidtNorm HilbertSchmidtAdjoint HilbertSchmidtCore HilbertSchmidtSums
open NuclearExpCommutator
set_option maxHeartbeats 1600000
local instance : Nontrivial H := ⟨⟨e 0 0,0,by
  intro H'
  have HH := (e_orthonormal 0).1 0
  rw [H',norm_zero] at HH
  norm_num at HH⟩⟩
local instance : Nontrivial Seq := ⟨⟨w 0,0,by
  intro H'
  have HH := congrArg (fun x : Seq => x 0) H'
  simpa [w_apply] using HH⟩⟩

theorem lift_pow_succ (n : ℕ) (A : Seq→L[ℝ] Seq) (k : ℕ) :
    lift n (A^(k+1))=(lift n A)^(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    change lift n (A^(k+1+1))=(lift n A)^(k+1+1)
    rw [pow_succ _ (k+1),lift_mul,ih,pow_succ _ (k+1)]

theorem lift_exp_sub (n : ℕ) (A : Seq→L[ℝ] Seq) (s : ℝ) :
    lift n (NormedSpace.exp ℝ (s • A))=
      NormedSpace.exp ℝ (s • lift n A)+P n-1 := by
  have H := ((liftMap n).hasSum (exp_summable A s).hasSum).tsum_eq
  change (∑' k,lift n (cf s k • A^k))=lift n (∑' k,cf s k • A^k) at H
  rw [exp_tsum A s,exp_tsum (lift n A) s,← H]
  have hs : Summable (fun k => lift n (cf s k • A^k)) :=
    ((liftMap n).hasSum (exp_summable A s).hasSum).summable
  rw [hs.tsum_eq_zero_add,(exp_summable (lift n A) s).tsum_eq_zero_add]
  simp only [cf,zero_div,pow_zero, Nat.factorial_zero,Nat.cast_one,div_one,one_smul,lift_one,lift_smul,lift_pow_succ]
  abel

theorem comm_lift_exp (n : ℕ) (A : Seq→L[ℝ] Seq) (s : ℝ) :
    LogEmbeddingCommutator.comm (lift n (NormedSpace.exp ℝ (s • A)))=
      HilbertSchmidtCommExp.comm negProj (NormedSpace.exp ℝ (s • lift n A)) := by
  rw [lift_exp_sub,comm_sub,comm_add,comm_P,comm_one,add_zero,sub_zero]
  rfl

theorem exp_offdiag_uniform (α : ℝ) (ha : 1/2≤α) (U : ℝ→ℝ)
    (hU : ContDiffOn ℝ 3 U (Icc 0 4)) {κ : Type} (b : HilbertBasis κ ℝ H) :
    ∃ C : ℝ, 0≤C ∧ ∀ (n : ℕ) (s : ℝ), |s|≤1 →
      hsNorm b (offN α ha (LogEmbeddingExpCorrection.expSym s U) n)≤C := by
  have hC := comm_smooth_HSConv α ha U hU b
  obtain ⟨M,hM,HM⟩ := HilbertSchmidtSums.HSConv.uniform_bound hC
  let K := max 1 ‖smoothOp α ha U‖
  let C := M*∑' k : ℕ,K^k/(k.factorial:ℝ)
  have hC0 : 0≤C := mul_nonneg hM (tsum_nonneg (fun k => by positivity))
  refine ⟨C,hC0,fun n s hs => ?_⟩
  have H := HilbertSchmidtCommExp.comm_exp_bound b negProj (lift n (smoothOp α ha U))
    (hC.term n) K M (le_max_left _ _) ((lift_norm n _).trans (le_max_right _ _)) (HM n) s hs
  have H1 : IsHS b (LogEmbeddingCommutator.comm (lift n (NormedSpace.exp ℝ (s • smoothOp α ha U)))) := by
    rw [comm_lift_exp]
    exact H.1
  have HH : hsNorm b (LogEmbeddingCommutator.comm (lift n (NormedSpace.exp ℝ (s • smoothOp α ha U))))≤C := by
    rw [comm_lift_exp]
    exact H.2
  unfold offN LogEmbeddingExpCorrection.expSym
  rw [← smooth_exp_scaled α ha U hU s,← offdiag_comm]
  have H2 := hsNorm_left b _ negProj (hs_right b _ posProj H1)
  have H3 := hsNorm_right b _ posProj H1
  calc
    _ ≤ ‖negProj‖ * hsNorm b (LogEmbeddingCommutator.comm (lift n (NormedSpace.exp ℝ (s • smoothOp α ha U)))*posProj) := H2
    _ ≤ 1 * (1*C) := by
      apply mul_le_mul (cutOp_norm _ _)
      · apply H3.trans
        exact mul_le_mul (cutOp_norm _ _) HH (hsNorm_nonneg _ _) (by norm_num)
      · exact hsNorm_nonneg _ _
      · norm_num
    _ = _ := by ring

#print axioms lift_exp_sub
#print axioms exp_offdiag_uniform
end LogEmbeddingUniformExp
