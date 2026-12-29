import HilbertCriticalOneSidedAlgebra
import OneSidedExpFactor
open Filter Set MeasureTheory Complex
open scoped Topology FourierTransform InnerProductSpace ENNReal
namespace HilbertCriticalExpFactor
open OneSidedOperators OneSidedAlgebra OneSidedExpFactor TriangularFactorization LogEmbeddingHilbert LogEmbeddingFunctional LogEmbeddingHalfline LogEmbeddingCorrectionTrace LogEmbeddingExpCorrection LogEmbeddingExpStrong LogEmbeddingCompressionInverse ReferenceSymbolAnalytic ReferenceSymbolSmooth HilbertCriticalSymbol HilbertCriticalOneSided HilbertCriticalOneSidedAlgebra
set_option maxHeartbeats 1500000
local instance : Nontrivial H := ⟨⟨e 0 0,0,by
  intro H'
  have HH := (e_orthonormal 0).1 0
  rw [H',norm_zero] at HH
  norm_num at HH⟩⟩
noncomputable def Ap_crit (α : ℝ) (hα : 1/2≤α) (s : ℝ) : H→L[ℝ] H :=
  NormedSpace.exp ℝ (s • Vp_crit α hα)

noncomputable def Am_crit (α : ℝ) (hα : 1/2≤α) (s : ℝ) : H→L[ℝ] H :=
  NormedSpace.exp ℝ (s • Vm_crit α hα)


theorem Ap_triangular_crit (α : ℝ) (hα : 1/2≤α) (s : ℝ) :
    negProj*Ap_crit α hα s*posProj=0 := by
  exact triangular_exp_smul negProj posProj _ s proj_add LogEmbeddingSmoothHS.neg_pos_zero
    (by rw [mul_assoc]; exact neg_conv_pos_zero_crit α hα)


theorem Am_triangular_crit (α : ℝ) (hα : 1/2≤α) (s : ℝ) :
    posProj*Am_crit α hα s*negProj=0 := by
  exact triangular_exp_smul posProj negProj _ s (by rw [add_comm,proj_add]) pos_neg_zero
    (by rw [mul_assoc]; exact pos_conv_neg_zero_crit α hα)


theorem Ap_inverse_crit (α : ℝ) (hα : 1/2≤α) (s : ℝ) :
    Ap_crit α hα s*Ap_crit α hα (-s)=1 := by
  unfold Ap_crit
  rw [neg_smul,← NormedSpace.exp_add_of_commute (Commute.refl (s • Vp_crit α hα)).neg_right,
    add_neg_cancel,NormedSpace.exp_zero]


theorem Am_inverse_crit (α : ℝ) (hα : 1/2≤α) (s : ℝ) :
    Am_crit α hα s*Am_crit α hα (-s)=1 := by
  unfold Am_crit
  rw [neg_smul,← NormedSpace.exp_add_of_commute (Commute.refl (s • Vm_crit α hα)).neg_right,
    add_neg_cancel,NormedSpace.exp_zero]


theorem exp_split_crit (α : ℝ) (hα : 1/2≤α) (s : ℝ) :
    NormedSpace.exp ℝ (s • slim α hα (U 0))=Ap_crit α hα s*Am_crit α hα s := by
  rw [← split_V_crit α hα,Ap_crit,Am_crit]
  exact exp_smul_split _ _ s (V_commute_crit α hα)


theorem offLimInv_oneSided_crit (α : ℝ) (hα : 1/2≤α) (s : ℝ) :
    offLimInv α hα (expSym s (U 0)) =
      posProj*Ap_crit α hα s*negProj*(negProj*Ap_crit α hα (-s)*negProj) := by
  have hU := U_smooth_zero
  have hW := expSym_smooth s (U 0) hU
  unfold offLimInv
  rw [offLim_adjoint α hα (expSym s (U 0)) hW,actual_expLim_compression α hα (U 0) hU s]
  have HE : slim α hα (expSym s (U 0))=NormedSpace.exp ℝ (s • slim α hα (U 0)) := by
    symm
    exact slim_exp_scaled α hα (U 0) hU s
  rw [HE,exp_split_crit α hα s]
  unfold CoerciveCompression.extended
  have Hq : 1-negProj=posProj := proj_pos_eq.symm
  have HF : negProj*(Ap_crit α hα s*Am_crit α hα s)*negProj+1-negProj=
      negProj*(Ap_crit α hα s*Am_crit α hα s)*negProj+posProj := by rw [Hq.symm]; noncomm_ring
  rw [HF,← mul_assoc posProj _ negProj]
  exact block_cross negProj posProj _ _ _ _ proj_add LogEmbeddingCompressionProj.negProj_idem pos_idem
    LogEmbeddingSmoothHS.neg_pos_zero pos_neg_zero
    (Ap_triangular_crit α hα s) (Ap_triangular_crit α hα (-s))
    (Am_triangular_crit α hα s) (Am_triangular_crit α hα (-s))
    (Ap_inverse_crit α hα s) (by simpa using Ap_inverse_crit α hα (-s))
    (Am_inverse_crit α hα s) (by simpa using Am_inverse_crit α hα (-s))

#print axioms Ap_triangular_crit
#print axioms Am_triangular_crit
#print axioms Ap_inverse_crit
#print axioms Am_inverse_crit
#print axioms exp_split_crit
#print axioms offLimInv_oneSided_crit
end HilbertCriticalExpFactor
