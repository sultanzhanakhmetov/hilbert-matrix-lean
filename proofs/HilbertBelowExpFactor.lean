import HilbertBelowOneSidedAlgebra
import OneSidedExpFactor
open Filter Set MeasureTheory Complex
open scoped Topology FourierTransform InnerProductSpace ENNReal
namespace HilbertBelowExpFactor
open OneSidedOperators OneSidedAlgebra OneSidedExpFactor TriangularFactorization LogEmbeddingHilbert LogEmbeddingFunctional LogEmbeddingHalfline LogEmbeddingCorrectionTrace LogEmbeddingExpCorrection LogEmbeddingExpStrong LogEmbeddingCompressionInverse HilbertBelowSymbol HilbertBelowSymbolDerivative HilbertBelowSymbol HilbertBelowSymbolDerivative HilbertBelowOneSided HilbertBelowOneSidedAlgebra
open HilbertBelowKernel HilbertBelowDominated
set_option maxHeartbeats 1500000
local instance : Nontrivial H := ⟨⟨e 0 0,0,by
  intro H'
  have HH := (e_orthonormal 0).1 0
  rw [H',norm_zero] at HH
  norm_num at HH⟩⟩
noncomputable def Ap_below (a:ℝ) (ha:0<a) (ha1:a<1) (α : ℝ) (hα : 1/2≤α) (s : ℝ) : H→L[ℝ] H :=
  NormedSpace.exp ℝ (s • Vp_below a ha ha1 α hα)

noncomputable def Am_below (a:ℝ) (ha:0<a) (ha1:a<1) (α : ℝ) (hα : 1/2≤α) (s : ℝ) : H→L[ℝ] H :=
  NormedSpace.exp ℝ (s • Vm_below a ha ha1 α hα)


theorem Ap_triangular_below (a:ℝ) (ha:0<a) (ha1:a<1) (α : ℝ) (hα : 1/2≤α) (s : ℝ) :
    negProj*Ap_below a ha ha1 α hα s*posProj=0 := by
  exact triangular_exp_smul negProj posProj _ s proj_add LogEmbeddingSmoothHS.neg_pos_zero
    (by rw [mul_assoc]; exact neg_conv_pos_zero_below a ha ha1 α hα)


theorem Am_triangular_below (a:ℝ) (ha:0<a) (ha1:a<1) (α : ℝ) (hα : 1/2≤α) (s : ℝ) :
    posProj*Am_below a ha ha1 α hα s*negProj=0 := by
  exact triangular_exp_smul posProj negProj _ s (by rw [add_comm,proj_add]) pos_neg_zero
    (by rw [mul_assoc]; exact pos_conv_neg_zero_below a ha ha1 α hα)


theorem Ap_inverse_below (a:ℝ) (ha:0<a) (ha1:a<1) (α : ℝ) (hα : 1/2≤α) (s : ℝ) :
    Ap_below a ha ha1 α hα s*Ap_below a ha ha1 α hα (-s)=1 := by
  unfold Ap_below
  rw [neg_smul,← NormedSpace.exp_add_of_commute (Commute.refl (s • Vp_below a ha ha1 α hα)).neg_right,
    add_neg_cancel,NormedSpace.exp_zero]


theorem Am_inverse_below (a:ℝ) (ha:0<a) (ha1:a<1) (α : ℝ) (hα : 1/2≤α) (s : ℝ) :
    Am_below a ha ha1 α hα s*Am_below a ha ha1 α hα (-s)=1 := by
  unfold Am_below
  rw [neg_smul,← NormedSpace.exp_add_of_commute (Commute.refl (s • Vm_below a ha ha1 α hα)).neg_right,
    add_neg_cancel,NormedSpace.exp_zero]


theorem exp_split_below (a:ℝ) (ha:0<a) (ha1:a<1) (α : ℝ) (hα : 1/2≤α) (s : ℝ) :
    NormedSpace.exp ℝ (s • slim α hα (U (Real.cos (Real.pi*a))))=Ap_below a ha ha1 α hα s*Am_below a ha ha1 α hα s := by
  rw [← split_V_below a ha ha1 α hα,Ap_below,Am_below]
  exact exp_smul_split _ _ s (V_commute_below a ha ha1 α hα)


theorem offLimInv_oneSided_below (a:ℝ) (ha:0<a) (ha1:a<1) (α : ℝ) (hα : 1/2≤α) (s : ℝ) :
    offLimInv α hα (expSym s (U (Real.cos (Real.pi*a)))) =
      posProj*Ap_below a ha ha1 α hα s*negProj*(negProj*Ap_below a ha ha1 α hα (-s)*negProj) := by
  have hU := (U_smooth _ (cos_pi_lt_one a ha ha1))
  have hW := expSym_smooth s (U (Real.cos (Real.pi*a))) hU
  unfold offLimInv
  rw [offLim_adjoint α hα (expSym s (U (Real.cos (Real.pi*a)))) hW,actual_expLim_compression α hα (U (Real.cos (Real.pi*a))) hU s]
  have HE : slim α hα (expSym s (U (Real.cos (Real.pi*a))))=NormedSpace.exp ℝ (s • slim α hα (U (Real.cos (Real.pi*a)))) := by
    symm
    exact slim_exp_scaled α hα (U (Real.cos (Real.pi*a))) hU s
  rw [HE,exp_split_below a ha ha1 α hα s]
  unfold CoerciveCompression.extended
  have Hq : 1-negProj=posProj := proj_pos_eq.symm
  have HF : negProj*(Ap_below a ha ha1 α hα s*Am_below a ha ha1 α hα s)*negProj+1-negProj=
      negProj*(Ap_below a ha ha1 α hα s*Am_below a ha ha1 α hα s)*negProj+posProj := by rw [Hq.symm]; noncomm_ring
  rw [HF,← mul_assoc posProj _ negProj]
  exact block_cross negProj posProj _ _ _ _ proj_add LogEmbeddingCompressionProj.negProj_idem pos_idem
    LogEmbeddingSmoothHS.neg_pos_zero pos_neg_zero
    (Ap_triangular_below a ha ha1 α hα s) (Ap_triangular_below a ha ha1 α hα (-s))
    (Am_triangular_below a ha ha1 α hα s) (Am_triangular_below a ha ha1 α hα (-s))
    (Ap_inverse_below a ha ha1 α hα s) (by simpa using Ap_inverse_below a ha ha1 α hα (-s))
    (Am_inverse_below a ha ha1 α hα s) (by simpa using Am_inverse_below a ha ha1 α hα (-s))

#print axioms Ap_triangular_below
#print axioms Am_triangular_below
#print axioms Ap_inverse_below
#print axioms Am_inverse_below
#print axioms exp_split_below
#print axioms offLimInv_oneSided_below
end HilbertBelowExpFactor
