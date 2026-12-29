import OneSidedAlgebra
import TriangularFactorization
import LogEmbeddingExpCorrection

open Filter Set MeasureTheory NormedSpace
open scoped Topology ENNReal InnerProductSpace
namespace OneSidedExpFactor
open OneSidedOperators OneSidedAlgebra TriangularFactorization
open LogEmbeddingHilbert LogEmbeddingFunctional LogEmbeddingHalfline LogEmbeddingCorrectionTrace
open LogEmbeddingExpCorrection LogEmbeddingExpStrong LogEmbeddingCompressionInverse ReferenceSymbolAnalytic ReferenceSymbolSmooth
set_option maxHeartbeats 1600000

local instance : Nontrivial H := ⟨⟨e 0 0,0,by
  intro H'
  have HH := (e_orthonormal 0).1 0
  rw [H',norm_zero] at HH
  norm_num at HH⟩⟩

theorem proj_pos_eq : posProj=1-negProj := by rw [← proj_add]; abel
theorem pos_idem : posProj*posProj=posProj := by
  rw [proj_pos_eq]
  have H := LogEmbeddingCompressionProj.negProj_idem
  calc
    _ = 1-negProj-negProj+negProj*negProj := by noncomm_ring
    _ = _ := by rw [H]; abel
theorem pos_neg_zero : posProj*negProj=0 := by
  rw [proj_pos_eq,sub_mul,one_mul,LogEmbeddingCompressionProj.negProj_idem,sub_self]

noncomputable def Ap (a α : ℝ) (ha : 0<a) (hα : 1/2≤α) (s : ℝ) : H→L[ℝ] H :=
  NormedSpace.exp ℝ (s • Vp a α ha hα)
noncomputable def Am (a α : ℝ) (ha : 0<a) (hα : 1/2≤α) (s : ℝ) : H→L[ℝ] H :=
  NormedSpace.exp ℝ (s • Vm a α ha hα)

theorem Ap_triangular (a α : ℝ) (ha : 0<a) (hα : 1/2≤α) (s : ℝ) :
    negProj*Ap a α ha hα s*posProj=0 := by
  exact triangular_exp_smul negProj posProj _ s proj_add LogEmbeddingSmoothHS.neg_pos_zero
    (by rw [mul_assoc]; exact neg_conv_pos_zero a α ha hα)

theorem Am_triangular (a α : ℝ) (ha : 0<a) (hα : 1/2≤α) (s : ℝ) :
    posProj*Am a α ha hα s*negProj=0 := by
  exact triangular_exp_smul posProj negProj _ s (by rw [add_comm,proj_add]) pos_neg_zero
    (by rw [mul_assoc]; exact pos_conv_neg_zero a α ha hα)

theorem Ap_inverse (a α : ℝ) (ha : 0<a) (hα : 1/2≤α) (s : ℝ) :
    Ap a α ha hα s*Ap a α ha hα (-s)=1 := by
  unfold Ap
  rw [neg_smul,← NormedSpace.exp_add_of_commute (Commute.refl (s • Vp a α ha hα)).neg_right,
    add_neg_cancel,NormedSpace.exp_zero]

theorem Am_inverse (a α : ℝ) (ha : 0<a) (hα : 1/2≤α) (s : ℝ) :
    Am a α ha hα s*Am a α ha hα (-s)=1 := by
  unfold Am
  rw [neg_smul,← NormedSpace.exp_add_of_commute (Commute.refl (s • Vm a α ha hα)).neg_right,
    add_neg_cancel,NormedSpace.exp_zero]

theorem exp_split (a α : ℝ) (ha : 0<a) (hα : 1/2≤α) (s : ℝ) :
    NormedSpace.exp ℝ (s • slim α hα (U a))=Ap a α ha hα s*Am a α ha hα s := by
  rw [← split_V a α ha hα,Ap,Am]
  exact exp_smul_split _ _ s (V_commute a α ha hα)

/-- Exact Wiener–Hopf block factorization, on the actual half-line Hilbert projections. -/
theorem offLimInv_oneSided (a α : ℝ) (ha : 0<a) (hα : 1/2≤α) (s : ℝ) :
    offLimInv α hα (expSym s (U a)) =
      posProj*Ap a α ha hα s*negProj*(negProj*Ap a α ha hα (-s)*negProj) := by
  have hU := U_smooth a ha
  have hW := expSym_smooth s (U a) hU
  unfold offLimInv
  rw [offLim_adjoint α hα (expSym s (U a)) hW,actual_expLim_compression α hα (U a) hU s]
  have HE : slim α hα (expSym s (U a))=NormedSpace.exp ℝ (s • slim α hα (U a)) := by
    symm
    exact slim_exp_scaled α hα (U a) hU s
  rw [HE,exp_split a α ha hα s]
  unfold CoerciveCompression.extended
  have Hq : 1-negProj=posProj := proj_pos_eq.symm
  have HF : negProj*(Ap a α ha hα s*Am a α ha hα s)*negProj+1-negProj=
      negProj*(Ap a α ha hα s*Am a α ha hα s)*negProj+posProj := by rw [Hq.symm]; noncomm_ring
  rw [HF,← mul_assoc posProj _ negProj]
  exact block_cross negProj posProj _ _ _ _ proj_add LogEmbeddingCompressionProj.negProj_idem pos_idem
    LogEmbeddingSmoothHS.neg_pos_zero pos_neg_zero
    (Ap_triangular a α ha hα s) (Ap_triangular a α ha hα (-s))
    (Am_triangular a α ha hα s) (Am_triangular a α ha hα (-s))
    (Ap_inverse a α ha hα s) (by simpa using Ap_inverse a α ha hα (-s))
    (Am_inverse a α ha hα s) (by simpa using Am_inverse a α ha hα (-s))

#print axioms Ap_triangular
#print axioms Am_triangular
#print axioms exp_split
#print axioms offLimInv_oneSided
end OneSidedExpFactor
