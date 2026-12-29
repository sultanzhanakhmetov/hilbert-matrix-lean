import OneSidedExpFactor
import TriangularConjugation
import NuclearExpCommutator

open Filter Set MeasureTheory NuclearTrace
open scoped Topology InnerProductSpace ENNReal
namespace LogEmbeddingLimitConjugation
open OneSidedOperators OneSidedAlgebra OneSidedExpFactor TriangularConjugation NuclearExpCommutator
open LogEmbeddingHilbert LogEmbeddingFunctional LogEmbeddingHalfline LogEmbeddingCorrectionTrace
open LogEmbeddingExpCorrection ReferenceSymbolAnalytic ReferenceSymbolSmooth LogEmbeddingCompressionProj
open HilbertSchmidtNuclear HilbertSchmidtConvergence
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 300000
local instance : Nontrivial H := ⟨⟨e 0 0,0,by
  intro H'
  have HH := (e_orthonormal 0).1 0
  rw [H',norm_zero] at HH
  norm_num at HH⟩⟩

theorem offLim_vm (a α : ℝ) (ha : 0<a) (hα : 1/2≤α) :
    offLim α hα (U a)=negProj*Vm a α ha hα*posProj := by
  unfold offLim
  rw [← split_V a α ha hα,add_mul,mul_add,neg_conv_pos_zero a α ha hα,zero_add,mul_assoc]

theorem offLim_adjoint_vp (a α : ℝ) (ha : 0<a) (hα : 1/2≤α) :
    (offLim α hα (U a)).adjoint=posProj*Vp a α ha hα*negProj := by
  rw [offLim_adjoint α hα (U a) (U_smooth a ha),← split_V a α ha hα,add_mul,mul_add,pos_conv_neg_zero a α ha hα,add_zero,mul_assoc]

noncomputable def X (a α : ℝ) (ha : 0<a) (hα : 1/2≤α) : H→L[ℝ] H :=
  negProj*Vp a α ha hα*negProj
noncomputable def Y (a α : ℝ) (ha : 0<a) (hα : 1/2≤α) : H→L[ℝ] H :=
  negProj*Vm a α ha hα*negProj

theorem cross_K (a α : ℝ) (ha : 0<a) (hα : 1/2≤α) :
    X a α ha hα*Y a α ha hα-Y a α ha hα*X a α ha hα=
      offLim α hα (U a)*(offLim α hα (U a)).adjoint := by
  unfold X Y
  rw [offLim_adjoint_vp a α ha hα,offLim_vm a α ha hα]
  exact cross_commutator negProj posProj _ _ proj_add negProj_idem
    (by rw [mul_assoc]; exact neg_conv_pos_zero a α ha hα)
    (by rw [mul_assoc]; exact pos_conv_neg_zero a α ha hα) (V_commute a α ha hα)

theorem X_exp (a α : ℝ) (ha : 0<a) (hα : 1/2≤α) (s : ℝ) :
    NormedSpace.exp ℝ (s • X a α ha hα)=negProj*Ap a α ha hα s*negProj+posProj := by
  unfold X Ap
  exact compress_exp negProj posProj _ proj_add negProj_idem
    (by rw [mul_assoc]; exact neg_conv_pos_zero a α ha hα) s

theorem cross_conjugation_exact (a α : ℝ) (ha : 0<a) (hα : 1/2≤α) (s : ℝ) :
    offLim α hα (U a)*offLimInv α hα (expSym s (U a))=
      NormedSpace.exp ℝ (s • X a α ha hα)*Y a α ha hα*
        NormedSpace.exp ℝ ((-s) • X a α ha hα)-Y a α ha hα := by
  rw [offLim_vm a α ha hα,offLimInv_oneSided a α ha hα s,X_exp a α ha hα s,X_exp a α ha hα (-s)]
  unfold Y
  have hComm : Commute (Vm a α ha hα) (Ap a α ha hα s) :=
    ((V_commute a α ha hα).symm.smul_right s).exp_right (𝕂:=ℝ)
  exact cross_conjugation negProj posProj _ _ _ proj_add negProj_idem pos_idem
    LogEmbeddingSmoothHS.neg_pos_zero pos_neg_zero
    (by rw [mul_assoc]; exact pos_conv_neg_zero a α ha hα)
    (Ap_triangular a α ha hα s) (Ap_inverse a α ha hα s) hComm

/-- The nonlinear correction trace is exactly linear in s. The only
remaining scalar quantity is the Hilbert–Schmidt square of the off block.
This avoids introducing convolution exponential measures. -/
theorem cross_trace_linear (a α : ℝ) (ha : 0<a) (hα : 1/2≤α) (s : ℝ)
    {κ : Type} (d : HilbertBasis κ ℝ H) :
    crossTrace d (offLim α hα (U a)) (offLimInv α hα (expSym s (U a)))=
      s*crossTrace d (offLim α hα (U a)) (offLim α hα (U a)).adjoint := by
  let A := offLim α hα (U a)
  let B := offLimInv α hα (expSym s (U a))
  have hU := U_smooth a ha
  have hA : HilbertSchmidtCore.IsHS d A := (LogEmbeddingSmoothHS.offdiag_smooth_HSConv α hα (U a) hU d).limit
  have hA' := HilbertSchmidtAdjoint.hs_adjoint d A hA
  obtain ⟨m,hm0,hm1,hm⟩ := expSym_lower s (U a) hU
  have hB : HilbertSchmidtCore.IsHS d B :=
    (offInv_HSConv α hα (expSym s (U a)) (expSym_smooth s (U a) hU) m hm hm0 hm1 d).limit
  let S := product d A A.adjoint hA hA'
  let T := product d A B hA hB
  have hS : S.op=X a α ha hα*Y a α ha hα-Y a α ha hα*X a α ha hα := by
    rw [product_op, cross_K]
  obtain ⟨N,hN,htrace⟩ := conjugation_trace S (X a α ha hα) (Y a α ha hα) s hS d
  have hT : T.op=N.op := by
    rw [product_op,hN]
    exact cross_conjugation_exact a α ha hα s
  have HT : T.trace=N.trace := by
    rw [T.trace_eq_diagonal_general d,N.trace_eq_diagonal_general d,hT]
  change T.trace=s*S.trace
  rw [HT,htrace]

#print axioms cross_K
#print axioms cross_conjugation_exact
#print axioms cross_trace_linear
end LogEmbeddingLimitConjugation
