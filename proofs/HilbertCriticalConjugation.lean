import HilbertCriticalExpFactor
import LogEmbeddingLimitConjugation
open Filter Set MeasureTheory Complex
open scoped Topology FourierTransform InnerProductSpace ENNReal
namespace HilbertCriticalConjugation
open OneSidedOperators OneSidedAlgebra OneSidedExpFactor TriangularConjugation NuclearExpCommutator LogEmbeddingHilbert LogEmbeddingFunctional LogEmbeddingHalfline LogEmbeddingCorrectionTrace LogEmbeddingExpCorrection ReferenceSymbolAnalytic ReferenceSymbolSmooth LogEmbeddingCompressionProj HilbertSchmidtNuclear HilbertSchmidtConvergence HilbertCriticalSymbol HilbertCriticalOneSided HilbertCriticalOneSidedAlgebra HilbertCriticalExpFactor NuclearTrace
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 300000
local instance : Nontrivial H := ⟨⟨e 0 0,0,by
  intro H'
  have HH := (e_orthonormal 0).1 0
  rw [H',norm_zero] at HH
  norm_num at HH⟩⟩
theorem offLim_vm_crit (α : ℝ) (hα : 1/2≤α) :
    offLim α hα (U 0)=negProj*Vm_crit α hα*posProj := by
  unfold offLim
  rw [← split_V_crit α hα,add_mul,mul_add,neg_conv_pos_zero_crit α hα,zero_add,mul_assoc]


theorem offLim_adjoint_vp_crit (α : ℝ) (hα : 1/2≤α) :
    (offLim α hα (U 0)).adjoint=posProj*Vp_crit α hα*negProj := by
  rw [offLim_adjoint α hα (U 0) (U_smooth_zero),← split_V_crit α hα,add_mul,mul_add,pos_conv_neg_zero_crit α hα,add_zero,mul_assoc]


noncomputable def X_crit (α : ℝ) (hα : 1/2≤α) : H→L[ℝ] H :=
  negProj*Vp_crit α hα*negProj

noncomputable def Y_crit (α : ℝ) (hα : 1/2≤α) : H→L[ℝ] H :=
  negProj*Vm_crit α hα*negProj


theorem cross_K_crit (α : ℝ) (hα : 1/2≤α) :
    X_crit α hα*Y_crit α hα-Y_crit α hα*X_crit α hα=
      offLim α hα (U 0)*(offLim α hα (U 0)).adjoint := by
  unfold X_crit Y_crit
  rw [offLim_adjoint_vp_crit α hα,offLim_vm_crit α hα]
  exact cross_commutator negProj posProj _ _ proj_add negProj_idem
    (by rw [mul_assoc]; exact neg_conv_pos_zero_crit α hα)
    (by rw [mul_assoc]; exact pos_conv_neg_zero_crit α hα) (V_commute_crit α hα)


theorem X_exp_crit (α : ℝ) (hα : 1/2≤α) (s : ℝ) :
    NormedSpace.exp ℝ (s • X_crit α hα)=negProj*Ap_crit α hα s*negProj+posProj := by
  unfold X_crit Ap_crit
  exact compress_exp negProj posProj _ proj_add negProj_idem
    (by rw [mul_assoc]; exact neg_conv_pos_zero_crit α hα) s


theorem cross_conjugation_exact_crit (α : ℝ) (hα : 1/2≤α) (s : ℝ) :
    offLim α hα (U 0)*offLimInv α hα (expSym s (U 0))=
      NormedSpace.exp ℝ (s • X_crit α hα)*Y_crit α hα*
        NormedSpace.exp ℝ ((-s) • X_crit α hα)-Y_crit α hα := by
  rw [offLim_vm_crit α hα,offLimInv_oneSided_crit α hα s,X_exp_crit α hα s,X_exp_crit α hα (-s)]
  unfold Y_crit
  have hComm : Commute (Vm_crit α hα) (Ap_crit α hα s) :=
    ((V_commute_crit α hα).symm.smul_right s).exp_right (𝕂:=ℝ)
  exact cross_conjugation negProj posProj _ _ _ proj_add negProj_idem pos_idem
    LogEmbeddingSmoothHS.neg_pos_zero pos_neg_zero
    (by rw [mul_assoc]; exact pos_conv_neg_zero_crit α hα)
    (Ap_triangular_crit α hα s) (Ap_inverse_crit α hα s) hComm


theorem cross_trace_linear_crit (α : ℝ) (hα : 1/2≤α) (s : ℝ)
    {κ : Type} (d : HilbertBasis κ ℝ H) :
    crossTrace d (offLim α hα (U 0)) (offLimInv α hα (expSym s (U 0)))=
      s*crossTrace d (offLim α hα (U 0)) (offLim α hα (U 0)).adjoint := by
  let A := offLim α hα (U 0)
  let B := offLimInv α hα (expSym s (U 0))
  have hU := U_smooth_zero
  have hA : HilbertSchmidtCore.IsHS d A := (LogEmbeddingSmoothHS.offdiag_smooth_HSConv α hα (U 0) hU d).limit
  have hA' := HilbertSchmidtAdjoint.hs_adjoint d A hA
  obtain ⟨m,hm0,hm1,hm⟩ := expSym_lower s (U 0) hU
  have hB : HilbertSchmidtCore.IsHS d B :=
    (offInv_HSConv α hα (expSym s (U 0)) (expSym_smooth s (U 0) hU) m hm hm0 hm1 d).limit
  let S := product d A A.adjoint hA hA'
  let T := product d A B hA hB
  have hS : S.op=X_crit α hα*Y_crit α hα-Y_crit α hα*X_crit α hα := by
    rw [product_op, cross_K_crit]
  obtain ⟨N,hN,htrace⟩ := conjugation_trace S (X_crit α hα) (Y_crit α hα) s hS d
  have hT : T.op=N.op := by
    rw [product_op,hN]
    exact cross_conjugation_exact_crit α hα s
  have HT : T.trace=N.trace := by
    rw [T.trace_eq_diagonal_general d,N.trace_eq_diagonal_general d,hT]
  change T.trace=s*S.trace
  rw [HT,htrace]

#print axioms offLim_vm_crit
#print axioms offLim_adjoint_vp_crit
#print axioms cross_K_crit
#print axioms X_exp_crit
#print axioms cross_conjugation_exact_crit
#print axioms cross_trace_linear_crit
end HilbertCriticalConjugation
