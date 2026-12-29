import HilbertBelowExpFactor
import LogEmbeddingLimitConjugation
open Filter Set MeasureTheory Complex
open scoped Topology FourierTransform InnerProductSpace ENNReal
namespace HilbertBelowConjugation
open OneSidedOperators OneSidedAlgebra OneSidedExpFactor TriangularConjugation NuclearExpCommutator LogEmbeddingHilbert LogEmbeddingFunctional LogEmbeddingHalfline LogEmbeddingCorrectionTrace LogEmbeddingExpCorrection HilbertBelowSymbol HilbertBelowSymbolDerivative LogEmbeddingCompressionProj HilbertSchmidtNuclear HilbertSchmidtConvergence HilbertBelowSymbol HilbertBelowSymbolDerivative HilbertBelowOneSided HilbertBelowOneSidedAlgebra HilbertBelowExpFactor NuclearTrace
open HilbertBelowKernel HilbertBelowDominated
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 300000
local instance : Nontrivial H := ⟨⟨e 0 0,0,by
  intro H'
  have HH := (e_orthonormal 0).1 0
  rw [H',norm_zero] at HH
  norm_num at HH⟩⟩
theorem offLim_vm_below (a:ℝ) (ha:0<a) (ha1:a<1) (α : ℝ) (hα : 1/2≤α) :
    offLim α hα (U (Real.cos (Real.pi*a)))=negProj*Vm_below a ha ha1 α hα*posProj := by
  unfold offLim
  rw [← split_V_below a ha ha1 α hα,add_mul,mul_add,neg_conv_pos_zero_below a ha ha1 α hα,zero_add,mul_assoc]


theorem offLim_adjoint_vp_below (a:ℝ) (ha:0<a) (ha1:a<1) (α : ℝ) (hα : 1/2≤α) :
    (offLim α hα (U (Real.cos (Real.pi*a)))).adjoint=posProj*Vp_below a ha ha1 α hα*negProj := by
  rw [offLim_adjoint α hα (U (Real.cos (Real.pi*a))) ((U_smooth _ (cos_pi_lt_one a ha ha1))),← split_V_below a ha ha1 α hα,add_mul,mul_add,pos_conv_neg_zero_below a ha ha1 α hα,add_zero,mul_assoc]


noncomputable def X_below (a:ℝ) (ha:0<a) (ha1:a<1) (α : ℝ) (hα : 1/2≤α) : H→L[ℝ] H :=
  negProj*Vp_below a ha ha1 α hα*negProj

noncomputable def Y_below (a:ℝ) (ha:0<a) (ha1:a<1) (α : ℝ) (hα : 1/2≤α) : H→L[ℝ] H :=
  negProj*Vm_below a ha ha1 α hα*negProj


theorem cross_K_below (a:ℝ) (ha:0<a) (ha1:a<1) (α : ℝ) (hα : 1/2≤α) :
    X_below a ha ha1 α hα*Y_below a ha ha1 α hα-Y_below a ha ha1 α hα*X_below a ha ha1 α hα=
      offLim α hα (U (Real.cos (Real.pi*a)))*(offLim α hα (U (Real.cos (Real.pi*a)))).adjoint := by
  unfold X_below Y_below
  rw [offLim_adjoint_vp_below a ha ha1 α hα,offLim_vm_below a ha ha1 α hα]
  exact cross_commutator negProj posProj _ _ proj_add negProj_idem
    (by rw [mul_assoc]; exact neg_conv_pos_zero_below a ha ha1 α hα)
    (by rw [mul_assoc]; exact pos_conv_neg_zero_below a ha ha1 α hα) (V_commute_below a ha ha1 α hα)


theorem X_exp_below (a:ℝ) (ha:0<a) (ha1:a<1) (α : ℝ) (hα : 1/2≤α) (s : ℝ) :
    NormedSpace.exp ℝ (s • X_below a ha ha1 α hα)=negProj*Ap_below a ha ha1 α hα s*negProj+posProj := by
  unfold X_below Ap_below
  exact compress_exp negProj posProj _ proj_add negProj_idem
    (by rw [mul_assoc]; exact neg_conv_pos_zero_below a ha ha1 α hα) s


theorem cross_conjugation_exact_below (a:ℝ) (ha:0<a) (ha1:a<1) (α : ℝ) (hα : 1/2≤α) (s : ℝ) :
    offLim α hα (U (Real.cos (Real.pi*a)))*offLimInv α hα (expSym s (U (Real.cos (Real.pi*a))))=
      NormedSpace.exp ℝ (s • X_below a ha ha1 α hα)*Y_below a ha ha1 α hα*
        NormedSpace.exp ℝ ((-s) • X_below a ha ha1 α hα)-Y_below a ha ha1 α hα := by
  rw [offLim_vm_below a ha ha1 α hα,offLimInv_oneSided_below a ha ha1 α hα s,X_exp_below a ha ha1 α hα s,X_exp_below a ha ha1 α hα (-s)]
  unfold Y_below
  have hComm : Commute (Vm_below a ha ha1 α hα) (Ap_below a ha ha1 α hα s) :=
    ((V_commute_below a ha ha1 α hα).symm.smul_right s).exp_right (𝕂:=ℝ)
  exact cross_conjugation negProj posProj _ _ _ proj_add negProj_idem pos_idem
    LogEmbeddingSmoothHS.neg_pos_zero pos_neg_zero
    (by rw [mul_assoc]; exact pos_conv_neg_zero_below a ha ha1 α hα)
    (Ap_triangular_below a ha ha1 α hα s) (Ap_inverse_below a ha ha1 α hα s) hComm


theorem cross_trace_linear_below (a:ℝ) (ha:0<a) (ha1:a<1) (α : ℝ) (hα : 1/2≤α) (s : ℝ)
    {κ : Type} (d : HilbertBasis κ ℝ H) :
    crossTrace d (offLim α hα (U (Real.cos (Real.pi*a)))) (offLimInv α hα (expSym s (U (Real.cos (Real.pi*a)))))=
      s*crossTrace d (offLim α hα (U (Real.cos (Real.pi*a)))) (offLim α hα (U (Real.cos (Real.pi*a)))).adjoint := by
  let A := offLim α hα (U (Real.cos (Real.pi*a)))
  let B := offLimInv α hα (expSym s (U (Real.cos (Real.pi*a))))
  have hU := (U_smooth _ (cos_pi_lt_one a ha ha1))
  have hA : HilbertSchmidtCore.IsHS d A := (LogEmbeddingSmoothHS.offdiag_smooth_HSConv α hα (U (Real.cos (Real.pi*a))) hU d).limit
  have hA' := HilbertSchmidtAdjoint.hs_adjoint d A hA
  obtain ⟨m,hm0,hm1,hm⟩ := expSym_lower s (U (Real.cos (Real.pi*a))) hU
  have hB : HilbertSchmidtCore.IsHS d B :=
    (offInv_HSConv α hα (expSym s (U (Real.cos (Real.pi*a)))) (expSym_smooth s (U (Real.cos (Real.pi*a))) hU) m hm hm0 hm1 d).limit
  let S := product d A A.adjoint hA hA'
  let T := product d A B hA hB
  have hS : S.op=X_below a ha ha1 α hα*Y_below a ha ha1 α hα-Y_below a ha ha1 α hα*X_below a ha ha1 α hα := by
    rw [product_op, cross_K_below]
  obtain ⟨N,hN,htrace⟩ := conjugation_trace S (X_below a ha ha1 α hα) (Y_below a ha ha1 α hα) s hS d
  have hT : T.op=N.op := by
    rw [product_op,hN]
    exact cross_conjugation_exact_below a ha ha1 α hα s
  have HT : T.trace=N.trace := by
    rw [T.trace_eq_diagonal_general d,N.trace_eq_diagonal_general d,hT]
  change T.trace=s*S.trace
  rw [HT,htrace]

#print axioms offLim_vm_below
#print axioms offLim_adjoint_vp_below
#print axioms cross_K_below
#print axioms X_exp_below
#print axioms cross_conjugation_exact_below
#print axioms cross_trace_linear_below
end HilbertBelowConjugation
