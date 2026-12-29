import HilbertBelowConjugation
import HilbertBelowOffDiagonalExact
import LogEmbeddingNonlinearLimit
open Filter Set MeasureTheory Complex
open scoped Topology FourierTransform InnerProductSpace ENNReal
namespace HilbertBelowNonlinear
open LogEmbeddingHilbert LogEmbeddingCorrectionTrace LogEmbeddingCompressionInverse LogEmbeddingExpCorrection LogEmbeddingFiniteDerivative LogEmbeddingUniformExp HilbertBelowOffDiagonalExact HilbertBelowOffDiagonalMoment GreenTraceShift GreenSmoothFunctional HilbertSchmidtCore HilbertSchmidtNorm HilbertSchmidtAdjoint HilbertSchmidtNuclear HilbertSchmidtSums LogEmbeddingHalfline LogEmbeddingFunctional HilbertBelowSymbol HilbertBelowSymbolDerivative HilbertBelowConjugation LogEmbeddingNonlinearLimit NuclearTrace LogEmbeddingStrong
set_option maxHeartbeats 1500000
theorem cross_trace_Qv_below (a:ℝ) (ha:0<a) (ha1:a<1) (α : ℝ) (hα : 1/2≤α) (s : ℝ)
    {κ : Type} (b : HilbertBasis κ ℝ H) :
    crossTrace b (offLim α hα (U (Real.cos (Real.pi*a)))) (offLimInv α hα (expSym s (U (Real.cos (Real.pi*a)))))=2*s*Qw a := by
  rw [cross_trace_linear_below a ha ha1 α hα s b]
  unfold crossTrace
  simp only [ContinuousLinearMap.adjoint_adjoint,real_inner_self_eq_norm_sq]
  rw [HilbertBelowOffDiagonalExact.offLim_hs_exact a α ha ha1 hα b]
  ring


theorem nonlinear_limit_below (a:ℝ) (ha:0<a) (ha1:a<1) (α : ℝ) (hα : 1/2≤α) {κ : Type} (b : HilbertBasis κ ℝ H) :
    Tendsto (fun n => finiteCorrection α hα (U (Real.cos (Real.pi*a))) n 1) atTop (𝓝 (Qw a)) := by
  have hU := (U_smooth _ (cos_pi_lt_one a ha ha1))
  obtain ⟨C,hC,HC⟩ := deriv_uniform α hα (U (Real.cos (Real.pi*a))) hU b
  let D := fun n s => deriv (finiteCorrection α hα (U (Real.cos (Real.pi*a))) n) s
  have Hderiv (n : ℕ) (s : ℝ) : HasDerivAt (finiteCorrection α hα (U (Real.cos (Real.pi*a))) n) (D n s) s :=
    (finiteCorrection_deriv α hα (U (Real.cos (Real.pi*a))) hU n s b).congr_deriv (finiteCorrection_deriv α hα (U (Real.cos (Real.pi*a))) hU n s b).deriv.symm
  have HMeas (n : ℕ) : Measurable (D n) := measurable_deriv _
  have HInt (n : ℕ) : IntegrableOn (D n) (Ioc (0:ℝ) 1) := by
    apply Integrable.mono' (integrableOn_const (C:=C) (s:=Ioc (0:ℝ) 1) (μ:=volume) (by simp))
      (HMeas n).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc : MeasurableSet (Ioc (0:ℝ) 1))] with t ht
    exact HC n t ⟨ht.1.le,ht.2⟩
  have HFTC (n : ℕ) : (∫ s in Ioc (0:ℝ) 1,D n s)=finiteCorrection α hα (U (Real.cos (Real.pi*a))) n 1 := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
    have HII : IntervalIntegrable (D n) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr (HInt n)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => Hderiv n x) HII,finiteCorrection_zero,sub_zero]
  have HD : ∀ s : ℝ,Tendsto (fun n => D n s) atTop (𝓝 (2*s*Qw a)) := by
    intro s
    rw [← cross_trace_Qv_below a ha ha1 α hα s b]
    exact finiteCorrection_deriv_limit α hα (U (Real.cos (Real.pi*a))) hU s b
  have H := tendsto_integral_of_dominated_convergence (μ:=volume.restrict (Ioc (0:ℝ) 1))
    (fun _ : ℝ => C) (fun n => (HMeas n).aestronglyMeasurable)
    (integrableOn_const (C:=C) (s:=Ioc (0:ℝ) 1) (μ:=volume) (by simp))
    (fun n => by
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc : MeasurableSet (Ioc (0:ℝ) 1))] with t ht
      exact HC n t ⟨ht.1.le,ht.2⟩)
    (Eventually.of_forall HD)
  simp_rw [HFTC] at H
  have E : (∫ s in Ioc (0:ℝ) 1,2*s*Qw a)=Qw a := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
    rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul,integral_id]
    norm_num <;> ring
  rw [E] at H
  exact H

#print axioms cross_trace_Qv_below
#print axioms nonlinear_limit_below
end HilbertBelowNonlinear
