import LogEmbeddingUniformExp
import HilbertOffDiagonalExact
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open Filter Set MeasureTheory NuclearTrace
open scoped Topology InnerProductSpace ENNReal
namespace LogEmbeddingNonlinearLimit
open LogEmbeddingHilbert LogEmbeddingCorrectionTrace LogEmbeddingCompressionInverse LogEmbeddingExpCorrection
open LogEmbeddingFiniteDerivative LogEmbeddingUniformExp HilbertOffDiagonalExact
open HilbertStatement GreenTraceShift GreenSmoothFunctional ReferenceSymbolAnalytic ReferenceSymbolSmooth
open HilbertSchmidtCore HilbertSchmidtNorm HilbertSchmidtAdjoint HilbertSchmidtNuclear HilbertSchmidtSums
set_option maxHeartbeats 1200000

theorem uniform_exp_lower (U : ℝ→ℝ) (hU : ContDiffOn ℝ 3 U (Icc 0 4)) :
    ∃ m : ℝ, 0<m ∧ m≤1 ∧ ∀ s∈Icc (0:ℝ) 1,∀ y∈Icc (0:ℝ) 4,m≤expSym s U y := by
  obtain ⟨M,HM⟩ := isCompact_Icc.exists_bound_of_continuousOn hU.continuousOn
  let C := max M 0
  refine ⟨Real.exp (-C),Real.exp_pos _,Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_right _ _)),?_⟩
  intro s hs y hy
  apply Real.exp_le_exp.mpr
  have H := (HM y hy).trans (le_max_left M 0)
  rw [Real.norm_eq_abs] at H
  have H1 := (abs_le.mp H).1
  have H2 := mul_le_mul_of_nonneg_left H1 hs.1
  nlinarith [mul_le_mul_of_nonneg_right hs.2 (le_max_right M 0)]

theorem deriv_uniform (α : ℝ) (ha : 1/2≤α) (U : ℝ→ℝ) (hU : ContDiffOn ℝ 3 U (Icc 0 4))
    {κ : Type} (b : HilbertBasis κ ℝ H) :
    ∃ C : ℝ, 0≤C ∧ ∀ n s, s∈Icc (0:ℝ) 1→‖deriv (finiteCorrection α ha U n) s‖≤C := by
  obtain ⟨m,hm0,hm1,hm⟩ := uniform_exp_lower U hU
  have HA := LogEmbeddingSmoothHS.offdiag_smooth_HSConv α ha U hU b
  obtain ⟨A,hA,HAu⟩ := HilbertSchmidtSums.HSConv.uniform_bound HA
  obtain ⟨B,hB,HBu⟩ := exp_offdiag_uniform α ha U hU b
  refine ⟨A*(m⁻¹*B),by positivity,?_⟩
  intro n s hs
  let W := expSym s U
  have hW := expSym_smooth s U hU
  have HB := (offInv_HSConv α ha W hW m (hm s hs) hm0 hm1 b).term n
  have Hexp := (LogEmbeddingSmoothHS.offdiag_smooth_HSConv α ha W hW b).term n
  have HA' : IsHS b (offN α ha U n) := HA.term n
  rw [(finiteCorrection_deriv α ha U hU n s b).deriv,crossTrace_eq b _ _ HA' HB,Real.norm_eq_abs]
  have hBd : hsNorm b (offNInv α ha W n) ≤m⁻¹*B := by
    unfold offNInv
    apply (hsNorm_right b _ _ (hs_adjoint b _ Hexp)).trans
    rw [hsNorm_adjoint b _ Hexp]
    exact mul_le_mul (inverseN_bound α ha W hW m (hm s hs) hm0 hm1 n)
      (HBu n s (abs_le.mpr ⟨by linarith [hs.1],hs.2⟩)) (hsNorm_nonneg _ _) (inv_nonneg.mpr hm0.le)
  exact (NuclearSeries.trace_bound (product b _ _ HA' HB)).trans
    ((product_bound b _ _ HA' HB).trans
      (mul_le_mul (HAu n) hBd (hsNorm_nonneg _ _) hA))

theorem finiteCorrection_zero (α : ℝ) (ha : 1/2≤α) (U : ℝ→ℝ) (n : ℕ) :
    finiteCorrection α ha U n 0=0 := by
  unfold finiteCorrection FiniteExpDerivative.expCompression
  rw [zero_smul,NormedSpace.exp_zero]
  have h : FiniteExpDerivative.compression (sb n) (1:Seq→L[ℝ] Seq)=1 := by
    ext i j
    change ⟪sb n i,sb n j⟫_ℝ=(1:Matrix (Fin n) (Fin n) ℝ) i j
    unfold sb
    rw [lp.inner_single_left]
    simp [lp.single_apply,Pi.single_apply,Matrix.one_apply,Fin.ext_iff]
  rw [h,Matrix.det_one,Real.log_one,zero_mul,sub_zero]

theorem nonlinear_limit (a α : ℝ) (ha : 0<a) (hα : 1/2≤α) {κ : Type} (b : HilbertBasis κ ℝ H) :
    Tendsto (fun n => finiteCorrection α hα (U a) n 1) atTop (𝓝 (Qv a)) := by
  have hU := U_smooth a ha
  obtain ⟨C,hC,HC⟩ := deriv_uniform α hα (U a) hU b
  let D := fun n s => deriv (finiteCorrection α hα (U a) n) s
  have Hderiv (n : ℕ) (s : ℝ) : HasDerivAt (finiteCorrection α hα (U a) n) (D n s) s :=
    (finiteCorrection_deriv α hα (U a) hU n s b).congr_deriv (finiteCorrection_deriv α hα (U a) hU n s b).deriv.symm
  have HMeas (n : ℕ) : Measurable (D n) := measurable_deriv _
  have HInt (n : ℕ) : IntegrableOn (D n) (Ioc (0:ℝ) 1) := by
    apply Integrable.mono' (integrableOn_const (C:=C) (s:=Ioc (0:ℝ) 1) (μ:=volume) (by simp))
      (HMeas n).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc : MeasurableSet (Ioc (0:ℝ) 1))] with t ht
    exact HC n t ⟨ht.1.le,ht.2⟩
  have HFTC (n : ℕ) : (∫ s in Ioc (0:ℝ) 1,D n s)=finiteCorrection α hα (U a) n 1 := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
    have HII : IntervalIntegrable (D n) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr (HInt n)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => Hderiv n x) HII,finiteCorrection_zero,sub_zero]
  have HD : ∀ s : ℝ,Tendsto (fun n => D n s) atTop (𝓝 (2*s*Qv a)) := by
    intro s
    rw [← cross_trace_Qv a α ha hα s b]
    exact finiteCorrection_deriv_limit α hα (U a) hU s b
  have H := tendsto_integral_of_dominated_convergence (μ:=volume.restrict (Ioc (0:ℝ) 1))
    (fun _ : ℝ => C) (fun n => (HMeas n).aestronglyMeasurable)
    (integrableOn_const (C:=C) (s:=Ioc (0:ℝ) 1) (μ:=volume) (by simp))
    (fun n => by
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc : MeasurableSet (Ioc (0:ℝ) 1))] with t ht
      exact HC n t ⟨ht.1.le,ht.2⟩)
    (Eventually.of_forall HD)
  simp_rw [HFTC] at H
  have E : (∫ s in Ioc (0:ℝ) 1,2*s*Qv a)=Qv a := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
    rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul,integral_id]
    norm_num <;> ring
  rw [E] at H
  exact H

#print axioms deriv_uniform
#print axioms nonlinear_limit
end LogEmbeddingNonlinearLimit
