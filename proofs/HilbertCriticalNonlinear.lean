import HilbertCriticalConjugation
import HilbertOffDiagonalExact
import LogEmbeddingNonlinearLimit
open Filter Set MeasureTheory Complex
open scoped Topology FourierTransform InnerProductSpace ENNReal
namespace HilbertCriticalNonlinear
open LogEmbeddingHilbert LogEmbeddingCorrectionTrace LogEmbeddingCompressionInverse LogEmbeddingExpCorrection LogEmbeddingFiniteDerivative LogEmbeddingUniformExp HilbertOffDiagonalExact HilbertStatement GreenTraceShift GreenSmoothFunctional ReferenceSymbolAnalytic ReferenceSymbolSmooth HilbertSchmidtCore HilbertSchmidtNorm HilbertSchmidtAdjoint HilbertSchmidtNuclear HilbertSchmidtSums LogEmbeddingVAll LogEmbeddingVPair LogEmbeddingVBound OneSidedConvolution LogEmbeddingHalfline LogEmbeddingFunctional HilbertCriticalConvolution HilbertCriticalSymbol HilbertCriticalConjugation LogEmbeddingNonlinearLimit NuclearTrace
open LogEmbeddingStrong HilbertOffDiagonalMoment
set_option maxHeartbeats 1500000

theorem offLim_ae_crit (α : ℝ) (hα : 1/2≤α) (f : H) :
    ⇑(offLim α hα (U 0) f)=ᵐ[volume]
      (Iio (0:ℝ)).indicator (fun t => ⟪rkLp 0 t,f⟫_ℝ) := by
  let q := posProj f
  have H1 := negProj_ae (slim α hα (U 0) q)
  have H2 := slim_v_ae_crit α hα q
  filter_upwards [H1,H2] with t ht h2
  change negProj (slim α hα (U 0) q) t=_
  rw [ht]
  by_cases h : t∈Iio (0:ℝ)
  · rw [Set.indicator_of_mem h,Set.indicator_of_mem h,h2,convV_inner,rk_inner]
    rw [real_inner_comm]
    change ⟪row 0 t,q⟫_ℝ=_
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(v_row_memLp 0 t).coeFn_toLp,posProj_ae f] with u hu hv
    change ⟪row 0 t u,q u⟫_ℝ=_
    rw [show row 0 t u=v 0 (t-u) from hu,show q u=(Ici 0).indicator f u from hv]
    unfold rk
    by_cases hs : u∈Ici (0:ℝ)
    · simp [Set.indicator_of_mem hs,mul_comm]
    · simp [Set.indicator_of_notMem hs]
  · rw [Set.indicator_of_notMem h,Set.indicator_of_notMem h]


theorem offLim_hs_exact_crit (α : ℝ) (hα : 1/2≤α) {κ : Type} (b : HilbertBasis κ ℝ H) :
    (∑' i,‖offLim α hα (U 0) (b i)‖^2)=2*Qv 0 := by
  letI := basis_countable b
  let A := offLim α hα (U 0)
  have hA : IsHS b A := (LogEmbeddingSmoothHS.offdiag_smooth_HSConv α hα (U 0) (U_smooth_zero) b).limit
  have H1 (i : κ) : Integrable (fun t : ℝ => (A (b i) t)^2) := (Lp.memLp _).integrable_sq
  have H2 : Summable (fun i : κ => ∫ t : ℝ, ‖(A (b i) t)^2‖) := by
    have E (i : κ) : (∫ t : ℝ, ‖(A (b i) t)^2‖)=‖A (b i)‖^2 := by
      rw [L2_norm_sq]
      apply integral_congr_ae
      filter_upwards with t
      exact Real.norm_of_nonneg (sq_nonneg _)
    simp_rw [E]
    exact hA
  have H3 := integral_tsum_of_summable_integral_norm H1 H2
  have HA : ∀ᵐ t : ℝ ∂volume, ∀ i : κ, A (b i) t=
      (Iio (0:ℝ)).indicator (fun t => ⟪rkLp 0 t,b i⟫_ℝ) t := by
    rw [ae_all_iff]
    exact fun i => offLim_ae_crit α hα (b i)
  have HE : (fun t : ℝ => ∑' i : κ,(A (b i) t)^2)=ᵐ[volume]
      (Iio (0:ℝ)).indicator (fun t => ‖rkLp 0 t‖^2) := by
    filter_upwards [HA] with t ht
    by_cases h : t∈Iio (0:ℝ)
    · rw [Set.indicator_of_mem h]
      calc
        _ = ∑' i, ‖⟪b i,rkLp 0 t⟫_ℝ‖^2 := by
          apply tsum_congr
          intro i
          rw [ht i,Set.indicator_of_mem h,real_inner_comm,Real.norm_eq_abs,sq_abs]
        _ = _ := (parseval_sq b (rkLp 0 t)).tsum_eq
    · rw [Set.indicator_of_notMem h]
      simp [ht,Set.indicator_of_notMem h]
  simp_rw [rk_norm_sq] at HE
  rw [← rowMoment 0,← integral_indicator measurableSet_Iio,← integral_congr_ae HE,← H3]
  simp_rw [← L2_norm_sq]
  rfl


theorem cross_trace_Qv_crit (α : ℝ) (hα : 1/2≤α) (s : ℝ)
    {κ : Type} (b : HilbertBasis κ ℝ H) :
    crossTrace b (offLim α hα (U 0)) (offLimInv α hα (expSym s (U 0)))=2*s*Qv 0 := by
  rw [cross_trace_linear_crit α hα s b]
  unfold crossTrace
  simp only [ContinuousLinearMap.adjoint_adjoint,real_inner_self_eq_norm_sq]
  rw [offLim_hs_exact_crit α hα b]
  ring


theorem nonlinear_limit_crit (α : ℝ) (hα : 1/2≤α) {κ : Type} (b : HilbertBasis κ ℝ H) :
    Tendsto (fun n => finiteCorrection α hα (U 0) n 1) atTop (𝓝 (Qv 0)) := by
  have hU := U_smooth_zero
  obtain ⟨C,hC,HC⟩ := deriv_uniform α hα (U 0) hU b
  let D := fun n s => deriv (finiteCorrection α hα (U 0) n) s
  have Hderiv (n : ℕ) (s : ℝ) : HasDerivAt (finiteCorrection α hα (U 0) n) (D n s) s :=
    (finiteCorrection_deriv α hα (U 0) hU n s b).congr_deriv (finiteCorrection_deriv α hα (U 0) hU n s b).deriv.symm
  have HMeas (n : ℕ) : Measurable (D n) := measurable_deriv _
  have HInt (n : ℕ) : IntegrableOn (D n) (Ioc (0:ℝ) 1) := by
    apply Integrable.mono' (integrableOn_const (C:=C) (s:=Ioc (0:ℝ) 1) (μ:=volume) (by simp))
      (HMeas n).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc : MeasurableSet (Ioc (0:ℝ) 1))] with t ht
    exact HC n t ⟨ht.1.le,ht.2⟩
  have HFTC (n : ℕ) : (∫ s in Ioc (0:ℝ) 1,D n s)=finiteCorrection α hα (U 0) n 1 := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
    have HII : IntervalIntegrable (D n) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr (HInt n)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => Hderiv n x) HII,finiteCorrection_zero,sub_zero]
  have HD : ∀ s : ℝ,Tendsto (fun n => D n s) atTop (𝓝 (2*s*Qv 0)) := by
    intro s
    rw [← cross_trace_Qv_crit α hα s b]
    exact finiteCorrection_deriv_limit α hα (U 0) hU s b
  have H := tendsto_integral_of_dominated_convergence (μ:=volume.restrict (Ioc (0:ℝ) 1))
    (fun _ : ℝ => C) (fun n => (HMeas n).aestronglyMeasurable)
    (integrableOn_const (C:=C) (s:=Ioc (0:ℝ) 1) (μ:=volume) (by simp))
    (fun n => by
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc : MeasurableSet (Ioc (0:ℝ) 1))] with t ht
      exact HC n t ⟨ht.1.le,ht.2⟩)
    (Eventually.of_forall HD)
  simp_rw [HFTC] at H
  have E : (∫ s in Ioc (0:ℝ) 1,2*s*Qv 0)=Qv 0 := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
    rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul,integral_id]
    norm_num <;> ring
  rw [E] at H
  exact H

#print axioms offLim_ae_crit
#print axioms offLim_hs_exact_crit
#print axioms cross_trace_Qv_crit
#print axioms nonlinear_limit_crit
end HilbertCriticalNonlinear
