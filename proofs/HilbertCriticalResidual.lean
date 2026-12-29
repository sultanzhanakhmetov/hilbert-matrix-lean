import HilbertCriticalCoercivity
import HilbertCriticalPositiveLimit
import HilbertPointwiseSeries
open Filter Set Complex MeasureTheory Finset
open scoped Topology ENNReal ComplexConjugate InnerProductSpace
namespace HilbertCriticalResidual
open DualHahnCore DualHahnOrthogonality DualHahnHilbertBasis GreenTraceShift InfiniteGreenSpectral ProjectedGramFactor ProjectedHilbertFactor ProjectedTailEquation ProjectedTailCompression HilbertReciprocalCoercivity HilbertActualTailOperator HilbertTailCompression HilbertTailCoordinates HilbertTailPivot GreenSmoothFunctional ReferenceSymbolAnalytic PositiveDeterminantAsymptotic CoerciveCompression PositiveHilbertFactor HilbertResidualSpectral HilbertNormalizedSeries HilbertPointwiseSeries HilbertSpectralAE HilbertTailFinal HilbertSpectralInput HilbertWeightedEvaluationSeries HilbertCriticalCoercivity HilbertCriticalPositiveLimit
set_option maxHeartbeats 1500000
theorem mY_ae_crit (α : ℝ)  (hα:1/2≤α) (x:Seq) :
    ⇑((hilbertBasis α hα).repr.symm (full 0 α hα x))=ᵐ[spectralY α]
    fun y=>mY 0 y*((hilbertBasis α hα).repr.symm x) y := by
  rw [full_smooth_crit α hα]
  filter_upwards [smoothOp_spectral α hα (m 0) (m_smooth_crit) x,spectral_nonneg α] with y hy hn
  rw [hy]
  have H:m 0 (R y)=mY 0 y:=by unfold m mY;rw [Real.exp_neg,exp_U_R_crit y hn]
  rw [H]


theorem actual_residual_tail_crit (α : ℝ)  (hα:1/2≤α) (n:ℕ) :
    residualSeq 0 α hα n=shift n (Ring.inverse (Ktail 0 α hα n) ((shift n).adjoint (greenOp α hα e0))) := by
  let x:=residualSeq 0 α hα n
  let s:=greenOp α hα e0
  have HX: (hilbertBasis α hα).repr.symm x=residualH 0 α hα n := by unfold x residualSeq;simp
  have HE : ⇑((hilbertBasis α hα).repr.symm (full 0 α hα x))=ᵐ[spectralY α]
      fun y=> E y-polyB α (projectionCoeffs α 0 n) y := by
    filter_upwards [mY_ae_crit α hα x,(residual_mem 0 α hα n).coeFn_toLp] with y hy hz
    rw [hy,HX]
    change residualH 0 α hα n y=residual 0 α n y at hz
    rw [hz]
    unfold HilbertResidualSpectral.residual mY
    rw [← mul_assoc,inv_mul_cancel₀ (show hY 0 y≠0 from (hX_pos 0 _).ne'),one_mul]
  have Htail (i:ℕ) (hi:n ≤ i) : full 0 α hα x i=s i := by
    rw [← (hilbertBasis α hα).repr.apply_symm_apply (full 0 α hα x),repr_integral α hα _ _ HE]
    rw [← (hilbertBasis α hα).repr.apply_symm_apply s,repr_integral α hα _ _ (green_source_ae α hα) i]
    simp_rw [mul_sub]
    have Hpoly := polyB_high_inner α hα n (projectionCoeffs α 0 n) i hi
    rw [integral_sub, Hpoly,sub_zero]
    · exact q_product_sq_integrable α hα E E_measurable (E_sq_integrable α hα) i
    · exact q_product_sq_integrable α hα _ (polyB_continuous α _).measurable (polyB_sq_integrable α hα _) i
  obtain ⟨c,hc,_,Hc,_⟩:=common_coercivity_crit α hα
  exact shift_tail_solve n _ x s (residual_prefix_zero 0 α hα n) Htail (coercive_unit _ c hc (Hc n))


theorem normalized_shift_crit (α : ℝ)  (hα:1/2≤α) (n:ℕ) :
    shift n (Ring.inverse (Ktail 0 α hα n) (source α hα n)) =
      Real.sqrt (anchor α n) • residualSeq 0 α hα n := by
  unfold source
  rw [map_smul,map_smul,actual_residual_tail_crit α hα n]


theorem normalized_basis_crit (α : ℝ)  (hα:1/2≤α) (n:ℕ) :
    (hilbertBasis α hα).repr.symm (shift n (Ring.inverse (Ktail 0 α hα n) (source α hα n))) =
      Real.sqrt (anchor α n) • residualH 0 α hα n := by
  rw [normalized_shift_crit α hα n,map_smul]
  simp [residualSeq]


theorem normalized_ae_crit (α : ℝ)  (hα:1/2≤α) (n:ℕ) :
    ⇑((hilbertBasis α hα).repr.symm (shift n (Ring.inverse (Ktail 0 α hα n) (source α hα n)))) =ᵐ[spectralY α]
    (fun y=>Real.sqrt (anchor α n)*residual 0 α n y) := by
  rw [normalized_basis_crit α hα n]
  filter_upwards [Lp.coeFn_smul (Real.sqrt (anchor α n)) (residualH 0 α hα n),(residual_mem 0 α hα n).coeFn_toLp] with y h1 h2
  rw [h1,Pi.smul_apply,smul_eq_mul]
  exact congrArg (fun r:ℝ=>Real.sqrt (anchor α n)*r) h2



theorem tail_series_ae_crit (α : ℝ)  (hα:1/2≤α) (n:ℕ) (hN:1≤anchor α n) :
    let x:=Ring.inverse (Ktail 0 α hα n) (source α hα n)
    ∃ ns:ℕ→ℕ,StrictMono ns ∧
      ∀ᵐ z ∂volume.restrict (Ioi (0:ℝ)),
        Tendsto (fun k:ℕ=>∑ j∈range (ns k),x j*DualHahnCore.q α (z^2) (n+j)) atTop
          (𝓝 (Real.sqrt (anchor α n)*residual 0 α n (z^2))) := by
  dsimp only
  let x:=Ring.inverse (Ktail 0 α hα n) (source α hα n)
  obtain ⟨ns,hns,Hsub⟩:=basis_subsequence α hα n x
  have Hrep := normalized_ae_crit α hα n
  change ∀ᵐ y ∂spectralY α, ((hilbertBasis α hα).repr.symm (shift n x)) y =
    Real.sqrt (anchor α n)*residual 0 α n y at Hrep
  have HB : ∀ᵐ y ∂spectralY α, Tendsto (fun k:ℕ=>∑ j∈range (ns k),x j*q α y (n+j)) atTop
      (𝓝 (Real.sqrt (anchor α n)*residual 0 α n y)) := by
    filter_upwards [Hsub,Hrep] with y hsub hrep
    rw [← hrep]
    exact hsub
  exact ⟨ns,hns,spectral_ae_to_x α hα _ HB⟩

#print axioms mY_ae_crit
#print axioms actual_residual_tail_crit
#print axioms normalized_shift_crit
#print axioms normalized_basis_crit
#print axioms normalized_ae_crit
#print axioms tail_series_ae_crit
end HilbertCriticalResidual
