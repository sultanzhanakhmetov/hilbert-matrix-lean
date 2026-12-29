import ProjectedTailCompression
import HilbertTailCoordinates
import PositiveDeterminantAsymptotic
import HilbertActualInverseWeight
open Filter Set MeasureTheory Matrix
open scoped Topology InnerProductSpace ENNReal
namespace HilbertResidualSpectral
open DualHahnCore DualHahnOrthogonality DualHahnHilbertBasis GreenTraceShift InfiniteGreenSpectral
  ProjectedGramFactor ProjectedHilbertFactor ProjectedTailEquation ProjectedTailCompression
  HilbertReciprocalCoercivity HilbertActualTailOperator HilbertTailCompression HilbertTailCoordinates
  HilbertTailPivot GreenSmoothFunctional ReferenceSymbolAnalytic PositiveDeterminantAsymptotic
  CoerciveCompression PositiveHilbertFactor
set_option maxHeartbeats 1500000

noncomputable def residual (a α:ℝ) (n:ℕ) (y:ℝ) :=
  hY a y*(E y-polyB α (projectionCoeffs α a n) y)

theorem residual_mem (a α:ℝ) (hα:1/2≤α) (n:ℕ) : MemLp (residual a α n) 2 (spectralY α) := by
  obtain ⟨_,hm,hi,_⟩:=weighted_residual_tail α a hα n
  exact (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hi

noncomputable def residualH (a α:ℝ) (hα:1/2≤α) (n:ℕ):SpectralSpace α :=
  (residual_mem a α hα n).toLp (residual a α n)

noncomputable def residualSeq (a α:ℝ) (hα:1/2≤α) (n:ℕ):Seq :=
  (hilbertBasis α hα).repr (residualH a α hα n)

theorem repr_integral (α:ℝ) (hα:1/2≤α) (u:SpectralSpace α) (f:ℝ→ℝ)
    (hf:⇑u=ᵐ[spectralY α] f) (j:ℕ) :
    (hilbertBasis α hα).repr u j=∫ y,q α y j*f y ∂spectralY α := by
  rw [HilbertBasis.repr_apply_apply,hilbertBasis_apply,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [qVec_ae α hα j,hf] with y hy hz
  rw [hy,hz,RCLike.inner_apply']
  simp

theorem residual_prefix_zero (a α:ℝ) (hα:1/2≤α) (n i:ℕ) (hi:i<n) :
    residualSeq a α hα n i=0 := by
  unfold residualSeq residualH
  rw [repr_integral α hα _ (residual a α n) (residual_mem a α hα n |>.coeFn_toLp) i]
  have Hsol := (weighted_residual_tail α a hα n).1
  have Hzero (k:Fin n) : (∫ y,basis α y k*residual a α n y ∂spectralY α)=0:=Hsol.1 k
  let j:Fin n:=⟨i,hi⟩
  have Hq : (∫ y,q α y j*residual a α n y ∂spectralY α)=0 := by
    simp_rw [GramBasisChange.q_sum α _ n j,Finset.sum_mul]
    have E1 : (fun y=>∑ k:Fin n,GramBasisChange.A n k j*basis α y k*residual a α n y)=
        fun y=>∑ k:Fin n,GramBasisChange.A n k j*(basis α y k*residual a α n y) := by
      funext y;apply Finset.sum_congr rfl;intro k hk;ring
    rw [E1,integral_finset_sum]
    · simp_rw [integral_const_mul,Hzero,mul_zero,Finset.sum_const_zero]
    · intro k hk
      have HB : Integrable (fun y=>(basis α y k)^2) (spectralY α) := by simpa [pow_two] using spectral_basis_product_integrable α hα k k
      obtain ⟨_,hm,hi,_⟩:=weighted_residual_tail α a hα n
      exact (sq_product_integrable _ _ _ (basis_continuous α k).measurable hm HB hi).const_mul _
  exact Hq

theorem mY_ae (a α:ℝ) (ha:0<a) (hα:1/2≤α) (x:Seq) :
    ⇑((hilbertBasis α hα).repr.symm (full a α hα x))=ᵐ[spectralY α]
    fun y=>mY a y*((hilbertBasis α hα).repr.symm x) y := by
  rw [full_smooth a α ha hα]
  filter_upwards [smoothOp_spectral α hα (m a) (m_smooth a ha) x,spectral_nonneg α] with y hy hn
  rw [hy]
  have H:m a (R y)=mY a y:=by unfold m mY;rw [Real.exp_neg,exp_U_R a y ha hn]
  rw [H]

theorem green_source_ae (α:ℝ) (hα:1/2≤α) :
    ⇑((hilbertBasis α hα).repr.symm (greenOp α hα e0))=ᵐ[spectralY α] E := by
  have H := green_ae α hα e0
  have Hq : (hilbertBasis α hα).repr.symm e0=qVec α hα 0 := by
    unfold HilbertTailPivot.e0
    rw [(hilbertBasis α hα).repr_symm_single,hilbertBasis_apply]
  filter_upwards [H,qVec_ae α hα 0,spectral_nonneg α] with y hy hq hny
  rw [hy,Hq,hq]
  simp [q,DualHahnCore.coeff,basis,R,E,max_eq_left hny]

theorem polyB_high_inner (α:ℝ) (hα:1/2≤α) (n:ℕ) (p:Fin n→ℝ) (i:ℕ) (hi:n ≤ i) :
    (∫ y,q α y i*polyB α p y ∂spectralY α)=0 := by
  rw [polyB_eq_polyQ α p]
  unfold polyQ
  simp_rw [Finset.mul_sum]
  have HE : (fun y=>∑ j:Fin n,q α y i*(((GramBasisChange.A n)⁻¹ *ᵥ p) j*q α y j))=
      fun y=>∑ j:Fin n,((GramBasisChange.A n)⁻¹ *ᵥ p) j*(q α y i*q α y j) := by
    funext y;apply Finset.sum_congr rfl;intro j hj;ring
  rw [HE,integral_finset_sum]
  · simp_rw [integral_const_mul]
    have H (j:Fin n):(∫ y,q α y i*q α y j ∂spectralY α)=0 := by
      rw [spectral_integral α hα _ ((q_continuous α i).mul (q_continuous α j)),orthogonality α hα]
      simp [DualHahnGram.delta,show i≠j.val by omega]
    simp [H]
  · intro j hj
    exact (spectral_q_product_integrable α hα i j).const_mul _

theorem actual_residual_tail (a α:ℝ) (ha:0<a) (hα:1/2≤α) (n:ℕ) :
    residualSeq a α hα n=shift n (Ring.inverse (Ktail a α hα n) ((shift n).adjoint (greenOp α hα e0))) := by
  let x:=residualSeq a α hα n
  let s:=greenOp α hα e0
  have HX: (hilbertBasis α hα).repr.symm x=residualH a α hα n := by unfold x residualSeq;simp
  have HE : ⇑((hilbertBasis α hα).repr.symm (full a α hα x))=ᵐ[spectralY α]
      fun y=> E y-polyB α (projectionCoeffs α a n) y := by
    filter_upwards [mY_ae a α ha hα x,(residual_mem a α hα n).coeFn_toLp] with y hy hz
    rw [hy,HX]
    change residualH a α hα n y=residual a α n y at hz
    rw [hz]
    unfold residual mY
    rw [← mul_assoc,inv_mul_cancel₀ (show hY a y≠0 from (hX_pos a _).ne'),one_mul]
  have Htail (i:ℕ) (hi:n ≤ i) : full a α hα x i=s i := by
    rw [← (hilbertBasis α hα).repr.apply_symm_apply (full a α hα x),repr_integral α hα _ _ HE]
    rw [← (hilbertBasis α hα).repr.apply_symm_apply s,repr_integral α hα _ _ (green_source_ae α hα) i]
    simp_rw [mul_sub]
    have Hpoly := polyB_high_inner α hα n (projectionCoeffs α a n) i hi
    rw [integral_sub, Hpoly,sub_zero]
    · exact q_product_sq_integrable α hα E E_measurable (E_sq_integrable α hα) i
    · exact q_product_sq_integrable α hα _ (polyB_continuous α _).measurable (polyB_sq_integrable α hα _) i
  obtain ⟨c,hc,_,Hc,_⟩:=common_coercivity a α ha hα
  exact shift_tail_solve n _ x s (residual_prefix_zero a α hα n) Htail (coercive_unit _ c hc (Hc n))

#print axioms repr_integral
#print axioms actual_residual_tail
end HilbertResidualSpectral
