import InfiniteGreenCore
import HilbertSpectralOperator

open MeasureTheory Set Filter Complex
open scoped Topology InnerProductSpace ENNReal
namespace InfiniteGreenSpectral
open DualHahnCore DualHahnGram DualHahnOrthogonality DualHahnHilbertBasis InfiniteGreenCore

noncomputable def R (y : ℝ) : ℝ := 1/(max y 0+1/4)

theorem R_continuous : Continuous R := by
  unfold R
  exact continuous_const.div ((continuous_id.max continuous_const).add continuous_const)
    (fun y => ne_of_gt (by linarith [le_max_right y 0]))

theorem R_bounds (y : ℝ) : 0≤R y ∧ R y≤4 := by
  have hp : 0<max y 0+1/4 := by linarith [le_max_right y 0]
  unfold R
  exact ⟨by positivity,(div_le_iff₀ hp).mpr (by linarith [le_max_right y 0])⟩

theorem R_cancel (y : ℝ) (hy : 0≤y) : R y*(y+1/4)=1 := by
  unfold R
  rw [max_eq_left hy]
  field_simp [show y+1/4≠0 by positivity]

noncomputable def greenMeasure (α : ℝ) : Measure ℝ :=
  (spectralY α).withDensity (fun y => ENNReal.ofReal (R y))

noncomputable def G (α : ℝ) : ℕ → ℕ → ℝ := gram (greenMeasure α) α

theorem green_product_integrable (α : ℝ) (ha : 1/2≤α) (i j : ℕ) :
    Integrable (fun y => q α y i*q α y j) (greenMeasure α) := by
  unfold greenMeasure
  rw [integrable_withDensity_iff_integrable_smul' R_continuous.measurable.ennreal_ofReal (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  simp_rw [ENNReal.toReal_ofReal (R_bounds _).1,smul_eq_mul]
  have H := (spectral_q_product_integrable α ha i j).abs.const_mul 4
  apply Integrable.mono' H (R_continuous.mul ((q_continuous α i).mul (q_continuous α j))).aestronglyMeasurable
  filter_upwards with y
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (R_bounds y).1]
  exact mul_le_mul_of_nonneg_right (R_bounds _).2 (abs_nonneg _)

theorem green_source (α : ℝ) (ha : 1/2≤α) (i j : ℕ) :
    J (edge α) (diag α) (fun k => G α k j) i = delta i j := by
  unfold G
  rw [gram_jacobi_left (greenMeasure α) α (green_product_integrable α ha) i j]
  simp_rw [jacobi_q α _ i (by linarith)]
  unfold greenMeasure
  rw [integral_withDensity_eq_integral_toReal_smul R_continuous.measurable.ennreal_ofReal (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  simp_rw [ENNReal.toReal_ofReal (R_bounds _).1,smul_eq_mul]
  have E : (∫ y, R y*((y+1/4)*q α y i*q α y j) ∂spectralY α) =
      ∫ y, q α y i*q α y j ∂spectralY α := by
    apply integral_congr_ae
    filter_upwards [spectral_nonneg α] with y hy
    rw [show R y*((y+1/4)*q α y i*q α y j) =
        (R y*(y+1/4))*q α y i*q α y j by ring,R_cancel y hy,one_mul]
  rw [E,spectral_integral α ha _ ((q_continuous α i).mul (q_continuous α j))]
  exact orthogonality α ha i j

theorem R_memLp (α : ℝ) : MemLp R ⊤ (spectralY α) := by
  apply memLp_top_of_bound R_continuous.aestronglyMeasurable 4
  exact ae_of_all _ (fun y => by rw [Real.norm_eq_abs,abs_of_nonneg (R_bounds y).1]; exact (R_bounds y).2)

noncomputable def RLp (α : ℝ) : Lp ℝ ⊤ (spectralY α) := (R_memLp α).toLp R

noncomputable def Gvec (α : ℝ) (ha : 1/2≤α) (j : ℕ) : SpectralSpace α := RLp α • qVec α ha j

theorem Gvec_ae (α : ℝ) (ha : 1/2≤α) (j : ℕ) :
    Gvec α ha j =ᵐ[spectralY α] fun y => R y*q α y j := by
  change (RLp α • qVec α ha j : SpectralSpace α) =ᵐ[spectralY α] _
  filter_upwards [Lp.coeFn_lpSMul (r:=2) (RLp α) (qVec α ha j),
    (R_memLp α).coeFn_toLp,qVec_ae α ha j] with y hy hR hq
  change RLp α y = R y at hR
  simpa [hR,hq,Pi.smul_apply,smul_eq_mul] using hy

theorem Gvec_coeff (α : ℝ) (ha : 1/2≤α) (i j : ℕ) :
    (hilbertBasis α ha).repr (Gvec α ha j) i=G α i j := by
  rw [(hilbertBasis α ha).repr_apply_apply,hilbertBasis_apply,L2.inner_def]
  unfold G gram greenMeasure
  rw [integral_withDensity_eq_integral_toReal_smul R_continuous.measurable.ennreal_ofReal (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  simp_rw [ENNReal.toReal_ofReal (R_bounds _).1,smul_eq_mul]
  apply integral_congr_ae
  filter_upwards [qVec_ae α ha i,Gvec_ae α ha j] with y hi hj
  rw [hi,hj]
  change (R y*q α y j)*q α y i = R y*(q α y i*q α y j)
  ring

theorem G_decay (α : ℝ) (ha : 1/2≤α) (j : ℕ) : Tendsto (fun i => G α i j) atTop (𝓝 0) := by
  let v := (hilbertBasis α ha).repr (Gvec α ha j)
  have E : (fun i => G α i j) = fun i => v i := funext (fun i => (Gvec_coeff α ha i j).symm)
  rw [E]
  have H := (lp.memℓp v).summable (by norm_num : 0<(2:ℝ≥0∞).toReal)
  have H' : Summable (fun i => (v i)^2) := by
    simpa [ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_eq_abs,sq_abs] using H
  have Ht := H'.tendsto_atTop_zero
  have HH := Real.continuous_sqrt.continuousAt.tendsto.comp Ht
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa [Function.comp_def,Real.sqrt_sq_eq_abs,Real.sqrt_zero,Real.norm_eq_abs] using HH

theorem explicit_green (α : ℝ) (ha : 1/2≤α) (i j : ℕ) :
    G α i j = ∑' k : ℕ, 1/c α (max i j+k) :=
  infinite_green_column α ha (fun i => G α i j) j i (fun i => green_source α ha i j) (G_decay α ha j)

#print axioms green_source
#print axioms Gvec_coeff
#print axioms G_decay
#print axioms explicit_green
end InfiniteGreenSpectral
