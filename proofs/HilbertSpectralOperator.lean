import HilbertMatrixElements
import DualHahnHilbertBasis
import Mathlib.MeasureTheory.Function.Holder

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ENNReal
namespace HilbertSpectralOperator
open DualHahnCore DualHahnOrthogonality DualHahnHilbertBasis HilbertMatrixElements HilbertWilsonMass

theorem κ_memLp (α : ℝ) : MemLp κ ⊤ (spectralY α) := by
  apply memLp_top_of_bound κ_continuous.aestronglyMeasurable Real.pi
  exact ae_of_all _ (fun y => by rw [Real.norm_eq_abs,abs_of_nonneg (κ_nonneg y)]; exact (multiplier_bound _).2)

noncomputable def κLp (α : ℝ) : Lp ℝ ⊤ (spectralY α) := (κ_memLp α).toLp κ

theorem κLp_ae (α : ℝ) : κLp α =ᵐ[spectralY α] κ := (κ_memLp α).coeFn_toLp

noncomputable def multLinear (α : ℝ) : SpectralSpace α →ₗ[ℝ] SpectralSpace α where
  toFun f := κLp α • f
  map_add' f g := Lp.add_smul _ _ _
  map_smul' c f := by simpa using (Lp.smul_comm c (κLp α) f).symm

noncomputable def multOp (α : ℝ) : SpectralSpace α →L[ℝ] SpectralSpace α :=
  (multLinear α).mkContinuous ‖κLp α‖ (fun f => Lp.norm_smul_le (κLp α) f)

theorem multOp_ae (α : ℝ) (f : SpectralSpace α) :
    multOp α f =ᵐ[spectralY α] fun y => κ y*f y := by
  change (κLp α • f : SpectralSpace α) =ᵐ[spectralY α] _
  filter_upwards [Lp.coeFn_lpSMul (r:=2) (κLp α) f,κLp_ae α] with y hy hκ
  simpa [hκ,Pi.smul_apply,smul_eq_mul] using hy

theorem κLp_norm_bound (α : ℝ) : ‖κLp α‖≤Real.pi := by
  rw [Lp.norm_def,eLpNorm_congr_ae (κLp_ae α),eLpNorm_exponent_top]
  apply ENNReal.toReal_le_of_le_ofReal Real.pi_pos.le
  apply eLpNormEssSup_le_of_ae_bound
  exact ae_of_all _ (fun y => by rw [Real.norm_eq_abs,abs_of_nonneg (κ_nonneg y)]; exact (multiplier_bound _).2)

theorem multOp_norm_bound (α : ℝ) : ‖multOp α‖≤Real.pi := by
  apply ContinuousLinearMap.opNorm_le_bound _ Real.pi_pos.le
  intro f
  change ‖κLp α • f‖≤Real.pi*‖f‖
  exact (Lp.norm_smul_le (κLp α) f).trans (mul_le_mul_of_nonneg_right (κLp_norm_bound α) (norm_nonneg _))

theorem multOp_matrix (α : ℝ) (ha : 1/2≤α) (i j : ℕ) :
    ⟪qVec α ha i, multOp α (qVec α ha j)⟫_ℝ = hilbertEntry α i j := by
  rw [L2.inner_def]
  calc
    _ = ∫ y, κ y*(q α y i*q α y j) ∂spectralY α := by
      apply integral_congr_ae
      filter_upwards [qVec_ae α ha i,qVec_ae α ha j,multOp_ae α (qVec α ha j)] with y hi hj hm
      rw [hi,hm,hj]
      change (κ y*q α y j)*q α y i = κ y*(q α y i*q α y j)
      ring
    _ = ∫ y, q α y i*q α y j ∂weightedY α := by
      unfold weightedY
      rw [integral_withDensity_eq_integral_toReal_smul κ_continuous.measurable.ennreal_ofReal
        (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
      simp_rw [ENNReal.toReal_ofReal (κ_nonneg _),smul_eq_mul]
    _ = _ := gram_hilbert_eq α ha i j

noncomputable def HilbertOp (α : ℝ) (ha : 1/2≤α) :
    lp (fun _ : ℕ => ℝ) 2 →L[ℝ] lp (fun _ : ℕ => ℝ) 2 :=
  (hilbertBasis α ha).repr.toLinearIsometry.toContinuousLinearMap.comp
    ((multOp α).comp (hilbertBasis α ha).repr.symm.toLinearIsometry.toContinuousLinearMap)

theorem HilbertOp_single (α : ℝ) (ha : 1/2≤α) (i j : ℕ) :
    HilbertOp α ha (lp.single 2 j (1:ℝ)) i=1/(α+(i:ℝ)+(j:ℝ)) := by
  change (hilbertBasis α ha).repr (multOp α ((hilbertBasis α ha).repr.symm (lp.single 2 j 1))) i=_
  rw [(hilbertBasis α ha).repr_symm_single,(hilbertBasis α ha).repr_apply_apply,
    hilbertBasis_apply,hilbertBasis_apply]
  exact multOp_matrix α ha i j

/-- The unitary equivalence in the real spectral model, now with the
exact Hilbert entries on the canonical ℓ² vectors. -/
theorem HilbertOp_intertwines (α : ℝ) (ha : 1/2≤α) (f : SpectralSpace α) :
    HilbertOp α ha ((hilbertBasis α ha).repr f) =
      (hilbertBasis α ha).repr (multOp α f) := by
  change (hilbertBasis α ha).repr (multOp α ((hilbertBasis α ha).repr.symm ((hilbertBasis α ha).repr f))) =_
  rw [LinearIsometryEquiv.symm_apply_apply]

noncomputable def coordinate (i : ℕ) : lp (fun _ : ℕ => ℝ) 2 →L[ℝ] ℝ :=
  ({ toFun := fun f => f i
     map_add' := fun f g => rfl
     map_smul' := fun c f => rfl } : lp (fun _ : ℕ => ℝ) 2 →ₗ[ℝ] ℝ).mkContinuous 1
    (fun f => by simpa using lp.norm_apply_le_norm (by norm_num : (2:ℝ≥0∞)≠0) f i)

/-- The bounded operator is the usual infinite matrix, not just a
formal array of basis coefficients. The row series converges on every ℓ²
vector and gives the coordinate of the transported operator. -/
theorem HilbertOp_row_hasSum (α : ℝ) (ha : 1/2≤α) (f : lp (fun _ : ℕ => ℝ) 2) (i : ℕ) :
    HasSum (fun j : ℕ => (1/(α+(i:ℝ)+(j:ℝ)))*f j) (HilbertOp α ha f i) := by
  have H := ((coordinate i).comp (HilbertOp α ha)).hasSum
    (lp.hasSum_single (by norm_num : (2:ℝ≥0∞)≠⊤) f)
  convert H using 1
  funext j
  change _ = HilbertOp α ha (lp.single 2 j (f j)) i
  have Hs : lp.single (E:=fun _ : ℕ => ℝ) 2 j (f j) = (f j) • lp.single 2 j (1:ℝ) := by
    rw [← lp.single_smul]; simp [smul_eq_mul]
  rw [Hs,map_smul]
  change _ = f j * HilbertOp α ha (lp.single 2 j 1) i
  rw [HilbertOp_single]
  ring

#print axioms HilbertOp_row_hasSum

#print axioms multOp_ae
#print axioms multOp_norm_bound
#print axioms multOp_matrix
#print axioms HilbertOp_single
#print axioms HilbertOp_intertwines
end HilbertSpectralOperator
