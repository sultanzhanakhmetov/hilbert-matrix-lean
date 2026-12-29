import DualHahnCompleteness
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Function.L2Space

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace
namespace DualHahnHilbertBasis
open DualHahnCore DualHahnOrthogonality DualHahnCompleteness

noncomputable abbrev SpectralSpace (α : ℝ) := Lp ℝ 2 (spectralY α)

theorem q_memLp (α : ℝ) (ha : 1/2≤α) (n : ℕ) :
    MemLp (fun y => q α y n) 2 (spectralY α) := by
  apply (memLp_two_iff_integrable_sq (q_continuous α n).aestronglyMeasurable).mpr
  simpa [pow_two] using spectral_q_product_integrable α ha n n

noncomputable def qVec (α : ℝ) (ha : 1/2≤α) (n : ℕ) : SpectralSpace α :=
  (q_memLp α ha n).toLp (fun y => q α y n)

theorem qVec_ae (α : ℝ) (ha : 1/2≤α) (n : ℕ) :
    qVec α ha n =ᵐ[spectralY α] fun y => q α y n :=
  (q_memLp α ha n).coeFn_toLp

theorem qVec_orthonormal (α : ℝ) (ha : 1/2≤α) :
    Orthonormal ℝ (qVec α ha) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [L2.inner_def]
  have H : (∫ y, ⟪qVec α ha i y, qVec α ha j y⟫_ℝ ∂spectralY α) =
      ∫ y, q α y i*q α y j ∂spectralY α := by
    apply integral_congr_ae
    filter_upwards [qVec_ae α ha i,qVec_ae α ha j] with y hi hj
    rw [hi,hj]; change q α y j * q α y i = q α y i * q α y j; ring
  rw [H,spectral_integral α ha _ ((q_continuous α i).mul (q_continuous α j))]
  exact orthogonality α ha i j

theorem qVec_orthogonal_bot (α : ℝ) (ha : 1/2≤α) :
    (Submodule.span ℝ (Set.range (qVec α ha)))ᗮ = ⊥ := by
  apply le_antisymm _ bot_le
  intro f hf
  rw [Submodule.mem_bot,Lp.eq_zero_iff_ae_eq_zero]
  have hfsq := (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  have hq (n : ℕ) : (∫ y, q α y n*f y ∂spectralY α)=0 := by
    have H := (Submodule.mem_orthogonal _ _).mp hf (qVec α ha n) (Submodule.subset_span ⟨n,rfl⟩)
    rw [L2.inner_def] at H
    convert H using 1
    apply integral_congr_ae
    filter_upwards [qVec_ae α ha n] with y hy
    rw [hy]; change q α y n * f y = f y * q α y n; ring
  exact spectral_complete α ha f (Lp.stronglyMeasurable f).measurable hfsq hq

noncomputable def hilbertBasis (α : ℝ) (ha : 1/2≤α) : HilbertBasis ℕ ℝ (SpectralSpace α) :=
  HilbertBasis.mkOfOrthogonalEqBot (qVec_orthonormal α ha) (qVec_orthogonal_bot α ha)

theorem hilbertBasis_apply (α : ℝ) (ha : 1/2≤α) (n : ℕ) :
    hilbertBasis α ha n = qVec α ha n := by
  simp [hilbertBasis]

#print axioms q_memLp
#print axioms qVec_orthonormal
#print axioms qVec_orthogonal_bot
#print axioms hilbertBasis
#print axioms hilbertBasis_apply

end DualHahnHilbertBasis
