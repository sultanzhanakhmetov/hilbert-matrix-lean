import LogEmbeddingPointwise
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Function.ContinuousMapDense

open Filter Set MeasureTheory
open scoped Topology InnerProductSpace ENNReal
namespace LogEmbeddingProjection
open LogEmbeddingScalar LogEmbeddingIndices LogEmbeddingHilbert LogEmbeddingPointwise GreenTraceShift
set_option maxHeartbeats 1000000

noncomputable def E (n : ℕ) : Seq →L[ℝ] H := (embed n).toContinuousLinearMap

noncomputable def P (n : ℕ) : H →L[ℝ] H := (E n).comp ((E n).adjoint)

theorem E_norm (n : ℕ) : ‖E n‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro f
  simp [E]

theorem E_adjoint_self (n : ℕ) : (E n).adjoint.comp (E n)=1 := by
  apply (ContinuousLinearMap.norm_map_iff_adjoint_comp_self (E n)).mp
  intro f
  exact (embed n).norm_map f

theorem P_norm (n : ℕ) : ‖P n‖≤1 := by
  unfold P
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [ContinuousLinearMap.adjoint.norm_map]
  exact mul_le_one₀ (E_norm n) (norm_nonneg _) (E_norm n)

theorem P_embed (n : ℕ) (f : Seq) : P n (embed n f)=embed n f := by
  change E n ((E n).adjoint (E n f))=E n f
  have H' := congrArg (fun T : Seq→L[ℝ] Seq => T f) (E_adjoint_self n)
  change (E n).adjoint (E n f)=f at H'
  rw [H']

theorem adjoint_coeff (n j : ℕ) (f : H) :
    ((E n).adjoint f) j=(Real.sqrt (len j))⁻¹*(∫ t in cell n j, f t) := by
  have H' := (E n).adjoint_inner_right (lp.single 2 j (1:ℝ)) f
  rw [lp.inner_single_left] at H'
  have H'' : ((E n).adjoint f) j=⟪E n (lp.single 2 j (1:ℝ)),f⟫_ℝ := by simpa using H'
  have EE : E n (lp.single 2 j (1:ℝ))=e n j := embed_single n j
  rw [H'',EE]
  unfold e
  rw [L2.inner_indicatorConstLp_eq_inner_setIntegral ℝ (cell_measurable n j) (cell_finite n j)]
  simp [mul_comm]

noncomputable def avg (n j : ℕ) (f : ℝ→ℝ) : ℝ :=
  (∫ t in cell n j, f t)/len j
noncomputable def avPiece (n : ℕ) (f : ℝ→ℝ) (t : ℝ) : ℝ :=
  if 1≤posIndex n t then avg n (idx n t) f else 0

theorem P_pointwise (n : ℕ) (f : H) : ⇑(P n f)=ᵐ[volume] avPiece n f := by
  have H' := embed_ae n ((E n).adjoint f)
  filter_upwards [H'] with t ht
  change embed n ((E n).adjoint f) t=_
  rw [ht]
  unfold piece avPiece avg
  split_ifs with h
  · rw [adjoint_coeff,div_eq_mul_inv,div_eq_mul_inv]
    have hsq := Real.sq_sqrt (len_pos (idx n t)).le
    rw [show (Real.sqrt (len (idx n t)))⁻¹ * (∫ t in cell n (idx n t), f t) * (Real.sqrt (len (idx n t)))⁻¹ = (∫ t in cell n (idx n t), f t) * ((Real.sqrt (len (idx n t)))⁻¹)^2 by ring,inv_pow,hsq]
  · rfl

theorem avPiece_congr (n : ℕ) {f g : ℝ→ℝ} (h : f=ᵐ[volume]g) : avPiece n f=avPiece n g := by
  funext t
  unfold avPiece avg
  rw [integral_congr_ae (h.filter_mono (ae_restrict_le))]

theorem P_toLp_ae (n : ℕ) (f : ℝ→ℝ) (hf : MemLp f 2 volume) :
    ⇑(P n (hf.toLp f))=ᵐ[volume] avPiece n f := by
  rw [← avPiece_congr n hf.coeFn_toLp]
  exact P_pointwise n _

#print axioms E_adjoint_self
#print axioms P_norm
#print axioms adjoint_coeff
#print axioms P_toLp_ae
end LogEmbeddingProjection
