import LogEmbeddingOffDiagonal
import GreenTraceShift
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.l2Space

open Filter Set MeasureTheory
open scoped Topology InnerProductSpace ENNReal
namespace LogEmbeddingHilbert
open LogEmbeddingScalar LogEmbeddingIndices GreenTraceShift
set_option maxHeartbeats 1000000

abbrev H := Lp ℝ 2 (volume : Measure ℝ)

noncomputable def left (n j : ℕ) : ℝ :=
  Real.log (((j:ℝ)+1)/((n:ℝ)+1))
noncomputable def cell (n j : ℕ) : Set ℝ := Ico (left n j) (left n (j+1))

theorem left_strictMono (n : ℕ) : StrictMono (left n) := by
  intro j k h
  unfold left
  apply Real.log_lt_log (by positivity)
  apply div_lt_div_of_pos_right _ (by positivity)
  exact add_lt_add_right (Nat.cast_lt.mpr h) _

theorem cell_length (n j : ℕ) : left n (j+1)-left n j=len j := by
  unfold left len
  push_cast
  rw [← Real.log_div (by positivity) (by positivity)]
  congr 1
  field_simp
  <;> ring

theorem cell_measurable (n j : ℕ) : MeasurableSet (cell n j) := measurableSet_Ico

theorem cell_finite (n j : ℕ) : volume (cell n j)≠∞ := by
  unfold cell
  rw [Real.volume_Ico]
  exact ENNReal.ofReal_ne_top

theorem cell_real (n j : ℕ) : volume.real (cell n j)=len j := by
  unfold cell
  rw [Real.volume_real_Ico_of_le (left_strictMono n (Nat.lt_succ_self j)).le,cell_length]

theorem cell_disjoint (n : ℕ) {i j : ℕ} (h : i≠j) : Disjoint (cell n i) (cell n j) := by
  rcases lt_or_gt_of_ne h with h'|h'
  · apply Set.disjoint_left.mpr
    intro t ht hu
    exact not_lt_of_ge ((left_strictMono n).monotone (show i+1≤j by omega)) (lt_of_le_of_lt hu.1 ht.2)
  · apply Disjoint.symm
    apply Set.disjoint_left.mpr
    intro t ht hu
    exact not_lt_of_ge ((left_strictMono n).monotone (show j + 1 ≤ i by omega)) (lt_of_le_of_lt hu.1 ht.2)

noncomputable def e (n j : ℕ) : H :=
  indicatorConstLp 2 (cell_measurable n j) (cell_finite n j) ((Real.sqrt (len j))⁻¹)

theorem e_ae (n j : ℕ) :
    (e n j : ℝ→ℝ)=ᵐ[volume] (cell n j).indicator (fun _ => (Real.sqrt (len j))⁻¹) :=
  indicatorConstLp_coeFn

theorem e_orthonormal (n : ℕ) : Orthonormal ℝ (e n) := by
  rw [orthonormal_iff_ite]
  intro i j
  unfold e
  rw [L2.inner_indicatorConstLp_indicatorConstLp (𝕜:=ℝ) (cell_measurable n i) (cell_measurable n j) (cell_finite n i) (cell_finite n j)]
  by_cases h : i=j
  · subst i
    rw [if_pos rfl,inter_self,cell_real]
    change len j * ((Real.sqrt (len j))⁻¹ * (Real.sqrt (len j))⁻¹)=1
    rw [← pow_two,inv_pow,Real.sq_sqrt (len_pos j).le]
    field_simp [(len_pos j).ne']
  · rw [if_neg h,(cell_disjoint n h).inter_eq]
    simp

noncomputable def embed (n : ℕ) : Seq →ₗᵢ[ℝ] H :=
  (e_orthonormal n).orthogonalFamily.linearIsometry

theorem embed_single (n j : ℕ) : embed n (lp.single 2 j (1:ℝ))=e n j := by
  unfold embed
  rw [OrthogonalFamily.linearIsometry_apply_single]
  simp

theorem embed_series (n : ℕ) (f : Seq) :
    HasSum (fun j => f j • e n j) (embed n f) := by
  exact (e_orthonormal n).orthogonalFamily.hasSum_linearIsometry f

#print axioms cell_real
#print axioms cell_disjoint
#print axioms e_orthonormal
#print axioms embed_single
#print axioms embed_series
end LogEmbeddingHilbert
