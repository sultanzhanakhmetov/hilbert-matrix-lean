import Hilbert18DiagonalLower
open Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace Hilbert18RankOptimal
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
open Hilbert18DiagonalRank Hilbert18DiagonalLower

noncomputable def extension (d : ι → ℝ) (r : ℝ) :
    ({i // d i>r} → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun x i := if h : d i>r then x ⟨i,h⟩ else 0
  map_add' x y := by
    funext i
    by_cases h : d i>r <;> simp [h]
  map_smul' a x := by
    funext i
    by_cases h : d i>r <;> simp [h]

theorem diagonal_rank_lower (d : ι → ℝ) (R : Matrix ι ι ℝ) (r : ℝ)
    (hr : 0≤r) (herr : ‖diagonal d-R‖≤r) :
    Fintype.card {i // d i>r}≤R.rank := by
  classical
  let F : ({i // d i>r} → ℝ) →ₗ[ℝ] LinearMap.range R.mulVecLin :=
    R.mulVecLin.rangeRestrict.comp (extension d r)
  have HF : Function.Injective F := by
    apply (injective_iff_map_eq_zero F).2
    intro y hy
    let x : EuclideanSpace ℝ ι := WithLp.toLp 2 (extension d r y)
    have Hsupp : ∀ i, ¬d i>r → x i=0 := by
      intro i hi
      change extension d r y i=0
      simp [extension,hi]
    have Hker : R *ᵥ (⇑x)=0 := by
      have H := congrArg Subtype.val hy
      change R *ᵥ (extension d r y) = 0 at H
      exact H
    have Hx := supported_kernel_trivial d R r hr herr x Hsupp Hker
    funext i
    have H := congrArg (fun v : EuclideanSpace ℝ ι => v i.val) Hx
    change extension d r y i.val = 0 at H
    simpa [extension,i.property] using H
  have HD := LinearMap.finrank_le_finrank_of_injective HF
  rw [Module.finrank_pi] at HD
  exact HD

theorem diagonal_rank_optimal (d : ι → ℝ) (r : ℝ) (hr : 0≤r) (hd : ∀ i, 0≤d i) :
    (∃ R : Matrix ι ι ℝ, ‖diagonal d-R‖≤r ∧ R.rank=Fintype.card {i // d i>r}) ∧
    ∀ R : Matrix ι ι ℝ, ‖diagonal d-R‖≤r → Fintype.card {i // d i>r}≤R.rank := by
  exact ⟨⟨diagonal (retained d r),retained_error d r hr hd,retained_rank d r hr⟩,
    fun R h => diagonal_rank_lower d R r hr h⟩

#print axioms diagonal_rank_lower
#print axioms diagonal_rank_optimal
end Hilbert18RankOptimal
