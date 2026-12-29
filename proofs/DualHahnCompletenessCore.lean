import DualHahnTail

open MeasureTheory Set Filter Finset
open scoped BigOperators
namespace DualHahnCompletenessCore
open DualHahnCore DualHahnOrthogonality DualHahnTail

/-- A subspace of test functions whose product with u is integrable and
has vanishing integral. This encodes the finite algebra without treating
the totalized Bochner integral as globally linear. -/
noncomputable def zeroMomentSpace (μ : Measure ℝ) (u : ℝ → ℝ) : Submodule ℝ (ℝ → ℝ) where
  carrier := {f | Integrable (fun y => f y*u y) μ ∧ (∫ y, f y*u y ∂μ)=0}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg
    change Integrable (fun y => (f y+g y)*u y) μ ∧ _ 
    change Integrable (fun y => f y*u y) μ ∧ (∫ y, f y*u y ∂μ)=0 at hf
    change Integrable (fun y => g y*u y) μ ∧ (∫ y, g y*u y ∂μ)=0 at hg
    simp only [Pi.add_apply,add_mul]
    exact ⟨hf.1.add hg.1,by rw [integral_add hf.1 hg.1,hf.2,hg.2,add_zero]⟩
  smul_mem' := by
    intro c f hf
    change Integrable (fun y => c*f y*u y) μ ∧ _
    change Integrable (fun y => f y*u y) μ ∧ (∫ y, f y*u y ∂μ)=0 at hf
    simp only [Pi.smul_apply,smul_eq_mul,mul_assoc]
    exact ⟨hf.1.const_mul c,by rw [integral_const_mul,hf.2,mul_zero]⟩

theorem basis_mem_of_q_mem (μ : Measure ℝ) (u : ℝ → ℝ) (α : ℝ)
    (hq : ∀ n, (fun y => q α y n) ∈ zeroMomentSpace μ u) :
    ∀ n, (fun y => basis α y n) ∈ zeroMomentSpace μ u := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let S := zeroMomentSpace μ u
    have Hsum : (∑ k ∈ range n, coeff n k • (fun y => basis α y k)) ∈ S := by
      apply S.sum_mem
      intro k hk
      exact S.smul_mem _ (ih k (mem_range.mp hk))
    have Hq : (fun y => q α y n) ∈ S := hq n
    have E : (fun y => q α y n) -
      (∑ k ∈ range n, coeff n k • (fun y => basis α y k)) =
        coeff n n • (fun y => basis α y n) := by
      funext y
      simp only [q,Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      rw [sum_range_succ]
      ring
    have H := S.sub_mem Hq Hsum
    rw [E] at H
    have hc : coeff n n ≠ 0 := by simp [coeff]
    have H' := S.smul_mem (coeff n n)⁻¹ H
    simpa [smul_smul,hc] using H'

/-- Vanishing against q_n implies vanishing against every monomial.
The multiplication step stays within the zero-moment submodule. -/
theorem monomial_mem_of_q_mem (μ : Measure ℝ) (u : ℝ → ℝ) (α : ℝ) (hα : 0<α)
    (hq : ∀ n, (fun y => q α y n) ∈ zeroMomentSpace μ u) (n : ℕ) :
    (fun y : ℝ => y^n) ∈ zeroMomentSpace μ u := by
  let S := zeroMomentSpace μ u
  have H (n k : ℕ) : (fun y => y^n*basis α y k) ∈ S := by
    induction n generalizing k with
    | zero => simpa using basis_mem_of_q_mem μ u α hq k
    | succ n ih =>
      have H1 := S.smul_mem (((k:ℝ)+1)*(α+k)) (ih (k+1))
      have H2 := S.smul_mem ((k:ℝ)*((k:ℝ)+1)+1/4) (ih k)
      have HE : (fun y => y^(n+1)*basis α y k) =
        (((k:ℝ)+1)*(α+k)) • (fun y => y^n*basis α y (k+1)) -
        ((k:ℝ)*((k:ℝ)+1)+1/4) • (fun y => y^n*basis α y k) := by
        funext y
        simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,pow_succ]
        have B := basis_step α y k hα
        linear_combination (y^n)*B
      rw [HE]
      exact S.sub_mem H1 H2
  simpa [basis] using H n 0

theorem monomial_orthogonal (α : ℝ) (ha : 1/2≤α) (u : ℝ → ℝ)
    (hu : Measurable u) (hu2 : Integrable (fun y => (u y)^2) (spectralY α))
    (hq : ∀ n, (∫ y, q α y n*u y ∂spectralY α)=0) (n : ℕ) :
    Integrable (fun y => y^n*u y) (spectralY α) ∧
      (∫ y, y^n*u y ∂spectralY α)=0 := by
  apply monomial_mem_of_q_mem (spectralY α) u α (by linarith) _ n
  intro k
  change Integrable (fun y => q α y k*u y) (spectralY α) ∧ _
  refine ⟨?_,hq k⟩
  have hq2 : Integrable (fun y => (q α y k)^2) (spectralY α) := by
    simpa [pow_two] using spectral_q_product_integrable α ha k k
  have hb := (hq2.add hu2).const_mul (1/2)
  apply Integrable.mono' hb ((q_continuous α k).measurable.mul hu).aestronglyMeasurable
  filter_upwards with y
  rw [Real.norm_eq_abs,abs_mul]
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (|q α y k|-|u y|),sq_abs (q α y k),sq_abs (u y)]

#print axioms basis_mem_of_q_mem
#print axioms monomial_mem_of_q_mem
#print axioms monomial_orthogonal
end DualHahnCompletenessCore
