import DualHahnCore
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
Algebraic reduction of continuous dual Hahn orthogonality to the scalar
moment evaluations and integrability still needed for the Gamma measure.
The Gram-matrix argument is independent of any unproved integral value.
-/

open scoped BigOperators
open Finset DualHahnCore
namespace DualHahnGram

/-- The integral of every normalized basis vector would be one. If so,
the binomial transform has initial moment δ_{0,j}. -/
theorem coeff_sum (n : ℕ) :
    ∑ k ∈ range (n+1), coeff n k = if n=0 then 1 else 0 := by
  have H := add_pow (-1:ℝ) 1 n
  simp [coeff] at H ⊢
  rw [← H]
  by_cases hn : n=0
  · simp [hn]
  · simp [hn]

/-- Jacobi multiplication on vectors, with the absent incoming edge at zero. -/
def J (d c u : ℕ → ℝ) (i : ℕ) : ℝ :=
  d i*u (i+1) + (if i=0 then 0 else d (i-1)*u (i-1)) + c i*u i

def delta (i j : ℕ) : ℝ := if i=j then 1 else 0

/-- The Kronecker Gram kernel commutes with a symmetric Jacobi matrix. -/
theorem delta_commutes (d c : ℕ → ℝ) (i j : ℕ) :
    J d c (fun k => delta k j) i = J d c (fun k => delta i k) j := by
  by_cases he : i=j
  · subst j
    have hnext : i+1 ≠ i := by omega
    by_cases hz : i=0
    · subst i; simp [J,delta]
    · have hpred : i-1 ≠ i := by omega
      have hpred' : i ≠ i-1 := Ne.symm hpred
      simp [J,delta,hz,hnext,Ne.symm hnext,hpred,hpred']
  · by_cases hn : i+1=j
    · subst j
      have hn' : i ≠ i+1 := by omega
      have h2 : i ≠ i+1+1 := by omega
      have hn2 : i-1 ≠ i+1 := by omega
      simp [J,delta,hn',h2,hn2]
    · by_cases hm : j+1=i
      · subst i
        have hm' : j+1 ≠ j := by omega
        have h2 : j+1+1 ≠ j := by omega
        have hm2 : j+1 ≠ j-1 := by omega
        simp [J,delta,hm',h2,hm2]
      · have hp₁ : i≠0 → i-1≠j := by omega
        have hp₂ : j≠0 → i≠j-1 := by omega
        by_cases hz₁ : i=0 <;> by_cases hz₂ : j=0
        · exfalso
          exact he (by omega)
        · subst i
          have h1 : 1 ≠ j := by omega
          have h2 : 0 ≠ j := by omega
          have h3 : 0 ≠ j-1 := by omega
          simp [J,delta,h1,h2,h3,hz₂]
        · subst j
          have h1 : i ≠ 1 := by omega
          have h2 : i ≠ 0 := hz₁
          have h3 : i-1 ≠ 0 := by omega
          simp [J,delta,h1,h2,h3]
        · simp [J,delta,hz₁,hz₂,he,hn,Ne.symm hm,hp₁ hz₁,hp₂ hz₂]

/-- A symmetric Jacobi relation determines every successive Gram row
from the initial row. In particular, no measure-specific identity
beyond the initial moments and symmetry of multiplication is hidden here. -/
theorem gram_unique (d c : ℕ → ℝ) (hd : ∀ i, d i ≠ 0)
    (W V : ℕ → ℕ → ℝ)
    (hW : ∀ i j, J d c (fun k => W k j) i = J d c (fun k => W i k) j)
    (hV : ∀ i j, J d c (fun k => V k j) i = J d c (fun k => V i k) j)
    (h0 : ∀ j, W 0 j=V 0 j) :
    ∀ i j, W i j=V i j := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases i with
    | zero => exact h0
    | succ n =>
      intro j
      have hn : ∀ k, W n k=V n k := ih n (by omega)
      have hp : ∀ k, W (n-1) k=V (n-1) k := ih (n-1) (by omega)
      have Hw := hW n j
      have Hv := hV n j
      unfold J at Hw Hv
      simp_rw [hn,hp] at Hw
      have hmul : d n*W (n+1) j = d n*V (n+1) j := by linarith
      exact (mul_left_cancel₀ (hd n) hmul)

/-- Abstract orthogonality reduction: if the Gram matrix respects the
symmetric Jacobi multiplication rule and has the initial moments,
it is the identity. The proof does not assume the desired orthogonality. -/
theorem gram_from_initial_moments (d c : ℕ → ℝ) (hd : ∀ i, d i≠0)
    (W : ℕ → ℕ → ℝ)
    (hW : ∀ i j, J d c (fun k => W k j) i = J d c (fun k => W i k) j)
    (h0 : ∀ j, W 0 j = if j=0 then 1 else 0) :
    ∀ i j, W i j=delta i j := by
  apply gram_unique d c hd W delta hW (delta_commutes d c)
  intro j
  rw [h0,delta]
  by_cases h : j=0
  · simp [h]
  · simp [h,Ne.symm h]

#print axioms coeff_sum
#print axioms delta_commutes
#print axioms gram_unique
#print axioms gram_from_initial_moments

section IntegralReduction

open MeasureTheory

noncomputable def edge (α : ℝ) (i : ℕ) : ℝ := -(((i:ℝ)+1)*((i:ℝ)+α))
noncomputable def diag (α : ℝ) (i : ℕ) : ℝ :=
  -edge α i-(if i=0 then 0 else edge α (i-1))

/-- The algebraic recurrence is the Jacobi action, pointwise in y. -/
theorem jacobi_q (α y : ℝ) (i : ℕ) (hα : 0<α) :
    J (edge α) (diag α) (q α y) i = (y+1/4)*q α y i := by
  by_cases hi : i=0
  · subst i
    simp [J, edge, diag]
    have H := dual_hahn_zero α y hα
    convert H using 1 <;> ring
  · have hp : 0 < i := Nat.pos_of_ne_zero hi
    simp [J,edge,diag,hi,Nat.cast_sub (by omega : 1 ≤ i)]
    have H := dual_hahn_recurrence α y i hp hα
    convert H using 1 <;> ring

/-- Given the normalized Newton-basis moments, every q_j has its required
first moment. No Gamma integral identity is assumed to be already proved. -/
theorem q_moment_from_basis (μ : Measure ℝ) (α : ℝ)
    (hb : ∀ k, Integrable (fun y => basis α y k) μ ∧
      (∫ y, basis α y k ∂μ)=1) (j : ℕ) :
    (∫ y, q α y j ∂μ) = if j=0 then 1 else 0 := by
  unfold q
  rw [integral_finset_sum]
  · simp_rw [integral_const_mul, (fun k => (hb k).2), mul_one]
    exact coeff_sum j
  · intro k hk
    exact (hb k).1.const_mul _

noncomputable def gram (μ : Measure ℝ) (α : ℝ) (i j : ℕ) : ℝ :=
  ∫ y, q α y i*q α y j ∂μ

theorem gram_symm (μ : Measure ℝ) (α : ℝ) (i j : ℕ) :
    gram μ α i j = gram μ α j i := by
  unfold gram
  congr 1
  funext y
  ring

/-- Integrability of the polynomial products permits moving a finite
Jacobi row into the integral. -/
theorem gram_jacobi_left (μ : Measure ℝ) (α : ℝ)
    (hprod : ∀ i j, Integrable (fun y => q α y i*q α y j) μ)
    (i j : ℕ) :
    J (edge α) (diag α) (fun k => gram μ α k j) i =
      ∫ y, J (edge α) (diag α) (q α y) i * q α y j ∂μ := by
  by_cases hi : i=0
  · subst i
    simp [J, gram]
    have HE : (fun y => (edge α 0*q α y 1+diag α 0*q α y 0)*q α y j) =
      (fun y => edge α 0*(q α y 1*q α y j)+diag α 0*(q α y 0*q α y j)) := by
      funext y; ring
    rw [HE]
    have H := integral_add ((hprod 1 j).const_mul (edge α 0)) ((hprod 0 j).const_mul (diag α 0))
    simp only [Pi.add_apply] at H
    rw [H,integral_const_mul,integral_const_mul]
  · simp only [J,if_neg hi,gram]
    have HE : (fun y => (edge α i*q α y (i+1)+edge α (i-1)*q α y (i-1)+diag α i*q α y i)*q α y j) =
      (fun y => edge α i*(q α y (i+1)*q α y j)+edge α (i-1)*(q α y (i-1)*q α y j)+diag α i*(q α y i*q α y j)) := by
      funext y; ring
    rw [HE]
    have H1 := (hprod (i+1) j).const_mul (edge α i)
    have H2 := (hprod (i-1) j).const_mul (edge α (i-1))
    have H3 := (hprod i j).const_mul (diag α i)
    have H := integral_add (H1.add H2) H3
    have H' := integral_add H1 H2
    simp only [Pi.add_apply] at H H'
    rw [H,H']
    simp_rw [integral_const_mul]

theorem gram_jacobi_commutes (μ : Measure ℝ) (α : ℝ) (hα : 0<α)
    (hprod : ∀ i j, Integrable (fun y => q α y i*q α y j) μ)
    (i j : ℕ) :
    J (edge α) (diag α) (fun k => gram μ α k j) i =
      J (edge α) (diag α) (fun k => gram μ α i k) j := by
  rw [show (fun k => gram μ α i k)=(fun k => gram μ α k i) by funext k; exact gram_symm _ _ _ _,
    gram_jacobi_left μ α hprod i j, gram_jacobi_left μ α hprod j i]
  congr 1
  funext y
  rw [jacobi_q α y i hα, jacobi_q α y j hα]
  ring

/-- Full orthonormality follows from the scalar normalized basis moments
and product integrability, for any measure on the spectral variable y.
For the explicit Gamma density, these hypotheses remain to be proved. -/
theorem orthogonality_of_basis_moments (μ : Measure ℝ) (α : ℝ) (hα : 0<α)
    (hb : ∀ k, Integrable (fun y => basis α y k) μ ∧
      (∫ y, basis α y k ∂μ)=1)
    (hprod : ∀ i j, Integrable (fun y => q α y i*q α y j) μ) :
    ∀ i j, (∫ y, q α y i*q α y j ∂μ) = delta i j := by
  have hd : ∀ i, edge α i ≠ 0 := by
    intro i
    unfold edge
    exact neg_ne_zero.mpr (mul_ne_zero (by positivity) (by positivity))
  have h0 : ∀ j, gram μ α 0 j=if j=0 then 1 else 0 := by
    intro j
    unfold gram
    have hq0 : ∀ y : ℝ, q α y 0 = 1 := by intro y; simp [q,coeff,basis]
    simp_rw [hq0,one_mul]
    exact q_moment_from_basis μ α hb j
  exact gram_from_initial_moments (edge α) (diag α) hd (gram μ α)
    (gram_jacobi_commutes μ α hα hprod) h0

end IntegralReduction

#print axioms jacobi_q
#print axioms q_moment_from_basis
#print axioms gram_jacobi_commutes
#print axioms orthogonality_of_basis_moments

end DualHahnGram
