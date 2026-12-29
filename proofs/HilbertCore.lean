import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-!
Formalization of Sultan Zhanakhmetov,
"Oscillatory asymptotics for generalized Hilbert determinants beyond the spectral threshold",
Hexagon 2612.09139. This file contains only the finite algebraic core. The full proofs
are in HilbertTheorem11 and the Verified16 / Verified18 entry points.
-/

open Matrix BigOperators

namespace HilbertOscillations

noncomputable def hilbert (n : ℕ) (α : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => ((i : ℝ) + (j : ℝ) + α)⁻¹

noncomputable def D (n : ℕ) (α β : ℝ) : ℝ :=
  (1 - (β / Real.pi) • hilbert n α).det

def d {n : ℕ} (α : ℝ) (i : Fin n) : ℝ :=
  ((i : ℝ) + 1) * ((i : ℝ) + α)

def tailSum (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i.val ≤ j.val then 1 else 0

def shift (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if j.val = i.val + 1 then 1 else 0

def difference (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := 1 - shift n

theorem difference_mul_tailSum (n : ℕ) :
    difference n * tailSum n = 1 := by
  rw [difference, Matrix.sub_mul, Matrix.one_mul]
  ext i j
  simp only [Matrix.sub_apply, Matrix.mul_apply, tailSum, shift, Matrix.one_apply]
  by_cases h : i.val + 1 < n
  · let k : Fin n := ⟨i.val + 1, h⟩
    have hs : (∑ x : Fin n,
        (if x.val = i.val + 1 then (1 : ℝ) else 0) *
          (if x.val ≤ j.val then 1 else 0)) =
        (if k.val ≤ j.val then 1 else 0) := by
      rw [Finset.sum_eq_single k]
      · simp [k]
      · intro b _ hb
        have hne : b.val ≠ i.val + 1 := by
          intro he
          apply hb
          apply Fin.ext
          exact he
        simp [hne]
      · simp
    rw [hs]
    by_cases hij : i = j
    · subst j
      simp [k]
    · have hv : i.val ≠ j.val := fun he => hij (Fin.ext he)
      by_cases hl : i.val < j.val
      · have h₁ : i.val ≤ j.val := by omega
        have h₂ : k.val ≤ j.val := by dsimp [k]; omega
        simp [hij, h₁, h₂]
      · have h₁ : ¬ i.val ≤ j.val := by omega
        have h₂ : ¬ k.val ≤ j.val := by dsimp [k]; omega
        simp [hij, h₁, h₂]
  · have hz : (∑ x : Fin n,
        (if x.val = i.val + 1 then (1 : ℝ) else 0) *
          (if x.val ≤ j.val then 1 else 0)) = 0 := by
      apply Finset.sum_eq_zero
      intro x _
      have hx : x.val ≠ i.val + 1 := by have := x.isLt; omega
      simp [hx]
    rw [hz, sub_zero]
    by_cases hij : i = j
    · subst j
      simp
    · have hv : i.val ≠ j.val := fun he => hij (Fin.ext he)
      have h₁ : ¬ i.val ≤ j.val := by have := j.isLt; omega
      simp [hij, h₁]

theorem tailSum_mul_difference (n : ℕ) :
    tailSum n * difference n = 1 :=
  Matrix.mul_eq_one_comm.mp (difference_mul_tailSum n)

/-- Right shift acting on vectors, with the Dirichlet boundary value zero. -/
theorem shift_mulVec (n : ℕ) (u : Fin n → ℝ) (i : Fin n) :
    (shift n *ᵥ u) i = if h : i.val+1 < n then u ⟨i.val+1,h⟩ else 0 := by
  simp only [Matrix.mulVec, dotProduct, shift]
  by_cases h : i.val+1 < n
  · rw [dif_pos h]
    let k : Fin n := ⟨i.val+1,h⟩
    rw [Finset.sum_eq_single k]
    · simp [k]
    · intro b _ hb
      have hne : b.val ≠ i.val+1 := fun he => hb (Fin.ext he)
      simp [hne]
    · simp
  · rw [dif_neg h]
    apply Finset.sum_eq_zero
    intro b _
    have hb : b.val ≠ i.val+1 := by have := b.isLt; omega
    simp [hb]

/-- The transpose shift acting on vectors, with zero incoming flux at j=0. -/
theorem shift_transpose_mulVec (n : ℕ) (u : Fin n → ℝ) (i : Fin n) :
    ((shift n)ᵀ *ᵥ u) i = if h : 0 < i.val then
      u ⟨i.val-1, by have := i.isLt; omega⟩ else 0 := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, shift]
  by_cases h : 0 < i.val
  · rw [dif_pos h]
    let k : Fin n := ⟨i.val-1,by have := i.isLt; omega⟩
    rw [Finset.sum_eq_single k]
    · have hk : i.val = k.val+1 := by dsimp [k]; omega
      simp [hk]
    · intro b _ hb
      have hne : i.val ≠ b.val+1 := by
        intro he
        apply hb
        apply Fin.ext
        dsimp [k]
        omega
      simp [hne]
    · simp
  · rw [dif_neg h]
    apply Finset.sum_eq_zero
    intro b _
    have hb : i.val ≠ b.val+1 := by omega
    simp [hb]

/-- Finite Dirichlet compression of the divergence-form tridiagonal operator (2.3).
The last difference uses the boundary value u_n=0. -/
noncomputable def M (n : ℕ) (α : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (difference n)ᵀ * diagonal (d α) * difference n

/-- The factored finite matrix really has the divergence form of equation (2.3). -/
theorem M_mulVec (n : ℕ) (α : ℝ) (u : Fin n → ℝ) (i : Fin n) :
    (M n α *ᵥ u) i =
      let v : Fin n → ℝ := fun j =>
        d α j * (u j - if h : j.val+1 < n then u ⟨j.val+1,h⟩ else 0)
      v i - if h : 0 < i.val then
        v ⟨i.val-1,by have := i.isLt; omega⟩ else 0 := by
  let v : Fin n → ℝ := fun j =>
    d α j * (u j - if h : j.val+1 < n then u ⟨j.val+1,h⟩ else 0)
  have hv : diagonal (d α) *ᵥ (difference n *ᵥ u) = v := by
    ext j
    rw [Matrix.mulVec_diagonal, difference, Matrix.sub_mulVec, Matrix.one_mulVec]
    change d α j * (u j - (shift n *ᵥ u) j) = _
    rw [shift_mulVec]
  unfold M
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hv, difference,
    Matrix.transpose_sub, Matrix.transpose_one, Matrix.sub_mulVec, Matrix.one_mulVec]
  change v i - ((shift n)ᵀ *ᵥ v) i = _
  rw [shift_transpose_mulVec]

/-- Finite Green matrix from (2.4), truncating the sum at n-1. -/
noncomputable def R (n : ℕ) (α : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  tailSum n * diagonal (fun k => (d α k)⁻¹) * (tailSum n)ᵀ

theorem d_pos {n : ℕ} {α : ℝ} (hα : 0 < α) (i : Fin n) : 0 < d α i := by
  unfold d
  positivity

theorem R_apply (n : ℕ) (α : ℝ) (i j : Fin n) :
    R n α i j = ∑ k : Fin n, if i.val ≤ k.val ∧ j.val ≤ k.val then (d α k)⁻¹ else 0 := by
  rw [R, Matrix.mul_apply]
  simp only [Matrix.transpose_apply, Matrix.mul_diagonal, tailSum]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hi : i.val ≤ k.val <;> by_cases hj : j.val ≤ k.val <;> simp [hi, hj]

theorem M_mul_R (n : ℕ) (α : ℝ) (hα : 0 < α) : M n α * R n α = 1 := by
  have hd : (diagonal (d α) : Matrix (Fin n) (Fin n) ℝ) *
      diagonal (fun k => (d α k)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst j
      simp [ne_of_gt (d_pos hα i)]
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  have ht : (difference n)ᵀ * (tailSum n)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, tailSum_mul_difference, Matrix.transpose_one]
  unfold M R
  calc
    ((difference n)ᵀ * diagonal (d α) * difference n) *
        (tailSum n * diagonal (fun k => (d α k)⁻¹) * (tailSum n)ᵀ)
        = (difference n)ᵀ * (diagonal (d α) *
          (difference n * tailSum n) * diagonal (fun k => (d α k)⁻¹)) *
          (tailSum n)ᵀ := by simp only [mul_assoc]
    _ = 1 := by rw [difference_mul_tailSum, mul_one, hd, mul_one, ht]

theorem R_eq_inv (n : ℕ) (α : ℝ) (hα : 0 < α) :
    (M n α)⁻¹ = R n α :=
  Matrix.inv_eq_right_inv (M_mul_R n α hα)

/-- The rank-one determinant step in Lemma 2.1 (finite-dimensional part).
The identification of the vectors with the polynomial projection is separate. -/
theorem rank_one_step {n : ℕ} (u v : Fin n → ℝ) :
    (1 + Matrix.replicateCol Unit u * Matrix.replicateRow Unit v).det =
      1 + v ⬝ᵥ u :=
  Matrix.det_one_add_replicateCol_mul_replicateRow u v

/-- A general form of the determinant reduction in (2.7):
if the polynomial part U has determinant one, a rank-one remainder factors off.
The projection/evaluation identity `r = E - p` is represented by the scalar e.
This does not assert that the spectral Gram matrix has this factorization. -/
theorem projected_rank_one_det {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (hU : U.det = 1) (p ev : Fin n → ℝ) (C e F : ℝ)
    (he : C*e = 1) (Dz : ℝ)
    (hDz : Dz = F * ((1 + Matrix.replicateCol Unit (fun i => -C*p i) *
      Matrix.replicateRow Unit ev) * U).det) :
    Dz = C * F * (e - ev ⬝ᵥ p) := by
  rw [hDz, Matrix.det_mul, hU, mul_one, rank_one_step]
  have hh : ev ⬝ᵥ (fun i => -C*p i) = -C * (ev ⬝ᵥ p) := by
    simp only [dotProduct, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hh]
  linear_combination -F * he

/-- Exact finite scalar Schur complement, the algebraic mechanism of (5.3).
The bottom-right block K is assumed invertible; the infinite compression
and its identification with F_n/F_{n+1} are not asserted here. -/
theorem scalar_schur_det {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ)
    [Invertible K] (a : ℝ) (z : Fin n → ℝ) :
    (Matrix.fromBlocks (fun (_ _ : Unit) => a)
      (Matrix.replicateRow Unit z) (Matrix.replicateCol Unit z) K).det =
      K.det * (a - (Matrix.replicateRow Unit z * ⅟K *
        Matrix.replicateCol Unit z) () ()) := by
  rw [Matrix.det_fromBlocks₂₂]
  congr 1
  rw [Matrix.det_unique]
  rfl

/-- Additive second-order errors can be multiplied without dividing by the
oscillatory factor (which may vanish). This is the elementary step in §5.2. -/
theorem multiply_errors (x y X Y e f δ a b : ℝ)
    (hx : |x-X| ≤ e*δ) (hy : |y-Y| ≤ f*δ)
    (hX : |X| ≤ a) (hY : |Y| ≤ b)
    (he : 0 ≤ e) (hf : 0 ≤ f) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |x*y-X*Y| ≤ (a*f+b*e+e*f)*δ := by
  have h1 : |(x-X)*(y-Y)| ≤ e*f*δ := by
    rw [abs_mul]
    calc
      |x-X| * |y-Y| ≤ (e*δ)*(f*δ) :=
        mul_le_mul hx hy (abs_nonneg _) (mul_nonneg he hδ)
      _ = (e*f*δ)*δ := by ring
      _ ≤ e*f*δ := mul_le_of_le_one_right (mul_nonneg (mul_nonneg he hf) hδ) hδ1
  have h2 : |X*(y-Y)| ≤ a*f*δ := by
    rw [abs_mul]
    calc
      |X| * |y-Y| ≤ a*(f*δ) := mul_le_mul hX hy (abs_nonneg _) ha
      _ = a*f*δ := by ring
  have h3 : |Y*(x-X)| ≤ b*e*δ := by
    rw [abs_mul]
    calc
      |Y| * |x-X| ≤ b*(e*δ) := mul_le_mul hY hx (abs_nonneg _) hb
      _ = b*e*δ := by ring
  calc
    |x*y-X*Y| = |X*(y-Y)+Y*(x-X)+(x-X)*(y-Y)| := by ring_nf
    _ ≤ |X*(y-Y)+Y*(x-X)|+|(x-X)*(y-Y)| := abs_add_le _ _
    _ ≤ |X*(y-Y)|+|Y*(x-X)|+|(x-X)*(y-Y)| := by
      exact add_le_add_right (abs_add_le _ _) _
    _ ≤ (a*f+b*e+e*f)*δ := by linarith

/-- The final multiplication in the proof of Theorem 1.1, conditional on
the normalized estimates (5.5), (5.6) and exact factorization (2.7).
No division by the cosine is used: the error remains additive at its zeros. -/
theorem combine_main_estimates
    (N κ C F r Dz L B φ e f : ℝ) (hN : 1 ≤ N)
    (hC : 0 ≤ C) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (he : 0 ≤ e) (hf : 0 ≤ f)
    (hDz : Dz = C*F*r)
    (hF : |N ^ (-(κ+1/2)) * F - L| ≤ e / N^2)
    (hr : |N ^ (1/2 : ℝ) * r - B * Real.cos φ| ≤ f / N^2) :
    |N ^ (-κ) * Dz - C*L*B*Real.cos φ| ≤
      C * (L*f+B*e+e*f) / N^2 := by
  have hNp : 0 < N := by linarith
  have hD : 0 ≤ (N^2)⁻¹ := by positivity
  have hD1 : (N^2)⁻¹ ≤ 1 := by
    apply (inv_le_one₀ (by positivity : 0 < N^2)).mpr
    nlinarith
  have hcos : |B * Real.cos φ| ≤ B := by
    rw [abs_mul, abs_of_nonneg hB]
    simpa using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one φ) hB
  have h := multiply_errors (N ^ (-(κ+1/2))*F) (N ^ (1/2 : ℝ)*r)
    L (B*Real.cos φ) e f (N^2)⁻¹ L B
    (by simpa [div_eq_mul_inv] using hF)
    (by simpa [div_eq_mul_inv] using hr) (by simp [abs_of_nonneg hL]) hcos
    he hf hD hD1 hL hB
  have hp : N ^ (-(κ+1/2)) * N ^ (1/2 : ℝ) = N ^ (-κ) := by
    rw [← Real.rpow_add hNp]
    congr 1
    ring
  have hprod : (N ^ (-(κ+1/2))*F) * (N ^ (1/2 : ℝ)*r) =
      N ^ (-κ) * F * r := by
    calc
      _ = (N ^ (-(κ+1/2)) * N ^ (1/2 : ℝ)) * F * r := by ring
      _ = _ := by rw [hp]
  rw [hprod] at h
  rw [hDz]
  have heq : N ^ (-κ) * (C*F*r) - C*L*B*Real.cos φ =
      C * (N ^ (-κ)*F*r - L*(B*Real.cos φ)) := by ring
  rw [heq, abs_mul, abs_of_nonneg hC]
  calc
    _ ≤ C * ((L*f+B*e+e*f)*(N^2)⁻¹) := mul_le_mul_of_nonneg_left h hC
    _ = _ := by rw [div_eq_mul_inv]; ring

/-- Statement skeleton of Theorem 1.1, only asserting existence of amplitude
and phase. The explicit constants and proof of the estimate remain to be formalized. -/
def OscillatoryEstimate (α β a κ : ℝ) : Prop :=
  ∃ A θ C : ℝ, 0 < A ∧ 0 ≤ C ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    let N : ℝ := (n : ℝ) + (α - 1)/2
    0 < N ∧
    |N ^ (-κ) * D n α β - A * Real.cos (a * Real.log N + θ)| ≤ C / N^2

#print axioms M_mulVec
#print axioms R_eq_inv
#print axioms R_apply
#print axioms rank_one_step
#print axioms multiply_errors
#print axioms projected_rank_one_det
#print axioms scalar_schur_det
#print axioms combine_main_estimates

end HilbertOscillations
