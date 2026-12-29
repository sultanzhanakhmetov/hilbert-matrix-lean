import HilbertCore
import DualHahnCore
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.LinearAlgebra.Matrix.Block

open MeasureTheory Set Filter Finset Matrix
open scoped BigOperators
namespace ProjectedGramFactor
open DualHahnCore

noncomputable def E (y : ℝ) : ℝ := 1/(y+1/4)
noncomputable def d (α : ℝ) (j : ℕ) : ℝ := ((j:ℝ)+1)*(α+j)

/-- Coefficients of the polynomial part of E B_j in the normalized
Newton basis. B_j(-1/4)=0 for j>0, and B_0=1. -/
noncomputable def T (α : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | j+1, k => (if k=j then 1/d α j else 0) +
      ((j:ℝ)*((j:ℝ)+1)/d α j)*T α j k

theorem T_zero (α : ℝ) {j k : ℕ} (h : j ≤ k) : T α j k=0 := by
  induction j generalizing k with
  | zero => rfl
  | succ j ih =>
    rw [T,if_neg (by omega),ih (by omega),mul_zero,add_zero]

theorem T_eval (α y : ℝ) (ha : 0<α) (hy : y+1/4≠0)
    (n j : ℕ) (hj : j<n) :
    E y*basis α y j =
      (∑ k : Fin n, T α j k*basis α y k)+(if j=0 then E y else 0) := by
  induction j with
  | zero => simp [T,basis]
  | succ j ih =>
    have hj0 : j<n := by omega
    have hd : d α j≠0 := by unfold d; positivity
    have H := basis_step α y j ha
    have HE : E y*basis α y (j+1) =
      (basis α y j+(j:ℝ)*((j:ℝ)+1)*(E y*basis α y j))/d α j := by
      apply (eq_div_iff hd).mpr
      have hE : E y*(y+1/4)=1 := by unfold E; exact div_mul_cancel₀ _ hy
      unfold d
      linear_combination -(E y)*H + basis α y j*hE
    rw [HE,ih hj0]
    simp only [T,if_neg (Nat.succ_ne_zero j),add_zero,add_mul,Finset.sum_add_distrib]
    have Hs : (∑ k : Fin n, (if (k:ℕ)=j then 1/d α j else 0)*basis α y k) =
        (1/d α j)*basis α y j := by
      rw [Finset.sum_eq_single (⟨j,hj0⟩:Fin n)]
      · simp
      · intro k hk hne
        have hk' : (k:ℕ)≠j := fun h => hne (Fin.ext h)
        simp [hk']
      · simp
    have HT : (∑ k : Fin n, (((j:ℝ)*((j:ℝ)+1)/d α j)*T α j k)*basis α y k) =
        ((j:ℝ)*((j:ℝ)+1)/d α j)*(∑ k : Fin n, T α j k*basis α y k) := by
      simp_rw [mul_assoc,← Finset.mul_sum]
    rw [Hs,HT]
    by_cases h : j=0
    · subst j
      norm_num [d,T]
      ring
    · rw [if_neg h]
      ring

noncomputable def U (α C : ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun k j => (if k=j then 1 else 0)-C*T α j k

theorem U_det (α C : ℝ) (n : ℕ) : (U α C n).det=1 := by
  rw [Matrix.det_of_upperTriangular]
  · simp [U,T_zero α (le_refl _)]
  · intro i j hij
    have hh : (j:ℕ) ≤ (i:ℕ) := by exact le_of_lt hij
    have hij' : j < i := hij
    simp [U,ne_of_gt hij',T_zero α hh]

theorem U_eval (α C y : ℝ) (ha : 0<α) (hy : y+1/4≠0) (n : ℕ) (j : Fin n) :
    (1-C*E y)*basis α y j =
      (∑ k : Fin n, U α C n k j*basis α y k) -
        C*(if (j:ℕ)=0 then E y else 0) := by
  have H := T_eval α y ha hy n j j.isLt
  unfold U
  simp only [sub_mul,Finset.sum_sub_distrib,mul_assoc,← Finset.mul_sum]
  have Hδ : (∑ k : Fin n, (if k=j then (1:ℝ) else 0)*basis α y k)=basis α y j := by
    classical simp
  rw [Hδ]
  linear_combination (-C)*H

noncomputable def eval (α a : ℝ) (n : ℕ) : Fin n → ℝ := fun k => basis α (a^2) k
noncomputable def e0 (n : ℕ) : Fin n → ℝ := fun k => if (k:ℕ)=0 then 1 else 0

theorem eval_U (α a : ℝ) (ha : 0<α) (n : ℕ) :
    Matrix.replicateRow Unit (eval α a n)*U α (a^2+1/4) n =
      Matrix.replicateRow Unit (e0 n) := by
  ext i j
  simp only [Matrix.mul_apply,Matrix.replicateRow_apply,eval,e0]
  have H := U_eval α (a^2+1/4) (a^2) ha (by positivity) n j
  have he : (a^2+1/4)*E (a^2)=1 := by unfold E; field_simp [show a^2+1/4≠0 by positivity]
  rw [he,sub_self,zero_mul] at H
  simp_rw [mul_comm (basis α (a^2) _) _]
  by_cases hj : (j:ℕ)=0
  · rw [if_pos hj] at H ⊢
    linarith
  · rw [if_neg hj,mul_zero,sub_zero] at H
    rw [if_neg hj]
    linarith

/-- All Gram matrices below are in the normalized Newton basis. The
change to the orthonormal q basis is unimodular (up to sign). -/
noncomputable def Hgram (μ : Measure ℝ) (α : ℝ) (h : ℝ → ℝ) (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ := fun i j => ∫ y, basis α y i*basis α y j*h y ∂μ

noncomputable def Evec (μ : Measure ℝ) (α : ℝ) (h : ℝ → ℝ) (n : ℕ) : Fin n → ℝ :=
  fun i => ∫ y, basis α y i*h y*E y ∂μ

noncomputable def Ggram (μ : Measure ℝ) (α C : ℝ) (h : ℝ → ℝ) (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ := fun i j => ∫ y, basis α y i*basis α y j*h y*(1-C*E y) ∂μ

theorem Ggram_factor (μ : Measure ℝ) (α C : ℝ) (ha : 0<α) (h : ℝ → ℝ) (n : ℕ)
    (hs : ∀ᵐ y ∂μ, y+1/4≠0)
    (hi : ∀ i j : Fin n, Integrable (fun y => basis α y i*basis α y j*h y) μ)
    (he : ∀ i : Fin n, Integrable (fun y => basis α y i*h y*E y) μ) :
    Ggram μ α C h n = Hgram μ α h n*U α C n -
      Matrix.replicateCol Unit (fun i => C*Evec μ α h n i)*Matrix.replicateRow Unit (e0 n) := by
  ext i j
  unfold Ggram Hgram Evec
  simp only [Matrix.sub_apply,Matrix.mul_apply,Matrix.replicateCol_apply,Matrix.replicateRow_apply,Finset.univ_unique,Finset.sum_singleton,e0]
  have HE : (fun y => basis α y i*basis α y j*h y*(1-C*E y)) =ᵐ[μ]
      fun y => (∑ k : Fin n, U α C n k j*(basis α y i*basis α y k*h y)) -
        (C*(if (j:ℕ)=0 then 1 else 0))*(basis α y i*h y*E y) := by
    filter_upwards [hs] with y hy
    have H := U_eval α C y ha hy n j
    have HH : (∑ k : Fin n, U α C n k j*(basis α y i*basis α y k*h y)) =
        basis α y i*h y*(∑ k : Fin n, U α C n k j*basis α y k) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      ring
    rw [HH]
    by_cases hj : (j:ℕ)=0 <;> simp [hj] at H ⊢ <;>
      linear_combination (basis α y i*h y)*H
  rw [integral_congr_ae HE,integral_sub (integrable_finset_sum _ (fun k _ => (hi i k).const_mul _))
    ((he i).const_mul _),integral_finset_sum _ (fun k _ => (hi i k).const_mul _),integral_const_mul]
  simp_rw [integral_const_mul,mul_comm (U α C n _ _) _]
  ring

theorem factor_exact (μ : Measure ℝ) (α a : ℝ) (ha : 0<α) (h : ℝ → ℝ) (n : ℕ)
    (hs : ∀ᵐ y ∂μ, y+1/4≠0)
    (hi : ∀ i j : Fin n, Integrable (fun y => basis α y i*basis α y j*h y) μ)
    (he : ∀ i : Fin n, Integrable (fun y => basis α y i*h y*E y) μ)
    (p : Fin n → ℝ) (hp : Hgram μ α h n *ᵥ p=Evec μ α h n) :
    (Ggram μ α (a^2+1/4) h n).det =
      (a^2+1/4)*(Hgram μ α h n).det*(E (a^2)-eval α a n ⬝ᵥ p) := by
  let C := a^2+1/4
  have hC : C*E (a^2)=1 := by unfold C E; field_simp [show a^2+1/4≠0 by positivity]
  apply HilbertOscillations.projected_rank_one_det (U α C n) (U_det α C n) p (eval α a n)
    C (E (a^2)) (Hgram μ α h n).det hC _
  rw [← Matrix.det_mul]
  congr 1
  rw [Ggram_factor μ α C ha h n hs hi he,Matrix.add_mul,Matrix.one_mul,
    Matrix.mul_add,Matrix.mul_assoc (Matrix.replicateCol Unit (fun i => -C*p i)),
    eval_U α a ha n,← Matrix.mul_assoc (Hgram μ α h n)]
  have Hcol : Hgram μ α h n*Matrix.replicateCol Unit (fun i => -C*p i) =
      Matrix.replicateCol Unit (fun i => -C*Evec μ α h n i) := by
    ext i j
    have H := congrFun hp i
    simp only [Matrix.mulVec,dotProduct] at H
    simp only [Matrix.mul_apply,Matrix.replicateCol_apply,mul_left_comm _ (-C) _,← Finset.mul_sum,H]
  rw [Hcol]
  ext i j
  simp [Matrix.mul_apply,Matrix.replicateCol_apply,Matrix.replicateRow_apply]
  ring

#print axioms T_eval
#print axioms U_det
#print axioms eval_U
#print axioms factor_exact
end ProjectedGramFactor
