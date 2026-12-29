import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

open Matrix Finset Equiv
open scoped BigOperators
namespace FiniteJacobi
set_option maxHeartbeats 1000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem perm_other_moved (σ : Perm ι) (hσ : σ≠1) (i : ι) : ∃ j : ι, j≠i ∧ σ j≠j := by
  by_contra! h
  apply hσ
  ext j
  change σ j=j
  by_cases hj : j=i
  · subst j
    by_contra hi
    have H : σ (σ i)=σ i := h _ hi
    exact hi (σ.injective H)
  · exact h j hj

theorem det_deriv_at_one (A : ℝ→Matrix ι ι ℝ) (D : Matrix ι ι ℝ) (s : ℝ) (hA : A s=1)
    (hd : ∀ i j,HasDerivAt (fun t => A t i j) (D i j) s) :
    HasDerivAt (fun t => (A t).det) D.trace s := by
  let E (σ : Perm ι) := ((Equiv.Perm.sign σ:ℤ):ℝ)
  let F (σ : Perm ι) := ∑ i : ι, (∏ j∈univ.erase i, A s (σ j) j)*D (σ i) i
  have HF (σ : Perm ι) : HasDerivAt (fun t => E σ*(∏ i : ι,A t (σ i) i)) (E σ*F σ) s := by
    have H := HasDerivAt.fun_finset_prod (u:=univ) (fun i (_ : i∈univ) => hd (σ i) i)
    exact H.const_mul _
  have H := HasDerivAt.fun_sum (u:=univ) (fun σ (_ : σ∈univ) => HF σ)
  have HE : (fun t => (A t).det)=fun t => ∑ σ : Perm ι,E σ*(∏ i : ι,A t (σ i) i) := by
    funext t
    rw [Matrix.det_apply']
  rw [HE]
  convert H using 1
  symm
  rw [Finset.sum_eq_single (1:Perm ι)]
  · simp [E,F,hA,Matrix.trace,Matrix.one_apply]
  · intro σ hσ hne
    suffices HF0 : F σ=0 by rw [HF0,mul_zero]
    unfold F
    apply Finset.sum_eq_zero
    intro i hi
    obtain ⟨j,hji,hj⟩ := perm_other_moved σ hne i
    have HP : (∏ j∈univ.erase i,A s (σ j) j)=0 := by
      apply Finset.prod_eq_zero (i:=j)
      · exact mem_erase.mpr ⟨hji,mem_univ _⟩
      · simp [hA,Matrix.one_apply,hj]
    rw [HP,zero_mul]
  · simp

theorem det_deriv_jacobi (A : ℝ→Matrix ι ι ℝ) (D C : Matrix ι ι ℝ) (s : ℝ)
    (hAC : A s*C=1) (hCA : C*A s=1)
    (hd : ∀ i j,HasDerivAt (fun t => A t i j) (D i j) s) :
    HasDerivAt (fun t => (A t).det) ((A s).det*(C*D).trace) s := by
  have HC : ∀ i j,HasDerivAt (fun t => (C*A t) i j) ((C*D) i j) s := by
    intro i j
    simp only [Matrix.mul_apply]
    exact HasDerivAt.fun_sum (fun k _ => (hd k j).const_mul (C i k))
  have H := (det_deriv_at_one (fun t => C*A t) (C*D) s hCA HC).const_mul ((A s).det)
  have HD : (A s).det*C.det=1 := by rw [← Matrix.det_mul,hAC,Matrix.det_one]
  have HE : (fun t => (A s).det*(C*A t).det)=fun t => (A t).det := by
    funext t
    rw [Matrix.det_mul,← mul_assoc,HD,one_mul]
  rwa [HE] at H

theorem logdet_deriv_jacobi (A : ℝ→Matrix ι ι ℝ) (D C : Matrix ι ι ℝ) (s : ℝ)
    (hAC : A s*C=1) (hCA : C*A s=1)
    (hd : ∀ i j,HasDerivAt (fun t => A t i j) (D i j) s) :
    HasDerivAt (fun t => Real.log ((A t).det)) ((C*D).trace) s := by
  have Hdet : (A s).det≠0 := by
    have H : (A s).det*C.det=1 := by rw [← Matrix.det_mul,hAC,Matrix.det_one]
    intro hz
    simp [hz] at H
  have H := (det_deriv_jacobi A D C s hAC hCA hd).log Hdet
  convert H using 1
  field_simp

#print axioms det_deriv_at_one
#print axioms det_deriv_jacobi
#print axioms logdet_deriv_jacobi
end FiniteJacobi
