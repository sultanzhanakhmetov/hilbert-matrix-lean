import HilbertInverseBasisBound
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

open Filter Set
open scoped Topology Matrix
namespace HilbertInverseBasis
open HilbertAnalytic HilbertReciprocalSinc HilbertInverseBasisBound
set_option maxHeartbeats 1000000

abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ

noncomputable def basis (X L h a : ℝ) : Mat :=
  !![trig false (L+h) a/Real.sqrt (X+1),trig true (L+h) a/Real.sqrt (X+1);
     trig false L a/Real.sqrt X,trig true L a/Real.sqrt X]

noncomputable def inverseBasis (X L h a : ℝ) : Mat :=
  !![-invEntry true (X+1) h L a,invEntry true X h (L+h) a;
     invEntry false (X+1) h L a,-invEntry false X h (L+h) a]

theorem basis_det (X L h a : ℝ) (hX : 0<X) :
    (basis X L h a).det= -(h*Real.sinc (a*h))/Real.sqrt (X*(X+1)) := by
  rw [basis,Matrix.det_fin_two_of]
  exact transfer_det a L h X hX

theorem inverseBasis_eq (X L h a : ℝ) (hX : 0<X) (hh : 0<h) (hs : |a*h|≤1) :
    inverseBasis X L h a=(basis X L h a)⁻¹ := by
  have hx : Real.sqrt X≠0 := (Real.sqrt_pos.mpr hX).ne'
  have hy : Real.sqrt (X+1)≠0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  have hS : Real.sinc (a*h)≠0 := by have H := sinc_ge_half hs; linarith
  rw [Matrix.inv_def,basis_det X L h a hX,Real.sqrt_mul hX.le,basis,Matrix.adjugate_fin_two_of,inverseBasis]
  simp only [Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [invEntry,recipSinc,trig] <;> field_simp

theorem inverseBasis_bound :
    ∃ C : ℝ, 0≤C ∧ ∀ X : ℝ, 1≤X → ∀ L : ℝ, 0≤L → ∀ a : ℝ,
      let h := Real.log (1+1/X)
      |a*h|≤1 → ∀ (m : ℕ), m≤5 → ∀ i j : Fin 2,
      |iteratedDeriv m (fun z => inverseBasis X L h z i j) a|≤C*X*Real.sqrt X*(1+L)^6 := by
  obtain ⟨C,hC,H⟩ := invEntry_bound
  refine ⟨C,hC,?_⟩
  intro X hX L hL a h ha m hm i j
  have hhp : 0<h := (inverse_factor_bound X hX).1
  have hh1 : h≤1 := (inverse_factor_bound X hX).2.1
  have hL1 : L+h∈Icc L (L+1) := ⟨by linarith,by linarith⟩
  have hL0 : L∈Icc L (L+1) := ⟨le_rfl,by linarith⟩
  have hX1 : X+1∈Icc X (X+1) := ⟨by linarith,le_rfl⟩
  have hX0 : X∈Icc X (X+1) := ⟨le_rfl,by linarith⟩
  fin_cases i <;> fin_cases j
  · change |iteratedDeriv m (-invEntry true (X+1) h L) a|≤_
    rw [iteratedDeriv_neg,abs_neg]
    exact H X hX L hL L hL0 (X+1) hX1 a ha true m hm
  · exact H X hX L hL (L+h) hL1 X hX0 a ha true m hm
  · exact H X hX L hL L hL0 (X+1) hX1 a ha false m hm
  · change |iteratedDeriv m (-invEntry false X h (L+h)) a|≤_
    rw [iteratedDeriv_neg,abs_neg]
    exact H X hX L hL (L+h) hL1 X hX0 a ha false m hm

#print axioms basis_det
#print axioms inverseBasis_eq
#print axioms inverseBasis_bound
end HilbertInverseBasis
