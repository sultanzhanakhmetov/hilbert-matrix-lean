import Mathlib.NumberTheory.Transcendental.Lindemann.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Localization.Integral
open Matrix Polynomial
namespace HilbertAlgebraicNonzero
noncomputable def hilbert (n : ℕ) (α : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of (fun i j => ((i : ℝ)+(j : ℝ)+α)⁻¹)

noncomputable def detHilbert (n : ℕ) (α β : ℝ) : ℝ :=
  (1 - (β/Real.pi) • hilbert n α).det
set_option maxHeartbeats 1500000

-- The only external input is transcendence of π. Mathlib v4.24.0
-- has the analytic part of Lindemann–Weierstrass, not the final theorem.
theorem det_nonzero_of_transcendental_pi_inv (α β:ℝ) (ha:1/2≤α)
    (hα:IsAlgebraic ℚ α) (hβ:IsAlgebraic ℚ β)
    (hpi:Transcendental ℚ ((Real.pi)⁻¹)) (n:ℕ):detHilbert n α β≠0:=by
  let F:=algebraicClosure ℚ ℝ
  let αF:F:=⟨α,mem_algebraicClosure_iff.mpr hα⟩
  let βF:F:=⟨β,mem_algebraicClosure_iff.mpr hβ⟩
  let M:Matrix (Fin n) (Fin n) F:=Matrix.of (fun i j=>βF*((i.val:F)+(j.val:F)+αF)⁻¹)
  let P:Matrix (Fin n) (Fin n) F[X]:=1-(Polynomial.X:F[X]) • M.map Polynomial.C
  let p:F[X]:=P.det
  have h0:Polynomial.eval 0 p=1:=by
    change (Polynomial.evalRingHom (0:F)) P.det=1
    rw [(Polynomial.evalRingHom (0:F)).map_det]
    have E:P.map (Polynomial.evalRingHom (0:F))=1:=by
      ext i j
      by_cases h:i=j <;> simp [P,Matrix.sub_apply,Matrix.smul_apply,Matrix.map_apply,smul_eq_mul,Matrix.one_apply,h]
    change (P.map (Polynomial.evalRingHom (0:F))).det=1
    rw [E,Matrix.det_one]
  have hp:p≠0:=by intro h;rw [h] at h0;simp at h0
  let e: F[X]→+*ℝ := Polynomial.eval₂RingHom (algebraMap F ℝ) (Real.pi⁻¹)
  have HM:P.map e=1-(β/Real.pi) • hilbert n α:=by
    ext i j
    have HE (i j:Fin n):e (C (M i j))=β*((i:ℝ)+(j:ℝ)+α)⁻¹:=by
      simp [e,M,αF,βF]
    have Hmap (i j:Fin n): e ((X:F[X]) * C (M i j))=Real.pi⁻¹*(β*((i:ℝ)+(j:ℝ)+α)⁻¹):=by
      rw [map_mul,HE]
      simp [e]
    by_cases h:i=j <;> simp only [P,Matrix.map_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,map_sub,Hmap,Matrix.one_apply,h,if_true,if_false,map_one,map_zero,hilbert,Matrix.of_apply,div_eq_mul_inv] <;> ring

  have He:e p=detHilbert n α β:=by
    unfold p detHilbert
    rw [e.map_det]
    change (P.map e).det=_
    rw [HM]
  have ht:Transcendental F (Real.pi⁻¹):=hpi.extendScalars F
  have hh:Polynomial.aeval (Real.pi⁻¹) p≠0:=by
    rw [transcendental_iff_injective] at ht
    intro hz
    apply hp
    exact ht (hz.trans (map_zero _).symm)
  rw [← He]
  exact hh

theorem det_nonzero_of_transcendental_pi (α β:ℝ) (ha:1/2≤α)
    (hα:IsAlgebraic ℚ α) (hβ:IsAlgebraic ℚ β)
    (hpi:Transcendental ℚ Real.pi) (n:ℕ):detHilbert n α β≠0:=by
  apply det_nonzero_of_transcendental_pi_inv α β ha hα hβ _ n
  intro H
  apply hpi
  have Hm:=mem_algebraicClosure_iff.mpr H
  have HE:Real.pi∈algebraicClosure ℚ ℝ:=by
    simpa only [inv_inv] using (algebraicClosure ℚ ℝ).inv_mem Hm
  exact mem_algebraicClosure_iff.mp HE

#print axioms det_nonzero_of_transcendental_pi
#print axioms det_nonzero_of_transcendental_pi_inv
theorem pi_transcendental_rat : Transcendental ℚ Real.pi := by
  intro H
  exact Real.transcendental_pi ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).mpr H)

theorem det_nonzero (α β:ℝ) (ha:1/2≤α)
    (hα:IsAlgebraic ℚ α) (hβ:IsAlgebraic ℚ β) (n:ℕ):
    detHilbert n α β≠0:=
  det_nonzero_of_transcendental_pi α β ha hα hβ pi_transcendental_rat n

#print axioms Real.transcendental_pi
#print axioms pi_transcendental_rat
#print axioms det_nonzero
end HilbertAlgebraicNonzero
