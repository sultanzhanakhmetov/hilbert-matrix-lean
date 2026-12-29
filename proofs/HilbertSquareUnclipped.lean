import HilbertUnclippedWeight
open Filter Set
open scoped Topology ENNReal InnerProductSpace
namespace HilbertSquareUnclipped
open HilbertUnclippedWeight HilbertBoundedDiagonal HilbertSchurTest
set_option maxHeartbeats 1500000

theorem square_min (L x:ℝ) (hL:0≤L) (hx:0≤x) : min (L^2) (x^2)=(min L x)^2 := by
  rcases le_total L x with H|H
  · rw [min_eq_left H,min_eq_left (pow_le_pow_left₀ hL H 2)]
  · rw [min_eq_right H,min_eq_right (pow_le_pow_left₀ hx H 2)]

theorem trunc_square_eq (w:ℕ→ℝ) (hw:∀ j,1≤w j) (L:ℝ) (hL:1≤L) :
    truncWeight (fun j=>w j^2) (fun j=>by nlinarith [hw j]) (L^2) (by nlinarith)=
      (truncWeight w hw L hL)^2 := by
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext j
  rw [show (truncWeight w hw L hL)^2=(truncWeight w hw L hL)*(truncWeight w hw L hL) from pow_two _,ContinuousLinearMap.mul_apply]
  unfold truncWeight
  rw [diagOp_apply,diagOp_apply,diagOp_apply,square_min L (w j) (by linarith) (by linarith [hw j])]
  ring

theorem trunc_inv_square_eq (w:ℕ→ℝ) (hw:∀ j,1≤w j) (L:ℝ) (hL:1≤L) :
    truncInverse (fun j=>w j^2) (fun j=>by nlinarith [hw j]) (L^2) (by nlinarith)=
      (truncInverse w hw L hL)^2 := by
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext j
  rw [show (truncInverse w hw L hL)^2=(truncInverse w hw L hL)*(truncInverse w hw L hL) from pow_two _,ContinuousLinearMap.mul_apply]
  unfold truncInverse inverseWeight
  rw [diagOp_apply,diagOp_apply,diagOp_apply]
  change (min (L^2) (w j^2))⁻¹*x j=(min L (w j))⁻¹*((min L (w j))⁻¹*x j)
  rw [square_min L (w j) (by linarith) (by linarith [hw j]),← inv_pow]
  ring

theorem square_unclipped_exists (A:Seq→L[ℝ] Seq) (w:ℕ→ℝ) (hw:∀ j,1≤w j)
    (C:ℝ) (hC:0≤C)
    (H:∀ L (hL:1≤L), ‖(truncWeight w hw L hL)^2*A*(truncInverse w hw L hL)^2‖≤C) :
    ∃ B:Seq→L[ℝ] Seq, ‖B‖≤C ∧ ∀ x i,
      B x i=w i^2*A (inverseWeight (fun j=>w j^2) (fun j=>by nlinarith [hw j]) x) i := by
  apply unclipped_exists A (fun j=>w j^2) (fun j=>by nlinarith [hw j]) C hC
  intro L hL
  let R:=Real.sqrt L
  have hR:1≤R:=Real.one_le_sqrt.mpr hL
  have E:R^2=L:=Real.sq_sqrt (by linarith)
  have HH:=H R hR
  rw [←trunc_square_eq w hw R hR,←trunc_inv_square_eq w hw R hR] at HH
  simpa only [E] using HH

#print axioms square_min
#print axioms trunc_square_eq
#print axioms trunc_inv_square_eq
#print axioms square_unclipped_exists
end HilbertSquareUnclipped
