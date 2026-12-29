import HilbertSquareConjugation
import HilbertChebSecondNorm
import HilbertTailInverseWeight
open Filter Set
open scoped Topology
namespace HilbertSquareInverseAlgebra
open ChebyshevCommutator HilbertSquareConjugation
set_option maxHeartbeats 1500000
variable {A:Type*} [NormedRing A] [NormOneClass A]

theorem d_inverse (K V W:A) (hVK:V*K=1) (hKV:K*V=1) :
    d W V= -(V*d W K*V) := by
  unfold d
  have H: V*(W*K-K*W)*V=V*W*K*V-V*K*W*V := by noncomm_ring
  rw [H,mul_assoc (V*W) K V,hKV,mul_one,hVK,one_mul]
  noncomm_ring

theorem d_inverse_bounds (K V W:A) (hVK:V*K=1) (hKV:K*V=1)
    (M C:ℝ) (hM:0≤M) (hC:0≤C) (hV:‖V‖≤M)
    (h1:‖d W K‖≤C) (h2:‖d W (d W K)‖≤C) :
    ‖d W V‖≤M^2*C ∧ ‖d W (d W V)‖≤2*M^3*C^2+M^2*C := by
  have H1 : ‖V*d W K*V‖≤M^2*C := by
    calc
      _ ≤ (‖V‖*‖d W K‖)*‖V‖:=(norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ (M*C)*M:=by gcongr
      _ = _:=by ring
  refine ⟨by rw [d_inverse K V W hVK hKV,norm_neg];exact H1,?_⟩
  rw [d2_inverse W K V hKV hVK]
  have HT : ‖2*V*d W K*V*d W K*V‖≤2*M^3*C^2 := by
    calc
      _ ≤ ((((2*‖V‖)*‖d W K‖)*‖V‖)*‖d W K‖)*‖V‖ := by
        have H:‖(2:A)*V‖≤2*‖V‖:=(norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (HilbertChebSecondNorm.norm_two) (norm_nonneg _))
        exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right H (norm_nonneg _))) (norm_nonneg _))) (norm_nonneg _))) (norm_nonneg _))
      _ ≤ ((((2*M)*C)*M)*C)*M := by gcongr
      _ = _ := by ring
  have HS : ‖V*d W (d W K)*V‖≤M^2*C := by
    calc
      _ ≤ (‖V‖*‖d W (d W K)‖)*‖V‖:=(norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ (M*C)*M:=by gcongr
      _ = _:=by ring
  exact (norm_sub_le _ _).trans (add_le_add HT HS)

theorem square_inverse_conjugate (K V W J:A) (hVK:V*K=1) (hKV:K*V=1)
    (hWJ:W*J=1) (hJ:‖J‖≤1) (M C:ℝ) (hM:0≤M) (hC:0≤C) (hV:‖V‖≤M)
    (h1:‖d W K‖≤C) (h2:‖d W (d W K)‖≤C) :
    ‖W^2*V*J^2‖≤M+3*M^2*C+2*M^3*C^2 := by
  have HWJ:(1+(W-1))*J=1:=by rw [show 1+(W-1)=W by noncomm_ring,hWJ]
  have Hd (x:A):d (W-1) x=d W x:=by unfold d;noncomm_ring
  have H:=square_conjugate_norm (W-1) V J hJ HWJ
  rw [show 1+(W-1)=W by noncomm_ring,Hd,Hd] at H
  obtain ⟨H1,H2⟩:=d_inverse_bounds K V W hVK hKV M C hM hC hV h1 h2
  exact H.trans (by linarith)

#print axioms d_inverse
#print axioms d_inverse_bounds
#print axioms square_inverse_conjugate
end HilbertSquareInverseAlgebra
