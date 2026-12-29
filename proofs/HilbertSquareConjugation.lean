import HilbertWeightConjugation
import HilbertInverseWeightAlgebra
open Filter Set
open scoped Topology
namespace HilbertSquareConjugation
open ChebyshevCommutator HilbertWeightConjugation
set_option maxHeartbeats 1000000
section Algebra
variable {A : Type*} [Ring A]
theorem d2_mul (P x y:A) : d P (d P (x*y))=d P (d P x)*y+2*d P x*d P y+x*d P (d P y) := by
  unfold d
  noncomm_ring
theorem d2_inverse (P x y:A) (hxy:x*y=1) (hyx:y*x=1) :
    d P (d P y)=2*y*d P x*y*d P x*y-y*d P (d P x)*y := by
  have Hd : d P y= -y*d P x*y := by
    calc
      _ = y*(x*d P y) := by rw [← mul_assoc,hyx,one_mul]
      _ = _ := by
        have H:=d_mul P x y
        rw [hxy,d_one] at H
        rw [show x*d P y= -(d P x*y) by exact eq_neg_of_add_eq_zero_right H.symm]
        noncomm_ring
  calc
    _ = d P (-y*d P x*y) := congrArg (d P) Hd
    _ = -(d P y*d P x*y+y*d P (d P x)*y+y*d P x*d P y) := by
      unfold d
      noncomm_ring
    _ = _ := by rw [Hd];noncomm_ring
end Algebra

section Norm
variable {A : Type*} [NormedRing A] [NormOneClass A]
theorem square_conjugate_norm (P x J:A) (hJ:‖J‖≤1) (hPJ:(1+P)*J=1) :
    ‖(1+P)^2*x*J^2‖≤‖x‖+2*‖d P x‖+‖d P (d P x)‖ := by
  have E : (1+P)^2*x*J^2=x+2*d P x*J+d P (d P x)*J^2 := by
    calc
      _ = x*((1+P)*((1+P)*J)*J)+2*d P x*((1+P)*J)*J+d P (d P x)*J^2 := by
        unfold d
        noncomm_ring
      _ = _ := by simp only [hPJ,mul_one,one_mul]
  rw [E]
  have H2:‖J^2‖≤1:= (norm_pow_le _ _).trans (by simpa using pow_le_pow_left₀ (norm_nonneg J) hJ 2)
  calc
    _ ≤ ‖x+2*d P x*J‖+‖d P (d P x)*J^2‖:=norm_add_le _ _
    _ ≤ ‖x‖+‖2*d P x*J‖+‖d P (d P x)*J^2‖:=add_le_add_right (norm_add_le _ _) _
    _ ≤ _ := by
      have H := (norm_mul_le (2*d P x) J).trans (mul_le_of_le_one_right (norm_nonneg _) hJ)
      have Hn : ‖(2:A)‖≤2 := by
        simpa only [one_add_one_eq_two, norm_one] using norm_add_le (1:A) (1:A)
      have H' := (norm_mul_le (2:A) (d P x)).trans (mul_le_mul_of_nonneg_right Hn (norm_nonneg _))
      have H'' := (norm_mul_le (d P (d P x)) (J^2)).trans (mul_le_of_le_one_right (norm_nonneg _) H2)
      linarith
end Norm
#print axioms d2_mul
#print axioms d2_inverse
#print axioms square_conjugate_norm
end HilbertSquareConjugation
