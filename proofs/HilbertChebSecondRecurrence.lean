import HilbertChebOperatorBound
import HilbertSquareConjugation
open Finset
namespace HilbertChebSecondRecurrence
open ChebyshevDifference ChebyshevCommutator HilbertSquareConjugation
set_option maxHeartbeats 1000000
variable {A : Type*} [Ring A]

def force (x p:A) (n:ℕ) : A := 4*d p x*d p (T x (n+1))+2*d p (d p x)*T x (n+1)

theorem d2_recurrence (x p:A) (n:ℕ) :
    d p (d p (T x (n+2)))=2*x*d p (d p (T x (n+1)))-d p (d p (T x n))+force x p n := by
  rw [T]
  unfold force d
  noncomm_ring

def drive (x p:A) (n:ℕ) : A := ∑ j∈range n,U x (n-1-j)*force x p j

theorem drive_recurrence (x p:A) (n:ℕ) :
    drive x p (n+2)=2*x*drive x p (n+1)-drive x p n+force x p (n+1) := by
  unfold drive
  rw [sum_range_succ,sum_range_succ,sum_range_succ]
  have E : ∑ j∈range n,U x (n+2-1-j)*force x p j =
      2*x*(∑ j∈range n,U x (n+1-1-j)*force x p j)-
      (∑ j∈range n,U x (n-1-j)*force x p j) := by
    rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    rw [show n+2-1-j=(n-1-j)+2 by omega,show n+1-1-j=(n-1-j)+1 by omega,U]
    noncomm_ring
  rw [E]
  simp only [show n+2-1-(n+1)=0 by omega,show n+2-1-n=1 by omega,
    show n+1-1-n=0 by omega,U,one_mul]
  noncomm_ring

theorem d2_T (x p:A) (n:ℕ) :
    d p (d p (T x (n+1)))=U x n*d p (d p x)+drive x p n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [T,U,drive]
  | one =>
    rw [d2_recurrence]
    simp [T,U,drive,d_one,force]
    simp [d]
  | more n ih₀ ih₁ =>
    rw [d2_recurrence,ih₁,ih₀,U,drive_recurrence]
    noncomm_ring

#print axioms d2_recurrence
#print axioms drive_recurrence
#print axioms d2_T
end HilbertChebSecondRecurrence
