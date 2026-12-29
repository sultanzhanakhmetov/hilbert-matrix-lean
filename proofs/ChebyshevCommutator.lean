import ChebyshevDifference

open Finset
namespace ChebyshevCommutator
open ChebyshevDifference
set_option maxHeartbeats 1000000

section Algebra
variable {A : Type*} [Ring A]

def d (p x : A) : A := p*x-x*p

theorem d_add (p x y : A) : d p (x+y)=d p x+d p y := by unfold d; noncomm_ring
theorem d_sub (p x y : A) : d p (x-y)=d p x-d p y := by unfold d; noncomm_ring
theorem d_mul (p x y : A) : d p (x*y)=d p x*y+x*d p y := by unfold d; noncomm_ring
theorem d_one (p : A) : d p 1=0 := by simp [d]
theorem d_two (p : A) : d p 2=0 := by unfold d; noncomm_ring

def mix (x z : A) (n : ℕ) : A :=
  ∑ j∈range n, U x (n-1-j)*z*T x (j+1)

theorem mix_recurrence (x z : A) (n : ℕ) :
    mix x z (n+2)=2*x*mix x z (n+1)-mix x z n+z*T x (n+2) := by
  unfold mix
  rw [sum_range_succ,sum_range_succ,sum_range_succ]
  have E : ∑ j∈range n, U x (n+2-1-j)*z*T x (j+1) =
      2*x*(∑ j∈range n, U x (n+1-1-j)*z*T x (j+1))-
      (∑ j∈range n, U x (n-1-j)*z*T x (j+1)) := by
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

theorem dT_recurrence (p x : A) (n : ℕ) :
    d p (T x (n+2))=2*x*d p (T x (n+1))-d p (T x n)+2*d p x*T x (n+1) := by
  rw [T,d_sub,d_mul,d_mul,d_two,zero_mul,zero_add]
  noncomm_ring

theorem d_T (p x : A) (n : ℕ) :
    d p (T x (n+1))=U x n*d p x+2*mix x (d p x) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [T,U,mix]
  | one =>
    rw [dT_recurrence]
    simp [T,U,mix,d_one]
    noncomm_ring
  | more n ih₀ ih₁ =>
    rw [dT_recurrence,ih₁,ih₀,U,mix_recurrence]
    noncomm_ring

theorem T_commute (x : A) (n : ℕ) : Commute x (T x n) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [T]
  | one => exact Commute.refl _
  | more n ih₀ ih₁ =>
    have H : Commute x (2*x) := by rw [two_mul]; exact (Commute.refl x).add_right (Commute.refl x)
    rw [T]
    exact (H.mul_right ih₁).sub_right ih₀

theorem U_commute (x : A) (n : ℕ) : Commute x (U x n) := by
  have H : Commute x (2*x) := by rw [two_mul]; exact (Commute.refl x).add_right (Commute.refl x)
  induction n using Nat.twoStepInduction with
  | zero => simp [U]
  | one => exact H
  | more n ih₀ ih₁ => rw [U]; exact (H.mul_right ih₁).sub_right ih₀

theorem T_star [StarRing A] (x : A) (hx : star x=x) (n : ℕ) : star (T x n)=T x n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [T]
  | one => simpa [T] using hx
  | more n ih₀ ih₁ =>
    rw [T,star_sub,star_mul,star_mul,ih₁,ih₀,hx,star_ofNat]
    have H : Commute (2*x) (T x (n+1)) := by
      rw [two_mul]
      exact (T_commute x _).add_left (T_commute x _)
    rw [show x*2=2*x by noncomm_ring,← H.eq]

theorem U_star [StarRing A] (x : A) (hx : star x=x) (n : ℕ) : star (U x n)=U x n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [U]
  | one => simp [U,star_mul,hx,two_mul]
  | more n ih₀ ih₁ =>
    rw [U,star_sub,star_mul,star_mul,ih₁,ih₀,hx,star_ofNat]
    have H : Commute (2*x) (U x (n+1)) := by
      rw [two_mul]
      exact (U_commute x _).add_left (U_commute x _)
    rw [show x*2=2*x by noncomm_ring,← H.eq]

end Algebra

#print axioms d_T
#print axioms T_commute
#print axioms T_star
#print axioms U_star
end ChebyshevCommutator
