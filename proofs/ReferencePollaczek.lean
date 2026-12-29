import DualHahnCore

namespace ReferencePollaczek
open DualHahnCore
set_option maxHeartbeats 1000000

noncomputable def p (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 2*x
  | n+2 => (2*x*p x (n+1)-((n:ℝ)+1)*p x n)/((n:ℝ)+2)

theorem p_recurrence (x : ℝ) (n : ℕ) :
    2*x*p x (n+1)=((n:ℝ)+2)*p x (n+2)+((n:ℝ)+1)*p x n := by
  rw [p]
  field_simp
  <;> ring

theorem p_even_recurrence (x : ℝ) (n : ℕ) :
    4*x^2*p x (n+2)=((n:ℝ)+3)*((n:ℝ)+4)*p x (n+4)+
      (((n:ℝ)+3)^2+((n:ℝ)+2)^2)*p x (n+2)+
      ((n:ℝ)+2)*((n:ℝ)+1)*p x n := by
  have h0 := p_recurrence x n
  have h1 := p_recurrence x (n+1)
  have h2 := p_recurrence x (n+2)
  push_cast at h1 h2
  linear_combination (2*x)*h1 + ((n:ℝ)+3)*h2 + ((n:ℝ)+2)*h0

theorem p_parity (x : ℝ) (n : ℕ) : p (-x) n=(-1:ℝ)^n*p x n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [p]
  | one => simp [p]
  | more n h0 h1 =>
    rw [p,p,h0,h1,pow_succ,pow_succ]
    ring

noncomputable def s (x : ℝ) (j : ℕ) := (-1:ℝ)^j*p x (2*j)

theorem s_zero (x : ℝ) : s x 0=1 := by simp [s,p]

theorem s_one (x : ℝ) : s x 1=(1/2:ℝ)-2*x^2 := by
  norm_num [s,p]
  ring

theorem s_recurrence (x : ℝ) (j : ℕ) :
    ((j:ℝ)+2)*((j:ℝ)+3/2)*(s x (j+1)-s x (j+2))+
    ((j:ℝ)+1)*((j:ℝ)+1/2)*(s x (j+1)-s x j) =
    (x^2+1/4)*s x (j+1) := by
  have H := p_even_recurrence x (2*j)
  push_cast at H
  unfold s
  rw [pow_succ,pow_succ,pow_succ]
  simp only [show 2*(j+1)=2*j+2 by omega,show 2*(j+2)=2*j+4 by omega]
  linear_combination ((-1:ℝ)^j)/4*H

theorem reference_polynomial (x : ℝ) (j : ℕ) : s x j=q (1/2) (x^2) j := by
  induction j using Nat.twoStepInduction with
  | zero => simp [s_zero,q,coeff,basis]
  | one =>
    rw [s_one]
    norm_num [q,Finset.sum_range_succ,coeff,basis]
    ring
  | more j h0 h1 =>
    have H := s_recurrence x j
    have Q := dual_hahn_recurrence (1/2) (x^2) (j+1) (by omega) (by norm_num)
    push_cast at Q
    rw [h0,h1] at H
    have E : ((j:ℝ)+2)*((j:ℝ)+3/2)*(s x (j+2)-q (1/2) (x^2) (j+2))=0 := by
      linear_combination Q-H
    have hpos : ((j:ℝ)+2)*((j:ℝ)+3/2)≠0 := by positivity
    exact sub_eq_zero.mp ((mul_eq_zero.mp E).resolve_left hpos)

theorem p_even_q (x : ℝ) (j : ℕ) :
    p x (2*j)=(-1:ℝ)^j*q (1/2) (x^2) j := by
  have H := reference_polynomial x j
  unfold s at H
  have E : (-1:ℝ)^j*(-1:ℝ)^j=1 := by rw [← mul_pow]; norm_num
  rw [← H,← mul_assoc,E,one_mul]

#print axioms p_recurrence
#print axioms p_even_recurrence
#print axioms p_parity
#print axioms reference_polynomial
#print axioms p_even_q
end ReferencePollaczek
