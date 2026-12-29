import ReferenceCoefficientRecurrence

open MeasureTheory Complex
open scoped Topology
namespace ReferenceMomentRecurrence
open ReferencePollaczek ReferenceJointSeries DoubleSeriesShift ReferenceCoefficientRecurrence
set_option maxHeartbeats 1000000

noncomputable def moment (t : ℝ) (m n : ℕ) : ℂ :=
  ∫ x : ℝ, exp (((t*x:ℝ):ℂ)*I)*((p x m*p x n:ℝ):ℂ)*(w x:ℂ)

theorem A_eq (t : ℝ) (m n : ℕ) :
    A t (m,n)=(1/8:ℂ)^(m+n)*moment t m n := by
  unfold A moment
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  unfold F
  push_cast
  rw [pow_add]
  ring

theorem C_ne_zero (t : ℝ) : C t≠0 := ofReal_ne_zero.mpr (Real.cosh_pos _).ne'

theorem moment_zero (t : ℝ) : C t*moment t 0 0=1 := by
  have H := coefficient_recurrence t (0,0)
  simp only [ReferenceCoefficientRecurrence.residual,B0,B1,B2,B3,shiftX,shiftY,swap,origin,if_pos rfl,mul_zero,sub_zero] at H
  rw [A_eq,pow_zero,one_mul] at H
  exact sub_eq_zero.mp H

theorem moment_left (t : ℝ) (m : ℕ) :
    C t*moment t (m+1) 0=J t*moment t m 0 := by
  have H := coefficient_recurrence t (m+1,0)
  simp [ReferenceCoefficientRecurrence.residual,B0,B1,B2,B3,shiftX,shiftY,swap,origin] at H
  rw [A_eq,A_eq] at H
  simp only [Nat.add_zero,pow_succ] at H
  have E : (1/8:ℂ)^m*(C t*moment t (m+1) 0-J t*moment t m 0)=0 := by
    linear_combination 8*H
  exact sub_eq_zero.mp ((mul_eq_zero.mp E).resolve_left (pow_ne_zero _ (by norm_num)))

theorem moment_right (t : ℝ) (n : ℕ) :
    C t*moment t 0 (n+1)=J t*moment t 0 n := by
  have H := coefficient_recurrence t (0,n+1)
  simp [ReferenceCoefficientRecurrence.residual,B0,B1,B2,B3,shiftX,shiftY,swap,origin] at H
  rw [A_eq,A_eq] at H
  simp only [Nat.zero_add,pow_succ] at H
  have E : (1/8:ℂ)^n*(C t*moment t 0 (n+1)-J t*moment t 0 n)=0 := by
    linear_combination 8*H
  exact sub_eq_zero.mp ((mul_eq_zero.mp E).resolve_left (pow_ne_zero _ (by norm_num)))

theorem moment_recurrence (t : ℝ) (m n : ℕ) :
    C t*moment t (m+1) (n+1) =
      C t*moment t m n+J t*moment t m (n+1)+J t*moment t (m+1) n := by
  have H := coefficient_recurrence t (m+1,n+1)
  simp [ReferenceCoefficientRecurrence.residual,B0,B1,B2,B3,shiftX,shiftY,swap,origin] at H
  simp_rw [A_eq] at H
  rw [show m+1+(n+1)=m+n+2 by omega,show m+(n+1)=m+n+1 by omega,show m+1+n=m+n+1 by omega] at H
  simp only [pow_succ] at H
  have E : (1/8:ℂ)^(m+n)*(C t*moment t (m+1) (n+1)-
      (C t*moment t m n+J t*moment t m (n+1)+J t*moment t (m+1) n))=0 := by
    linear_combination 64*H
  exact sub_eq_zero.mp ((mul_eq_zero.mp E).resolve_left (pow_ne_zero _ (by norm_num)))

theorem moment_unique (t : ℝ) (f : ℕ → ℕ → ℂ)
    (h0 : C t*f 0 0=1)
    (hl : ∀ m, C t*f (m+1) 0=J t*f m 0)
    (hr : ∀ n, C t*f 0 (n+1)=J t*f 0 n)
    (hm : ∀ m n, C t*f (m+1) (n+1)=
      C t*f m n+J t*f m (n+1)+J t*f (m+1) n) :
    ∀ m n, f m n=moment t m n := by
  intro m
  induction m with
  | zero =>
    intro n
    induction n with
    | zero => exact mul_left_cancel₀ (C_ne_zero t) (h0.trans (moment_zero t).symm)
    | succ n ih =>
      apply mul_left_cancel₀ (C_ne_zero t)
      rw [hr,ih,moment_right]
  | succ m ih =>
    intro n
    induction n with
    | zero =>
      apply mul_left_cancel₀ (C_ne_zero t)
      rw [hl,ih,moment_left]
    | succ n hn =>
      apply mul_left_cancel₀ (C_ne_zero t)
      rw [hm,ih,ih,hn,moment_recurrence]

#print axioms A_eq
#print axioms moment_zero
#print axioms moment_left
#print axioms moment_right
#print axioms moment_recurrence
#print axioms moment_unique
end ReferenceMomentRecurrence
