import ReferenceMomentRecurrence

open Finset
open scoped BigOperators
namespace WeightedDelannoy
set_option maxHeartbeats 1000000

noncomputable def c (a : ℂ) (m k : ℕ) : ℂ := (m.choose k:ℂ)*a^(m-k)

theorem c_zero (a : ℂ) (m : ℕ) : c a m 0=a^m := by simp [c]

theorem c_vanish (a : ℂ) (m k : ℕ) (h : m<k) : c a m k=0 := by
  simp [c,Nat.choose_eq_zero_of_lt h]

theorem c_step (a : ℂ) (m k : ℕ) :
    c a (m+1) (k+1)-a*c a m (k+1)=c a m k := by
  by_cases h : k≤m
  · by_cases e : k=m
    · subst k
      rw [c_vanish a m (m+1) (by omega)]
      simp [c]
    · have hm : k<m := lt_of_le_of_ne h e
      unfold c
      rw [Nat.choose_succ_succ,show m+1-(k+1)=m-k by omega,
        ← show m-(k+1)+1=m-k by omega,pow_succ]
      push_cast
      ring
  · rw [c_vanish a (m+1) (k+1) (by omega),c_vanish a m (k+1) (by omega),
      c_vanish a m k (by omega)]
    ring

noncomputable def f (a g : ℂ) (m n : ℕ) : ℂ := ∑' k : ℕ, c a m k*c a n k*g^k

theorem f_terms_summable (a g : ℂ) (m n : ℕ) :
    Summable (fun k : ℕ => c a m k*c a n k*g^k) := by
  apply summable_of_ne_finset_zero (s:=range (m+1))
  intro k hk
  rw [c_vanish a m k (by simpa [mem_range,Nat.lt_succ_iff] using hk),zero_mul,zero_mul]

theorem f_left (a g : ℂ) (m : ℕ) : f a g m 0=a^m := by
  unfold f
  rw [tsum_eq_sum (s:={0})]
  · simp [c_zero]
  · intro k hk
    rw [c_vanish a 0 k (by simp at hk; omega),mul_zero,zero_mul]

theorem f_right (a g : ℂ) (n : ℕ) : f a g 0 n=a^n := by
  unfold f
  rw [tsum_eq_sum (s:={0})]
  · simp [c_zero]
  · intro k hk
    rw [c_vanish a 0 k (by simp at hk; omega),zero_mul,zero_mul]

theorem f_rec (a g : ℂ) (m n : ℕ) :
    f a g (m+1) (n+1)=a*f a g m (n+1)+a*f a g (m+1) n+(g-a^2)*f a g m n := by
  have H1 := f_terms_summable a g (m+1) (n+1)
  have H2 := (f_terms_summable a g m (n+1)).mul_left a
  have H3 := (f_terms_summable a g (m+1) n).mul_left a
  have H4 := (f_terms_summable a g m n).mul_left (a^2)
  let q := fun k : ℕ => (c a (m+1) k-a*c a m k)*(c a (n+1) k-a*c a n k)*g^k
  have Eq (k : ℕ) : q k=c a (m+1) k*c a (n+1) k*g^k-
      a*(c a m k*c a (n+1) k*g^k)-
      a*(c a (m+1) k*c a n k*g^k)+a^2*(c a m k*c a n k*g^k) := by
    unfold q
    ring
  have HS : Summable q := (((H1.sub H2).sub H3).add H4).congr (fun k => (Eq k).symm)
  have H : (∑' k, q k)=f a g (m+1) (n+1)-a*f a g m (n+1)-a*f a g (m+1) n+a^2*f a g m n := by
    unfold f
    simp_rw [Eq]
    rw [(((H1.sub H2).sub H3)).tsum_add H4, (H1.sub H2).tsum_sub H3,H1.tsum_sub H2,tsum_mul_left,tsum_mul_left,tsum_mul_left]
  have H' : (∑' k, q k)=g*f a g m n := by
    rw [HS.tsum_eq_zero_add]
    have E0 : q 0=0 := by unfold q; rw [c_zero,c_zero,c_zero,c_zero]; simp [pow_succ']
    rw [E0,zero_add]
    unfold f
    rw [← tsum_mul_left]
    apply tsum_congr
    intro k
    unfold q
    rw [c_step,c_step,pow_succ]
    ring
  rw [H'] at H
  linear_combination -H

open ReferenceCoefficientRecurrence ReferenceMomentRecurrence

/-- Explicit weighted Delannoy coefficients for the actual Fourier
moments, deduced solely from the previously verified recurrence. -/
theorem moment_explicit (t : ℝ) (m n : ℕ) :
    moment t m n=(C t)⁻¹*f (J t/C t) (1+(J t/C t)^2) m n := by
  let a := J t/C t
  let g := 1+a^2
  let F := fun m n => (C t)⁻¹*f a g m n
  have hC := C_ne_zero t
  have E (m n : ℕ) : C t*F m n=f a g m n := by
    unfold F
    rw [← mul_assoc,mul_inv_cancel₀ hC,one_mul]
  have EJ (m n : ℕ) : J t*F m n=a*f a g m n := by unfold F a; ring
  symm
  apply moment_unique t F
  · rw [E,f_left,pow_zero]
  · intro j
    rw [E,EJ,f_left,f_left,pow_succ]
    ring
  · intro j
    rw [E,EJ,f_right,f_right,pow_succ]
    ring
  · intro i j
    rw [E,E,EJ,EJ,f_rec]
    unfold g
    ring

#print axioms c_step
#print axioms f_left
#print axioms f_right
#print axioms f_rec
#print axioms moment_explicit
end WeightedDelannoy
