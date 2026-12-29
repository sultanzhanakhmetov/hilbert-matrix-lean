import HilbertSignBeta
open scoped BigOperators
namespace HilbertProbabilityParity
open Finset Complex HilbertStatement
set_option maxHeartbeats 1000000

theorem exp_even (r:ℕ) (hr:Even r):Complex.exp ((Real.pi:ℂ)*I*(r:ℂ)/2)=
  if r%4=0 then (1:ℂ) else -1:=by
  obtain ⟨k,hk⟩:=hr
  rw [hk]
  have E:((Real.pi:ℂ)*I*((k+k:ℕ):ℂ)/2)=k*((Real.pi:ℂ)*I):=by push_cast;ring
  rw [E,Complex.exp_nat_mul,Complex.exp_pi_mul_I]
  by_cases h:k%2=0
  · have he:Even k:=Nat.even_iff.mpr h
    have H:(k+k)%4=0:=by omega
    rw [if_pos H,he.neg_one_pow]
  · have ho:Odd k:=Nat.odd_iff.mpr (by omega)
    have H:(k+k)%4≠0:=by omega
    rw [if_neg H,ho.neg_one_pow]

/-- Consequence of the finite generating-function identity, stated explicitly as a hypothesis.
The input p is the distribution of the even real-eigenvalue count. -/
theorem parity_difference (n:ℕ) (p:ℕ→ℝ)
    (hEven:∀ r∈range (2*n+1), ¬Even r → p r=0)
    (hGF:(∑ r∈range (2*n+1), (p r:ℂ)*Complex.exp ((Real.pi:ℂ)*I*(r:ℂ)/2))=
      (detHilbert n (1/2) 2:ℂ)):
    (∑ r∈(range (2*n+1)).filter (fun r=>r%4=0),p r) -
    (∑ r∈(range (2*n+1)).filter (fun r=>r%4=2),p r)=detHilbert n (1/2) 2:=by
  classical
  have H:=congrArg Complex.re hGF
  simp only [Complex.re_sum,Complex.ofReal_re] at H
  rw [sum_filter,sum_filter,← sum_sub_distrib]
  refine (sum_congr rfl (fun r hr=>?_)).trans H
  by_cases h:Even r
  · rw [exp_even r h]
    have he:=Nat.even_iff.mp h
    by_cases h0:r%4=0
    · simp [h0,Complex.mul_re]
    · have h2:r%4=2:=by omega
      simp [h0,h2,Complex.mul_re]
  · rw [hEven r hr h];simp

theorem probability_switch (p:ℕ→ℕ→ℝ)
    (hEven:∀ n r, r∈range (2*n+1) → ¬Even r → p n r=0)
    (hGF:∀ n, (∑ r∈range (2*n+1), (p n r:ℂ)*Complex.exp ((Real.pi:ℂ)*I*(r:ℂ)/2))=
      (detHilbert n (1/2) 2:ℂ)):
    let d:=fun n=>(∑ r∈(range (2*n+1)).filter (fun r=>r%4=0),p n r) -
      (∑ r∈(range (2*n+1)).filter (fun r=>r%4=2),p n r)
    (∀ m:ℕ,∃ n≥m,0<d n) ∧ (∀ m:ℕ,∃ n≥m,d n<0):=by
  have H:=HilbertSignBeta.sign_beta (1/2) 2 (by norm_num) (by norm_num)
  have E (n:ℕ):=(parity_difference n (p n) (hEven n) (hGF n))
  dsimp only
  simpa only [E] using H

#print axioms exp_even
#print axioms parity_difference
#print axioms probability_switch
end HilbertProbabilityParity
