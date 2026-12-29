import HilbertProbabilityParity
import HilbertTheorem11
open Complex Finset
namespace HilbertProbabilityAsymptotic
open HilbertStatement HilbertProbabilityParity
set_option maxHeartbeats 1000000

/-- Section 8: the asymptotic follows from the generating function of the cited GP proposition.
    The probability distribution and cited identity are explicit premises, not axioms. -/
theorem parity_asymptotic (p:ℕ→ℕ→ℝ)
    (hEven:∀ n r, r∈range (2*n+1) → ¬Even r → p n r=0)
    (hGF:∀ n, (∑ r∈range (2*n+1), (p n r:ℂ)*Complex.exp ((Real.pi:ℂ)*I*(r:ℂ)/2))=
      (detHilbert n (1/2) 2:ℂ)):
    let a:=frequency 2
    let κ:=exponent a
    let d:=fun n=>(∑ r∈(range (2*n+1)).filter (fun r=>r%4=0),p n r) -
      (∑ r∈(range (2*n+1)).filter (fun r=>r%4=2),p n r)
    0<A (1/2) a 2 ∧ ∃ C:ℝ,0≤C ∧ ∃ n₀:ℕ,∀ n≥n₀,
      let N:ℝ:=(n:ℝ)-1/4
      0<N ∧ |N^(-κ)*d n-A (1/2) a 2*Real.cos (a*Real.log N+theta (1/2) a 2)|≤C/N^2:=by
  have H:=HilbertTheorem11.theorem11 (1/2) 2 (by norm_num) (by norm_num)
  have E (n:ℕ):=(parity_difference n (p n) (hEven n) (hGF n))
  dsimp only
  simp only [E]
  obtain ⟨hA,C,hC,n₀,hN⟩:=H
  refine ⟨hA,C,hC,n₀,?_⟩
  intro n hn
  have Hn:=hN n hn
  dsimp only at Hn
  rw [show ((1/2:ℝ)-1)/2= -(1/4) by norm_num] at Hn
  simpa only [sub_eq_add_neg] using Hn

#print axioms parity_asymptotic
end HilbertProbabilityAsymptotic
