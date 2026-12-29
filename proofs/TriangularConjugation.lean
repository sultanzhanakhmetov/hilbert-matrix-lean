import TriangularFactorization
import Mathlib.Analysis.Normed.Algebra.Exponential

open Filter NormedSpace
open scoped Topology
namespace TriangularConjugation
open TriangularFactorization
set_option maxHeartbeats 1200000

section Ring
variable {R : Type*} [Ring R]

theorem cross_commutator (P Q X Y : R) (hPQ : P+Q=1) (hP : P*P=P)
    (hX : P*X*Q=0) (hY : Q*Y*P=0) (hXY : Commute X Y) :
    (P*X*P)*(P*Y*P)-(P*Y*P)*(P*X*P)=(P*Y*Q)*(Q*X*P) := by
  have hQ : Q*Q=Q := by
    have E : Q=1-P := by rw [← hPQ]; abel
    rw [E]
    calc
      _ = 1-P-P+P*P := by noncomm_ring
      _ = _ := by rw [hP]; abel
  have H1 : P*X*Y*P=P*X*P*Y*P := by
    calc
      _ = P*X*(P+Q)*Y*P := by rw [hPQ,mul_one]
      _ = P*X*P*Y*P+(P*X*Q)*Y*P := by noncomm_ring
      _ = _ := by rw [hX,zero_mul,zero_mul,add_zero]
  have H2 : P*Y*X*P=P*Y*P*X*P+P*Y*Q*X*P := by
    calc
      _ = P*Y*(P+Q)*X*P := by rw [hPQ,mul_one]
      _ = _ := by noncomm_ring
  have H3 : P*X*Y*P=P*Y*X*P := by rw [mul_assoc P X Y,hXY.eq,← mul_assoc]
  have H4 : (P*Y*Q)*(Q*X*P)=P*Y*Q*X*P := by
    calc
      _ = P*Y*(Q*Q)*X*P := by noncomm_ring
      _ = _ := by rw [hQ]
  rw [H4]
  calc
    _ = P*X*P*Y*P-P*Y*P*X*P := by
      rw [show P*X*P*(P*Y*P)=P*X*(P*P)*Y*P by noncomm_ring,
        show P*Y*P*(P*X*P)=P*Y*(P*P)*X*P by noncomm_ring,hP]
    _ = _ := by rw [← H1,H3,H2]; abel

theorem cross_conjugation (P Q Y A Ai : R) (hPQ : P+Q=1) (hP : P*P=P)
    (hQ : Q*Q=Q) (h0 : P*Q=0) (h1 : Q*P=0)
    (hY : Q*Y*P=0) (hA : P*A*Q=0) (hAA : A*Ai=1) (hYA : Commute Y A) :
    (P*Y*Q)*(Q*A*P*(P*Ai*P))=
      (P*A*P+Q)*(P*Y*P)*(P*Ai*P+Q)-P*Y*P := by
  have H1 : P*Y*Q*A*P=P*Y*A*P-P*Y*P*A*P := by
    have E : P*Y*A*P=P*Y*(P+Q)*A*P := by rw [hPQ,mul_one]
    rw [E]
    noncomm_ring
  have H2 : P*Y*A*P=P*A*P*Y*P := by
    calc
      _ = P*A*Y*P := by rw [mul_assoc P Y A,hYA.eq,← mul_assoc]
      _ = P*A*(P+Q)*Y*P := by rw [hPQ,mul_one]
      _ = P*A*P*Y*P+P*A*(Q*Y*P) := by noncomm_ring
      _ = _ := by rw [hY,mul_zero,add_zero]
  have H3 : P*A*P*Ai*P=P := by
    have E : P*A*Ai*P=P*A*(P+Q)*Ai*P := by rw [hPQ,mul_one]
    have E' : P*A*(P+Q)*Ai*P=P*A*P*Ai*P+(P*A*Q)*Ai*P := by noncomm_ring
    rw [E',hA,zero_mul,zero_mul,add_zero] at E
    rw [← E,mul_assoc P A Ai,hAA,mul_one,hP]
  calc
    _ = P*Y*(Q*Q)*A*P*(P*Ai*P) := by noncomm_ring
    _ = (P*Y*Q*A*P)*(P*Ai*P) := by rw [hQ]
    _ = (P*A*P*Y*P-P*Y*P*A*P)*(P*Ai*P) := by rw [H1,H2]
    _ = P*A*P*Y*(P*P)*Ai*P-P*Y*(P*A*P*P*Ai*P) := by noncomm_ring
    _ = P*A*P*Y*P*Ai*P-P*Y*P := by
      rw [hP,show P*A*P*P*Ai*P=P*A*(P*P)*Ai*P by noncomm_ring,hP,H3]
    _ = _ := by
      rw [show (P*A*P+Q)*(P*Y*P)*(P*Ai*P+Q) =
        P*A*(P*P)*Y*(P*P)*Ai*P+(Q*P)*Y*(P*P)*Ai*P+
        P*A*(P*P)*Y*(P*Q)+(Q*P)*Y*(P*Q) by noncomm_ring,hP,h0,h1]
      simp

theorem compress_pow (P Q A : R) (hPQ : P+Q=1) (hP : P*P=P) (hA : P*A*Q=0) (n : ℕ) :
    (P*A*P)^(n+1)=P*A^(n+1)*P := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hPQ0 : P*Q=0 := by
      have E : Q=1-P := by rw [← hPQ]; abel
      rw [E,mul_sub,mul_one,hP,sub_self]
    have H : P*A^(n+1)*Q=0 := triangular_pow P Q A hPQ hPQ0 hA _
    change (P*A*P)^(n+1+1)=P*A^(n+1+1)*P
    rw [pow_succ _ (n+1),ih,pow_succ A (n+1)]
    calc
      _ = P*A^(n+1)*(P*P)*A*P := by noncomm_ring
      _ = P*A^(n+1)*P*A*P := by rw [hP]
      _ = P*A^(n+1)*(P+Q)*A*P := by
        rw [show P*A^(n+1)*(P+Q)*A*P=P*A^(n+1)*P*A*P+(P*A^(n+1)*Q)*A*P by noncomm_ring,H,zero_mul,zero_mul,add_zero]
      _ = _ := by rw [hPQ,mul_one]; noncomm_ring

end Ring

section Banach
variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

theorem compress_exp (P Q A : R) (hPQ : P+Q=1) (hP : P*P=P) (hA : P*A*Q=0) (s : ℝ) :
    NormedSpace.exp ℝ (s • (P*A*P))=P*NormedSpace.exp ℝ (s • A)*P+Q := by
  have hAP : P*(s • A)*P=s • (P*A*P) := by rw [mul_smul_comm,smul_mul_assoc]
  have hA' : P*(s • A)*Q=0 := by rw [mul_smul_comm,smul_mul_assoc,hA,smul_zero]
  rw [← hAP]
  rw [congrFun (NormedSpace.exp_eq_tsum (𝕂:=ℝ) (𝔸:=R)) (P*(s • A)*P),
    congrFun (NormedSpace.exp_eq_tsum (𝕂:=ℝ) (𝔸:=R)) (s • A)]
  have H := NormedSpace.expSeries_summable' (𝕂:=ℝ) (s • A)
  have H' := NormedSpace.expSeries_summable' (𝕂:=ℝ) (P*(s • A)*P)
  rw [H'.tsum_eq_zero_add,H.tsum_eq_zero_add]
  simp only [Nat.factorial_zero,Nat.cast_one,inv_one,pow_zero,one_smul,mul_add,add_mul,mul_one,hP]
  rw [show P+(P*(∑' n : ℕ, ((n+1).factorial:ℝ)⁻¹ • (s • A)^(n+1))*P)+Q =
      P+Q+(P*(∑' n : ℕ, ((n+1).factorial:ℝ)⁻¹ • (s • A)^(n+1))*P) by abel,hPQ]
  congr 1
  have HS := (summable_nat_add_iff 1).mpr H
  rw [← HS.tsum_mul_left,← (HS.mul_left P).tsum_mul_right]
  apply tsum_congr
  intro n
  rw [compress_pow P Q (s • A) hPQ hP hA',mul_smul_comm,smul_mul_assoc]

#print axioms cross_commutator
#print axioms cross_conjugation
#print axioms compress_exp
end Banach
end TriangularConjugation
