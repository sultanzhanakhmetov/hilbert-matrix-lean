import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Tactic

open Filter NormedSpace
open scoped Topology
namespace TriangularFactorization
set_option maxHeartbeats 1000000

section Ring
variable {R : Type*} [Ring R]

/-- Block vanishing is preserved by nonnegative powers. -/
theorem triangular_pow (P Q X : R) (hPQ : P+Q=1) (hzero : P*Q=0) (hX : P*X*Q=0) (n : ℕ) :
    P*X^n*Q=0 := by
  induction n with
  | zero => simpa using hzero
  | succ n ih =>
    rw [pow_succ]
    calc
      _ = P*X^n*(P+Q)*X*Q := by rw [hPQ,mul_one]; noncomm_ring
      _ = (P*X^n)*(P*X*Q)+(P*X^n*Q)*X*Q := by noncomm_ring
      _ = 0 := by rw [hX,ih]; simp

theorem comp_mul (P Q A B : R) (hPQ : P+Q=1) (hPP : P*P=P) (hQQ : Q*Q=Q)
    (h0 : P*Q=0) (h1 : Q*P=0) (hA : P*A*Q=0) :
    (P*A*P+Q)*(P*B*P+Q)=P*A*B*P+Q := by
  have H : P*A*B*P=P*A*(P+Q)*B*P := by rw [hPQ,mul_one]
  rw [H]
  calc
    _ = P*A*(P*P)*B*P+P*A*(P*Q)+(Q*P)*B*P+Q*Q := by noncomm_ring
    _ = _ := by
      rw [hPP,h0,h1,hQQ]
      have E : P*A*(P+Q)*B*P=P*A*P*B*P+(P*A*Q)*B*P := by noncomm_ring
      rw [E,hA]
      simp

theorem comp_mul_right (P Q A B : R) (hPQ : P+Q=1) (hPP : P*P=P) (hQQ : Q*Q=Q)
    (h0 : P*Q=0) (h1 : Q*P=0) (hB : Q*B*P=0) :
    (P*A*P+Q)*(P*B*P+Q)=P*A*B*P+Q := by
  have H : P*A*B*P=P*A*(P+Q)*B*P := by rw [hPQ,mul_one]
  rw [H]
  calc
    _ = P*A*(P*P)*B*P+P*A*(P*Q)+(Q*P)*B*P+Q*Q := by noncomm_ring
    _ = _ := by
      rw [hPP,h0,h1,hQQ]
      have E : P*A*(P+Q)*B*P=P*A*P*B*P+P*A*(Q*B*P) := by noncomm_ring
      rw [E,hB]
      simp

theorem inverse_unique (C D : R) (hCD : C*D=1) (hDC : D*C=1) : Ring.inverse C=D := by
  have HU : IsUnit C := ⟨⟨C,D,hCD,hDC⟩,rfl⟩
  calc
    _ = Ring.inverse C*1 := by simp
    _ = Ring.inverse C*(C*D) := by rw [hCD]
    _ = _ := by rw [← mul_assoc,Ring.inverse_mul_cancel _ HU,one_mul]

theorem block_inverse (P Q A Ai B Bi : R) (hPQ : P+Q=1) (hPP : P*P=P) (hQQ : Q*Q=Q)
    (h0 : P*Q=0) (h1 : Q*P=0) (hA : P*A*Q=0) (hAi : P*Ai*Q=0)
    (hB : Q*B*P=0) (hBi : Q*Bi*P=0)
    (hAA : A*Ai=1) (hAA' : Ai*A=1) (hBB : B*Bi=1) (hBB' : Bi*B=1) :
    Ring.inverse (P*(A*B)*P+Q)=(P*Bi*P+Q)*(P*Ai*P+Q) := by
  have H := comp_mul P Q A B hPQ hPP hQQ h0 h1 hA
  rw [← mul_assoc P A B,← H]
  have HAA := comp_mul P Q A Ai hPQ hPP hQQ h0 h1 hA
  have HAA' := comp_mul P Q Ai A hPQ hPP hQQ h0 h1 hAi
  have HBB := comp_mul_right P Q B Bi hPQ hPP hQQ h0 h1 hBi
  have HBB' := comp_mul_right P Q Bi B hPQ hPP hQQ h0 h1 hB
  have HH : P*1*P+Q=1 := by rw [mul_one,hPP,hPQ]
  have eA : (P*A*P+Q)*(P*Ai*P+Q)=1 := by rw [HAA,mul_assoc P A Ai,hAA,HH]
  have eAi : (P*Ai*P+Q)*(P*A*P+Q)=1 := by rw [HAA',mul_assoc P Ai A,hAA',HH]
  have eB : (P*B*P+Q)*(P*Bi*P+Q)=1 := by rw [HBB,mul_assoc P B Bi,hBB,HH]
  have eBi : (P*Bi*P+Q)*(P*B*P+Q)=1 := by rw [HBB',mul_assoc P Bi B,hBB',HH]
  apply inverse_unique
  · rw [show (P*A*P+Q)*(P*B*P+Q)*((P*Bi*P+Q)*(P*Ai*P+Q)) =
       (P*A*P+Q)*((P*B*P+Q)*(P*Bi*P+Q))*(P*Ai*P+Q) by noncomm_ring,eB,mul_one,eA]
  · rw [show (P*Bi*P+Q)*(P*Ai*P+Q)*((P*A*P+Q)*(P*B*P+Q)) =
       (P*Bi*P+Q)*((P*Ai*P+Q)*(P*A*P+Q))*(P*B*P+Q) by noncomm_ring,eAi,mul_one,eBi]

theorem block_cross (P Q A Ai B Bi : R) (hPQ : P+Q=1) (hPP : P*P=P) (hQQ : Q*Q=Q)
    (h0 : P*Q=0) (h1 : Q*P=0) (hA : P*A*Q=0) (hAi : P*Ai*Q=0)
    (hB : Q*B*P=0) (hBi : Q*Bi*P=0)
    (hAA : A*Ai=1) (hAA' : Ai*A=1) (hBB : B*Bi=1) (hBB' : Bi*B=1) :
    Q*(A*B)*P*Ring.inverse (P*(A*B)*P+Q)=Q*A*P*(P*Ai*P) := by
  rw [block_inverse P Q A Ai B Bi hPQ hPP hQQ h0 h1 hA hAi hB hBi hAA hAA' hBB hBB']
  have HB : Q*A*B*P=Q*A*(P+Q)*B*P := by rw [hPQ,mul_one]
  have HB' : Q*A*(P+Q)*B*P=Q*A*P*B*P+Q*A*(Q*B*P) := by noncomm_ring
  rw [← mul_assoc Q A B,HB,HB',hB,mul_zero,add_zero]
  have E : (P*B*P+Q)*(P*Bi*P+Q)=1 := by
    rw [comp_mul_right P Q B Bi hPQ hPP hQQ h0 h1 hBi, mul_assoc P B Bi,hBB,mul_one,hPP,hPQ]
  have HC : Q*A*P*(P*B*P+Q)=Q*A*P*B*P := by
    rw [mul_add,show Q*A*P*(P*B*P)=Q*A*(P*P)*B*P by noncomm_ring,hPP,
      show Q*A*P*Q=Q*A*(P*Q) by noncomm_ring,h0,mul_zero,add_zero]
  rw [← HC]
  calc
    _ = Q*A*P*((P*B*P+Q)*(P*Bi*P+Q))*(P*Ai*P+Q) := by noncomm_ring
    _ = _ := by
      rw [E,mul_one,mul_add,show Q*A*P*Q=Q*A*(P*Q) by noncomm_ring,h0,mul_zero,add_zero]

end Ring

section Banach
variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

theorem triangular_exp (P Q X : R) (hPQ : P+Q=1) (hzero : P*Q=0) (hX : P*X*Q=0) :
    P*NormedSpace.exp ℝ X*Q=0 := by
  have H := NormedSpace.expSeries_summable' (𝕂:=ℝ) X
  rw [show NormedSpace.exp ℝ X=∑' m : ℕ, ((m.factorial:ℝ)⁻¹) • X^m from congrFun (NormedSpace.exp_eq_tsum (𝕂:=ℝ) (𝔸:=R)) X,
    ← H.tsum_mul_left,← (H.mul_left P).tsum_mul_right]
  simp_rw [mul_smul_comm,smul_mul_assoc,triangular_pow P Q X hPQ hzero hX,smul_zero,tsum_zero]

theorem triangular_exp_smul (P Q X : R) (s : ℝ) (hPQ : P+Q=1) (hzero : P*Q=0) (hX : P*X*Q=0) :
    P*NormedSpace.exp ℝ (s • X)*Q=0 := by
  apply triangular_exp P Q _ hPQ hzero
  rw [mul_smul_comm,smul_mul_assoc,hX,smul_zero]

theorem exp_smul_split (X Y : R) (s : ℝ) (h : Commute X Y) :
    NormedSpace.exp ℝ (s • (X+Y))=NormedSpace.exp ℝ (s • X)*NormedSpace.exp ℝ (s • Y) := by
  rw [smul_add]
  exact NormedSpace.exp_add_of_commute ((h.smul_left s).smul_right s)

#print axioms triangular_exp_smul
#print axioms exp_smul_split
#print axioms triangular_pow
#print axioms block_inverse
#print axioms block_cross
#print axioms triangular_exp
end Banach
end TriangularFactorization
