import NuclearCommutatorPower
import Mathlib.Analysis.Normed.Algebra.Exponential
import OneSidedExpSummability

open Filter Set MeasureTheory NuclearTrace
open scoped Topology InnerProductSpace BigOperators
namespace NuclearExpCommutator
open NuclearTrace.NuclearSeries NuclearCommutatorPower
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 300000
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [Nontrivial V]
variable {ι κ : Type}

noncomputable def cf (s : ℝ) (n : ℕ) : ℝ := s^n/(n.factorial:ℝ)

theorem cf_abs (s : ℝ) (n : ℕ) : |cf s n|=|s|^n/(n.factorial:ℝ) := by
  rw [cf,abs_div,abs_pow,abs_of_nonneg (by positivity : 0≤(n.factorial:ℝ))]

theorem cf_succ (s : ℝ) (n : ℕ) : cf s (n+1)*((n:ℝ)+1)=s*cf s n := by
  unfold cf
  rw [pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  have h : (n.factorial:ℝ)≠0 := by exact_mod_cast Nat.factorial_ne_zero n
  field_simp [h,show (n:ℝ)+1≠0 by positivity]

theorem exp_tsum {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R] (A : R) (s : ℝ) :
    NormedSpace.exp ℝ (s • A)=∑' n, cf s n • A^n := by
  rw [congrFun (NormedSpace.exp_eq_tsum (𝕂:=ℝ) (𝔸:=R)) (s • A)]
  apply tsum_congr
  intro n
  rw [smul_pow,smul_smul,cf,div_eq_mul_inv,mul_comm]

theorem exp_summable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R] (A : R) (s : ℝ) :
    Summable (fun n => cf s n • A^n) := by
  have H := NormedSpace.expSeries_summable' (𝕂:=ℝ) (s • A)
  convert H using 1
  funext n
  rw [smul_pow,smul_smul,cf,div_eq_mul_inv,mul_comm]

theorem smul_triple {R : Type*} [Ring R] [Algebra ℝ R] (r : ℝ) (A B E : R) :
    r • (A*(B*E))=(A*(r • B))*E := by rw [mul_smul_comm,smul_mul_assoc,mul_assoc]

theorem smul_commutator {R : Type*} [Ring R] [Algebra ℝ R] (r : ℝ) (A D E : R) :
    r • ((A*D-D*A)*E)=((r • A)*D-D*(r • A))*E := by
  rw [smul_mul_assoc,mul_smul_comm,← smul_sub,smul_mul_assoc]

noncomputable def expRightPiece (S : NuclearSeries V ι) (A E : V→L[ℝ] V) (s : ℝ) (n : ℕ) :=
  (S.right (A^n*E)).scale (cf s n)

theorem expRight_summable (S : NuclearSeries V ι) (A E : V→L[ℝ] V) (s : ℝ) :
    Summable (fun n => (expRightPiece S A E s n).bound) := by
  apply Summable.of_nonneg_of_le (fun n => (expRightPiece S A E s n).bound_nonneg) _
    ((Real.summable_pow_div_factorial (|s| * ‖A‖)).mul_left (‖E‖*S.bound))
  intro n
  unfold expRightPiece
  rw [scale_bound,cf_abs,mul_pow]
  have H : ‖A^n*E‖≤‖A‖^n*‖E‖ := (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_pow_le _ _) (norm_nonneg _))
  calc
    _ ≤ (|s|^n/(n.factorial:ℝ))*(‖A^n*E‖*S.bound) := mul_le_mul_of_nonneg_left (S.right_bound _) (by positivity)
    _ ≤ (|s|^n/(n.factorial:ℝ))*(‖A‖^n*‖E‖*S.bound) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right H S.bound_nonneg) (by positivity)
    _ = _ := by ring

noncomputable def expRight (S : NuclearSeries V ι) (A E : V→L[ℝ] V) (s : ℝ) :=
  combine (expRightPiece S A E s) (expRight_summable S A E s)

theorem expRight_op (S : NuclearSeries V ι) (A E : V→L[ℝ] V) (s : ℝ) :
    (expRight S A E s).op=S.op*NormedSpace.exp ℝ (s • A)*E := by
  rw [expRight,combine_op,exp_tsum A s]
  have h := exp_summable A s
  rw [← h.tsum_mul_left,← (h.mul_left S.op).tsum_mul_right]
  apply tsum_congr
  intro n
  rw [expRightPiece,scale_op,right_op]
  change cf s n • (S.op*(A^n*E))=(S.op*(cf s n • A^n))*E
  exact smul_triple _ _ _ _

noncomputable def commExpPiece (S : NuclearSeries V ι) (A E : V→L[ℝ] V) (s : ℝ) (n : ℕ) :=
  ((S.powerDifference A A (n+1)).right E).scale (cf s (n+1))

theorem commExp_summable (S : NuclearSeries V ι) (A E : V→L[ℝ] V) (s : ℝ) :
    Summable (fun n => (commExpPiece S A E s n).bound) := by
  let K := max 1 ‖A‖
  have hK : 1≤K := le_max_left _ _
  have hA : ‖A‖≤K := le_max_right _ _
  apply Summable.of_nonneg_of_le (fun n => (commExpPiece S A E s n).bound_nonneg) _
    ((Real.summable_pow_div_factorial (|s| * K)).mul_left (|s| * ‖E‖*S.bound))
  intro n
  unfold commExpPiece
  rw [scale_bound]
  have H := (S.powerDifference A A (n+1)).right_bound E
  have H2 := S.powerDifference_bound A A K hK hA hA (n+1)
  have H3 : |cf s (n+1)| * ((n:ℝ)+1)=|s| * |cf s n| := by
    have h := congrArg abs (cf_succ s n)
    rwa [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0≤(n:ℝ)+1)] at h
  calc
    _ ≤ |cf s (n+1)| * (‖E‖*(S.powerDifference A A (n+1)).bound) :=
      mul_le_mul_of_nonneg_left H (abs_nonneg _)
    _ ≤ |cf s (n+1)| * (‖E‖*((((n+1):ℕ):ℝ)*K^(n+1-1)*S.bound)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left H2 (norm_nonneg _)) (abs_nonneg _)
    _ = _ := by
      simp only [Nat.cast_succ,Nat.add_sub_cancel,mul_pow]
      rw [show |cf s (n+1)| * (‖E‖*(((n:ℝ)+1)*K^n*S.bound)) =
        (|cf s (n+1)| * ((n:ℝ)+1))*(‖E‖*K^n*S.bound) by ring,H3,cf_abs]
      ring

noncomputable def commExp (S : NuclearSeries V ι) (A E : V→L[ℝ] V) (s : ℝ) :=
  combine (commExpPiece S A E s) (commExp_summable S A E s)

theorem commExp_trace (S : NuclearSeries V ι) (A E : V→L[ℝ] V) (s : ℝ)
    (hAE : Commute A E) :
    (commExp S A E s).trace=s*(expRight S A E s).trace := by
  rw [commExp,combine_trace,expRight,combine_trace,← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [commExpPiece,expRightPiece,scale_trace,scale_trace,comm_power_trace S A E hAE]
  rw [← mul_assoc,cf_succ]
  ring

theorem commExp_op (S : NuclearSeries V ι) (A D E : V→L[ℝ] V) (s : ℝ)
    (hS : S.op=A*D-D*A) :
    (commExp S A E s).op=(NormedSpace.exp ℝ (s • A)*D-D*NormedSpace.exp ℝ (s • A))*E := by
  rw [commExp,combine_op,exp_tsum A s]
  let f := fun n : ℕ => cf s n • A^n
  have hf : Summable f := exp_summable A s
  have H : Summable (fun n => (f n*D-D*f n)*E) := ((hf.mul_right D).sub (hf.mul_left D)).mul_right E
  change (∑' n,(commExpPiece S A E s n).op)=((∑' n,f n)*D-D*(∑' n,f n))*E
  rw [← hf.tsum_mul_right,← hf.tsum_mul_left,← Summable.tsum_sub (hf.mul_right D) (hf.mul_left D),← ((hf.mul_right D).sub (hf.mul_left D)).tsum_mul_right,H.tsum_eq_zero_add]
  have H0 : (f 0*D-D*f 0)*E=0 := by simp [f,cf]
  rw [H0,zero_add]
  apply tsum_congr
  intro n
  rw [commExpPiece,scale_op,right_op,comm_power_op S A D hS]
  change cf s (n+1) • ((A^(n+1)*D-D*A^(n+1))*E)=(f (n+1)*D-D*f (n+1))*E
  unfold f
  exact smul_commutator _ _ _ _

theorem exp_mul_neg (A : V→L[ℝ] V) (s : ℝ) :
    NormedSpace.exp ℝ (s • A)*NormedSpace.exp ℝ ((-s) • A)=1 := by
  rw [neg_smul,← NormedSpace.exp_add_of_commute (Commute.refl (s • A)).neg_right,add_neg_cancel,NormedSpace.exp_zero]

/-- Trace of an exponential conjugation difference for a nuclear commutator. -/
theorem conjugation_trace (S : NuclearSeries V ι) (A D : V→L[ℝ] V) (s : ℝ)
    (hS : S.op=A*D-D*A) (b : HilbertBasis κ ℝ V) :
    ∃ T : NuclearSeries V (ℕ × (ℕ × ι)),
      T.op=NormedSpace.exp ℝ (s • A)*D*NormedSpace.exp ℝ ((-s) • A)-D ∧
      T.trace=s*S.trace := by
  let E := NormedSpace.exp ℝ ((-s) • A)
  have hAE : Commute A E := by
    unfold E
    exact ((Commute.refl A).smul_right (-s)).exp_right (𝕂:=ℝ)
  refine ⟨commExp S A E s,?_,?_⟩
  · rw [commExp_op S A D E s hS]
    have H : NormedSpace.exp ℝ (s • A)*E=1 := exp_mul_neg A s
    rw [sub_mul,mul_assoc D _ E,H,mul_one]
  · rw [commExp_trace S A E s hAE]
    have H : (expRight S A E s).op=S.op := by
      rw [expRight_op,mul_assoc,exp_mul_neg A s,mul_one]
    rw [(expRight S A E s).trace_eq_diagonal_general b,S.trace_eq_diagonal_general b,H]

#print axioms commExp_op
#print axioms commExp_trace
#print axioms conjugation_trace
end NuclearExpCommutator
