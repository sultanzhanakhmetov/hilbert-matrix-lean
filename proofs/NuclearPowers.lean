import NuclearCalculus
import Mathlib.Analysis.SpecificLimits.Normed

open Filter Finset
open scoped Topology InnerProductSpace ENNReal BigOperators
namespace NuclearTrace
namespace NuclearSeries

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H]
variable {ι : Type} (S : NuclearSeries H ι)

theorem pow_difference {R : Type*} [Ring R] (A B : R) (n : ℕ) :
    A^n-B^n = ∑ j ∈ range n, A^j*(A-B)*B^(n-1-j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have H : A^(n+1)-B^(n+1)=(A^n-B^n)*B+A^n*(A-B) := by
      rw [pow_succ,pow_succ]
      noncomm_ring
    rw [H,ih,Finset.sum_mul,Finset.sum_range_succ]
    have E : (∑ j ∈ range n, A^j*(A-B)*B^(n-1-j)*B) =
        ∑ j ∈ range n, A^j*(A-B)*B^(n+1-1-j) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := mem_range.mp hj
      rw [mul_assoc,← pow_succ]
      congr 2
      omega
    rw [E]
    simp

noncomputable def powerPiece (A B : H →L[ℝ] H) (n j : ℕ) : NuclearSeries H ι :=
  if j<n then (S.left (A^j)).right (B^(n-1-j)) else S.scale 0

theorem powerPiece_bound (A B : H →L[ℝ] H) (K : ℝ) (hK : 1≤K)
    (hA : ‖A‖≤K) (hB : ‖B‖≤K) (n j : ℕ) :
    (S.powerPiece A B n j).bound ≤ if j<n then K^(n-1)*S.bound else 0 := by
  by_cases hj : j<n
  · rw [powerPiece,if_pos hj,if_pos hj]
    have HK : 0≤K := by linarith
    have h1 : ‖A^j‖≤K^j := (norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hA _)
    have h2 : ‖B^(n-1-j)‖≤K^(n-1-j) := (norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hB _)
    calc
      _ ≤ ‖B^(n-1-j)‖*(S.left (A^j)).bound := right_bound _ _
      _ ≤ ‖B^(n-1-j)‖*(‖A^j‖*S.bound) :=
        mul_le_mul_of_nonneg_left (S.left_bound _) (norm_nonneg _)
      _ ≤ K^(n-1-j)*(K^j*S.bound) := mul_le_mul h2
        (mul_le_mul_of_nonneg_right h1 S.bound_nonneg) (mul_nonneg (norm_nonneg _) S.bound_nonneg) (by positivity)
      _ = _ := by rw [← mul_assoc,← pow_add,show n-1-j+j=n-1 by omega]
  · rw [powerPiece,if_neg hj,if_neg hj,scale_bound]
    simp

theorem powerPiece_summable (A B : H →L[ℝ] H) (n : ℕ) :
    Summable (fun j => (S.powerPiece A B n j).bound) := by
  apply summable_of_ne_finset_zero (s:=range n)
  intro j hj
  have h : ¬j<n := fun h => hj (mem_range.mpr h)
  rw [powerPiece,if_neg h,scale_bound]
  simp

noncomputable def powerDifference (A B : H →L[ℝ] H) (n : ℕ) : NuclearSeries H (ℕ × ι) :=
  combine (S.powerPiece A B n) (S.powerPiece_summable A B n)

theorem powerDifference_bound (A B : H →L[ℝ] H) (K : ℝ) (hK : 1≤K)
    (hA : ‖A‖≤K) (hB : ‖B‖≤K) (n : ℕ) :
    (S.powerDifference A B n).bound≤(n:ℝ)*K^(n-1)*S.bound := by
  rw [powerDifference,combine_bound,tsum_eq_sum (s:=range n)]
  · calc
      _ ≤ ∑ _j ∈ range n, K^(n-1)*S.bound := by
        apply Finset.sum_le_sum
        intro j hj
        simpa [mem_range.mp hj] using S.powerPiece_bound A B K hK hA hB n j
      _ = _ := by simp [mul_assoc]
  · intro j hj
    have H : ¬j<n := fun h => hj (mem_range.mpr h)
    rw [powerPiece,if_neg H,scale_bound]
    simp

theorem powerDifference_op (A B : H →L[ℝ] H) (hS : S.op=A-B) (n : ℕ) :
    (S.powerDifference A B n).op=A^n-B^n := by
  rw [powerDifference,combine_op,tsum_eq_sum (s:=range n)]
  · rw [pow_difference]
    apply Finset.sum_congr rfl
    intro j hj
    rw [powerPiece,if_pos (mem_range.mp hj),right_op,left_op,hS]
    rfl
  · intro j hj
    have H : ¬j<n := fun h => hj (mem_range.mpr h)
    rw [powerPiece,if_neg H,scale_op,zero_smul]

/-- Coefficients for log(1-rA), where r is nonnegative and rK<1. -/
noncomputable def logCoeff (r : ℝ) (n : ℕ) : ℝ := -(r^(n+1)/(n+1:ℕ))

noncomputable def logPiece (A B : H →L[ℝ] H) (r : ℝ) (n : ℕ) :
    NuclearSeries H (ℕ × ι) :=
  (S.powerDifference A B (n+1)).scale (logCoeff r n)

theorem logPiece_bound (A B : H →L[ℝ] H) (K : ℝ) (hK : 1≤K)
    (hA : ‖A‖≤K) (hB : ‖B‖≤K) (r : ℝ) (hr : 0≤r) (n : ℕ) :
    (S.logPiece A B r n).bound ≤ (r*S.bound)*(r*K)^n := by
  rw [logPiece,scale_bound]
  have H := S.powerDifference_bound A B K hK hA hB (n+1)
  calc
    _ ≤ |logCoeff r n| * (((n+1:ℕ):ℝ)*K^((n+1)-1)*S.bound) :=
      mul_le_mul_of_nonneg_left H (abs_nonneg _)
    _ = _ := by
      unfold logCoeff
      rw [abs_neg,abs_of_nonneg (by positivity)]
      simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
      rw [pow_succ,mul_pow]
      field_simp [show (n:ℝ)+1≠0 by positivity]
      <;> ring

theorem logPiece_summable (A B : H →L[ℝ] H) (K : ℝ) (hK : 1≤K)
    (hA : ‖A‖≤K) (hB : ‖B‖≤K) (r : ℝ) (hr : 0≤r) (hrK : r*K<1) :
    Summable (fun n => (S.logPiece A B r n).bound) := by
  apply Summable.of_nonneg_of_le (fun n => (S.logPiece A B r n).bound_nonneg) _
    ((summable_geometric_of_lt_one (by positivity : 0≤r*K) hrK).mul_left (r*S.bound))
  intro n
  exact S.logPiece_bound A B K hK hA hB r hr n

noncomputable def logDifference (A B : H →L[ℝ] H) (K : ℝ) (hK : 1≤K)
    (hA : ‖A‖≤K) (hB : ‖B‖≤K) (r : ℝ) (hr : 0≤r) (hrK : r*K<1) :
    NuclearSeries H (ℕ × (ℕ × ι)) :=
  combine (S.logPiece A B r) (S.logPiece_summable A B K hK hA hB r hr hrK)

theorem logDifference_bound (A B : H →L[ℝ] H) (K : ℝ) (hK : 1≤K)
    (hA : ‖A‖≤K) (hB : ‖B‖≤K) (r : ℝ) (hr : 0≤r) (hrK : r*K<1) :
    (S.logDifference A B K hK hA hB r hr hrK).bound≤r*S.bound/(1-r*K) := by
  rw [logDifference,combine_bound]
  have H := S.logPiece_summable A B K hK hA hB r hr hrK
  have H' := (summable_geometric_of_lt_one (by positivity : 0≤r*K) hrK).mul_left (r*S.bound)
  calc
    _ ≤ ∑' n : ℕ, (r*S.bound)*(r*K)^n := H.tsum_le_tsum (S.logPiece_bound A B K hK hA hB r hr) H'
    _ = _ := by rw [tsum_mul_left,tsum_geometric_of_lt_one (by positivity) hrK]; ring

theorem logDifference_op (A B : H →L[ℝ] H) (hS : S.op=A-B) (K : ℝ) (hK : 1≤K)
    (hA : ‖A‖≤K) (hB : ‖B‖≤K) (r : ℝ) (hr : 0≤r) (hrK : r*K<1) :
    (S.logDifference A B K hK hA hB r hr hrK).op =
      ∑' n, logCoeff r n • (A^(n+1)-B^(n+1)) := by
  rw [logDifference,combine_op]
  apply tsum_congr
  intro n
  rw [logPiece,scale_op,powerDifference_op _ _ _ hS]

end NuclearSeries
#print axioms NuclearSeries.pow_difference
#print axioms NuclearSeries.powerDifference_bound
#print axioms NuclearSeries.powerDifference_op
#print axioms NuclearSeries.logDifference_bound
#print axioms NuclearSeries.logDifference_op
end NuclearTrace
