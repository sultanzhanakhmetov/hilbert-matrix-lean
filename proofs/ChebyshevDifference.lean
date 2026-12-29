import NuclearPowers

open Finset Filter
open scoped Topology InnerProductSpace ENNReal
namespace ChebyshevDifference
open NuclearTrace NuclearSeries

section Algebra
variable {A : Type*} [Ring A]

def T (x : A) : ℕ → A
  | 0 => 1
  | 1 => x
  | n+2 => 2*x*T x (n+1)-T x n

def U (x : A) : ℕ → A
  | 0 => 1
  | 1 => 2*x
  | n+2 => 2*x*U x (n+1)-U x n

def conv (x y : A) (n : ℕ) : A :=
  ∑ j ∈ range n, U x (n-1-j)*(x-y)*T y (j+1)

theorem conv_recurrence (x y : A) (n : ℕ) :
    conv x y (n+2)=2*x*conv x y (n+1)-conv x y n+(x-y)*T y (n+2) := by
  unfold conv
  rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ]
  have E : ∑ j ∈ range n, U x (n+2-1-j)*(x-y)*T y (j+1) =
      2*x*(∑ j ∈ range n, U x (n+1-1-j)*(x-y)*T y (j+1)) -
      (∑ j ∈ range n, U x (n-1-j)*(x-y)*T y (j+1)) := by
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

/-- Noncommutative Chebyshev difference formula. It is valid without
assuming A and B commute. -/
theorem T_difference (x y : A) (n : ℕ) :
    T x (n+1)-T y (n+1)=U x n*(x-y)+2*conv x y n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [T,U,conv]
  | one => simp [T,U,conv]; noncomm_ring
  | more n ih₀ ih₁ =>
    have H : T x ((n+2)+1)-T y ((n+2)+1)=
        2*x*(T x (n+2)-T y (n+2))-(T x (n+1)-T y (n+1))+
        2*(x-y)*T y (n+2) := by
      have HX : T x (n+2+1)=2*x*T x (n+2)-T x (n+1) := by rfl
      have HY : T y (n+2+1)=2*y*T y (n+2)-T y (n+1) := by rfl
      rw [HX,HY]
      noncomm_ring
    rw [H,ih₁,ih₀,conv_recurrence,U]
    noncomm_ring
end Algebra

section Nuclear
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H]
variable {ι : Type} (S : NuclearSeries H ι)

noncomputable def chebPiece (A B : H →L[ℝ] H) (n j : ℕ) : NuclearSeries H ι :=
  if j=0 then S.left (U A n)
  else if j≤n then ((S.left (U A (n-j))).right (T B j)).scale 2
  else S.scale 0

theorem chebPiece_summable (A B : H →L[ℝ] H) (n : ℕ) :
    Summable (fun j => (chebPiece S A B n j).bound) := by
  apply summable_of_ne_finset_zero (s:=range (n+1))
  intro j hj
  have H : ¬j≤n := by simpa [Nat.lt_succ_iff] using hj
  rw [chebPiece,if_neg (by omega),if_neg H,scale_bound]
  simp

noncomputable def chebDifference (A B : H →L[ℝ] H) (n : ℕ) : NuclearSeries H (ℕ×ι) :=
  combine (chebPiece S A B n) (chebPiece_summable S A B n)

theorem chebDifference_op (A B : H →L[ℝ] H) (hS : S.op=A-B) (n : ℕ) :
    (chebDifference S A B n).op=T A (n+1)-T B (n+1) := by
  rw [chebDifference,combine_op,tsum_eq_sum (s:=range (n+1))]
  · rw [Finset.sum_range_succ',chebPiece,if_pos rfl,left_op,hS,T_difference,conv]
    have E : ∑ j ∈ range n, (chebPiece S A B n (j+1)).op =
        2*∑ j ∈ range n, U A (n-1-j)*(A-B)*T B (j+1) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := mem_range.mp hj
      rw [chebPiece,if_neg (by omega),if_pos (by omega),scale_op,right_op,left_op,hS,
        show n-(j+1)=n-1-j by omega]
      change (2:ℝ) • (U A (n-1-j)*(A-B)*T B (j+1))=2*(U A (n-1-j)*(A-B)*T B (j+1))
      simp [two_smul,two_mul]
    rw [E]
    change _+U A n*(A-B)=_
    abel
  · intro j hj
    have H : ¬j≤n := by simpa [Nat.lt_succ_iff] using hj
    rw [chebPiece,if_neg (by omega),if_neg H,scale_op,zero_smul]

theorem chebDifference_bound (A B : H →L[ℝ] H)
    (hU : ∀ m, ‖U A m‖≤(m:ℝ)+1) (hT : ∀ m, ‖T B m‖≤1) (n : ℕ) :
    (chebDifference S A B n).bound≤((n+1:ℕ):ℝ)*(2*(n+1:ℕ):ℝ)*S.bound := by
  rw [chebDifference,combine_bound,tsum_eq_sum (s:=range (n+1))]
  · calc
      _ ≤ ∑ j ∈ range (n+1), (2*((n:ℝ)+1))*S.bound := by
        apply Finset.sum_le_sum
        intro j hj
        have hj' : j≤n := Nat.lt_succ_iff.mp (mem_range.mp hj)
        by_cases hz : j=0
        · rw [chebPiece,if_pos hz]
          exact (S.left_bound _).trans (mul_le_mul_of_nonneg_right
            ((hU n).trans (by linarith [show 0≤(n:ℝ) by positivity])) S.bound_nonneg)
        · rw [chebPiece,if_neg hz,if_pos hj',scale_bound,abs_of_nonneg (by norm_num : 0≤(2:ℝ))]
          have H := (S.left (U A (n-j))).right_bound (T B j)
          have H1 := mul_le_mul_of_nonneg_left (S.left_bound (U A (n-j))) (norm_nonneg (T B j))
          have H2 : ‖U A (n-j)‖≤(n:ℝ)+1 := by
            have HH : ((n-j:ℕ):ℝ)≤(n:ℝ) := by exact_mod_cast Nat.sub_le n j
            exact (hU _).trans (by linarith)
          have H3 : ‖T B j‖*(‖U A (n-j)‖*S.bound)≤1*((n+1:ℝ)*S.bound) :=
            mul_le_mul (hT j) (mul_le_mul_of_nonneg_right H2 S.bound_nonneg) (mul_nonneg (norm_nonneg _) S.bound_nonneg) (by norm_num)
          linarith [mul_le_mul_of_nonneg_left (H.trans (H1.trans H3)) (by norm_num : 0≤(2:ℝ))]
      _ = _ := by simp; ring
  · intro j hj
    have H : ¬j≤n := by simpa [Nat.lt_succ_iff] using hj
    rw [chebPiece,if_neg (by omega),if_neg H,scale_bound]
    simp


/-- A Chebyshev series with absolutely summable degree-squared coefficients
has a nuclear operator difference, given the spectral polynomial bounds. -/
theorem chebSeries_summable (A B : H →L[ℝ] H)
    (hU : ∀ m, ‖U A m‖≤(m:ℝ)+1) (hT : ∀ m, ‖T B m‖≤1)
    (a : ℕ → ℝ) (ha : Summable (fun n => |a n| *((n:ℝ)+1)^2)) :
    Summable (fun n => ((chebDifference S A B n).scale (a n)).bound) := by
  apply Summable.of_nonneg_of_le (fun n => ((chebDifference S A B n).scale (a n)).bound_nonneg) _
    (ha.mul_left (2*S.bound))
  intro n
  rw [scale_bound]
  have H := chebDifference_bound S A B hU hT n
  exact (mul_le_mul_of_nonneg_left H (abs_nonneg _)).trans_eq (by push_cast; ring)

noncomputable def chebSeriesDifference (A B : H →L[ℝ] H)
    (hU : ∀ m, ‖U A m‖≤(m:ℝ)+1) (hT : ∀ m, ‖T B m‖≤1)
    (a : ℕ → ℝ) (ha : Summable (fun n => |a n| *((n:ℝ)+1)^2)) : NuclearSeries H (ℕ×(ℕ×ι)) :=
  combine (fun n => (chebDifference S A B n).scale (a n)) (chebSeries_summable S A B hU hT a ha)

theorem chebSeries_op (A B : H →L[ℝ] H) (hS : S.op=A-B)
    (hU : ∀ m, ‖U A m‖≤(m:ℝ)+1) (hT : ∀ m, ‖T B m‖≤1)
    (a : ℕ → ℝ) (ha : Summable (fun n => |a n| *((n:ℝ)+1)^2)) :
    (chebSeriesDifference S A B hU hT a ha).op =
      ∑' n, a n • (T A (n+1)-T B (n+1)) := by
  rw [chebSeriesDifference,combine_op]
  apply tsum_congr
  intro n
  rw [scale_op,chebDifference_op S A B hS n]

theorem chebSeries_bound (A B : H →L[ℝ] H)
    (hU : ∀ m, ‖U A m‖≤(m:ℝ)+1) (hT : ∀ m, ‖T B m‖≤1)
    (a : ℕ → ℝ) (ha : Summable (fun n => |a n| *((n:ℝ)+1)^2)) :
    (chebSeriesDifference S A B hU hT a ha).bound ≤ 2*S.bound*∑' n, |a n| *((n:ℝ)+1)^2 := by
  rw [chebSeriesDifference,combine_bound,← tsum_mul_left]
  apply Summable.tsum_le_tsum _ (chebSeries_summable S A B hU hT a ha) (ha.mul_left _)
  intro n
  rw [scale_bound]
  exact (mul_le_mul_of_nonneg_left (chebDifference_bound S A B hU hT n) (abs_nonneg _)).trans_eq
    (by push_cast; ring)

#print axioms chebSeries_op
#print axioms chebSeries_bound
#print axioms T_difference
#print axioms chebDifference_op
#print axioms chebDifference_bound
end Nuclear
end ChebyshevDifference
