import HilbertChebSecondRecurrence
open Finset
namespace HilbertChebSecondNorm
open ChebyshevDifference ChebyshevCommutator HilbertChebOperatorBound HilbertChebSecondRecurrence
set_option maxHeartbeats 1500000
variable {A : Type*} [NormedRing A] [NormOneClass A]
theorem norm_four : ‖(4:A)‖≤4 := by
  have H:‖(2:A)‖≤2:=by simpa only [one_add_one_eq_two,norm_one] using norm_add_le (1:A) 1
  have E:(4:A)=2+2:=by norm_num
  rw [E]
  exact (norm_add_le (2:A) 2).trans (by linarith)
theorem norm_two : ‖(2:A)‖≤2 := by
  simpa only [one_add_one_eq_two,norm_one] using norm_add_le (1:A) 1

theorem force_bound (x p:A) (hT:∀ n,‖T x n‖≤1) (hU:∀ n,‖U x n‖≤(n:ℝ)+1)
    (M:ℝ) (hM:0≤M) (H1:‖d p x‖≤M) (H2:‖d p (d p x)‖≤M) (n:ℕ) :
    ‖force x p n‖≤(4*M^2+2*M)*((n:ℝ)+1)^2 := by
  unfold force
  have Hd:= (d_T_norm x p hT hU n).trans (mul_le_mul_of_nonneg_left H1 (by positivity))
  calc
    _ ≤ ‖4*d p x*d p (T x (n+1))‖+‖2*d p (d p x)*T x (n+1)‖:=norm_add_le _ _
    _ ≤ (‖(4:A)‖*‖d p x‖)*‖d p (T x (n+1))‖+(‖(2:A)‖*‖d p (d p x)‖)*‖T x (n+1)‖ := by
      exact add_le_add
        ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le (4:A) (d p x)) (norm_nonneg _)))
        ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le (2:A) (d p (d p x))) (norm_nonneg _)))
    _ ≤ (4*M)*(((n:ℝ)+1)^2*M)+(2*M)*1:=by
      gcongr
      · exact norm_four
      · exact norm_two
      · exact hT _
    _ ≤ _ := by nlinarith [mul_nonneg hM (show 0≤((n:ℝ)+1)^2-1 by nlinarith [Nat.cast_nonneg (α:=ℝ) n])]

theorem d2_T_norm (x p:A) (hT:∀ n,‖T x n‖≤1) (hU:∀ n,‖U x n‖≤(n:ℝ)+1)
    (M:ℝ) (hM:0≤M) (H1:‖d p x‖≤M) (H2:‖d p (d p x)‖≤M) (n:ℕ) :
    ‖d p (d p (T x (n+1)))‖≤(4*M^2+3*M)*((n:ℝ)+1)^4 := by
  let L:= (n:ℝ)+1
  let K:=4*M^2+2*M
  have hL:1≤L:=by dsimp [L];linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hK:0≤K:=by dsimp [K];positivity
  have Hdrive : ‖drive x p n‖≤K*L^4 := by
    unfold drive
    calc
      _ ≤ ∑ j∈range n,‖U x (n-1-j)*force x p j‖:=norm_sum_le _ _
      _ ≤ ∑ _j∈range n,K*L^3 := by
        apply sum_le_sum
        intro j hj
        have hj' :=mem_range.mp hj
        have HU:‖U x (n-1-j)‖≤L := (hU _).trans (by dsimp [L];gcongr;omega)
        have Hj:((j:ℝ)+1)≤L:=by dsimp [L];exact_mod_cast Nat.succ_le_succ hj'.le
        have HF:‖force x p j‖≤K*L^2:=(force_bound x p hT hU M hM H1 H2 j).trans (by dsimp [K];gcongr)
        exact ((norm_mul_le _ _).trans (mul_le_mul HU HF (norm_nonneg _) (by linarith))).trans_eq (by ring)
      _ = (n:ℝ)*(K*L^3):=by simp
      _ ≤ _:=by
        calc
          _ ≤ L*(K*L^3):=mul_le_mul_of_nonneg_right (by dsimp [L];linarith) (by positivity)
          _ = _:=by ring
  rw [d2_T]
  calc
    _ ≤ ‖U x n*d p (d p x)‖+‖drive x p n‖:=norm_add_le _ _
    _ ≤ L*M+K*L^4:=add_le_add ((norm_mul_le _ _).trans (mul_le_mul (hU n) H2 (norm_nonneg _) (by linarith))) Hdrive
    _ ≤ (M+K)*L^4:=by
      have Hp : L≤L^4:=by nlinarith [mul_nonneg (by linarith : 0≤L-1) (by positivity : 0≤L^3+L^2+L)]
      nlinarith [mul_le_mul_of_nonneg_right Hp hM]
    _ = _:=by dsimp [K,L];ring

#print axioms force_bound
#print axioms d2_T_norm
end HilbertChebSecondNorm
