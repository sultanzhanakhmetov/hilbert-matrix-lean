import HilbertLogCommutatorOperator
import HilbertLogCommutatorSquareRows
import ChebyshevCommutator
open Filter Set Finset
open scoped Topology ENNReal InnerProductSpace
namespace HilbertLogCommutatorSquareOperator
open HilbertBoundedDiagonal HilbertLogCommutatorRows HilbertLogCommutatorSquareRows HilbertSchurTest CenteredGreenTail LogEmbeddingScalar ChebyshevCommutator
open GreenTraceShift (greenOp greenOp_single)
set_option maxHeartbeats 1000000

theorem d_entry (d0 : ℕ→ℝ) (L:ℝ) (hL:0≤L) (hd:∀ j,|d0 j|≤L)
    (A:Seq→L[ℝ] Seq) (i j:ℕ) :
    entry (d (diagOp d0 L hL hd) A) i j=(d0 i-d0 j)*entry A i j := by
  unfold d entry
  rw [ContinuousLinearMap.sub_apply,lp.coeFn_sub,Pi.sub_apply,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    diagOp_apply,diagOp_single,map_smul]
  change d0 i*A (lp.single 2 j (1:ℝ)) i-d0 j*A (lp.single 2 j (1:ℝ)) i=_
  ring

theorem d2_entry (α:ℝ) (ha:1/2≤α) (d0 : ℕ→ℝ) (L:ℝ) (hL:0≤L) (hd:∀ j,|d0 j|≤L)
    (i j:ℕ) :
    entry (d (diagOp d0 L hL hd) (d (diagOp d0 L hL hd) (greenOp α ha))) i j=
      (d0 i-d0 j)^2*G α (max i j) := by
  rw [d_entry,d_entry]
  unfold entry
  rw [greenOp_single]
  unfold G
  ring

theorem diag_comm2_norm_uniform (α : ℝ) (ha : 1/2≤α) :
    ∃ M>0, ∀ d : ℕ→ℝ, ∀ L : ℝ,∀ hL : 0≤L, ∀ hd : ∀ j, |d j|≤L,
      (∀ i j, |d i-d j|≤|Real.log (X α i)-Real.log (X α j)|) →
      ‖ChebyshevCommutator.d (diagOp d L hL hd) (ChebyshevCommutator.d (diagOp d L hL hd) (greenOp α ha))‖≤M := by
  obtain ⟨M,hM,H⟩ := row_sum2 α ha
  refine ⟨M,hM,?_⟩
  intro d L hL hd hlip
  let B := ChebyshevCommutator.d (diagOp d L hL hd) (ChebyshevCommutator.d (diagOp d L hL hd) (greenOp α ha))
  have HB (i j : ℕ) : |entry B i j|≤|logEntry2 α i j| := by
    change |entry (ChebyshevCommutator.d (diagOp d L hL hd) (ChebyshevCommutator.d (diagOp d L hL hd) (greenOp α ha))) i j|≤_
    rw [d2_entry,logEntry2]
    simp only [abs_mul,abs_pow,abs_of_nonneg (G_nonneg α ha _)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hlip i j) 2) (G_nonneg α ha _)
  let w := fun j : ℕ => (Real.sqrt (X α j))⁻¹
  have hx (j : ℕ) : 0<X α j := by
    unfold X
    linarith [Nat.cast_nonneg (α:=ℝ) j]
  have hw (j : ℕ) : 0<w j := by dsimp [w]; exact inv_pos.mpr (Real.sqrt_pos.mpr (hx j))
  apply schur_bound _ w M hM.le hw
  · intro i S
    have HE (j : ℕ) : w j/w i=Real.sqrt (X α i)/Real.sqrt (X α j) := by
      unfold w
      rw [inv_div_inv]
    calc
      _ ≤ ∑ j∈S,normalized2 α i j := by
        apply sum_le_sum
        intro j hj
        rw [HE]
        exact mul_le_mul_of_nonneg_right (HB i j) (by positivity)
      _ ≤ ∑' j,normalized2 α i j := (H i).1.sum_le_tsum _ (fun j hj=>by unfold normalized2;positivity)
      _ ≤ M := (H i).2
  · intro j S
    have HE (i : ℕ) : w i/w j=Real.sqrt (X α j)/Real.sqrt (X α i) := by
      unfold w
      rw [inv_div_inv]
    have Hsym (i : ℕ) : |logEntry2 α i j|=|logEntry2 α j i| := by
      unfold logEntry2
      simp only [abs_mul,abs_pow]
      rw [abs_sub_comm,max_comm i j]
    calc
      _ ≤ ∑ i∈S,normalized2 α j i := by
        apply sum_le_sum
        intro i hi
        rw [HE]
        unfold normalized2
        rw [← Hsym]
        exact mul_le_mul_of_nonneg_right (HB i j) (by positivity)
      _ ≤ ∑' i,normalized2 α j i := (H j).1.sum_le_tsum _ (fun i hi=>by unfold normalized2;positivity)
      _ ≤ M := (H j).2


#print axioms d_entry
#print axioms d2_entry
#print axioms diag_comm2_norm_uniform
end HilbertLogCommutatorSquareOperator
