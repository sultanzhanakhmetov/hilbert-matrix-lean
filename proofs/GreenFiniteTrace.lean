import GreenTruncation

open NuclearTrace NuclearSeries GreenTraceShift GreenTruncation Finset Matrix
open scoped InnerProductSpace ENNReal
namespace GreenFiniteTrace

local instance : Nontrivial Seq := ⟨⟨w 0,0,by
  intro H
  have HH := congrArg (fun x : Seq => x 0) H
  simpa [w_apply] using HH⟩⟩

theorem finiteOp_column (α : ℝ) (n : ℕ) (j : Fin n) :
    finiteOp α n (lp.single 2 j.val (1:ℝ)) =
      ∑ k : Fin n, lp.single 2 k.val (HilbertOscillations.R n α k j) := by
  apply Subtype.ext
  funext i
  change _ = ((∑ k : Fin n, lp.single 2 k.val (HilbertOscillations.R n α k j)):Seq) i
  simp only [lp.coeFn_sum,Finset.sum_apply,lp.single_apply]
  by_cases hi : i < n
  · let k : Fin n := ⟨i,hi⟩
    rw [Finset.sum_eq_single k]
    · simpa [k] using finiteOp_entry α n k j
    · intro b _ hb
      have H : i≠b.val := by intro hh; apply hb; apply Fin.ext; exact hh.symm
      simp [H]
    · simp
  · rw [finiteOp_zero_row α n i j (by omega)]
    symm
    apply Finset.sum_eq_zero
    intro k _
    have H : i≠k.val := by have := k.isLt; omega
    simp [H]

theorem finiteOp_power_entry (α : ℝ) (n m : ℕ) (i j : Fin n) :
    (finiteOp α n^m) (lp.single 2 j.val (1:ℝ)) i.val =
      (HilbertOscillations.R n α ^ m) i j := by
  induction m generalizing i j with
  | zero =>
    rw [pow_zero,pow_zero]
    simp [lp.single_apply,Pi.single_apply,Matrix.one_apply,Fin.ext_iff]
  | succ m ih =>
    rw [pow_succ,pow_succ]
    change (finiteOp α n^m) (finiteOp α n (lp.single 2 j.val (1:ℝ))) i.val = _
    rw [finiteOp_column,map_sum,Matrix.mul_apply]
    simp only [lp.coeFn_sum,Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro k _
    have H : lp.single (E:=fun _ : ℕ => ℝ) 2 k.val (HilbertOscillations.R n α k j) =
        (HilbertOscillations.R n α k j) • lp.single 2 k.val (1:ℝ) := by
      rw [← lp.single_smul]; simp
    rw [H,map_smul]
    change HilbertOscillations.R n α k j * ((finiteOp α n^m) (lp.single 2 k.val 1)) i.val = _
    rw [ih i k]
    ring

theorem finiteOp_power_zero_col (α : ℝ) (n m j : ℕ) (h : n≤j) :
    (finiteOp α n^(m+1)) (lp.single 2 j (1:ℝ))=0 := by
  rw [pow_succ]
  change (finiteOp α n^m) (finiteOp α n (lp.single 2 j (1:ℝ)))=0
  have H : finiteOp α n (lp.single 2 j (1:ℝ))=0 := by
    apply Subtype.ext
    funext i
    exact finiteOp_zero_col α n i j h
  rw [H,map_zero]

theorem finite_power_trace (α : ℝ) (ha : 1/2≤α) (n m : ℕ) :
    (((diffSeries α ha).truncate n).powerDifference (finiteOp α n) (finiteOp (1/2) n) (m+1)).trace =
      (HilbertOscillations.R n α ^ (m+1)).trace -
      (HilbertOscillations.R n (1/2) ^ (m+1)).trace := by
  let S := ((diffSeries α ha).truncate n).powerDifference (finiteOp α n) (finiteOp (1/2) n) (m+1)
  change S.trace=_
  rw [S.trace_eq_diagonal canonicalBasis]
  have H : S.op = finiteOp α n^(m+1)-finiteOp (1/2) n^(m+1) := by
    exact ((diffSeries α ha).truncate n).powerDifference_op _ _ (finiteOp_diff α ha n).symm _
  rw [H]
  simp only [canonicalBasis_apply,lp.inner_single_left]
  have E (i : ℕ) : ⟪(1:ℝ), ((finiteOp α n^(m+1)-finiteOp (1/2) n^(m+1)) (lp.single 2 i (1:ℝ))) i⟫_ℝ =
      ((finiteOp α n^(m+1)) (lp.single 2 i (1:ℝ))) i-
      ((finiteOp (1/2) n^(m+1)) (lp.single 2 i (1:ℝ))) i := by
    simp [real_inner_comm]
  simp_rw [E]
  rw [tsum_eq_sum (s:=range n)]
  · rw [Finset.sum_sub_distrib,Matrix.trace,Matrix.trace,Finset.sum_range,Finset.sum_range]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro i hi <;> exact finiteOp_power_entry _ _ _ _ _
  · intro j hj
    have HJ : n≤j := by simpa using hj
    rw [finiteOp_power_zero_col α n m j HJ,finiteOp_power_zero_col (1/2) n m j HJ]
    simp

#print axioms finiteOp_power_entry
#print axioms finite_power_trace
end GreenFiniteTrace
