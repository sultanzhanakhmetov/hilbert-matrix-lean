import HilbertSchurTest
import HilbertLogCommutatorRows
import GreenTraceShift
import HilbertBoundedDiagonal
open Filter Set Finset
open scoped Topology ENNReal InnerProductSpace
namespace HilbertLogCommutatorOperator
open HilbertBoundedDiagonal HilbertLogCommutatorRows HilbertSchurTest CenteredGreenTail LogEmbeddingScalar
open GreenTraceShift (greenOp greenOp_single)
set_option maxHeartbeats 1000000

noncomputable def trlog (α L : ℝ) (j : ℕ) : ℝ :=
  min L (Real.log (X α j)-Real.log (X α 0))

theorem trlog_bound (α L : ℝ) (ha : 1/2≤α) (hL : 0≤L) (j : ℕ) :
    |trlog α L j|≤L := by
  have hx : 0<X α 0 := by unfold X; simp; linarith
  have H : X α 0≤X α j := by unfold X; simp
  have h := Real.log_le_log hx H
  rw [trlog,abs_of_nonneg (le_min hL (sub_nonneg.mpr h))]
  exact min_le_left _ _

theorem min_lipschitz (L x y : ℝ) : |min L x-min L y|≤|x-y| := by
  rcases le_total x y with h|h
  · have hmin : min L x≤min L y := min_le_min_left _ h
    rw [abs_of_nonpos (sub_nonpos.mpr hmin),abs_of_nonpos (sub_nonpos.mpr h)]
    rcases le_total L x with hL|hL
    · rw [min_eq_left hL,min_eq_left (hL.trans h)]
      linarith
    · rcases le_total L y with hy|hy
      · rw [min_eq_right hL,min_eq_left hy];linarith
      · rw [min_eq_right hL,min_eq_right hy]
  · rw [abs_sub_comm (min L x),abs_sub_comm x]
    have hmin : min L y≤min L x := min_le_min_left _ h
    rw [abs_of_nonpos (sub_nonpos.mpr hmin),abs_of_nonpos (sub_nonpos.mpr h)]
    rcases le_total L y with hL|hL
    · rw [min_eq_left hL,min_eq_left (hL.trans h)]
      linarith
    · rcases le_total L x with hy|hy
      · rw [min_eq_right hL,min_eq_left hy];linarith
      · rw [min_eq_right hL,min_eq_right hy]

theorem trlog_lipschitz (α L : ℝ) (i j : ℕ) :
    |trlog α L i-trlog α L j|≤|Real.log (X α i)-Real.log (X α j)| := by
  unfold trlog
  have H := min_lipschitz L (Real.log (X α i)-Real.log (X α 0)) (Real.log (X α j)-Real.log (X α 0))
  convert H using 1
  congr 1
  ring

noncomputable def D (α L : ℝ) (ha : 1/2≤α) (hL : 0≤L) : Seq→L[ℝ] Seq :=
  diagOp (trlog α L) L hL (trlog_bound α L ha hL)

noncomputable def comm (α L : ℝ) (ha : 1/2≤α) (hL : 0≤L) : Seq→L[ℝ] Seq :=
  D α L ha hL*greenOp α ha-greenOp α ha*D α L ha hL

theorem comm_entry (α L : ℝ) (ha : 1/2≤α) (hL : 0≤L) (i j : ℕ) :
    entry (comm α L ha hL) i j=(trlog α L i-trlog α L j)*G α (max i j) := by
  unfold comm entry D
  rw [ContinuousLinearMap.sub_apply,lp.coeFn_sub,Pi.sub_apply,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    diagOp_apply,diagOp_single,map_smul]
  change trlog α L i*greenOp α ha (lp.single 2 j (1:ℝ)) i-
    trlog α L j*greenOp α ha (lp.single 2 j (1:ℝ)) i=_
  rw [greenOp_single]
  unfold G
  ring

theorem comm_entry_abs (α L : ℝ) (ha : 1/2≤α) (hL : 0≤L) (i j : ℕ) :
    |entry (comm α L ha hL) i j|≤|logEntry α i j| := by
  rw [comm_entry]
  unfold logEntry
  rw [abs_mul,abs_mul,abs_of_nonneg (G_nonneg α ha _)]
  exact mul_le_mul_of_nonneg_right (trlog_lipschitz α L i j) (G_nonneg α ha _)

theorem diag_comm_norm_uniform (α : ℝ) (ha : 1/2≤α) :
    ∃ M>0, ∀ d : ℕ→ℝ, ∀ L : ℝ,∀ hL : 0≤L, ∀ hd : ∀ j, |d j|≤L,
      (∀ i j, |d i-d j|≤|Real.log (X α i)-Real.log (X α j)|) →
      ‖diagOp d L hL hd*greenOp α ha-greenOp α ha*diagOp d L hL hd‖≤M := by
  obtain ⟨M,hM,H⟩ := row_sum α ha
  refine ⟨M,hM,?_⟩
  intro d L hL hd hlip
  let B := diagOp d L hL hd*greenOp α ha-greenOp α ha*diagOp d L hL hd
  have HB (i j : ℕ) : |entry B i j|≤|logEntry α i j| := by
    have HE : entry B i j=(d i-d j)*G α (max i j) := by
      unfold B entry
      rw [ContinuousLinearMap.sub_apply,lp.coeFn_sub,Pi.sub_apply,ContinuousLinearMap.mul_apply,
        ContinuousLinearMap.mul_apply,diagOp_apply,diagOp_single,map_smul]
      change d i*greenOp α ha (lp.single 2 j (1:ℝ)) i-
        d j*greenOp α ha (lp.single 2 j (1:ℝ)) i=_
      rw [greenOp_single]
      unfold G
      ring
    rw [HE]
    unfold logEntry
    rw [abs_mul,abs_mul,abs_of_nonneg (G_nonneg α ha _)]
    exact mul_le_mul_of_nonneg_right (hlip i j) (G_nonneg α ha _)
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
      _ ≤ ∑ j∈S,normalized α i j := by
        apply sum_le_sum
        intro j hj
        rw [HE]
        exact mul_le_mul_of_nonneg_right (HB i j) (by positivity)
      _ ≤ ∑' j,normalized α i j := (H i).1.sum_le_tsum _ (fun j hj=>by unfold normalized;positivity)
      _ ≤ M := (H i).2
  · intro j S
    have HE (i : ℕ) : w i/w j=Real.sqrt (X α j)/Real.sqrt (X α i) := by
      unfold w
      rw [inv_div_inv]
    have Hsym (i : ℕ) : |logEntry α i j|=|logEntry α j i| := by
      unfold logEntry
      rw [abs_mul,abs_mul,abs_sub_comm,max_comm i j]
    calc
      _ ≤ ∑ i∈S,normalized α j i := by
        apply sum_le_sum
        intro i hi
        rw [HE]
        unfold normalized
        rw [← Hsym]
        exact mul_le_mul_of_nonneg_right (HB i j) (by positivity)
      _ ≤ ∑' i,normalized α j i := (H j).1.sum_le_tsum _ (fun i hi=>by unfold normalized;positivity)
      _ ≤ M := (H j).2

theorem comm_norm_uniform (α : ℝ) (ha : 1/2≤α) :
    ∃ M>0, ∀ L : ℝ,∀ hL : 0≤L, ‖comm α L ha hL‖≤M := by
  obtain ⟨M,hM,H⟩ := diag_comm_norm_uniform α ha
  exact ⟨M,hM,fun L hL=>H (trlog α L) L hL (trlog_bound α L ha hL) (trlog_lipschitz α L)⟩

#print axioms trlog_lipschitz
#print axioms comm_entry
#print axioms diag_comm_norm_uniform
#print axioms comm_norm_uniform
end HilbertLogCommutatorOperator
