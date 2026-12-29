import HilbertLogCommutatorRows
import HilbertLogCommutatorSquareScalar
open Filter Set Finset MeasureTheory
open scoped Topology
namespace HilbertLogCommutatorSquareRows
open HilbertLogCommutatorScalar HilbertLogCommutatorSums HilbertLogCommutatorRows HilbertLogCommutatorSquareScalar CenteredGreenTail LogEmbeddingScalar
set_option maxHeartbeats 1000000
noncomputable def logEntry2 (α : ℝ) (j l : ℕ) : ℝ :=
  (Real.log (X α j)-Real.log (X α l))^2*G α (max j l)

noncomputable def normalized2 (α : ℝ) (j l : ℕ) : ℝ :=
  |logEntry2 α j l| *(Real.sqrt (X α j)/Real.sqrt (X α l))

theorem normalized2_bound (α : ℝ) (ha : 1/2≤α) (C : ℝ) (hC : 0<C)
    (hG : ∀ j, G α j≤C/X α j) (j l : ℕ) :
    normalized2 α j l≤(64*C)*envelope (α/2) j l := by
  have hb : 0<α/2 := by linarith
  have hx : 0<X α j := by unfold X; positivity
  have hy : 0<X α l := by unfold X; positivity
  unfold normalized2 logEntry2
  rw [abs_mul,abs_of_nonneg (sq_nonneg _),abs_of_nonneg (G_nonneg α ha _)]
  by_cases hjl : l<j
  · rw [max_eq_left hjl.le]
    have H : X α l≤X α j := by unfold X; exact add_le_add_right (by exact_mod_cast hjl.le) _
    have E := normalized_square_left (X α j) (X α l) hx hy H
    rw [sq_abs] at E
    have H' := mul_le_mul_of_nonneg_left (hG j) (sq_nonneg (Real.log (X α j)-Real.log (X α l)))
    have HH := mul_le_mul_of_nonneg_right H' (by positivity : 0≤Real.sqrt (X α j)/Real.sqrt (X α l))
    calc
      _ ≤ _ := HH
      _ = C*((Real.log (X α j)-Real.log (X α l))^2 *(1/X α j)*(Real.sqrt (X α j)/Real.sqrt (X α l))) := by ring
      _ ≤ C*(64*(X α j)^(-1/4:ℝ)*(X α l)^(-3/4:ℝ)) := mul_le_mul_of_nonneg_left E hC.le
      _ = _ := by rw [envelope,if_pos hjl]; unfold X; rw [add_comm (↑j:ℝ),add_comm (↑l:ℝ)]; ring
  · have h : j≤l := by omega
    rw [max_eq_right h]
    have H : X α j≤X α l := by unfold X; exact add_le_add_right (by exact_mod_cast h) _
    have E := normalized_square_right (X α j) (X α l) hx hy H
    rw [sq_abs] at E
    have H' := mul_le_mul_of_nonneg_left (hG l) (sq_nonneg (Real.log (X α j)-Real.log (X α l)))
    have HH := mul_le_mul_of_nonneg_right H' (by positivity : 0≤Real.sqrt (X α j)/Real.sqrt (X α l))
    calc
      _ ≤ _ := HH
      _ = C*((Real.log (X α j)-Real.log (X α l))^2 *(1/X α l)*(Real.sqrt (X α j)/Real.sqrt (X α l))) := by ring
      _ ≤ C*(64*(X α j)^(1/4:ℝ)*(X α l)^(-5/4:ℝ)) := mul_le_mul_of_nonneg_left E hC.le
      _ = _ := by rw [envelope,if_neg hjl]; unfold X; rw [add_comm (↑j:ℝ),add_comm (↑l:ℝ)]; ring

theorem row_sum2 (α : ℝ) (ha : 1/2≤α) :
    ∃ M : ℝ, 0<M ∧ ∀ j : ℕ, Summable (normalized2 α j) ∧ (∑' l,normalized2 α j l)≤M := by
  obtain ⟨C,hC,hG⟩ := G_global_center_bound α ha
  have hb : 0<α/2 := by linarith
  refine ⟨64*C*(2/(α/2)+8),by positivity,?_⟩
  intro j
  have H := envelope_sum (α/2) hb j
  have HS := H.1.mul_left (64*C)
  have HN := Summable.of_nonneg_of_le (fun l => by unfold normalized2; positivity) (normalized2_bound α ha C hC hG j) HS
  refine ⟨HN,?_⟩
  calc
    _ ≤ ∑' l,64*C*envelope (α/2) j l := HN.tsum_le_tsum (normalized2_bound α ha C hC hG j) HS
    _ ≤ _ := by rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left H.2 (by positivity)


#print axioms normalized2_bound
#print axioms row_sum2
end HilbertLogCommutatorSquareRows
