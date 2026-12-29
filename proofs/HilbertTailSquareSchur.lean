import HilbertTailSchurEstimate
open Filter Set Finset
open scoped Topology ENNReal
namespace HilbertTailSquareSchur
open HilbertTailSchurEstimate HilbertLogRowSum HilbertSchurMatrix HilbertSchurTest
set_option maxHeartbeats 1000000

theorem tail_ops2 (N b C : ℝ) (hN : 1≤N) (hb : 0<b) (hbN : b≤N) (hC : 0≤C)
    (A : ℕ→ℕ→ℝ)
    (H : ∀ i j,|A i j|≤C*sw N i*sw N j/(1+|left N i-left N j|)^5) :
    ∃ B D : Seq→L[ℝ] Seq, ‖B‖≤10*Real.pi*C ∧ ‖D‖≤10*Real.pi*C ∧
    (∀ i j,B (lp.single 2 j 1) i=A i j) ∧
    (∀ i j,D (lp.single 2 j 1) i=(weight N b i/weight N b j)^2*A i j) := by
  have hN0 : 0<N := by linarith
  have HS (p : ℕ) (hp : 2≤p) (F : ℕ→ℕ→ℝ)
      (HF : ∀ i j,|F i j|≤C*sw N i*sw N j/(1+|left N i-left N j|)^p) :
      ∃ B:Seq→L[ℝ] Seq,‖B‖≤10*Real.pi*C ∧ ∀ i j,B (lp.single 2 j 1) i=F i j := by
    have Hr := row_bound N C hN hC p hp F HF
    have Hc (j : ℕ) (S : Finset ℕ) : ∑ i∈S,|F i j| *(sw N i/sw N j)≤10*Real.pi*C := by
      apply row_bound N C hN hC p hp (fun i j=>F j i) _ j S
      intro i j
      have J := HF j i
      rwa [abs_sub_comm (left N j),mul_comm (C*sw N j),show sw N i*(C*sw N j)=C*sw N i*sw N j by ring] at J
    exact ⟨matrixOp F (sw N) _ (by positivity) (sw_pos N hN0) Hr Hc,
      matrixOp_bound F (sw N) _ (by positivity) (sw_pos N hN0) Hr Hc,
      matrixOp_entry F (sw N) _ (by positivity) (sw_pos N hN0) Hr Hc⟩
  obtain ⟨B,hB,HB⟩:=HS 5 (by norm_num) A H
  let F i j := (weight N b i/weight N b j)^2*A i j
  have HF : ∀ i j,|F i j|≤C*sw N i*sw N j/(1+|left N i-left N j|)^3 := by
    intro i j
    have Hpos : 0≤weight N b i/weight N b j := div_nonneg (by linarith [weight_ge_one N b hb hbN i]) (by linarith [weight_ge_one N b hb hbN j])
    dsimp [F]
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    refine (mul_le_mul (pow_le_pow_left₀ Hpos (weight_ratio N b hb hbN i j) 2) (H i j) (abs_nonneg _) (by positivity)).trans_eq ?_
    field_simp <;> ring
  obtain ⟨D,hD,HD⟩:=HS 3 (by norm_num) F HF
  exact ⟨B,D,hB,hD,HB,HD⟩


#print axioms tail_ops2
end HilbertTailSquareSchur
