import HilbertLogRowSum
import HilbertSchurMatrix
open Filter Set Finset
open scoped Topology ENNReal
namespace HilbertTailSchurEstimate
open HilbertLogRowSum HilbertSchurMatrix HilbertSchurTest
set_option maxHeartbeats 1000000

noncomputable def omega (N : ℝ) (j : ℕ) : ℝ := 1/(N+j)
noncomputable def sw (N : ℝ) (j : ℕ) : ℝ := Real.sqrt (omega N j)
noncomputable def weight (N b : ℝ) (j : ℕ) : ℝ := 1+Real.log (N+j)-Real.log b

theorem omega_pos (N : ℝ) (hN : 0<N) (j : ℕ) : 0<omega N j := by unfold omega;positivity
theorem sw_pos (N : ℝ) (hN : 0<N) (j : ℕ) : 0<sw N j := Real.sqrt_pos.mpr (omega_pos N hN j)
theorem sw_sq (N : ℝ) (hN : 0<N) (j : ℕ) : (sw N j)^2=omega N j := Real.sq_sqrt (omega_pos N hN j).le

theorem weight_ge_one (N b : ℝ) (hb : 0<b) (hbN : b≤N) (j : ℕ) :
    1≤weight N b j := by
  have H : b≤N+(j:ℝ) := hbN.trans (le_add_of_nonneg_right (Nat.cast_nonneg j))
  have H1 := Real.log_le_log hb H
  unfold weight;linarith

theorem weight_ratio (N b : ℝ) (hb : 0<b) (hbN : b≤N) (j l : ℕ) :
    weight N b j / weight N b l ≤ 1+|left N j-left N l| := by
  have hwj := weight_ge_one N b hb hbN j
  have hwl := weight_ge_one N b hb hbN l
  have hw : 0<weight N b l := by linarith
  have E : weight N b j - weight N b l = left N j-left N l := by unfold weight left;ring
  apply (div_le_iff₀ hw).2
  have H := le_abs_self (left N j-left N l)
  nlinarith [mul_nonneg (abs_nonneg (left N j-left N l)) (sub_nonneg.mpr hwl)]

theorem row_bound (N C : ℝ) (hN : 1≤N) (hC : 0≤C) (p : ℕ) (hp : 2≤p)
    (A : ℕ→ℕ→ℝ)
    (H : ∀ i j, |A i j|≤C*sw N i*sw N j/((1+|left N i-left N j|)^p))
    (i : ℕ) (S : Finset ℕ) :
    ∑ j∈S,|A i j| *(sw N j/sw N i)≤10*Real.pi*C := by
  have hN0 : 0<N := by linarith
  have hs := row_sum N hN (left N i) p hp
  calc
    _ ≤ ∑ j∈S,(C*sw N i*sw N j/((1+|left N i-left N j|)^p))*(sw N j/sw N i) :=
      sum_le_sum (fun j _=>mul_le_mul_of_nonneg_right (H i j) (div_nonneg (sw_pos N hN0 j).le (sw_pos N hN0 i).le))
    _ = C*∑ j∈S,term N (left N i) p j := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j hj
      unfold term
      rw [abs_sub_comm (left N i)]
      change _ = C*(omega N j*((1+|left N j-left N i|)^p)⁻¹)
      rw [← sw_sq N hN0 j]
      field_simp [(sw_pos N hN0 i).ne',show 1+|left N j-left N i|≠0 by positivity]
    _ ≤ _ := by
      have HH := hs.1.sum_le_tsum S (fun j _=> by unfold term;positivity)
      exact (mul_le_mul_of_nonneg_left (HH.trans hs.2) hC).trans_eq (by ring)

theorem tail_ops (N b C : ℝ) (hN : 1≤N) (hb : 0<b) (hbN : b≤N) (hC : 0≤C)
    (A : ℕ→ℕ→ℝ)
    (H : ∀ i j,|A i j|≤C*sw N i*sw N j/(1+|left N i-left N j|)^5) :
    ∃ B D : Seq→L[ℝ] Seq, ‖B‖≤10*Real.pi*C ∧ ‖D‖≤10*Real.pi*C ∧
    (∀ i j,B (lp.single 2 j 1) i=A i j) ∧
    (∀ i j,D (lp.single 2 j 1) i=(weight N b i/weight N b j)*A i j) := by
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
  let F i j := (weight N b i/weight N b j)*A i j
  have HF : ∀ i j,|F i j|≤C*sw N i*sw N j/(1+|left N i-left N j|)^4 := by
    intro i j
    have Hpos : 0≤weight N b i/weight N b j := div_nonneg (by linarith [weight_ge_one N b hb hbN i]) (by linarith [weight_ge_one N b hb hbN j])
    dsimp [F]
    rw [abs_mul,abs_of_nonneg Hpos]
    refine (mul_le_mul (weight_ratio N b hb hbN i j) (H i j) (abs_nonneg _) (by positivity)).trans_eq ?_
    field_simp <;> ring
  obtain ⟨D,hD,HD⟩:=HS 4 (by norm_num) F HF
  exact ⟨B,D,hB,hD,HB,HD⟩

#print axioms row_bound
#print axioms tail_ops
end HilbertTailSchurEstimate
