import HilbertTailSchurEstimate
open Filter Set Finset
open scoped Topology ENNReal
namespace HilbertTailColumns
open HilbertTailSchurEstimate HilbertLogRowSum HilbertSchurTest
set_option maxHeartbeats 1000000

theorem diagonal_bound (N C : ℝ) (hN : 1≤N) (hC : 0≤C) (A : ℕ→ℕ→ℝ)
    (H : ∀ i j, |A i j|≤C*sw N i*sw N j/(1+|left N i-left N j|)^5) :
    |A 0 0|≤C*omega N 0 := by
  have hN0 : 0<N := by linarith
  have J := H 0 0
  rw [sub_self,abs_zero,add_zero,one_pow,div_one,mul_assoc C,← pow_two,sw_sq N hN0] at J
  exact J

theorem column_bound (N b C : ℝ) (hN : 1≤N) (hb : 0<b) (hbN : b≤N) (hC : 0≤C)
    (A : ℕ→ℕ→ℝ) (D : Seq→L[ℝ] Seq)
    (H : ∀ i j, |A i j|≤C*sw N i*sw N j/(1+|left N i-left N j|)^5)
    (HD : ∀ i j,D (lp.single 2 j 1) i=(weight N b i/weight N b j)*A i j) :
    ‖D (lp.single 2 0 1)‖≤Real.sqrt (10*Real.pi)*C*sw N 0 := by
  have hN0 : 0<N := by linarith
  let x := D (lp.single 2 0 1)
  have HF (i : ℕ) : |x i|≤C*sw N i*sw N 0/(1+|left N i-left N 0|)^4 := by
    unfold x
    rw [HD,abs_mul,abs_of_nonneg (div_nonneg (by linarith [weight_ge_one N b hb hbN i])
      (by linarith [weight_ge_one N b hb hbN 0]))]
    refine (mul_le_mul (weight_ratio N b hb hbN i 0) (H i 0) (abs_nonneg _) (by positivity)).trans_eq ?_
    field_simp
  have Hs := row_sum N hN (left N 0) 8 (by norm_num)
  have HG (i : ℕ) : (x i)^2≤(C^2*omega N 0)*term N (left N 0) 8 i := by
    have J := pow_le_pow_left₀ (abs_nonneg (x i)) (HF i) 2
    rw [sq_abs,div_pow,mul_pow,mul_pow,sw_sq N hN0 i,sw_sq N hN0 0,← pow_mul] at J
    unfold term
    change (x i)^2≤(C^2*omega N 0)*(omega N i*((1+|left N i-left N 0|)^8)⁻¹)
    exact J.trans_eq (by ring)
  have Hx : HasSum (fun i:ℕ=>(x i)^2) (‖x‖^2) := by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_eq_abs,sq_abs] using
      lp.hasSum_norm (by norm_num : 0<(2:ℝ≥0∞).toReal) x
  have HE : ‖x‖^2≤C^2*omega N 0*(10*Real.pi) := by
    rw [← Hx.tsum_eq]
    calc
      _ ≤ ∑' i,(C^2*omega N 0)*term N (left N 0) 8 i :=
        Hx.summable.tsum_le_tsum HG (Hs.1.mul_left _)
      _ = (C^2*omega N 0)*(∑' i,term N (left N 0) 8 i) := by rw [tsum_mul_left]
      _ ≤ _ := mul_le_mul_of_nonneg_left Hs.2 (mul_nonneg (sq_nonneg C) (omega_pos N hN0 0).le)
  have HR : (Real.sqrt (10*Real.pi)*C*sw N 0)^2=C^2*omega N 0*(10*Real.pi) := by
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),sw_sq N hN0]
    ring
  have Hnon : 0≤Real.sqrt (10*Real.pi)*C*sw N 0 := mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hC) (sw_pos N hN0 0).le
  change ‖x‖≤_
  nlinarith [norm_nonneg x]

#print axioms diagonal_bound
#print axioms column_bound
end HilbertTailColumns
