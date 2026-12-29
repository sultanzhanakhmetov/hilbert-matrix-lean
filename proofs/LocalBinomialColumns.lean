import LocalBinomialGenerating

open Filter Finset
open scoped Topology
namespace LocalBinomialColumns
open LocalBinomialGenerating
set_option maxHeartbeats 500000
theorem term_summable (f : ℕ→ℂ) (z : ℂ) (K : ℝ) (hK : 0≤K) (hf : ∀ k,‖f k‖≤K^k)
    (hz : (1+K)*‖z‖<1) : Summable (fun nk : ℕ×ℕ => ‖term f z nk‖) := by
  apply (summable_prod_of_nonneg (fun nk => norm_nonneg _)).mpr
  constructor
  · intro n
    apply summable_of_ne_finset_zero (s:=range (n+1))
    intro k hk
    have hkn : n<k := by simpa [mem_range] using hk
    simp [term,Nat.choose_eq_zero_of_lt hkn]
  · apply Summable.of_nonneg_of_le (fun n => tsum_nonneg (fun k => norm_nonneg _)) (term_norm_row f z K hK hf)
    exact summable_geometric_of_lt_one (by positivity) hz

theorem choose_column_tsum (z : ℂ) (hz : ‖z‖<1) (k : ℕ) :
    (∑' n : ℕ,(n.choose k:ℂ)*z^n)=z^k/(1-z)^(k+1) := by
  have HS : Summable (fun n : ℕ => z^k*((n+k).choose k:ℂ)*z^n) := by
    simpa only [mul_assoc] using (hasSum_choose_mul_geometric_of_norm_lt_one k hz).summable.mul_left (z^k)
  have Hshift : Summable (fun n : ℕ => (((n+k).choose k:ℂ)*z^(n+k))) := by
    apply HS.congr
    intro n
    rw [pow_add]
    ring
  have H : Summable (fun n : ℕ => (n.choose k:ℂ)*z^n) := (summable_nat_add_iff (f:=fun n : ℕ => (n.choose k:ℂ)*z^n) k).mp Hshift
  have Hsplit := H.sum_add_tsum_nat_add k
  rw [← Hsplit]
  have Hzero : (∑ n∈range k,(n.choose k:ℂ)*z^n)=0 := by
    apply sum_eq_zero
    intro n hn
    simp [Nat.choose_eq_zero_of_lt (mem_range.mp hn)]
  rw [Hzero,zero_add]
  have E (n : ℕ) : (((n+k).choose k:ℂ)*z^(n+k))=z^k*((n+k).choose k*z^n) := by rw [pow_add]; ring
  simp_rw [E,tsum_mul_left]
  rw [tsum_choose_mul_geometric_of_norm_lt_one k hz]
  ring

theorem term_column (f : ℕ→ℂ) (z : ℂ) (hz : ‖z‖<1) (k : ℕ) :
    (∑' n : ℕ,term f z (n,k))=(1-z)⁻¹*(f k*(z/(1-z))^k) := by
  have E (n : ℕ) : term f z (n,k)=f k*((n.choose k:ℂ)*z^n) := by unfold term; ring
  simp_rw [E,tsum_mul_left,choose_column_tsum z hz k]
  rw [div_pow,pow_succ]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring


#print axioms term_summable
#print axioms choose_column_tsum
#print axioms term_column
end LocalBinomialColumns
