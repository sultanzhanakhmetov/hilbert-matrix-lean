import NuclearPowers
import Mathlib.Analysis.Normed.Group.Tannery

open Filter Finset
open scoped Topology InnerProductSpace
namespace NuclearTrace
namespace NuclearSeries

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H]

/-- Strong convergence of products under a uniform operator norm bound. -/
theorem strong_mul {A B : ℕ → H →L[ℝ] H} {a b : H →L[ℝ] H} (K : ℝ)
    (hA : ∀ n, ‖A n‖≤K) (ha : ∀ x, Tendsto (fun n => A n x) atTop (𝓝 (a x)))
    (hb : ∀ x, Tendsto (fun n => B n x) atTop (𝓝 (b x))) (x : H) :
    Tendsto (fun n => (A n*B n) x) atTop (𝓝 ((a*b) x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have H1 := (tendsto_iff_norm_sub_tendsto_zero.mp (hb x)).const_mul K
  have H2 := tendsto_iff_norm_sub_tendsto_zero.mp (ha (b x))
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _
    (by simpa using H1.add H2)
  filter_upwards with n
  have E : (A n*B n) x-(a*b) x = A n (B n x-b x)+(A n (b x)-a (b x)) := by
    change A n (B n x)-a (b x)=_
    rw [map_sub]
    abel
  rw [E]
  exact (norm_add_le _ _).trans (add_le_add_right ((A n).le_opNorm _ |>.trans
    (mul_le_mul_of_nonneg_right (hA n) (norm_nonneg _))) _)

theorem strong_pow {A : ℕ → H →L[ℝ] H} {a : H →L[ℝ] H} (K : ℝ)
    (hA : ∀ n, ‖A n‖≤K) (ha : ∀ x, Tendsto (fun n => A n x) atTop (𝓝 (a x))) (m : ℕ) (x : H) :
    Tendsto (fun n => (A n^m) x) atTop (𝓝 ((a^m) x)) := by
  induction m generalizing x with
  | zero => simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ => x) atTop (𝓝 x))
  | succ m ih =>
    simp only [pow_succ']
    exact strong_mul K hA ha ih x

variable (S : NuclearSeries H ℕ)

noncomputable def truncate (n : ℕ) : NuclearSeries H ℕ :=
  ⟨fun k => if k<n then S.u k else 0,S.v,by
    apply Summable.of_nonneg_of_le (fun k => mul_nonneg (norm_nonneg _) (norm_nonneg _)) _ S.summable_norm
    intro k
    split_ifs <;> simp <;> positivity⟩

theorem prefix_op (n : ℕ) :
    (S.truncate n).op=∑ k ∈ range n, rankOne (S.u k) (S.v k) := by
  unfold op truncate
  rw [tsum_eq_sum (s:=range n)]
  · apply Finset.sum_congr rfl
    intro k hk
    simp [mem_range.mp hk]
  · intro k hk
    have H : ¬k<n := fun H => hk (mem_range.mpr H)
    change rankOne (if k<n then S.u k else 0) (S.v k)=0
    rw [if_neg H]
    ext x
    simp [rankOne_apply]

theorem prefix_bound (n : ℕ) : (S.truncate n).bound≤S.bound := by
  unfold bound
  apply Summable.tsum_le_tsum _ (S.truncate n).summable_norm S.summable_norm
  intro k
  change ‖if k<n then S.u k else 0‖ * ‖S.v k‖ ≤ _
  split_ifs <;> simp <;> positivity

theorem prefix_trace (n : ℕ) : (S.truncate n).trace=∑ k ∈ range n, ⟪S.v k,S.u k⟫_ℝ := by
  unfold trace truncate
  rw [tsum_eq_sum (s:=range n)]
  · apply Finset.sum_congr rfl
    intro k hk
    simp [mem_range.mp hk]
  · intro k hk
    have H : ¬k<n := fun H => hk (mem_range.mpr H)
    simp [H]

/-- A nuclear-series trace paired with a uniformly bounded strongly
convergent operator converges. Prefixes of the nuclear series are allowed
to vary simultaneously with the strong approximation. -/
theorem prefix_trace_left_tendsto (A : ℕ → H →L[ℝ] H) (a : H →L[ℝ] H) (K : ℝ)
    (hK : 0≤K) (hA : ∀ n, ‖A n‖≤K)
    (ha : ∀ x, Tendsto (fun n => A n x) atTop (𝓝 (a x))) :
    Tendsto (fun n => ((S.truncate n).left (A n)).trace) atTop (𝓝 ((S.left a).trace)) := by
  unfold trace left truncate
  apply tendsto_tsum_of_dominated_convergence (bound:=fun k => K*(‖S.u k‖*‖S.v k‖))
    (S.summable_norm.mul_left K)
  · intro k
    have H := (innerSL ℝ (S.v k)).continuous.continuousAt.tendsto.comp (ha (S.u k))
    apply H.congr'
    filter_upwards [eventually_gt_atTop k] with n hn
    simp [hn]
  · apply Eventually.of_forall
    intro n k
    by_cases hn : k<n
    · change ‖⟪S.v k,A n (if k<n then S.u k else 0)⟫_ℝ‖ ≤ _
      rw [if_pos hn]
      calc
        _ ≤ ‖S.v k‖*‖A n (S.u k)‖ := norm_inner_le_norm _ _
        _ ≤ ‖S.v k‖*(K*‖S.u k‖) := mul_le_mul_of_nonneg_left
          ((A n).le_opNorm _ |>.trans (mul_le_mul_of_nonneg_right (hA n) (norm_nonneg _))) (norm_nonneg _)
        _ = _ := by ring
    · simp [hn]
      positivity

/-- Trace of each power difference is a finite sum of traces of the nuclear
difference composed with bounded powers; cyclicity is explicit. -/
theorem powerDifference_trace (A B : H →L[ℝ] H) (n : ℕ) :
    (S.powerDifference A B n).trace =
        ∑ j ∈ range n, (S.left (B^(n-1-j)*A^j)).trace := by
  rw [powerDifference,combine_trace,tsum_eq_sum (s:=range n)]
  · apply Finset.sum_congr rfl
    intro j hj
    rw [powerPiece,if_pos (mem_range.mp hj)]
    unfold trace left right
    apply tsum_congr
    intro k
    exact ContinuousLinearMap.adjoint_inner_left _ _ _
  · intro j hj
    have H : ¬j<n := fun H => hj (mem_range.mpr H)
    rw [powerPiece,if_neg H,scale_trace,zero_mul]

theorem prefix_power_trace_tendsto (A B : ℕ → H →L[ℝ] H) (a b : H →L[ℝ] H) (K : ℝ)
    (hK : 1≤K) (hA : ∀ n, ‖A n‖≤K) (hB : ∀ n, ‖B n‖≤K)
    (ha : ∀ x, Tendsto (fun n => A n x) atTop (𝓝 (a x)))
    (hb : ∀ x, Tendsto (fun n => B n x) atTop (𝓝 (b x))) (m : ℕ) :
    Tendsto (fun n => ((S.truncate n).powerDifference (A n) (B n) m).trace) atTop
      (𝓝 ((S.powerDifference a b m).trace)) := by
  simp_rw [powerDifference_trace]
  apply tendsto_finset_sum
  intro j hj
  have HK : 0≤K := le_trans (by norm_num) hK
  have hpowA (n : ℕ) (k : ℕ) : ‖A n^k‖≤K^k :=
    (norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) (hA n) _)
  have hpowB (n : ℕ) (k : ℕ) : ‖B n^k‖≤K^k :=
    (norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) (hB n) _)
  apply S.prefix_trace_left_tendsto _ _ (K^(m-1-j)*K^j) (by positivity)
  · intro n
    exact (norm_mul_le _ _).trans (mul_le_mul (hpowB n _) (hpowA n _) (norm_nonneg _) (by positivity))
  · intro x
    exact strong_mul (K^(m-1-j)) (fun n => hpowB n _) (strong_pow K hB hb _) (strong_pow K hA ha _) x

theorem prefix_log_trace_tendsto (A B : ℕ → H →L[ℝ] H) (a b : H →L[ℝ] H) (K : ℝ)
    (hK : 1≤K) (hA : ∀ n, ‖A n‖≤K) (hB : ∀ n, ‖B n‖≤K)
    (ha : ∀ x, Tendsto (fun n => A n x) atTop (𝓝 (a x)))
    (hb : ∀ x, Tendsto (fun n => B n x) atTop (𝓝 (b x)))
    (h'a : ‖a‖≤K) (h'b : ‖b‖≤K)
    (r : ℝ) (hr : 0≤r) (hrK : r*K<1) :
    Tendsto (fun n => ((S.truncate n).logDifference (A n) (B n) K hK (hA n) (hB n) r hr hrK).trace)
      atTop (𝓝 ((S.logDifference a b K hK h'a h'b r hr hrK).trace)) := by
  simp_rw [logDifference,combine_trace,logPiece,scale_trace]
  apply tendsto_tsum_of_dominated_convergence (bound:=fun k => (r*S.bound)*(r*K)^k)
    ((summable_geometric_of_lt_one (by positivity) hrK).mul_left (r*S.bound))
  · intro k
    exact (S.prefix_power_trace_tendsto A B a b K hK hA hB ha hb (k+1)).const_mul (logCoeff r k)
  · apply Eventually.of_forall
    intro n k
    rw [Real.norm_eq_abs,abs_mul]
    have HT := ((S.truncate n).powerDifference (A n) (B n) (k+1)).trace_bound
    have HB := (S.truncate n).logPiece_bound (A n) (B n) K hK (hA n) (hB n) r hr k
    rw [logPiece,scale_bound] at HB
    exact (mul_le_mul_of_nonneg_left HT (abs_nonneg _)).trans
      (HB.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (S.prefix_bound n) hr) (by positivity)))

end NuclearSeries
#print axioms NuclearSeries.strong_mul
#print axioms NuclearSeries.prefix_trace_left_tendsto
#print axioms NuclearSeries.prefix_power_trace_tendsto
#print axioms NuclearSeries.prefix_log_trace_tendsto
end NuclearTrace
