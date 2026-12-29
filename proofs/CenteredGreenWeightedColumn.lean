import CenteredGreenWeightedRow

open Filter Set Finset
open scoped Topology
namespace CenteredGreenWeightedColumn
open CenteredGreenTail CenteredGreenKernel CenteredGreenRowBound CenteredGreenErrorRow CenteredGreenWeighted CenteredGreenWeightedRow
set_option maxHeartbeats 1000000

theorem inv_four_sum_bound (x : ℝ) (hx : 1≤x) :
    Summable (fun k : ℕ => 1/(x+k)^4) ∧ (∑' k : ℕ,1/(x+k)^4)≤8/x^3 := by
  have H := (cubeTel_hasSum x (by linarith)).summable.mul_left 8
  have HB (k : ℕ) := inv_four_le_cubeTel (x+k) (by linarith [Nat.cast_nonneg (α:=ℝ) k])
  have HS := Summable.of_nonneg_of_le (fun _ => by positivity) HB H
  refine ⟨HS,(HS.tsum_le_tsum HB H).trans_eq ?_⟩
  rw [tsum_mul_left,(cubeTel_hasSum x (by linarith)).tsum_eq]
  ring

theorem base_weight_le (b : ℝ) (hb : 1≤b) : weight (b-1/2) b≤2 := by
  have hN : 0<b-1/2 := by linarith
  have hratio : b/(b-1/2)≤2 := (div_le_iff₀ hN).2 (by linarith)
  have H := Real.log_le_sub_one_of_pos (div_pos (show 0<b by linarith) hN)
  unfold weight
  linarith

theorem weighted_column (α : ℝ) (ha : 1/2≤α) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      let b := X α n
      let N := b-1/2
      let f := fun l : ℕ => weight N (X α (n+l))*error α ha (n+l) n
      |error α ha n n|≤16*|δ α|/b^3 ∧
      Summable (fun l : ℕ => (f l)^2) ∧
      (∑' l : ℕ,(f l)^2)≤8192*|δ α|^2/b^5 := by
  have H := (centered_G_eventually α ha).and ((X_atTop α).eventually_ge_atTop 1)
  obtain ⟨n₀,Hn⟩ := eventually_atTop.mp H
  refine ⟨n₀,?_⟩
  intro n hn
  let b := X α n
  let N := b-1/2
  let f := fun l : ℕ => weight N (X α (n+l))*error α ha (n+l) n
  change |error α ha n n|≤16*|δ α|/b^3 ∧ Summable (fun l : ℕ => (f l)^2) ∧ _
  have hb : 1≤b := (Hn n hn).2
  have hbp : 0<b := by linarith
  have hN : 0<N := by dsimp [N]; linarith
  have hNb : N≤b := by dsimp [N]; linarith
  have hbase := base_weight_le b hb
  have HE (l : ℕ) : |error α ha (n+l) n|≤16*|δ α|/(b+l)^3 := by
    rw [error_eq,max_eq_left (Nat.le_add_right n l)]
    have H := (Hn _ (hn.trans (Nat.le_add_right n l))).1
    rw [X_add] at H ⊢
    exact H
  have hw (l : ℕ) : weight N (X α (n+l))≤2*(b+l)/b := by
    have Hx : b≤X α (n+l) := X_mono α (Nat.le_add_right n l)
    have H := weight_ratio_le hN (hNb.trans Hx) hNb
    rw [max_eq_left Hx,min_eq_right Hx] at H
    have H1 := (div_le_iff₀ (weight_pos hN hNb)).mp H
    have H2 := mul_le_mul_of_nonneg_left hbase (show 0≤X α (n+l)/b from div_nonneg (hbp.le.trans Hx) hbp.le)
    calc
      _ ≤ X α (n+l)/b*weight N b := H1
      _ ≤ X α (n+l)/b*2 := H2
      _ = _ := by rw [X_add]; ring
  let s := fun l : ℕ => (32*|δ α|/b)^2 * (1/(b+l)^4)
  have Hpoint (l : ℕ) : |f l|≤(32*|δ α|/b)*(1/(b+l)^2) := by
    dsimp [f]
    rw [abs_mul,abs_of_pos (weight_pos hN (hNb.trans (X_mono α (Nat.le_add_right n l))))]
    calc
      _ ≤ (2*(b+l)/b)*(16*|δ α|/(b+l)^3) :=
        mul_le_mul (hw l) (HE l) (abs_nonneg _) (by positivity)
      _ = _ := by field_simp; ring
  have HB (l : ℕ) : (f l)^2≤s l := by
    have HH := pow_le_pow_left₀ (abs_nonneg _) (Hpoint l) 2
    rw [sq_abs] at HH
    apply HH.trans_eq
    unfold s
    simp only [mul_pow,div_pow,one_pow,← pow_mul]
  have HS := inv_four_sum_bound b hb
  have Hs : Summable s := HS.1.mul_left _
  have Hf := Summable.of_nonneg_of_le (fun l => sq_nonneg (f l)) HB Hs
  refine ⟨?_,Hf,(Hf.tsum_le_tsum HB Hs).trans ?_⟩
  · rw [error_eq,max_self]
    exact (Hn n hn).1
  · dsimp [s]
    rw [tsum_mul_left]
    calc
      _ ≤ (32*|δ α|/b)^2*(8/b^3) := mul_le_mul_of_nonneg_left HS.2 (sq_nonneg _)
      _ = _ := by ring

#print axioms inv_four_sum_bound
#print axioms base_weight_le
#print axioms weighted_column
end CenteredGreenWeightedColumn
