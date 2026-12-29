import LogEmbeddingScalar

open Filter Set Finset
open scoped Topology
namespace CenteredGreenTail
open LogEmbeddingScalar InfiniteGreenCore
set_option maxHeartbeats 1000000

noncomputable def X (α : ℝ) (j : ℕ) := (j:ℝ)+α/2
noncomputable def δ (α : ℝ) := α/2-α^2/4

theorem centered_c (α : ℝ) (j : ℕ) : c α j=X α j*(X α j+1)+δ α := by
  unfold c X δ
  ring

theorem cubeTel_nonneg (z : ℝ) (hz : 0<z) :
    0≤ 1/z^3-1/(z+1)^3 := by
  apply sub_nonneg.mpr
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hz.le (by linarith) _)

theorem cubeTel_hasSum (x : ℝ) (hx : 0<x) :
    HasSum (fun k : ℕ => 1/(x+k)^3-1/(x+k+1)^3) (1/x^3) := by
  have H (n : ℕ) : (∑ k∈range n,(1/(x+k)^3-1/(x+k+1)^3))=1/x^3-1/(x+n)^3 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,ih]
      push_cast
      rw [show x+(n:ℝ)+1=x+((n:ℝ)+1) by ring]
      ring
  have hs : Summable (fun k : ℕ => 1/(x+k)^3-1/(x+k+1)^3) := by
    apply summable_of_sum_range_le (fun k => cubeTel_nonneg _ (by positivity)) (c:=1/x^3)
    intro n
    rw [H]
    exact sub_le_self _ (by positivity)
  rw [Summable.hasSum_iff_tendsto_nat hs]
  simp_rw [H]
  have HT : Tendsto (fun n : ℕ => 1/(x+n)^3) atTop (𝓝 0) := by
    have Hx : Tendsto (fun n : ℕ => x+(n:ℝ)) atTop atTop := tendsto_atTop_add_const_left atTop x tendsto_natCast_atTop_atTop
    have hi := tendsto_inv_atTop_zero.comp Hx
    simpa only [Function.comp_apply,one_div,inv_pow,zero_pow (by norm_num : (3:ℕ)≠0)] using hi.pow 3
  simpa using tendsto_const_nhds.sub HT

theorem inv_four_le_cubeTel (z : ℝ) (hz : 1≤z) :
    1/z^4≤8*(1/z^3-1/(z+1)^3) := by
  have hz0 : 0<z := by linarith
  have H1 : (z+1)^3≤8*z^3 := by
    have H := pow_le_pow_left₀ (show 0≤z+1 by positivity) (show z+1≤2*z by linarith) 3
    nlinarith
  have H2 : z^2 ≤ (z+1)^3-z^3 := by nlinarith [sq_nonneg z]
  have H3 : (z+1)^3≤8*z*((z+1)^3-z^3) := by
    calc
      _ ≤ 8*z^3 := H1
      _ = (8*z)*z^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left H2 (by positivity)
  rw [show 8*(1/z^3-1/(z+1)^3)=8*((z+1)^3-z^3)/(z^3*(z+1)^3) by field_simp <;> ring]
  apply (div_le_div_iff₀ (by positivity : 0<z^4) (by positivity : 0<z^3*(z+1)^3)).mpr
  nlinarith [mul_le_mul_of_nonneg_left H3 (pow_nonneg hz0.le 3)]

theorem centered_term_bound (α : ℝ) (j : ℕ) (hz : 1≤X α j) (hδ : |δ α|≤(X α j)^2/2) :
    |1/c α j-1/(X α j*(X α j+1))|≤2*|δ α|/(X α j)^4 := by
  let z := X α j
  have hz0 : 0<z := by linarith
  have hD : z^2/2≤c α j := by
    rw [centered_c]
    change z^2/2≤z*(z+1)+δ α
    linarith [(abs_le.mp hδ).1]
  have hd : 0<c α j := (by positivity : 0<z^2/2).trans_le hD
  have hP : 0<z*(z+1) := by positivity
  have E : 1/c α j-1/(z*(z+1))= -δ α/(c α j*(z*(z+1))) := by
    have hc : c α j=z*(z+1)+δ α := centered_c α j
    field_simp [hd.ne',hP.ne']
    rw [hc]
    ring
  change |1/c α j-1/(z*(z+1))|≤_
  rw [E,abs_div,abs_neg,abs_of_pos (mul_pos hd hP)]
  apply (div_le_div_iff₀ (mul_pos hd hP) (by positivity : 0<z^4)).mpr
  have Hprod : z^4/2≤c α j*(z*(z+1)) := by
    calc
      _ = (z^2/2)*z^2 := by ring
      _ ≤ c α j*(z*(z+1)) := mul_le_mul hD (by nlinarith) (by positivity) hd.le
  nlinarith [mul_le_mul_of_nonneg_right Hprod (abs_nonneg (δ α))]

theorem centered_G_bound (α : ℝ) (ha : 1/2≤α) (m : ℕ)
    (hz : 1≤X α m) (hδ : |δ α|≤(X α m)^2/2) :
    |G α m-1/X α m|≤16*|δ α|/(X α m)^3 := by
  let x := X α m
  have hx : 0<x := by linarith
  have E (k : ℕ) : X α (m+k)=x+k := by dsimp [x,X]; push_cast; ring
  have h1 := shifted_resistance_summable α ha m
  have h2 := (telescope_inf x hx).summable
  have H (k : ℕ) : |1/c α (m+k)-1/((x+k)*(x+k+1))|≤
      16*|δ α| * (1/(x+k)^3-1/(x+k+1)^3) := by
    have hk : 1≤X α (m+k) := by rw [E]; linarith [Nat.cast_nonneg (α:=ℝ) k]
    have hδ' : |δ α|≤(X α (m+k))^2/2 := by
      apply hδ.trans
      rw [E]
      have hk0 : 0≤(k:ℝ) := by positivity
      nlinarith
    have Ht := centered_term_bound α (m+k) hk hδ'
    rw [E] at Ht
    apply Ht.trans
    have HC := inv_four_le_cubeTel (x+k) (by linarith [Nat.cast_nonneg (α:=ℝ) k])
    calc
      _ = (2*|δ α|)*(1/(x+k)^4) := by ring
      _ ≤ (2*|δ α|)*(8*(1/(x+k)^3-1/(x+k+1)^3)) :=
        mul_le_mul_of_nonneg_left HC (by positivity)
      _ = _ := by ring
  have hs := (cubeTel_hasSum x hx).summable.mul_left (16*|δ α|)
  have hnorm : Summable (fun k : ℕ => |1/c α (m+k)-1/((x+k)*(x+k+1))|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) H hs
  unfold G
  rw [← (telescope_inf x hx).tsum_eq,← Summable.tsum_sub h1 h2]
  change |(∑' k : ℕ, (1/c α (m+k)-1/((x+k)*(x+k+1))))|≤_
  calc
    _ ≤ ∑' k : ℕ, |1/c α (m+k)-1/((x+k)*(x+k+1))| := by
      have hn : Summable (fun k : ℕ => ‖1/c α (m+k)-1/((x+k)*(x+k+1))‖) := by simpa [Real.norm_eq_abs] using hnorm
      simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hn
    _ ≤ ∑' k : ℕ,16*|δ α| * (1/(x+k)^3-1/(x+k+1)^3) := hnorm.tsum_le_tsum H hs
    _ = _ := by rw [tsum_mul_left,(cubeTel_hasSum x hx).tsum_eq]; ring

theorem X_atTop (α : ℝ) : Tendsto (X α) atTop atTop :=
  tendsto_atTop_add_const_right atTop (α/2) tendsto_natCast_atTop_atTop

theorem centered_G_eventually (α : ℝ) (ha : 1/2≤α) :
    ∀ᶠ m in atTop, |G α m-1/X α m|≤16*|δ α|/(X α m)^3 := by
  filter_upwards [(X_atTop α).eventually_ge_atTop (max 1 (2*|δ α|+1))] with m hm
  have hz := (le_max_left _ _).trans hm
  have hd := (le_max_right _ _).trans hm
  have hδ : |δ α|≤(X α m)^2/2 := by
    nlinarith [abs_nonneg (δ α),mul_nonneg (sub_nonneg.mpr hz) (show 0≤X α m by linarith)]
  exact centered_G_bound α ha m hz hδ

#print axioms centered_G_bound
#print axioms centered_G_eventually
end CenteredGreenTail
