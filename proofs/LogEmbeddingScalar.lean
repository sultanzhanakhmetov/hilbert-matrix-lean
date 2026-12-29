import InfiniteGreenCore
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.Order.Floor.Ring

open Filter Set Finset
open scoped Topology
namespace LogEmbeddingScalar
open InfiniteGreenCore
set_option maxHeartbeats 1000000

noncomputable def G (α : ℝ) (m : ℕ) : ℝ := ∑' k : ℕ, 1/c α (m+k)

theorem G_nonneg (α : ℝ) (ha : 1/2≤α) (m : ℕ) : 0≤G α m :=
  tsum_nonneg (fun k => by unfold c; positivity)

theorem telescope_sum (x : ℝ) (hx : 0<x) (n : ℕ) :
    (∑ k∈range n, (1/(x+(k:ℝ))-1/(x+k+1)))=1/x-1/(x+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih]
    push_cast
    rw [show x+(n:ℝ)+1=x+((n:ℝ)+1) by ring]
    ring

theorem telescope_inf (x : ℝ) (hx : 0<x) :
    HasSum (fun k : ℕ => 1/((x+k)*(x+k+1))) (1/x) := by
  have EF (k : ℕ) : 1/((x+k)*(x+k+1))=1/(x+k)-1/(x+k+1) := by field_simp; ring
  have Hs : Summable (fun k : ℕ => 1/((x+k)*(x+k+1))) := by
    apply summable_of_sum_range_le (fun k => by positivity) (c:=1/x)
    intro n
    simp_rw [EF]
    rw [telescope_sum x hx n]
    have H : 0≤1/(x+(n:ℝ)) := by positivity
    linarith
  rw [Summable.hasSum_iff_tendsto_nat Hs]
  have HT : Tendsto (fun n : ℕ => 1/(x+(n:ℝ))) atTop (𝓝 0) := by
    simp_rw [one_div,add_comm x]
    exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop x tendsto_natCast_atTop_atTop)
  have H := (tendsto_const_nhds (x:=1/x)).sub HT
  simp only [sub_zero] at H
  apply H.congr
  intro n
  rw [← telescope_sum x hx n]
  apply sum_congr rfl
  intro k hk
  field_simp
  <;> ring

theorem G_lower (α : ℝ) (ha : 1/2≤α) (m : ℕ) :
    1/((m:ℝ)+max 1 α)≤G α m := by
  let x := (m:ℝ)+max 1 α
  have hx : 0<x := by
    have H := le_max_left (1:ℝ) α
    positivity
  rw [← (telescope_inf x hx).tsum_eq]
  apply (telescope_inf x hx).summable.tsum_le_tsum _ (shifted_resistance_summable α ha m)
  intro k
  unfold c x
  push_cast
  apply one_div_le_one_div_of_le (by positivity)
  apply mul_le_mul (by linarith [le_max_left (1:ℝ) α]) (by linarith [le_max_right (1:ℝ) α]) (by positivity)
  have := le_max_left (1:ℝ) α
  positivity

theorem G_upper (α : ℝ) (ha : 1/2≤α) (m : ℕ) (hm : 0<m) :
    G α m≤1/(m:ℝ) := by
  have hx : 0<(m:ℝ) := Nat.cast_pos.mpr hm
  rw [← (telescope_inf (m:ℝ) hx).tsum_eq]
  apply (shifted_resistance_summable α ha m).tsum_le_tsum _ (telescope_inf (m:ℝ) hx).summable
  intro k
  unfold c
  push_cast
  apply one_div_le_one_div_of_le (by positivity)
  rw [mul_comm ((m:ℝ)+k)]
  exact mul_le_mul_of_nonneg_left (by linarith : (m:ℝ)+k≤(m:ℝ)+k+α) (by positivity)

theorem G_normalized (α : ℝ) (ha : 1/2≤α) :
    Tendsto (fun m : ℕ => ((m:ℝ)+1)*G α m) atTop (𝓝 1) := by
  have Hm : Tendsto (fun m : ℕ => (m:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have H (d : ℝ) : Tendsto (fun m : ℕ => ((m:ℝ)+1)/((m:ℝ)+d)) atTop (𝓝 1) := by
    have Hd := tendsto_atTop_add_const_right atTop d Hm
    have HH := (tendsto_inv_atTop_zero.comp Hd).const_mul (1-d)
    have H := tendsto_const_nhds (x:=(1:ℝ)) |>.add HH
    simp only [mul_zero,add_zero] at H
    apply H.congr'
    filter_upwards [Hd.eventually_gt_atTop 0] with m hm
    simp only [Function.comp_apply]
    field_simp [hm.ne']
    <;> ring
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (H (max 1 α)) (H 0)
  · filter_upwards with m
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (G_lower α ha m) (by positivity)
  · filter_upwards [eventually_gt_atTop 0] with m hm
    rw [add_zero,div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (G_upper α ha m hm) (by positivity)

noncomputable def len (m : ℕ) : ℝ := Real.log (((m:ℝ)+2)/((m:ℝ)+1))

theorem len_bounds (m : ℕ) : 1/((m:ℝ)+2)≤len m ∧ len m≤1/((m:ℝ)+1) := by
  have Hx : 0<(m:ℝ)+1 := by positivity
  have Hy : 0<(m:ℝ)+2 := by positivity
  have H1 := Real.log_le_sub_one_of_pos (div_pos Hy Hx)
  have H2 := Real.log_le_sub_one_of_pos (div_pos Hx Hy)
  unfold len
  rw [show ((m:ℝ)+1)/((m:ℝ)+2)=(((m:ℝ)+2)/((m:ℝ)+1))⁻¹ by field_simp,Real.log_inv] at H2
  rw [inv_div] at H2
  constructor
  · have E : ((m:ℝ)+1)/((m:ℝ)+2)-1= -1/((m:ℝ)+2) := by field_simp; ring
    rw [E,neg_div] at H2
    linarith only [H2]
  · have E : ((m:ℝ)+2)/((m:ℝ)+1)-1=1/((m:ℝ)+1) := by field_simp; ring
    rw [E] at H1
    linarith

theorem len_pos (m : ℕ) : 0<len m := (by positivity : 0<1/((m:ℝ)+2)).trans_le (len_bounds m).1

theorem len_normalized : Tendsto (fun m : ℕ => ((m:ℝ)+1)*len m) atTop (𝓝 1) := by
  have H : Tendsto (fun m : ℕ => 1-1/((m:ℝ)+2)) atTop (𝓝 1) := by
    have HH : Tendsto (fun m : ℕ => 1/((m:ℝ)+2)) atTop (𝓝 0) := by
      simpa [one_div] using tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop)
    simpa using tendsto_const_nhds.sub HH
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' H tendsto_const_nhds
  · filter_upwards with m
    have HH := mul_le_mul_of_nonneg_left (len_bounds m).1 (show 0≤(m:ℝ)+1 by positivity)
    have E : ((m:ℝ)+1)*(1/((m:ℝ)+2))=1-1/((m:ℝ)+2) := by field_simp; ring
    rwa [E] at HH
  · filter_upwards with m
    have HH := mul_le_mul_of_nonneg_left (len_bounds m).2 (show 0≤(m:ℝ)+1 by positivity)
    rwa [mul_one_div,div_self (by positivity : (m:ℝ)+1≠0)] at HH

#print axioms telescope_inf
#print axioms G_lower
#print axioms G_upper
#print axioms G_normalized
#print axioms len_normalized
end LogEmbeddingScalar
