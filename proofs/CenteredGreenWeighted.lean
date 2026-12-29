import CenteredGreenErrorRow

open Filter Set Finset
open scoped Topology
namespace CenteredGreenWeighted
open CenteredGreenTail CenteredGreenKernel CenteredGreenRowBound CenteredGreenErrorRow LogEmbeddingScalar
set_option maxHeartbeats 1000000

noncomputable def weight (N x : ℝ) := 1+Real.log (x/N)

theorem weight_pos {N x : ℝ} (hN : 0<N) (hx : N≤x) : 0<weight N x := by
  unfold weight
  have H := Real.log_nonneg ((le_div_iff₀ hN).2 (by simpa using hx))
  linarith

theorem weight_ge {N x : ℝ} (hN : 0<N) (hx : N≤x) : 1≤weight N x := by
  unfold weight
  have H := Real.log_nonneg ((le_div_iff₀ hN).2 (by simpa using hx))
  linarith

theorem weight_mono {N x y : ℝ} (hN : 0<N) (hx : 0<x) (hxy : x≤y) :
    weight N x≤weight N y := by
  unfold weight
  exact add_le_add_left (Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hxy hN.le)) _

theorem weight_ratio_le {N x y : ℝ} (hN : 0<N) (hx : N≤x) (hy : N≤y) :
    weight N x / weight N y ≤ max x y / min x y := by
  have hx0 : 0<x := hN.trans_le hx
  have hy0 : 0<y := hN.trans_le hy
  have hw := weight_pos hN hy
  rcases le_total x y with h|h
  · rw [max_eq_right h,min_eq_left h]
    have H1 : weight N x / weight N y≤1 := (div_le_iff₀ hw).2 (by simpa using weight_mono hN hx0 h)
    exact H1.trans ((le_div_iff₀ hx0).2 (by simpa using h))
  · rw [max_eq_left h,min_eq_right h]
    have E : weight N x=weight N y+Real.log (x/y) := by
      unfold weight
      rw [Real.log_div hx0.ne' hN.ne',Real.log_div hy0.ne' hN.ne',Real.log_div hx0.ne' hy0.ne']
      ring
    have Hlog := Real.log_le_sub_one_of_pos (div_pos hx0 hy0)
    have Hnon : 0≤x/y-1 := sub_nonneg.mpr ((le_div_iff₀ hy0).2 (by simpa using h))
    apply (div_le_iff₀ hw).2
    rw [E]
    have Hmul := mul_le_mul_of_nonneg_left (weight_ge hN hy) Hnon
    nlinarith

theorem inv_square_sum_bound (x : ℝ) (hx : 1≤x) :
    Summable (fun k : ℕ => 1/(x+k)^2) ∧ (∑' k : ℕ,1/(x+k)^2)≤2/x := by
  have H := (telescope_inf x (by linarith)).summable.mul_left 2
  have HB (k : ℕ) : 1/(x+k)^2≤2*(1/((x+k)*(x+k+1))) := by
    let z := x+(k:ℝ)
    have hz : 1≤z := by dsimp [z]; linarith [Nat.cast_nonneg (α:=ℝ) k]
    have hzp : 0<z := by linarith
    change 1/z^2≤2*(1/(z*(z+1)))
    rw [mul_one_div]
    apply (div_le_div_iff₀ (by positivity : 0<z^2) (by positivity : 0<z*(z+1))).mpr
    nlinarith
  have HS := Summable.of_nonneg_of_le (fun _ => by positivity) HB H
  refine ⟨HS,(HS.tsum_le_tsum HB H).trans_eq ?_⟩
  rw [tsum_mul_left,(telescope_inf x (by linarith)).tsum_eq]
  ring

theorem weighted_majorant {N b x y : ℝ} (hN : 0<N) (hb : N≤b)
    (hx : b≤x) (hy : b≤y) :
    (weight N x / weight N y) * (1/(max x y)^3) ≤ 1/(b*y^2) := by
  have hb0 := hN.trans_le hb
  have hx0 := hb0.trans_le hx
  have hy0 := hb0.trans_le hy
  have H := mul_le_mul_of_nonneg_right (weight_ratio_le hN (hb.trans hx) (hb.trans hy)) (show 0≤1/(max x y)^3 by positivity)
  refine H.trans ?_
  rcases le_total x y with h|h
  · rw [max_eq_right h,min_eq_left h]
    rw [show y/x*(1/y^3)=1/(x*y^2) by field_simp <;> ring]
    exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right hx (sq_nonneg y))
  · rw [max_eq_left h,min_eq_right h]
    rw [show x/y*(1/x^3)=1/(y*x^2) by field_simp <;> ring]
    apply one_div_le_one_div_of_le (by positivity)
    calc
      b*y^2 ≤ y*y^2 := mul_le_mul_of_nonneg_right hy (sq_nonneg y)
      _ ≤ y*x^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy0.le h 2) hy0.le

theorem weighted_majorant_reverse {N b x y : ℝ} (hN : 0<N) (hb : N≤b)
    (hx : b≤x) (hy : b≤y) :
    (weight N y / weight N x) * (1/(max x y)^3) ≤ 1/(b*y^2) := by
  have hb0 := hN.trans_le hb
  have hx0 := hb0.trans_le hx
  have hy0 := hb0.trans_le hy
  have H := mul_le_mul_of_nonneg_right (weight_ratio_le hN (hb.trans hy) (hb.trans hx)) (show 0≤1/(max x y)^3 by positivity)
  rw [max_comm y x,min_comm y x] at H
  refine H.trans ?_
  rcases le_total x y with h|h
  · rw [max_eq_right h,min_eq_left h]
    rw [show y/x*(1/y^3)=1/(x*y^2) by field_simp <;> ring]
    exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right hx (sq_nonneg y))
  · rw [max_eq_left h,min_eq_right h]
    rw [show x/y*(1/x^3)=1/(y*x^2) by field_simp <;> ring]
    apply one_div_le_one_div_of_le (by positivity)
    calc
      b*y^2 ≤ y*y^2 := mul_le_mul_of_nonneg_right hy (sq_nonneg y)
      _ ≤ y*x^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy0.le h 2) hy0.le

#print axioms weight_ratio_le
#print axioms inv_square_sum_bound
#print axioms weighted_majorant
#print axioms weighted_majorant_reverse
end CenteredGreenWeighted
