import CenteredGreenErrorOperator
open Filter Set Finset
open scoped Topology
namespace CenteredGreenSquareWeight
open CenteredGreenWeighted CenteredGreenErrorOperator
set_option maxHeartbeats 1500000

theorem weight_ratio_square_le {N x y:ℝ} (hN:0<N) (hx:N≤x) (hy:N≤y) :
    (weight N x/weight N y)^2≤4*(max x y/min x y) := by
  have hx0:=hN.trans_le hx
  have hy0:=hN.trans_le hy
  have hw:=weight_pos hN hy
  have hq:0≤weight N x/weight N y:=div_nonneg (weight_pos hN hx).le hw.le
  rcases le_total x y with h|h
  · have H1:weight N x/weight N y≤1:=(div_le_iff₀ hw).2 (by simpa using weight_mono hN hx0 h)
    have H2:=pow_le_pow_left₀ hq H1 2
    have H3:=one_le_ratio hx0 hy0
    nlinarith
  · rw [max_eq_left h,min_eq_right h]
    let r:=x/y
    have hr:1≤r:=(le_div_iff₀ hy0).2 (by simpa using h)
    have hp:0<r:=by linarith
    have hs:0<Real.sqrt r:=Real.sqrt_pos.mpr hp
    have Hlog:=Real.log_le_sub_one_of_pos hs
    rw [Real.log_sqrt hp.le] at Hlog
    have Hlog0:0≤Real.log r:=Real.log_nonneg hr
    have E:weight N x=weight N y+Real.log r:=by
      unfold weight r
      rw [Real.log_div hx0.ne' hN.ne',Real.log_div hy0.ne' hN.ne',Real.log_div hx0.ne' hy0.ne']
      ring
    have H1:weight N x/weight N y≤1+Real.log r:=by
      apply (div_le_iff₀ hw).2
      rw [E]
      nlinarith [mul_nonneg Hlog0 (sub_nonneg.mpr (weight_ge hN hy))]
    have H2:weight N x/weight N y≤2*Real.sqrt r:=by linarith
    have H3:=pow_le_pow_left₀ hq H2 2
    rw [mul_pow,Real.sq_sqrt hp.le] at H3
    norm_num at H3
    exact H3

#print axioms weight_ratio_square_le
end CenteredGreenSquareWeight
