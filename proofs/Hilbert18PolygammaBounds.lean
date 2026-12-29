import Hilbert18PolygammaSeries
open Set Filter
open scoped Topology
namespace Hilbert18PolygammaBounds
open Hilbert18PolygammaSeries
set_option maxHeartbeats 1000000

theorem denominator_lower (l q:ℝ)(n:ℕ)(hl:0<l)(hlq:l≤q):
    min l 1*(1+(n:ℝ))≤q+n:=by
  have H1:min l 1≤q:=(min_le_left _ _).trans hlq
  have H2:=mul_le_mul_of_nonneg_right (min_le_right l 1) (show 0≤(n:ℝ) by positivity)
  linarith

theorem derivative_bounds (l r q:ℝ)(n:ℕ)(hl:0<l)(hq:q∈Ioo l r):
    let c:=min l 1
    |g1 n q|≤((r+1)/c)/(1+(n:ℝ))^2 ∧
    |g2 n q|≤(1/c^2)/(1+(n:ℝ))^2 ∧
    |g3 n q|≤(2/c^3)/(1+(n:ℝ))^2:=by
  let c:=min l 1
  have hc:0<c:=lt_min hl zero_lt_one
  have hqp:0<q:=hl.trans hq.1
  have hqn:0<q+(n:ℝ):=by positivity
  have h1n:0<1+(n:ℝ):=by positivity
  have H:=denominator_lower l q n hl hq.1.le
  change c*(1+(n:ℝ))≤q+n at H
  refine ⟨?_,?_,?_⟩
  · unfold g1
    rw [show 1/(q+(n:ℝ))-1/(1+n)=(1-q)/((q+n)*(1+n)) by field_simp [hqn.ne',h1n.ne'] <;> ring,abs_div,abs_of_pos (mul_pos hqn h1n)]
    have hnum:|1-q|≤r+1:=abs_le.mpr ⟨by linarith [hq.2],by linarith [hq.2]⟩
    refine (div_le_div_of_nonneg_right hnum (by positivity)).trans ?_
    have HH:c*(1+(n:ℝ))^2≤(q+n)*(1+n):=by nlinarith [mul_le_mul_of_nonneg_right H h1n.le]
    exact (div_le_div_of_nonneg_left (by linarith [hq.2]) (by positivity) HH).trans_eq (by dsimp [c] at hc ⊢; field_simp [hc.ne',h1n.ne'] <;> ring)
  · unfold g2
    rw [abs_neg,abs_of_pos (by positivity:0<1/(q+(n:ℝ))^2)]
    have HH:c^2*(1+(n:ℝ))^2≤(q+n)^2:=by nlinarith only [pow_le_pow_left₀ (by positivity:0≤c*(1+(n:ℝ))) H 2]
    exact (div_le_div_of_nonneg_left (by norm_num) (by positivity) HH).trans_eq (by dsimp [c] at hc ⊢; field_simp [hc.ne',h1n.ne'] <;> ring)
  · unfold g3
    rw [abs_of_pos (by positivity:0<2/(q+(n:ℝ))^3)]
    have Hpow:c^3*(1+(n:ℝ))^3≤(q+n)^3:=by nlinarith only [pow_le_pow_left₀ (by positivity:0≤c*(1+(n:ℝ))) H 3]
    have HH:c^3*(1+(n:ℝ))^2≤(q+n)^3:=by
      have HH0:(1+(n:ℝ))^2≤(1+(n:ℝ))^3:=by nlinarith [mul_nonneg (sq_nonneg (1+(n:ℝ))) (show 0≤(n:ℝ) by positivity)]
      exact (mul_le_mul_of_nonneg_left HH0 (by positivity)).trans Hpow
    exact (div_le_div_of_nonneg_left (by norm_num) (by positivity) HH).trans_eq (by dsimp [c] at hc ⊢; field_simp [hc.ne',h1n.ne'] <;> ring)

theorem bound_summable (C:ℝ):Summable (fun n:ℕ=>C/(1+(n:ℝ))^2):=by
  have H0:= (Real.summable_one_div_nat_add_rpow 1 2).mpr (by norm_num)
  have H:Summable (fun n:ℕ=>1/(1+(n:ℝ))^(2:ℝ)):=H0.congr (fun n=>by rw [abs_of_pos (by positivity:0<(n:ℝ)+1),add_comm])
  have H':Summable (fun n:ℕ=>C*(1/(1+(n:ℝ))^(2:ℝ))):=H.mul_left _
  apply H'.congr
  intro n
  rw [Real.rpow_two]
  ring

#print axioms denominator_lower
#print axioms derivative_bounds
#print axioms bound_summable
end Hilbert18PolygammaBounds
