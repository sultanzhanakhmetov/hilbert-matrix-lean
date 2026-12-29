import HilbertBelowGammaSeries
import HilbertCriticalGammaDerivative
import Mathlib.Analysis.Calculus.SmoothSeries
open Set Filter Finset
open scoped Topology
namespace Hilbert18PolygammaSeries
open HilbertBelowGammaSeries HilbertCriticalRegularAmplitude
set_option maxHeartbeats 1200000

noncomputable def g1 (n:ℕ)(q:ℝ):ℝ:=1/(q+n)-1/(1+n)
noncomputable def g2 (n:ℕ)(q:ℝ):ℝ:= -(1/(q+n)^2)
noncomputable def g3 (n:ℕ)(q:ℝ):ℝ:=2/(q+n)^3

theorem term_nonpos (q:ℝ)(hq:0<q)(n:ℕ):term q n≤0:=by
  unfold term
  have H:=Real.log_le_sub_one_of_pos (show 0<(q+n)/(1+n) by positivity)
  have E:(q+(n:ℝ))/(1+n)-1=(q-1)/(1+n):=by field_simp;ring
  linarith

theorem term_hasSum (q:ℝ)(hq:0<q):HasSum (term q) (-Real.log (Real.Gamma q)-(q-1)*Real.eulerMascheroniConstant):=by
  let c:ℝ:= -Real.log (Real.Gamma q)-(q-1)*Real.eulerMascheroniConstant
  have H:Tendsto (fun N:ℕ=>∑ n∈range N,term q n) atTop (𝓝 c):=by
    rw [← tendsto_add_atTop_iff_nat 1]
    exact term_limit q hq
  have Hs:HasSum (fun n=>-term q n) (-c):=by
    apply (hasSum_iff_tendsto_nat_of_nonneg (fun n=>neg_nonneg.mpr (term_nonpos q hq n)) _).mpr
    simpa only [sum_neg_distrib] using H.neg
  simpa only [neg_neg] using Hs.neg

theorem term_deriv (n:ℕ)(q:ℝ)(hq:0<q):HasDerivAt (fun x=>term x n) (g1 n q) q:=by
  have H0:0<q+(n:ℝ):=by positivity
  have Hn:0<1+(n:ℝ):=by positivity
  have H:HasDerivAt (fun x:ℝ=>Real.log (x+n)-Real.log (1+n)-(x-1)/(1+n))
      (g1 n q) q:=by
    have H1:=((hasDerivAt_id q).add_const (n:ℝ)).log H0.ne'
    have H2:=((hasDerivAt_id q).sub_const 1).div_const (1+(n:ℝ))
    convert (H1.sub_const (Real.log (1+n))).sub H2 using 1 <;> simp [g1,div_eq_mul_inv]
  apply H.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hq] with y hy
  change 0<y at hy
  unfold term
  rw [Real.log_div (by positivity) Hn.ne']

theorem g1_deriv (n:ℕ)(q:ℝ)(hq:0<q):HasDerivAt (g1 n) (g2 n q) q:=by
  have H:= ((hasDerivAt_id q).add_const (n:ℝ)).inv (by positivity: q+(n:ℝ)≠0)
  convert H.sub_const (1/(1+(n:ℝ))) using 1
  · funext x
    simp [g1,div_eq_mul_inv]
  · simp [g2,id,neg_div]

theorem g2_deriv (n:ℕ)(q:ℝ)(hq:0<q):HasDerivAt (g2 n) (g3 n q) q:=by
  have H:= ((hasDerivAt_id q).add_const (n:ℝ)).pow 2 |>.inv (show (q+(n:ℝ))^2≠0 by positivity)
  convert H.neg using 1
  · funext x; simp [g2,div_eq_mul_inv]
  · unfold g3
    simp only [Pi.pow_apply,id, Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one]
    field_simp [show q+(n:ℝ)≠0 by positivity]
    <;> ring

#print axioms term_nonpos
#print axioms term_hasSum
#print axioms term_deriv
#print axioms g1_deriv
#print axioms g2_deriv
end Hilbert18PolygammaSeries
