import Hilbert18PolygammaBounds
open Set Filter
open scoped Topology
namespace Hilbert18PolygammaDerivative
open Hilbert18PolygammaSeries Hilbert18PolygammaBounds HilbertCriticalRegularAmplitude
set_option maxHeartbeats 1000000

noncomputable def S1 (q:ℝ):ℝ:=∑' n:ℕ,g1 n q
noncomputable def S2 (q:ℝ):ℝ:=∑' n:ℕ,g2 n q
noncomputable def S3 (q:ℝ):ℝ:=∑' n:ℕ,g3 n q

theorem sum_derivatives (q:ℝ)(hq:0<q):
    HasDerivAt ψ (-S2 q) q ∧ HasDerivAt S2 (S3 q) q:=by
  let l:=q/2
  let r:=q+1
  let c:=min l 1
  have hl:0<l:=by dsimp [l];positivity
  have hqmem:q∈Ioo l r:=by dsimp [l,r];constructor <;> linarith
  have H1 (n:ℕ)(y:ℝ)(hy:y∈Ioo l r):HasDerivAt (fun x=>HilbertBelowGammaSeries.term x n) (g1 n y) y:=term_deriv n y (hl.trans hy.1)
  have B1(n:ℕ)(y:ℝ)(hy:y∈Ioo l r):‖g1 n y‖≤((r+1)/c)/(1+(n:ℝ))^2:=by simpa [Real.norm_eq_abs,c] using (derivative_bounds l r y n hl hy).1
  have B2(n:ℕ)(y:ℝ)(hy:y∈Ioo l r):‖g2 n y‖≤(1/c^2)/(1+(n:ℝ))^2:=by simpa [Real.norm_eq_abs,c] using (derivative_bounds l r y n hl hy).2.1
  have B3(n:ℕ)(y:ℝ)(hy:y∈Ioo l r):‖g3 n y‖≤(2/c^3)/(1+(n:ℝ))^2:=by simpa [Real.norm_eq_abs,c] using (derivative_bounds l r y n hl hy).2.2
  have Hs1:Summable (fun n=>g1 n q):=Summable.of_norm_bounded (bound_summable ((r+1)/c)) (fun n=>B1 n q hqmem)
  have Hs2:Summable (fun n=>g2 n q):=Summable.of_norm_bounded (bound_summable (1/c^2)) (fun n=>B2 n q hqmem)
  have Hterm(y:ℝ)(hy:y∈Ioo l r):HasDerivAt (fun y=>∑' n, HilbertBelowGammaSeries.term y n) (S1 y) y:=
    hasDerivAt_tsum_of_isPreconnected (bound_summable ((r+1)/c)) isOpen_Ioo isPreconnected_Ioo H1 B1 hqmem (term_hasSum q hq).summable hy
  have Hψ(y:ℝ)(hy:y∈Ioo l r):ψ y= -S1 y-Real.eulerMascheroniConstant:=by
    have hyp:0<y:=hl.trans hy.1
    have Hd:=Hterm y hy
    have Hlog:HasDerivAt (fun y=>Real.log (Real.Gamma y)) (ψ y) y:=by
      exact ((Real.differentiableAt_Gamma (fun m h=>by linarith [Nat.cast_nonneg (α:=ℝ) m])).hasDerivAt.log (Real.Gamma_pos_of_pos hyp).ne')
    have Hneg:HasDerivAt (fun y=> -Real.log (Real.Gamma y)-(y-1)*Real.eulerMascheroniConstant) (-ψ y-Real.eulerMascheroniConstant) y:=by
      simpa using Hlog.neg.sub (((hasDerivAt_id y).sub_const 1).mul_const Real.eulerMascheroniConstant)
    have Hsame:(fun y=>∑' n, HilbertBelowGammaSeries.term y n)=ᶠ[𝓝 y] (fun y=> -Real.log (Real.Gamma y)-(y-1)*Real.eulerMascheroniConstant):=by
      filter_upwards [Ioi_mem_nhds hyp] with z hz
      exact (term_hasSum z hz).tsum_eq
    have E:= (Hd.congr_of_eventuallyEq Hsame.symm).deriv
    rw [Hneg.deriv] at E
    linarith
  have HD1:HasDerivAt S1 (S2 q) q:=
    hasDerivAt_tsum_of_isPreconnected (bound_summable (1/c^2)) isOpen_Ioo isPreconnected_Ioo
      (fun n y hy=>g1_deriv n y (hl.trans hy.1)) B2 hqmem Hs1 hqmem
  have HD2:HasDerivAt S2 (S3 q) q:=
    hasDerivAt_tsum_of_isPreconnected (bound_summable (2/c^3)) isOpen_Ioo isPreconnected_Ioo
      (fun n y hy=>g2_deriv n y (hl.trans hy.1)) B3 hqmem Hs2 hqmem
  refine ⟨?_,HD2⟩
  apply (HD1.neg.sub_const Real.eulerMascheroniConstant).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hqmem] with y hy
  exact Hψ y hy

theorem psi_second (q:ℝ)(hq:0<q):
    deriv (deriv ψ) q= -S3 q:=by
  have H:(deriv ψ)=ᶠ[𝓝 q] (fun y=>-S2 y):=by
    filter_upwards [Ioi_mem_nhds hq] with y hy
    exact ((sum_derivatives y hy).1).deriv
  rw [H.deriv_eq]
  exact ((sum_derivatives q hq).2.neg).deriv

#print axioms sum_derivatives
#print axioms psi_second
end Hilbert18PolygammaDerivative
