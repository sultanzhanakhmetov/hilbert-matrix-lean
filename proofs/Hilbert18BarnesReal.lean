import Hilbert18HurwitzExtended
import HilbertClosedConstantC0
open Complex Set Filter Finset
open scoped Topology
namespace Hilbert18BarnesReal
open Hilbert18HurwitzExtended HilbertZetaPoleCleared
set_option maxHeartbeats 1600000

theorem Z_diff (q:ℝ)(hq:0<q)(s:ℂ)(hs:s≠1):DifferentiableAt ℂ (Z q) s := by
  have hb:0<base q:=(base_bounds q hq).1
  unfold Z HZ
  apply (HurwitzZeta.differentiableAt_hurwitzZeta _ hs).sub
  apply DifferentiableAt.fun_sum
  intro j _
  have Hc:((base q+(j:ℝ):ℝ):ℂ)≠0:=by exact_mod_cast (show 0<base q+(j:ℝ) by positivity).ne'
  have H:= (hasStrictDerivAt_const_cpow (x:=((base q+(j:ℝ):ℝ):ℂ)) (y:=-s) (Or.inl Hc)).hasDerivAt
  have H' : HasDerivAt (fun z:ℂ=>((base q+(j:ℝ):ℝ):ℂ)^z) _ ((fun z:ℂ=>-z) s):=H
  exact (H'.comp s ((hasDerivAt_id s).neg)).differentiableAt

theorem Z_derivative_shift (q:ℝ)(hq:0<q):
    deriv (Z (q+1)) (-1)=deriv (Z q) (-1)+(q*Real.log q:ℝ) := by
  have Hf:HasDerivAt (Z q) (deriv (Z q) (-1)) (-1):=(Z_diff q hq _ (by norm_num)).hasDerivAt
  have Hc:HasDerivAt (fun s:ℂ=>(q:ℂ)^s) (Complex.log (q:ℂ)*(q:ℂ)) 1:=by
    simpa [mul_comm] using (hasStrictDerivAt_const_cpow (x:=(q:ℂ)) (y:=(1:ℂ)) (Or.inl (ofReal_ne_zero.mpr hq.ne'))).hasDerivAt
  have Hterm:HasDerivAt (fun s:ℂ=>(q:ℂ)^(-s)) (-(q*Real.log q:ℝ):ℂ) (-1):=by
    have H0:HasDerivAt (fun s:ℂ=>(q:ℂ)^s) (Complex.log (q:ℂ)*(q:ℂ)) ((fun s:ℂ=>-s) (-1)):=by simpa using Hc
    have H:=H0.comp (-1) ((hasDerivAt_id (-1:ℂ)).neg)
    have HH:HasDerivAt (fun s:ℂ=>(q:ℂ)^(-s)) (-(Complex.log (q:ℂ)*(q:ℂ))) (-1):=by simpa [Function.comp_def] using H
    convert HH using 1
    rw [← ofReal_log hq.le]
    push_cast
    ring
  have H:=Hf.sub Hterm
  have E:Z (q+1)=fun s=>Z q s-(q:ℂ)^(-s):=funext (Z_shift q hq)
  change HasDerivAt (fun s=>Z q s-(q:ℂ)^(-s)) _ (-1) at H
  rw [← E] at H
  simpa [sub_eq_add_neg] using H.deriv

noncomputable def barnesLog (q:ℝ):ℝ:=(q-1)*Real.log (Real.Gamma q)+(deriv riemannZeta (-1)).re-(deriv (Z q) (-1)).re
noncomputable def barnesG (q:ℝ):ℝ:=Real.exp (barnesLog q)

theorem barnes_positive (q:ℝ):0<barnesG q:=Real.exp_pos _

theorem barnes_one : barnesG 1=1 := by
  have E:Z 1=riemannZeta:=by funext s;rw [Z_base 1 (by norm_num) (by norm_num),HilbertZetaPoleCleared.param_one]
  unfold barnesG barnesLog
  rw [E]
  simp

theorem barnes_log_shift (q:ℝ)(hq:0<q):barnesLog (q+1)=barnesLog q+Real.log (Real.Gamma q):=by
  unfold barnesLog
  rw [Z_derivative_shift q hq,Complex.add_re,Complex.ofReal_re,Real.Gamma_add_one hq.ne',Real.log_mul hq.ne' (Real.Gamma_pos_of_pos hq).ne']
  ring

theorem barnes_shift (q:ℝ)(hq:0<q):barnesG (q+1)=Real.Gamma q*barnesG q:=by
  unfold barnesG
  rw [barnes_log_shift q hq,Real.exp_add,Real.exp_log (Real.Gamma_pos_of_pos hq)]
  ring

theorem adamchik_real (q:ℝ)(hq:0<q):
    (deriv (Z q) (-1)).re+(1-q)*(deriv (Z q) 0).re=
    (deriv riemannZeta (-1)).re-Real.log (barnesG q)+(q-1)*Real.log (2*Real.pi)/2 := by
  rw [(Z_derivative_zero q hq).deriv]
  simp only [Complex.sub_re,Complex.ofReal_re]
  rw [show ((Real.log (2*Real.pi):ℂ)/2).re=Real.log (2*Real.pi)/2 by rw [show (2:ℂ)=((2:ℝ):ℂ) by norm_num,← Complex.ofReal_div,Complex.ofReal_re]]
  unfold barnesG
  rw [Real.log_exp]
  unfold barnesLog
  ring

#print axioms Z_diff
#print axioms Z_derivative_shift
#print axioms barnes_positive
#print axioms barnes_one
#print axioms barnes_log_shift
#print axioms barnes_shift
#print axioms adamchik_real
end Hilbert18BarnesReal
