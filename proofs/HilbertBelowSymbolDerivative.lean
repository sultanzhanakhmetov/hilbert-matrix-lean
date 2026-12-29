import HilbertBelowSymbol
import HilbertShiftedCot
open Filter Set
open scoped Topology
namespace HilbertBelowSymbolDerivative
open HilbertBelowSymbol FourierPositiveFactor HilbertShiftedCot
set_option maxHeartbeats 1500000

theorem cos_pi_lt_one (d:ℝ) (hd:0<d) (hd1:d<1):Real.cos (Real.pi*d)<1:=by
  have H:=Real.cos_lt_cos_of_nonneg_of_le_pi (show 0≤(0:ℝ) by norm_num) (show Real.pi*d≤Real.pi by nlinarith [Real.pi_pos]) (show 0<Real.pi*d by positivity)
  simpa using H

theorem f_deriv (β x:ℝ) (hβ:β<1):HasDerivAt (f β)
    (Real.pi*Real.sinh (Real.pi*x)/(Real.cosh (Real.pi*x)-β)-
      Real.pi*(Real.sinh (Real.pi*x)/Real.cosh (Real.pi*x))) x:=by
  have E : f β = fun x=>Real.log (Real.cosh (Real.pi*x)-β)-Real.log (Real.cosh (Real.pi*x)):=by
    funext x
    unfold f g
    have H:0<Real.cosh (Real.pi*x)-β:=by linarith [Real.one_le_cosh (Real.pi*x)]
    rw [show 1-β/Real.cosh (Real.pi*x)=(Real.cosh (Real.pi*x)-β)/Real.cosh (Real.pi*x) by field_simp [(Real.cosh_pos _).ne']]
    exact Real.log_div H.ne' (Real.cosh_pos _).ne'
  rw [E]
  have Hc:HasDerivAt (fun x=>Real.cosh (Real.pi*x)) (Real.sinh (Real.pi*x)*Real.pi) x:=by
    convert (Real.hasDerivAt_cosh (Real.pi*x)).comp x ((hasDerivAt_id x).const_mul Real.pi) using 1 <;> simp [id]
  have Hp:0<Real.cosh (Real.pi*x)-β:=by linarith [Real.one_le_cosh (Real.pi*x)]
  have H:=((Real.hasDerivAt_log Hp.ne').comp x (Hc.sub_const β)).sub ((Real.hasDerivAt_log (Real.cosh_pos (Real.pi*x)).ne').comp x Hc)
  convert H using 1 <;> ring

theorem f_even (β x:ℝ):f β (-x)=f β x:=by simp [f,g,mul_neg,Real.cosh_neg]

theorem f_limit (β:ℝ):Tendsto (f β) atTop (𝓝 0):=by
  have H : Tendsto (fun x:ℝ=>Real.exp (-Real.pi*x)) atTop (𝓝 0):=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos Real.pi_pos))
  have HH : Tendsto (fun x:ℝ=>1-β*(2*Real.exp (-Real.pi*x)/(1+Real.exp (-Real.pi*x)^2))) atTop (𝓝 1):=by
    have D:=((H.const_mul 2).div ((H.pow 2).const_add 1) (by norm_num:(1:ℝ)+0^2≠0))
    simpa using (D.const_mul β).const_sub 1
  have HT:= (Real.continuousAt_log one_ne_zero).tendsto.comp HH
  simp only [Real.log_one] at HT
  apply HT.congr
  intro x
  unfold f g
  have E: 2*Real.exp (-Real.pi*x)/(1+Real.exp (-Real.pi*x)^2)=(Real.cosh (Real.pi*x))⁻¹:=by
    rw [show -Real.pi*x= -(Real.pi*x) by ring,Real.cosh_eq,Real.exp_neg]
    let p:=Real.exp (Real.pi*x)
    have hp:0<p:=Real.exp_pos _
    change 2*p⁻¹/(1+p⁻¹^2)=((p+p⁻¹)/2)⁻¹
    field_simp [hp.ne',show p^2+1≠0 by positivity]
    <;> ring
  change Real.log (1-β*(2*Real.exp (-Real.pi*x)/(1+Real.exp (-Real.pi*x)^2)))=_
  rw [E,div_eq_mul_inv]

theorem tanh_series (x:ℝ) (hx:0<x):
    2*S (1/2) 1 x=Real.pi*(Real.sinh (Real.pi*x)/Real.cosh (Real.pi*x)):=by
  rw [TanhTransform.tanh_half_integer_series x hx]
  unfold S
  simp_rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  unfold TanhTransform.term
  ring

#print axioms cos_pi_lt_one
#print axioms f_deriv
#print axioms f_even
#print axioms f_limit
#print axioms tanh_series
end HilbertBelowSymbolDerivative
