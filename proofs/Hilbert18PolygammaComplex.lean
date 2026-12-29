import Hilbert18PolygammaDerivative
import Hilbert18PhaseTaylor
open Complex Set Filter
open scoped Topology
namespace Hilbert18PolygammaComplex
open Hilbert18GammaPhase HilbertCriticalRegularAmplitude HilbertCriticalGammaDerivative Hilbert18PolygammaDerivative Hilbert18CriticalData HilbertWaveFrequency
set_option maxHeartbeats 900000

noncomputable def D (z:ℂ):ℂ:=deriv Gamma z/Gamma z

theorem D_analytic (z:ℂ)(hz:0<z.re):AnalyticAt ℂ D z:=
  (gamma_analytic z hz).deriv.div (gamma_analytic z hz) (Gamma_ne_zero_of_re_pos hz)

theorem D_real (q:ℝ)(hq:0<q):(D (q:ℂ)).re=ψ q:=by
  simpa [D,gammaLogDeriv] using gammaLogDeriv_zero q hq

theorem re_line_deriv (F:ℂ→ℂ)(u:ℝ)(hF:DifferentiableAt ℂ F (u:ℂ)):
    HasDerivAt (fun x:ℝ=>(F (x:ℂ)).re) (deriv F (u:ℂ)).re u:=by
  have H:=hF.hasDerivAt.scomp u (ofReal_hasDeriv u)
  have HH:=Complex.reCLM.hasFDerivAt.comp_hasDerivAt u H
  simpa [Function.comp_def,smul_eq_mul] using HH

theorem real_deriv_D (u:ℝ)(hu:0<u):deriv ψ u=(deriv D (u:ℂ)).re:=by
  have H:=re_line_deriv D u (D_analytic _ (by simpa)).differentiableAt
  apply HasDerivAt.deriv
  apply H.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hu] with x hx
  exact (D_real x hx).symm

theorem real_second_D (u:ℝ)(hu:0<u):deriv (deriv ψ) u=(deriv (deriv D) (u:ℂ)).re:=by
  have H:=re_line_deriv (deriv D) u (D_analytic _ (by simpa)).deriv.differentiableAt
  apply HasDerivAt.deriv
  apply H.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hu] with x hx
  exact real_deriv_D x hx

theorem D_vertical_deriv (F:ℂ→ℂ)(u a:ℝ)
    (hF:DifferentiableAt ℂ F ((u:ℂ)+(a:ℂ)*I)):
    HasDerivAt (fun x:ℝ=>F ((u:ℂ)+(x:ℂ)*I)) (deriv F ((u:ℂ)+(a:ℂ)*I)*I) a:=by
  have H:HasDerivAt (fun x:ℝ=>(u:ℂ)+(x:ℂ)*I) I a:=by
    simpa using ((ofReal_hasDeriv a).mul_const I).const_add (u:ℂ)
  simpa [smul_eq_mul,Function.comp_def,mul_comm] using hF.hasDerivAt.scomp a H

theorem vertical_re_deriv (u a:ℝ)(hu:0<u):
    HasDerivAt (fun x:ℝ=>(gammaLogDeriv u x).re) (deriv D ((u:ℂ)+(a:ℂ)*I)*I).re a:=by
  have H:=D_vertical_deriv D u a (D_analytic _ (by simpa)).differentiableAt
  have HH:=Complex.reCLM.hasFDerivAt.comp_hasDerivAt a H
  exact HH

theorem vertical_re_second (u:ℝ)(hu:0<u):
    deriv (deriv (fun a:ℝ=>(gammaLogDeriv u a).re)) 0= -(deriv (deriv ψ) u):=by
  have Hf:(deriv (fun a:ℝ=>(gammaLogDeriv u a).re)) =
    (fun a:ℝ=>(deriv D ((u:ℂ)+(a:ℂ)*I)*I).re):=funext (fun a=>(vertical_re_deriv u a hu).deriv)
  rw [Hf,real_second_D u hu]
  have H:=D_vertical_deriv (deriv D) u 0 (D_analytic _ (by simpa)).deriv.differentiableAt
  have HH:HasDerivAt (fun a:ℝ=>deriv D ((u:ℂ)+(a:ℂ)*I)*I) (-(deriv (deriv D) (u:ℂ))) 0:=by
    convert H.mul_const I using 1
    simp [mul_assoc,I_mul_I]
  have HR:=Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 HH
  simpa [Function.comp_def] using HR.deriv

#print axioms D_analytic
#print axioms D_real
#print axioms re_line_deriv
#print axioms real_deriv_D
#print axioms real_second_D
#print axioms D_vertical_deriv
#print axioms vertical_re_deriv
#print axioms vertical_re_second
end Hilbert18PolygammaComplex
