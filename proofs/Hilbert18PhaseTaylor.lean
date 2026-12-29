import Hilbert18CriticalData
import Mathlib.Analysis.Calculus.Deriv.Star
open Complex Filter Set
open scoped Topology ComplexConjugate
namespace Hilbert18PhaseTaylor
open Hilbert18GammaPhase Hilbert18PhaseSlope Hilbert18CriticalData Hilbert18Statement
set_option maxHeartbeats 750000

theorem gamma_deriv_conj (z:ℂ)(hz:0<z.re):deriv Gamma (conj z)=conj (deriv Gamma z):=by
  have H:HasDerivAt Gamma (deriv Gamma z) z:=(gamma_analytic z hz).differentiableAt.hasDerivAt
  have HC:=H.conj_conj
  have E:conj ∘ Gamma ∘ conj=Gamma:=by funext w; simp [Function.comp_def,Gamma_conj]
  rw [E] at HC
  exact HC.deriv

theorem gamma_log_re_even (u t:ℝ)(hu:0<u):
    (gammaLogDeriv u (-t)).re=(gammaLogDeriv u t).re:=by
  unfold gammaLogDeriv
  have E:(u:ℂ)+((-t:ℝ):ℂ)*I=conj ((u:ℂ)+(t:ℂ)*I):=by simp
  rw [E,gamma_deriv_conj _ (by simpa),Gamma_conj,← map_div₀,Complex.conj_re]

theorem slope_even (α a:ℝ)(ha:1/2≤α):thetaSlope α (-a)=thetaSlope α a:=by
  unfold thetaSlope
  rw [gamma_log_re_even 1 a (by norm_num),gamma_log_re_even (1/2) a (by norm_num)]
  by_cases h:α=1/2
  · simp [h]
  · rw [if_neg (sub_ne_zero.mpr h),if_neg (sub_ne_zero.mpr h),gamma_log_re_even (α-1/2) a (by linarith [lt_of_le_of_ne ha (Ne.symm h)])]

theorem gamma_log_re_analytic (u t:ℝ)(hu:0<u):
    AnalyticAt ℝ (fun a:ℝ=>(gammaLogDeriv u a).re) t:=by
  let z:ℝ→ℂ:=fun x=>(u:ℂ)+(x:ℂ)*I
  have Hz:0<(z t).re:=by simpa [z]
  have HG:=gamma_analytic _ Hz
  have HF:AnalyticAt ℂ (fun w=>deriv Gamma w/Gamma w) (z t):=HG.deriv.div HG (Gamma_ne_zero_of_re_pos Hz)
  have Hcast:AnalyticAt ℝ (fun x:ℝ=>(x:ℂ)) t:=Complex.ofRealCLM.analyticAt t
  have HZ:AnalyticAt ℝ z t:=analyticAt_const.add (Hcast.mul analyticAt_const)
  have H:=HF.restrictScalars (𝕜:=ℝ) |>.comp HZ
  have H':AnalyticAt ℝ (fun x=>gammaLogDeriv u x) t:=H
  exact (Complex.reCLM.analyticAt (gammaLogDeriv u t)).comp H'

theorem slope_analytic (α a:ℝ)(ha:1/2≤α):AnalyticAt ℝ (thetaSlope α) a:=by
  have H1:=gamma_log_re_analytic 1 a (by norm_num)
  have H2:=gamma_log_re_analytic (1/2) a (by norm_num)
  have HV:AnalyticAt ℝ (fun x=>3*Real.log 2+(gammaLogDeriv 1 x).re-2*(gammaLogDeriv (1/2) x).re) a:=
    (analyticAt_const.add H1).sub (analyticAt_const.mul H2)
  by_cases h:α=1/2
  · subst α
    convert HV using 1
    funext x
    simp [thetaSlope]
  · have H3:=gamma_log_re_analytic (α-1/2) a (by linarith [lt_of_le_of_ne ha (Ne.symm h)])
    have HH:AnalyticAt ℝ (fun x=>3*Real.log 2+(gammaLogDeriv 1 x).re-2*(gammaLogDeriv (1/2) x).re+(gammaLogDeriv 1 x).re-(gammaLogDeriv (α-1/2) x).re) a:=(HV.add H1).sub H3
    convert HH using 1
    funext x
    simp only [thetaSlope,if_neg (sub_ne_zero.mpr h)]

theorem slope_deriv_zero (α:ℝ)(ha:1/2≤α):deriv (thetaSlope α) 0=0:=by
  have H:HasDerivAt (thetaSlope α) (deriv (thetaSlope α) 0) 0:=(slope_analytic α 0 ha).differentiableAt.hasDerivAt
  have H0:HasDerivAt (thetaSlope α) (deriv (thetaSlope α) 0) ((fun x:ℝ=>-x) 0):=by simpa using H
  have HC:=H0.comp 0 ((hasDerivAt_id (0:ℝ)).neg)
  have E:thetaSlope α ∘ (fun x:ℝ=>-x)=thetaSlope α:=funext (fun x=>slope_even α x ha)
  change HasDerivAt (thetaSlope α ∘ (fun x:ℝ=>-x)) _ 0 at HC
  rw [E] at HC
  have hh:=HC.deriv
  linarith

#print axioms gamma_deriv_conj
#print axioms gamma_log_re_even
#print axioms slope_even
#print axioms gamma_log_re_analytic
#print axioms slope_analytic
#print axioms slope_deriv_zero
end Hilbert18PhaseTaylor
