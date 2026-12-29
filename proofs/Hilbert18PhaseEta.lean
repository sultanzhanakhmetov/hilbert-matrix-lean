import Hilbert18PolygammaComplex
import Hilbert18PolygammaZeta
import Hilbert18PhaseQuintic
open Set Filter
namespace Hilbert18PhaseEta
open Hilbert18PolygammaComplex Hilbert18PolygammaZeta Hilbert18PhaseQuintic Hilbert18PhaseSlope Hilbert18PhaseTaylor Hilbert18GammaPhase Hilbert18CriticalData Hilbert18Statement HilbertCriticalRegularAmplitude
set_option maxHeartbeats 1000000

noncomputable def eta (α:ℝ):ℝ:=if α=1/2 then -13*ζ3/3 else -4*ζ3+deriv (deriv ψ) (α-1/2)/6

theorem slope_second (α:ℝ)(ha:1/2≤α):
    deriv (deriv (thetaSlope α)) 0=6*eta α:=by
  let g:=fun u:ℝ=>fun a:ℝ=>(gammaLogDeriv u a).re
  have HG(u:ℝ)(hu:0<u):Differentiable ℝ (g u):=fun x=>(gamma_log_re_analytic u x hu).differentiableAt
  have HG1(u:ℝ)(hu:0<u):Differentiable ℝ (deriv (g u)):=fun x=>(gamma_log_re_analytic u x hu).deriv.differentiableAt
  have H1:deriv (deriv (g 1)) 0=2*ζ3:=by rw [vertical_re_second 1 (by norm_num),psi2_one];ring
  have H2:deriv (deriv (g (1/2))) 0=14*ζ3:=by rw [vertical_re_second (1/2) (by norm_num),psi2_half];ring
  by_cases h:α=1/2
  · subst α
    have E:thetaSlope (1/2)=fun a=>3*Real.log 2+g 1 a-2*g (1/2) a:=by funext x;simp [thetaSlope,g]
    rw [E,eta,if_pos rfl]
    have D1:deriv (thetaSlope (1/2))=fun a=>deriv (g 1) a-2*deriv (g (1/2)) a:=by
      funext a
      rw [E]
      have H:=(((HG 1 (by norm_num) a).hasDerivAt).const_add (3*Real.log 2)).sub (((HG (1/2) (by norm_num) a).hasDerivAt).const_mul 2)
      exact H.deriv
    rw [E] at D1
    rw [D1]
    have H:=((HG1 1 (by norm_num) 0).hasDerivAt).sub ((HG1 (1/2) (by norm_num) 0).hasDerivAt.const_mul 2)
    change HasDerivAt (fun a=>deriv (g 1) a-2*deriv (g (1/2)) a) _ 0 at H
    rw [H.deriv,H1,H2]
    ring
  · have hb:0<α-1/2:=by linarith [lt_of_le_of_ne ha (Ne.symm h)]
    have E:thetaSlope α=fun a=>3*Real.log 2+g 1 a-2*g (1/2) a+g 1 a-g (α-1/2) a:=by funext x;simp only [thetaSlope,if_neg hb.ne',g]
    rw [eta,if_neg h]
    have D1:deriv (thetaSlope α)=fun a=>deriv (g 1) a-2*deriv (g (1/2)) a+deriv (g 1) a-deriv (g (α-1/2)) a:=by
      funext a
      rw [E]
      have H:=(((((HG 1 (by norm_num) a).hasDerivAt).const_add (3*Real.log 2)).sub (((HG (1/2) (by norm_num) a).hasDerivAt).const_mul 2)).add ((HG 1 (by norm_num) a).hasDerivAt)).sub ((HG (α-1/2) hb a).hasDerivAt)
      exact H.deriv
    rw [D1]
    have H:=((((HG1 1 (by norm_num) 0).hasDerivAt).sub ((HG1 (1/2) (by norm_num) 0).hasDerivAt.const_mul 2)).add ((HG1 1 (by norm_num) 0).hasDerivAt)).sub ((HG1 (α-1/2) hb 0).hasDerivAt)
    change HasDerivAt (fun a=>deriv (g 1) a-2*deriv (g (1/2)) a+deriv (g 1) a-deriv (g (α-1/2)) a) _ 0 at H
    have HB:deriv (deriv (g (α-1/2))) 0= -(deriv (deriv ψ) (α-1/2)):=vertical_re_second _ hb
    rw [H.deriv,H1,H2,HB]
    ring

theorem explicit_quintic (α:ℝ)(ha:1/2≤α):
    ∃ C≥0,∀ a∈Icc (0:ℝ) 1,
      |theta α a-theta α 0-ell α*a-eta α*a^3|≤C*a^5:=by
  obtain ⟨C,hC,HC⟩:=phase_quintic α ha
  rw [slope_second α ha] at HC
  have E:6*eta α/6=eta α:=by ring
  rw [E] at HC
  exact ⟨C,hC,HC⟩

#print axioms slope_second
#print axioms explicit_quintic
end Hilbert18PhaseEta
