import Hilbert18AmplitudeLogQuad
import Hilbert18PhaseCubic
import Hilbert18CosineUniform
open Filter Set
open scoped Topology
namespace Hilbert18TransitionMain
open Hilbert18AmplitudeLogQuad Hilbert18PhaseCubic Hilbert18CriticalData Hilbert18AmplitudeContinuous Hilbert18CosineUniform Hilbert18DeterminantUniform Hilbert18UniformPositiveRate Hilbert18UniformWave HilbertStatement HilbertTailFinal Hilbert18Statement
set_option maxHeartbeats 900000

theorem sin_lip (x y:ℝ):|Real.sin x-Real.sin y|≤|x-y|:=by
  have H:‖Real.sin x-Real.sin y‖≤1*‖x-y‖:=(convex_univ : Convex ℝ (univ:Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun z _=>(Real.hasDerivAt_sin z).differentiableAt)
    (fun z _=>by rw [(Real.hasDerivAt_sin z).deriv,Real.norm_eq_abs];exact Real.abs_cos_le_one _)
    (mem_univ _) (mem_univ _)
  simpa [Real.norm_eq_abs] using H

theorem cos_lip (x y:ℝ):|Real.cos x-Real.cos y|≤|x-y|:=by
  have H:‖Real.cos x-Real.cos y‖≤1*‖x-y‖:=(convex_univ : Convex ℝ (univ:Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun z _=>(Real.hasDerivAt_cos z).differentiableAt)
    (fun z _=>by rw [(Real.hasDerivAt_cos z).deriv,Real.norm_eq_abs,abs_neg];exact Real.abs_sin_le_one _)
    (mem_univ _) (mem_univ _)
  simpa [Real.norm_eq_abs] using H

theorem main_bound (α:ℝ)(hα:1/2≤α):
    ∃ C≥0,∀ a∈Ioc (0:ℝ) 1,∀ L:ℝ,
    |regularAmplitude α a*Real.cos (a*L+Hilbert18Statement.theta α a)-
       regularAmplitude α 0*(if α=1/2 then Real.cos (a*(L+ell α)) else Real.sin (a*(L+ell α)))|≤C*a^2:=by
  obtain ⟨C,hC,HC⟩:=amplitude_quad α hα
  obtain ⟨D,hD,HD⟩:=phase_cubic_bound α hα
  have hH:=regularAmplitude_pos α 0 hα
  refine ⟨C+regularAmplitude α 0*D,by positivity,?_⟩
  intro a ha L
  have ha0:0≤a:=ha.1.le
  have Ha3:a^3≤a^2:=by nlinarith [mul_le_mul_of_nonneg_right ha.2 (sq_nonneg a)]
  let T:=a*(L+ell α)
  let r:=Hilbert18Statement.theta α a-Hilbert18Statement.theta α 0-ell α*a
  have Hphase:|r|≤D*a^3:=HD a ⟨ha0,ha.2⟩
  have E:a*L+Hilbert18Statement.theta α a=T+r+Hilbert18Statement.theta α 0:=by unfold T r;ring
  rw [E]
  have Htrig: |Real.cos (T+r+Hilbert18Statement.theta α 0)-(if α=1/2 then Real.cos T else Real.sin T)|≤D*a^3:=by
    by_cases h:α=1/2
    · rw [if_pos h,Hilbert18Statement.theta_zero,if_pos h,add_zero]
      exact (cos_lip _ _).trans (by simpa using Hphase)
    · rw [if_neg h,Hilbert18Statement.theta_zero,if_neg h,show T+r + (-Real.pi)/2=T+r-Real.pi/2 by ring,Real.cos_sub_pi_div_two]
      exact (sin_lip _ _).trans (by simpa using Hphase)
  change |regularAmplitude α a*Real.cos (T+r+Hilbert18Statement.theta α 0)-regularAmplitude α 0*(if α=1/2 then Real.cos T else Real.sin T)|≤_
  rw [show regularAmplitude α a*Real.cos (T+r+Hilbert18Statement.theta α 0)-regularAmplitude α 0*(if α=1/2 then Real.cos T else Real.sin T)=
    (regularAmplitude α a-regularAmplitude α 0)*Real.cos (T+r+Hilbert18Statement.theta α 0)+regularAmplitude α 0*(Real.cos (T+r+Hilbert18Statement.theta α 0)-(if α=1/2 then Real.cos T else Real.sin T)) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos hH]
  have H1:=mul_le_mul (HC a ⟨ha0,ha.2⟩) (Real.abs_cos_le_one (T+r+Hilbert18Statement.theta α 0)) (abs_nonneg _) (by positivity:C*a^2≥0)
  have H2:=mul_le_mul_of_nonneg_left (Htrig.trans (mul_le_mul_of_nonneg_left Ha3 hD)) hH.le
  exact (add_le_add H1 H2).trans_eq (by ring)

#print axioms sin_lip
#print axioms cos_lip
#print axioms main_bound
end Hilbert18TransitionMain
