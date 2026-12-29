import Hilbert18GammaPhase
open Complex Set Filter
namespace Hilbert18PhaseSlope
open Hilbert18Statement Hilbert18GammaPhase

noncomputable def thetaSlope (α a : ℝ) : ℝ :=
  let b:=α-1/2
  let v:=3*Real.log 2+(gammaLogDeriv 1 a).re-2*(gammaLogDeriv (1/2) a).re
  if b=0 then v else v+(gammaLogDeriv 1 a).re-(gammaLogDeriv b a).re

theorem theta_deriv (α a : ℝ) (ha : 1/2≤α) :
    HasDerivAt (theta α) (thetaSlope α a) a := by
  have Hv0 := (((hasDerivAt_id a).const_mul (3*Real.log 2)).add
    (phase_deriv 1 a (by norm_num))).sub ((phase_deriv (1/2) a (by norm_num)).const_mul 2)
  have Hv : HasDerivAt (fun x:ℝ => 3*x*Real.log 2+gammaPhase 1 x-2*gammaPhase (1/2) x)
      (3*Real.log 2+(gammaLogDeriv 1 a).re-2*(gammaLogDeriv (1/2) a).re) a := by
    convert Hv0 using 1
    · funext x
      change _ = (3*Real.log 2)*x+gammaPhase 1 x-2*gammaPhase (1/2) x
      ring
    · ring
  by_cases h : α=1/2
  · subst α
    have H : theta (1/2) = (fun x:ℝ => 3*x*Real.log 2+gammaPhase 1 x-2*gammaPhase (1/2) x) := by
      funext x; simp only [theta,sub_self,if_true]
    rw [H]
    simpa only [thetaSlope,sub_self,if_true] using Hv
  · have hb : 0<α-1/2 := sub_pos.mpr (lt_of_le_of_ne ha (Ne.symm h))
    have hi : α-1/2≠0 := hb.ne'
    have HH := ((Hv.sub_const (Real.pi/2)).add (phase_deriv 1 a (by norm_num))).sub (phase_deriv (α-1/2) a hb)
    have H : theta α = (fun x:ℝ => 3*x*Real.log 2+gammaPhase 1 x-2*gammaPhase (1/2) x-Real.pi/2+gammaPhase 1 x-gammaPhase (α-1/2) x) := by
      funext x; simp only [theta,if_neg hi]
    rw [H]
    simpa only [thetaSlope,if_neg hi] using HH

theorem theta_slope_continuous (α : ℝ) (ha : 1/2≤α) : Continuous (thetaSlope α) := by
  have H1 := Complex.continuous_re.comp (gamma_log_deriv_continuous 1 (by norm_num))
  have H2 := Complex.continuous_re.comp (gamma_log_deriv_continuous (1/2) (by norm_num))
  by_cases h : α=1/2
  · subst α
    have H : thetaSlope (1/2) = (fun x:ℝ => 3*Real.log 2+(gammaLogDeriv 1 x).re-2*(gammaLogDeriv (1/2) x).re) := by
      funext x; simp only [thetaSlope,sub_self,if_true]
    rw [H]
    exact (continuous_const.add H1).sub (continuous_const.mul H2)
  · have hb : 0<α-1/2 := sub_pos.mpr (lt_of_le_of_ne ha (Ne.symm h))
    have H3 := Complex.continuous_re.comp (gamma_log_deriv_continuous (α-1/2) hb)
    have H : thetaSlope α = (fun x:ℝ => 3*Real.log 2+(gammaLogDeriv 1 x).re-2*(gammaLogDeriv (1/2) x).re+(gammaLogDeriv 1 x).re-(gammaLogDeriv (α-1/2) x).re) := by
      funext x; simp only [thetaSlope,if_neg hb.ne']
    rw [H]
    exact (((continuous_const.add H1).sub (continuous_const.mul H2)).add H1).sub H3

theorem phase_derivative (α : ℝ) (n : ℕ) (a : ℝ) (ha : 1/2≤α) :
    HasDerivAt (phase α n) (Real.log ((n:ℝ)+(α-1)/2)+thetaSlope α a) a := by
  simpa [phase] using ((hasDerivAt_id a).const_mul (Real.log ((n:ℝ)+(α-1)/2))).add (theta_deriv α a ha)

#print axioms theta_deriv
#print axioms theta_slope_continuous
#print axioms phase_derivative
end Hilbert18PhaseSlope
