import Hilbert18PhaseTaylor
open Set Filter
namespace Hilbert18PhaseCubic
open Hilbert18PhaseTaylor Hilbert18PhaseSlope Hilbert18CriticalData Hilbert18Statement
set_option maxHeartbeats 700000

theorem phase_cubic_bound (α:ℝ)(ha:1/2≤α):
    ∃ C≥0,∀ a∈Icc (0:ℝ) 1,|theta α a-theta α 0-ell α*a|≤C*a^3:=by
  have HC:ContDiff ℝ 2 (thetaSlope α):=contDiff_iff_contDiffAt.mpr (fun x=>(slope_analytic α x ha).contDiffAt)
  have HD:ContDiff ℝ 1 (deriv (thetaSlope α)):=HC.deriv'
  obtain ⟨C,hC,HB⟩:=GreenSmoothSymbol.compact_bound _ HD.continuous_deriv_one.continuousOn
  have Hs(s:ℝ)(hs:0≤s)(hs1:s≤1):|deriv (thetaSlope α) s|≤C*s:=by
    have H:‖deriv (thetaSlope α) s-deriv (thetaSlope α) 0‖≤C*‖s-0‖:=(convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_deriv_le
      (fun x _=>HD.differentiable (by norm_num) x)
      (fun x hx=>by simpa [Real.norm_eq_abs] using HB x ⟨hx.1,by linarith [hx.2]⟩)
      (by norm_num) ⟨hs,hs1⟩
    simpa [slope_deriv_zero α ha,Real.norm_eq_abs,abs_of_nonneg hs] using H
  have Hs2(s:ℝ)(hs:0≤s)(hs1:s≤1):|thetaSlope α s-ell α|≤C*s^2:=by
    have H:‖thetaSlope α s-thetaSlope α 0‖≤(C*s)*‖s-0‖:=(convex_Icc (0:ℝ) s).norm_image_sub_le_of_norm_deriv_le
      (fun x _=>(slope_analytic α x ha).differentiableAt)
      (fun x hx=>by
        rw [Real.norm_eq_abs]
        have hx1:x≤s:=hx.2
        exact (Hs x hx.1 (hx1.trans hs1)).trans (mul_le_mul_of_nonneg_left hx1 hC))
      ⟨by norm_num,hs⟩ ⟨hs,le_rfl⟩
    rw [slope_zero α ha,Real.norm_eq_abs,sub_zero,Real.norm_eq_abs,abs_of_nonneg hs] at H
    exact H.trans_eq (by ring)
  refine ⟨C,hC,?_⟩
  intro a ha'
  let f:=fun x:ℝ=>theta α x-ell α*x
  have Hder(x:ℝ):HasDerivAt f (thetaSlope α x-ell α) x:=by
    simpa [f,id] using (theta_deriv α x ha).sub ((hasDerivAt_id x).const_mul (ell α))
  have H:‖f a-f 0‖≤(C*a^2)*‖a-0‖:=(convex_Icc (0:ℝ) a).norm_image_sub_le_of_norm_deriv_le
      (fun x _=>(Hder x).differentiableAt)
      (fun x hx=>by
        rw [(Hder x).deriv,Real.norm_eq_abs]
        exact (Hs2 x hx.1 (hx.2.trans ha'.2)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hx.2 2) hC))
      ⟨by norm_num,ha'.1⟩ ⟨ha'.1,le_rfl⟩
  have E: f a-f 0=theta α a-theta α 0-ell α*a:=by dsimp [f];ring
  rw [E,Real.norm_eq_abs,sub_zero,Real.norm_eq_abs,abs_of_nonneg ha'.1] at H
  exact H.trans_eq (by ring)

#print axioms phase_cubic_bound
end Hilbert18PhaseCubic
