import Hilbert18TransitionRatio
import HilbertReciprocalSinc
open Set Filter
open scoped Topology
namespace Hilbert18TransitionTaylor
open Hilbert18TransitionRatio HilbertReciprocalSinc
set_option maxHeartbeats 800000

theorem f_smooth (α:ℝ):ContDiff ℝ 2 (f α):=by
  by_cases h:α=1/2
  · have E:f α=Real.cos:=by funext x;rw [f,if_pos h]
    rw [E];exact Real.contDiff_cos
  · have E:f α=Real.sinc:=by funext x;rw [f,if_neg h]
    rw [E];exact sinc_smooth.of_le (by change (↑(2:ℕ∞):WithTop ℕ∞)≤↑(⊤:ℕ∞);exact WithTop.coe_le_coe.mpr le_top)

noncomputable def dterm (α x:ℝ):ℝ:=if α=1/2 then -x*Real.sin x else Real.cos x-Real.sinc x

theorem dterm_eq (α x:ℝ):x*deriv (f α) x=dterm α x:=by
  by_cases h:α=1/2
  · have E:f α=Real.cos:=by funext z;rw [f,if_pos h]
    rw [E,dterm,if_pos h,(Real.hasDerivAt_cos x).deriv]
    ring
  · have E:f α=Real.sinc:=by funext z;rw [f,if_neg h]
    rw [E,dterm,if_neg h]
    by_cases hx:x=0
    · simp [hx]
    · have H:HasDerivAt (fun t:ℝ=>Real.sin t/t) ((Real.cos x*x-Real.sin x)/x^2) x:=by
        simpa using (Real.hasDerivAt_sin x).div (hasDerivAt_id x) hx
      have HE:Real.sinc =ᶠ[𝓝 x] (fun t:ℝ=>Real.sin t/t):=by
        filter_upwards [isOpen_ne.mem_nhds hx] with t ht
        exact Real.sinc_of_ne_zero ht
      rw [HE.deriv_eq,H.deriv,Real.sinc_of_ne_zero hx]
      field_simp [hx]

theorem f_taylor (α R:ℝ)(hR:0≤R):
    ∃ M≥0,∀ x∈Icc (-R) R,∀ y∈Icc (-R) R,
    |f α y-f α x-deriv (f α) x*(y-x)|≤M*(y-x)^2:=by
  have HD:ContDiff ℝ 1 (deriv (f α)) := (f_smooth α).deriv'
  obtain ⟨M,hM,HM⟩:∃ M≥0,∀ z∈Icc (-R) R,|deriv (deriv (f α)) z|≤M:=by
    have HC:Continuous (fun z=>|deriv (deriv (f α)) z|):=HD.continuous_deriv_one.abs
    obtain ⟨M,hM⟩:=isCompact_Icc.bddAbove_image HC.continuousOn
    refine ⟨max 0 M,le_max_left _ _,fun z hz=>(hM (mem_image_of_mem _ hz)).trans (le_max_right _ _)⟩
  refine ⟨M,hM,?_⟩
  intro x hx y hy
  have Hlip(z:ℝ)(hz:z∈Icc (-R) R):|deriv (f α) z-deriv (f α) x|≤M*|z-x|:=by
    have H:‖deriv (f α) z-deriv (f α) x‖≤M*‖z-x‖:=(convex_Icc (-R) R).norm_image_sub_le_of_norm_deriv_le
      (fun t _=>HD.differentiable (by norm_num) t)
      (fun t ht=>by simpa [Real.norm_eq_abs] using HM t ht) hx hz
    simpa [Real.norm_eq_abs] using H
  let g:=fun t:ℝ=>f α t-deriv (f α) x*t
  have Hg(t:ℝ):HasDerivAt g (deriv (f α) t-deriv (f α) x) t:=by
    simpa [g,id] using ((f_smooth α).differentiable (by norm_num) t).hasDerivAt.sub ((hasDerivAt_id t).const_mul (deriv (f α) x))
  have hxy: x∈Icc (min x y) (max x y):=⟨min_le_left _ _,le_max_left _ _⟩
  have hyx: y∈Icc (min x y) (max x y):=⟨min_le_right _ _,le_max_right _ _⟩
  have HH(z:ℝ)(hz:z∈Icc (min x y) (max x y)):|z-x|≤|y-x|:=by
    rcases le_total x y with H|H
    · rw [min_eq_left H,max_eq_right H] at hz
      rw [abs_of_nonneg (sub_nonneg.mpr hz.1),abs_of_nonneg (sub_nonneg.mpr H)]
      linarith [hz.2]
    · rw [min_eq_right H,max_eq_left H] at hz
      rw [abs_of_nonpos (sub_nonpos.mpr hz.2),abs_of_nonpos (sub_nonpos.mpr H)]
      linarith [hz.1]
  have H:‖g y-g x‖≤(M*|y-x|)*‖y-x‖:=(convex_Icc (min x y) (max x y)).norm_image_sub_le_of_norm_deriv_le
      (fun t _=>(Hg t).differentiableAt)
      (fun t ht=>by
        rw [(Hg t).deriv,Real.norm_eq_abs]
        have ht':t∈Icc (-R) R:=⟨(le_min hx.1 hy.1).trans ht.1,ht.2.trans (max_le hx.2 hy.2)⟩
        exact (Hlip t ht').trans (mul_le_mul_of_nonneg_left (HH t ht) hM)) hxy hyx
  rw [show g y-g x=f α y-f α x-deriv (f α) x*(y-x) by unfold g;ring,Real.norm_eq_abs,Real.norm_eq_abs] at H
  exact H.trans_eq (by rw [mul_assoc,← sq,sq_abs])

#print axioms f_smooth
#print axioms dterm_eq
#print axioms f_taylor
end Hilbert18TransitionTaylor
