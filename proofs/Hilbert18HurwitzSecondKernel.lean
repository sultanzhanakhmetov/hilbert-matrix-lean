import HilbertHurwitzKernel
import Hilbert18BarnesRegular
open Set Filter MeasureTheory Complex Asymptotics
open scoped Topology
namespace Hilbert18HurwitzSecondKernel
open HilbertHurwitzKernel Hilbert18BarnesRegular
set_option maxHeartbeats 1000000

noncomputable def u0 (q:ℝ):ℝ:=1-q
noncomputable def u1 (q:ℝ):ℝ:=(q^2-q)/2
noncomputable def R2 (q t:ℝ):ℝ:=F q t-(if t<1 then u0 q+u1 q*t else 0)

theorem exp_slope_deriv_zero:HasDerivAt (dslope Real.exp 0) (1/2) 0:=by
  have H:=NormedSpace.exp_hasFPowerSeriesAt_zero (𝕂:=ℝ) (𝔸:=ℝ)
  rw [← Real.exp_eq_exp_ℝ] at H
  have HS:=H.has_fpower_series_dslope_fslope
  have HD:=HS.hasDerivAt
  convert HD using 1
  simp [FormalMultilinearSeries.coeff_fslope]
  rw [FormalMultilinearSeries.coeff]
  change (2:ℝ)⁻¹=(NormedSpace.expSeries ℝ ℝ 2) (fun _=>1)
  rw [NormedSpace.expSeries_apply_eq_div]
  norm_num

noncomputable def Fr (q t:ℝ):ℝ:=1-q*dslope Real.exp 0 (-q*t)/dslope Real.exp 0 (-t)

theorem Fr_eq (q t:ℝ)(ht:0<t):Fr q t=F q t:=by
  unfold Fr F
  by_cases hq:q=0
  · subst q
    simp [show -(0:ℝ)*t=0 by ring]
    rw [div_self (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))).ne']
  · have hn:-q*t≠0:=mul_ne_zero (neg_ne_zero.mpr hq) ht.ne'
    rw [dslope_of_ne _ hn,dslope_of_ne _ (neg_ne_zero.mpr ht.ne'),slope_def_field,slope_def_field,Real.exp_zero,sub_zero,sub_zero]
    have h1:Real.exp (-t)-1≠0:=(sub_neg.mpr (Real.exp_lt_one_iff.mpr (by linarith))).ne
    have h2:1-Real.exp (-t)≠0:=(sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))).ne'
    field_simp [ht.ne',hq,h1,h2]
    <;> ring

theorem Fr_zero (q:ℝ):Fr q 0=u0 q:=by
  simp [Fr,u0,dslope_same,(Real.hasDerivAt_exp 0).deriv]

theorem Fr_deriv_zero(q:ℝ):HasDerivAt (Fr q) (u1 q) 0:=by
  have H1:HasDerivAt (fun t:ℝ=>dslope Real.exp 0 (-q*t)) (-(q/2)) 0:=by
    have H:HasDerivAt (dslope Real.exp 0) (1/2) ((fun t:ℝ=>-q*t) 0):=by simpa using exp_slope_deriv_zero
    convert H.comp 0 ((hasDerivAt_id (0:ℝ)).const_mul (-q)) using 1 <;> simp [Function.comp_def] <;> ring
  have H2:HasDerivAt (fun t:ℝ=>dslope Real.exp 0 (-t)) (-(1/2)) 0:=by
    have H:HasDerivAt (dslope Real.exp 0) (1/2) ((fun t:ℝ=>-t) 0):=by simpa using exp_slope_deriv_zero
    simpa [Function.comp_def] using H.comp 0 ((hasDerivAt_id (0:ℝ)).neg)
  have Hq:dslope Real.exp 0 (-(0:ℝ))≠0:=(exp_slope_pos _).ne'
  have HD:=((H1.const_mul q).div H2 Hq).const_sub 1
  convert HD using 1 <;> simp [Fr,u1,dslope_same,(Real.hasDerivAt_exp 0).deriv] <;> ring

theorem Fr_analytic (q t:ℝ):AnalyticAt ℝ (Fr q) t:=by
  have H1:AnalyticAt ℝ (fun t:ℝ=>dslope Real.exp 0 (-q*t)) t:=(exp_slope_analytic _).comp (by fun_prop)
  have H2:AnalyticAt ℝ (fun t:ℝ=>dslope Real.exp 0 (-t)) t:=(exp_slope_analytic _).comp (by fun_prop)
  unfold Fr
  exact analyticAt_const.sub ((analyticAt_const.mul H1).div H2 (exp_slope_pos _).ne')

theorem near (q:ℝ):∃ C≥0,∀ t∈Ioo (0:ℝ) 1,|R2 q t|≤C*t^2:=by
  have Hc:ContDiff ℝ 2 (Fr q):=contDiff_iff_contDiffAt.mpr (fun t=>(Fr_analytic q t).contDiffAt)
  have Hd:ContDiff ℝ 1 (deriv (Fr q)):=Hc.deriv'
  obtain ⟨C,hC,HC⟩:=GreenSmoothSymbol.compact_bound _ Hd.continuous_deriv_one.continuousOn
  have HL(s:ℝ)(hs:0≤s)(hs1:s≤1):|deriv (Fr q) s-u1 q|≤C*s:=by
    have H:‖deriv (Fr q) s-deriv (Fr q) 0‖≤C*‖s-0‖:=(convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_deriv_le
      (fun x _=>Hd.differentiable (by norm_num) x)
      (fun x hx=>by simpa [Real.norm_eq_abs] using HC x ⟨hx.1,by linarith [hx.2]⟩)
      (by norm_num) ⟨hs,hs1⟩
    simpa [(Fr_deriv_zero q).deriv,Real.norm_eq_abs,abs_of_nonneg hs] using H
  let g:=fun t:ℝ=>Fr q t-u1 q*t
  have Hg(t:ℝ):HasDerivAt g (deriv (Fr q) t-u1 q) t:=by
    simpa [g,id] using ((Fr_analytic q t).differentiableAt.hasDerivAt).sub ((hasDerivAt_id t).const_mul (u1 q))
  refine ⟨C,hC,?_⟩
  intro t ht
  have H:‖g t-g 0‖≤(C*t)*‖t-0‖:=(convex_Icc (0:ℝ) t).norm_image_sub_le_of_norm_deriv_le
    (fun s _=>(Hg s).differentiableAt)
    (fun s hs=>by rw [(Hg s).deriv,Real.norm_eq_abs];exact (HL s hs.1 (hs.2.trans ht.2.le)).trans (mul_le_mul_of_nonneg_left hs.2 hC))
    ⟨by norm_num,ht.1.le⟩ ⟨ht.1.le,le_rfl⟩
  have E:g t-g 0=R2 q t:=by unfold g R2;rw [Fr_eq q t ht.1,Fr_zero,if_pos ht.2];ring
  rw [E,Real.norm_eq_abs,sub_zero,Real.norm_eq_abs,abs_of_pos ht.1] at H
  exact H.trans_eq (by ring)

#print axioms exp_slope_deriv_zero
#print axioms Fr_eq
#print axioms Fr_zero
#print axioms Fr_deriv_zero
#print axioms Fr_analytic
#print axioms near
end Hilbert18HurwitzSecondKernel
