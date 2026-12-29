import Hilbert18BarnesKernel
import HilbertBelowKernelRegular
open Set Filter Asymptotics
open scoped Topology
namespace Hilbert18BarnesRegular
open Hilbert18BarnesKernel HilbertBelowKernel HilbertBelowKernelRegular
set_option maxHeartbeats 1200000

theorem exp_slope_analytic (t:ℝ):AnalyticAt ℝ (dslope Real.exp 0) t:=by
  by_cases ht:t=0
  · subst t
    obtain ⟨p,hp⟩:= (analyticAt_rexp (x:=0))
    exact ⟨_,hp.has_fpower_series_dslope_fslope⟩
  · have H:AnalyticAt ℝ (fun t=>(Real.exp t-1)/t) t:=((analyticAt_rexp (x:=t)).sub analyticAt_const).div analyticAt_id ht
    apply H.congr
    filter_upwards [isOpen_ne.mem_nhds ht] with z hz
    simp [dslope_of_ne _ hz,slope_def_field]

theorem exp_slope_pos (t:ℝ):0<dslope Real.exp 0 t:=by
  rcases lt_trichotomy t 0 with h|h|h
  · simp only [dslope_of_ne _ h.ne,slope_def_field,Real.exp_zero,sub_zero]
    exact div_pos_of_neg_of_neg (sub_neg.mpr (Real.exp_lt_one_iff.mpr h)) h
  · subst t
    rw [dslope_same,(Real.hasDerivAt_exp 0).deriv,Real.exp_zero]
    norm_num
  · simp only [dslope_of_ne _ h.ne',slope_def_field,Real.exp_zero,sub_zero]
    exact div_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr h)) h

noncomputable def Fr (d b t:ℝ):ℝ :=
  w d t/dslope Real.sinh 0 (t/2)+t^2*(w d t)^2/2-
  b*t*w d t*dslope Real.exp 0 (-b*t)/dslope Real.exp 0 (-t)

theorem Fr_zero (d b:ℝ):Fr d b 0=w0 d:=by
  unfold Fr
  simp [dslope_same,(Real.hasDerivAt_sinh 0).deriv,Real.cosh_zero,w]

theorem Fr_eq (d b t:ℝ)(ht:0<t):Fr d b t=F d b t:=by
  rw [F_identity d b t ht]
  unfold Fr
  rw [dslope_of_ne _ (by positivity: t/2 ≠0),slope_def_field,Real.sinh_zero,sub_zero,sub_zero,
      dslope_of_ne _ (neg_ne_zero.mpr ht.ne'),slope_def_field,Real.exp_zero,sub_zero]
  by_cases hb:b=0
  · subst b
    simp
    field_simp [ht.ne'] <;> ring
  · have hbt:-b*t≠0:=mul_ne_zero (neg_ne_zero.mpr hb) ht.ne'
    rw [dslope_of_ne _ hbt,slope_def_field,Real.exp_zero,sub_zero]
    have h1:Real.exp (-t)-1≠0:=(sub_neg.mpr (Real.exp_lt_one_iff.mpr (by linarith))).ne
    have h2:Real.sinh (t/2)≠0:=(Real.sinh_pos_iff.mpr (by linarith)).ne'
    have h3:1-Real.exp (-t)≠0:=(sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))).ne'
    field_simp [ht.ne',hb,h1,h2,h3]
    <;> ring

theorem Fr_analytic (d b t:ℝ):AnalyticAt ℝ (Fr d b) t:=by
  have W:AnalyticAt ℝ (w d) t:=by rw [← funext (W_eq d)];exact W_analytic d t
  have A:AnalyticAt ℝ (fun t:ℝ=>dslope Real.sinh 0 (t/2)) t:=(sinh_slope_analytic _).comp (by fun_prop (disch:=norm_num))
  have B:AnalyticAt ℝ (fun t:ℝ=>dslope Real.exp 0 (-b*t)) t:=(exp_slope_analytic _).comp (by fun_prop)
  have C:AnalyticAt ℝ (fun t:ℝ=>dslope Real.exp 0 (-t)) t:=(exp_slope_analytic _).comp (by fun_prop)
  unfold Fr
  exact ((W.div A (sinh_slope_pos _).ne').add ((analyticAt_id.pow 2 |>.mul (W.pow 2)).div analyticAt_const (by norm_num : (2:ℝ)≠0))).sub ((((analyticAt_const.mul analyticAt_id).mul W).mul B).div C (exp_slope_pos _).ne')

#print axioms exp_slope_analytic
#print axioms exp_slope_pos
#print axioms Fr_zero
#print axioms Fr_eq
#print axioms Fr_analytic
end Hilbert18BarnesRegular
