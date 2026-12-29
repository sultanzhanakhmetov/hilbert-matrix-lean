import Hilbert18AmplitudeQuadraticKernel
import Hilbert18BarnesRegular
open Set Filter
open scoped Topology
namespace Hilbert18AmplitudeRegKernel
open Hilbert18AmplitudeQuadraticKernel Hilbert18BarnesRegular HilbertBelowKernelRegular HilbertStatement
set_option maxHeartbeats 700000

theorem sin_slope_analytic (t:ℝ):AnalyticAt ℝ (dslope Real.sin 0) t:=by
  by_cases ht:t=0
  · subst t
    obtain ⟨p,hp⟩:= (Real.analyticAt_sin (x:=0))
    exact ⟨_,hp.has_fpower_series_dslope_fslope⟩
  · have H:AnalyticAt ℝ (fun t=>Real.sin t/t) t:=Real.analyticAt_sin.div analyticAt_id ht
    apply H.congr
    filter_upwards [isOpen_ne.mem_nhds ht] with z hz
    simp [dslope_of_ne _ hz,slope_def_field]

noncomputable def U (x:ℝ):ℝ:=(dslope Real.sin 0 (x/2))^2
noncomputable def V (t:ℝ):ℝ:=(dslope Real.exp 0 (2*t))⁻¹*(dslope Real.sinh 0 (t/2))⁻¹/2

theorem U_zero:U 0=1:=by simp [U,dslope_same,(Real.hasDerivAt_sin 0).deriv]
theorem V_zero:V 0=1/2:=by simp [V,dslope_same,(Real.hasDerivAt_exp 0).deriv,(Real.hasDerivAt_sinh 0).deriv]

theorem U_analytic (x:ℝ):AnalyticAt ℝ U x:=by
  unfold U
  exact ((sin_slope_analytic _).comp (by fun_prop (disch:=norm_num))).pow 2

theorem V_analytic (x:ℝ):AnalyticAt ℝ V x:=by
  have H1:AnalyticAt ℝ (fun t:ℝ=>dslope Real.exp 0 (2*t)) x:=(exp_slope_analytic _).comp (by fun_prop)
  have H2:AnalyticAt ℝ (fun t:ℝ=>dslope Real.sinh 0 (t/2)) x:=(sinh_slope_analytic _).comp (by fun_prop (disch:=norm_num))
  unfold V
  exact ((H1.inv (exp_slope_pos _).ne').mul (H2.inv (sinh_slope_pos _).ne')).div analyticAt_const (by norm_num : (2:ℝ)≠0)

theorem reg_identity (a t:ℝ)(ht:0<t):
    (v a t-v 0 t)/(2*Real.sinh (t/2))=a^2/t*(U (a*t)*V t):=by
  rw [v_difference a t ht]
  by_cases ha:a=0
  · simp [ha]
  have hat:a*t/2≠0:=div_ne_zero (mul_ne_zero ha ht.ne') (by norm_num)
  unfold U V
  rw [dslope_of_ne _ hat,dslope_of_ne _ (by positivity:2*t≠0),dslope_of_ne _ (by positivity:t/2≠0)]
  simp only [slope_def_field,Real.sin_zero,Real.exp_zero,Real.sinh_zero,sub_zero]
  have hs:Real.sinh (t/2)≠0:=(Real.sinh_pos_iff.mpr (by positivity)).ne'
  have he:Real.exp (2*t)-1≠0:=(sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))).ne'
  have HC:=Real.cos_two_mul (a*t/2)
  rw [show 2*(a*t/2)=a*t by ring] at HC
  field_simp [ht.ne',ha,hs,he]
  nlinarith [Real.sin_sq_add_cos_sq (a*t/2)]

theorem comp_lipschitz (f:ℝ→ℝ)(hf:∀ x,AnalyticAt ℝ f x):
    ∃ C≥0,∀ x∈Icc (0:ℝ) 1,|f x-f 0|≤C*x:=by
  have Hc:ContDiff ℝ 1 f:=contDiff_iff_contDiffAt.mpr (fun x=>(hf x).contDiffAt)
  obtain ⟨C,hC,HC⟩:=GreenSmoothSymbol.compact_bound _ Hc.continuous_deriv_one.continuousOn
  refine ⟨C,hC,?_⟩
  intro x hx
  have H:‖f x-f 0‖≤C*‖x-0‖:=(convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_deriv_le
      (fun z _=>(hf z).differentiableAt)
      (fun z hz=>by simpa [Real.norm_eq_abs] using HC z ⟨hz.1,by linarith [hz.2]⟩)
      (by norm_num) hx
  simpa [Real.norm_eq_abs,abs_of_nonneg hx.1] using H

theorem reg_near_bound:
    ∃ C≥0,∀ a∈Icc (0:ℝ) 1,∀ t∈Ioo (0:ℝ) 1,
    |(v a t-v 0 t)/(2*Real.sinh (t/2))-a^2/(2*t)|≤C*a^2:=by
  obtain ⟨A,hA,HA⟩:=comp_lipschitz U U_analytic
  obtain ⟨B,hB,HB⟩:=comp_lipschitz V V_analytic
  refine ⟨A*(1/2+B)+B,by positivity,?_⟩
  intro a ha t ht
  have Ht0:0≤t:=ht.1.le
  have Ht1:t≤1:=ht.2.le
  have Hx:0≤a*t:=mul_nonneg ha.1 Ht0
  have Hx1:a*t≤1:=(mul_le_mul_of_nonneg_right ha.2 Ht0).trans (by simpa using Ht1)
  have HU:=HA (a*t) ⟨Hx,Hx1⟩
  have HV:=HB t ⟨Ht0,Ht1⟩
  rw [U_zero] at HU
  rw [V_zero] at HV
  have HVb:|V t|≤1/2+B:=by
    have HH:=abs_add_le (V t-1/2) (1/2:ℝ)
    rw [sub_add_cancel,abs_of_pos (by norm_num :0<(1/2:ℝ))] at HH
    linarith [mul_le_mul_of_nonneg_left Ht1 hB]
  have Ht:|U (a*t)*V t-1/2|≤(A*(1/2+B)+B)*t:=by
    rw [show U (a*t)*V t-1/2=(U (a*t)-1)*V t+(V t-1/2) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have HU':|U (a*t)-1|≤A*t:=HU.trans (mul_le_mul_of_nonneg_left (by nlinarith [mul_le_mul_of_nonneg_right ha.2 Ht0]) hA)
    have Hmul:=mul_le_mul HU' HVb (abs_nonneg _) (by positivity :0≤A*t)
    nlinarith
  rw [reg_identity a t ht.1,show a^2/t*(U (a*t)*V t)-a^2/(2*t)=a^2/t*(U (a*t)*V t-1/2) by ring,abs_mul,abs_of_nonneg (by positivity :0≤a^2/t)]
  exact (mul_le_mul_of_nonneg_left Ht (by positivity)).trans_eq (by field_simp [ht.1.ne'])

#print axioms sin_slope_analytic
#print axioms U_analytic
#print axioms V_analytic
#print axioms reg_identity
#print axioms comp_lipschitz
#print axioms reg_near_bound
end Hilbert18AmplitudeRegKernel
