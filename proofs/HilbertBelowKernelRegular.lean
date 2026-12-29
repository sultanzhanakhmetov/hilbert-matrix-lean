import HilbertBelowKernel
import ReferenceSymbolAnalytic
open Set Filter MeasureTheory FormalMultilinearSeries
open scoped Topology
namespace HilbertBelowKernelRegular
open HilbertBelowKernel ReferenceSymbolAnalytic
set_option maxHeartbeats 1500000

theorem D_zero : D 0 0=Real.pi^2/2:=by
  have H:= (ofScalars ℝ coeff).hasFPowerSeriesOnBall (by rw [C_radius];simp)
  have H0 : HasFPowerSeriesAt C (ofScalars ℝ coeff) 0:=H.hasFPowerSeriesAt
  unfold D
  rw [zero_pow (by norm_num:2≠0)]
  rw [dslope_same,H0.deriv]
  change (ofScalars ℝ coeff).coeff 1=Real.pi^2/2
  rw [coeff_ofScalars]
  norm_num [ReferenceSymbolAnalytic.coeff]

theorem sinh_slope_analytic (t:ℝ):AnalyticAt ℝ (dslope Real.sinh 0) t:=by
  by_cases ht:t=0
  · subst t
    obtain ⟨p,hp⟩:= (Real.analyticAt_sinh (x:=0))
    exact ⟨_,hp.has_fpower_series_dslope_fslope⟩
  · have H:AnalyticAt ℝ (fun t=>Real.sinh t/t) t:=Real.analyticAt_sinh.div analyticAt_id ht
    apply H.congr
    filter_upwards [isOpen_ne.mem_nhds ht] with z hz
    simp [dslope_of_ne _ hz,slope_def_field]

theorem sinh_slope_pos (t:ℝ):0<dslope Real.sinh 0 t:=by
  rcases lt_trichotomy t 0 with h|h|h
  · rw [dslope_of_ne _ h.ne,slope_def_field,Real.sinh_zero,sub_zero,sub_zero]
    exact div_pos_of_neg_of_neg (Real.sinh_neg_iff.mpr h) h
  · subst t
    rw [dslope_same,(Real.hasDerivAt_sinh 0).deriv,Real.cosh_zero]
    norm_num
  · rw [dslope_of_ne _ h.ne',slope_def_field,Real.sinh_zero,sub_zero,sub_zero]
    exact div_pos (Real.sinh_pos_iff.mpr h) h

noncomputable def A (k t:ℝ):ℝ:=k^2/Real.pi^2*D 0 ((k*t/Real.pi)^2)
noncomputable def W (d t:ℝ):ℝ:=(A (1/2) t-A (1-d) t)/(dslope Real.sinh 0 t)

theorem A_eq (k t:ℝ) (ht:t≠0):A k t=(Real.cosh (k*t)-1)/t^2:=by
  by_cases hk:k=0
  · simp [A,hk]
  · have H:(k*t/Real.pi)^2≠0:=pow_ne_zero _ (div_ne_zero (mul_ne_zero hk ht) Real.pi_ne_zero)
    unfold A D
    rw [zero_pow (by norm_num:2≠0)]
    rw [dslope_of_ne _ H,slope_def_field,sub_zero,C_eq _ (sq_nonneg _),Real.sqrt_sq_eq_abs,C_eq 0 (by norm_num)]
    simp only [Real.sqrt_zero,mul_zero,Real.cosh_zero]
    rw [← abs_of_pos Real.pi_pos,← abs_mul,Real.cosh_abs,abs_of_pos Real.pi_pos]
    rw [show Real.pi*(k*t/Real.pi)=k*t by field_simp [Real.pi_ne_zero]]
    field_simp [Real.pi_ne_zero,hk,ht]
    <;> ring

theorem W_eq (d t:ℝ):W d t=w d t:=by
  by_cases ht:t=0
  · subst t
    unfold W A w
    simp only [mul_zero,zero_div,zero_pow (by norm_num:2≠0),D_zero,dslope_same,(Real.hasDerivAt_sinh 0).deriv,Real.cosh_zero,div_one,if_pos rfl]
    simp only [if_true]
    unfold w0
    field_simp [Real.pi_ne_zero]
    <;> ring
  · have H (s:ℝ) (hs:0<s):W d s=w d s:=by
      unfold W
      rw [A_eq _ _ hs.ne',A_eq _ _ hs.ne',dslope_of_ne _ hs.ne',slope_def_field,Real.sinh_zero,sub_zero,sub_zero]
      have HH:=w_hyperbolic d s hs
      have hs2:0<Real.sinh (s/2):=Real.sinh_pos_iff.mpr (by linarith)
      have hs3:0<Real.sinh s:=Real.sinh_pos_iff.mpr hs
      have HD : Real.sinh s=2*Real.sinh (s/2)*Real.cosh (s/2):=by
        rw [show s=s/2+s/2 by ring,Real.sinh_add];ring
      rw [show (1/2:ℝ)*s=s/2 by ring]
      have HF : w d s=(1/(2*Real.sinh (s/2))-Real.cosh ((1-d)*s)/Real.sinh s)/s:=by
        rw [← HH];field_simp [hs.ne']
      rw [HF]
      field_simp [hs.ne',hs2.ne',hs3.ne']
      nlinarith [HD]
    rcases lt_or_gt_of_ne ht with h|h
    · have E:W d (-t)=W d t:=by unfold W A;rw [show (1/2:ℝ)*(-t)/Real.pi= -((1/2:ℝ)*t/Real.pi) by ring,neg_sq,show (1-d)*(-t)/Real.pi= -((1-d)*t/Real.pi) by ring,neg_sq,dslope_of_ne _ (neg_ne_zero.mpr ht),dslope_of_ne _ ht,slope_def_field,slope_def_field,Real.sinh_neg,Real.sinh_zero,sub_zero,sub_zero,sub_zero,sub_zero,neg_div_neg_eq]
      rw [← E, H (-t) (by linarith),w_even]
    · exact H t h

theorem W_analytic (d t:ℝ):AnalyticAt ℝ (W d) t:=by
  have HA (k:ℝ):AnalyticAt ℝ (A k) t:=by
    unfold A
    exact analyticAt_const.mul ((D_analytic 0 _).comp (by fun_prop (disch:=exact Real.pi_ne_zero)))
  exact ((HA _).sub (HA _)).div (sinh_slope_analytic t) (sinh_slope_pos t).ne'

#print axioms D_zero
#print axioms sinh_slope_analytic
#print axioms sinh_slope_pos
#print axioms A_eq
#print axioms W_eq
#print axioms W_analytic
end HilbertBelowKernelRegular
