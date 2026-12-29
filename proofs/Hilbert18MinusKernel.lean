import HilbertBelowKernelDecay
import HilbertBelowIntegrable
open Complex Set Filter MeasureTheory
open scoped Topology
namespace Hilbert18MinusKernel
open HilbertBelowKernelRegular
set_option maxHeartbeats 1500000
noncomputable def beta (u:ℝ):ℝ:= -Real.cosh (Real.pi*u)
noncomputable def w0 (u:ℝ):ℝ:=1/8+u^2/2
noncomputable def S (u:ℝ):ℝ→ℝ:=dslope (fun t:ℝ=>Real.sin (u*t/2)) 0
noncomputable def w (u t:ℝ):ℝ:=HilbertBelowKernel.w 1 t+2*(S u t)^2/(dslope Real.sinh 0 t)

theorem beta_lt_one (u:ℝ):beta u<1:=by unfold beta;linarith [Real.one_le_cosh (Real.pi*u)]
theorem S_zero (u:ℝ):S u 0=u/2:=by
  have H:HasDerivAt (fun t:ℝ=>Real.sin (u*t/2)) (u/2) 0:=by
    have H1:HasDerivAt (fun t:ℝ=>u*t/2) (u/2) 0:=by simpa using ((hasDerivAt_id (0:ℝ)).const_mul u).div_const 2
    simpa using (Real.hasDerivAt_sin (u*0/2)).comp 0 H1
  rw [S,dslope_same,H.deriv]
theorem S_eq (u t:ℝ)(ht:t≠0):S u t=Real.sin (u*t/2)/t:=by
  rw [S,dslope_of_ne _ ht,slope_def_field,sub_zero]
  simp
theorem S_analytic (u t:ℝ):AnalyticAt ℝ (S u) t:=by
  by_cases ht:t=0
  · subst t
    have H:AnalyticAt ℝ (fun t:ℝ=>Real.sin (u*t/2)) 0:=by fun_prop (disch:=norm_num)
    obtain ⟨p,hp⟩:=H
    exact ⟨_,hp.has_fpower_series_dslope_fslope⟩
  · have H0:AnalyticAt ℝ (fun t:ℝ=>Real.sin (u*t/2)) t:=by fun_prop (disch:=norm_num)
    have H:AnalyticAt ℝ (fun t:ℝ=>Real.sin (u*t/2)/t) t:=H0.div analyticAt_id ht
    apply H.congr
    filter_upwards [isOpen_ne.mem_nhds ht] with z hz
    exact (S_eq u z hz).symm
theorem w_contDiff(u:ℝ):ContDiff ℝ 1 (w u):=by
  have H:ContDiff ℝ 1 (fun t=>2*(S u t)^2/(dslope Real.sinh 0 t)):=contDiff_iff_contDiffAt.mpr (fun t=>((analyticAt_const.mul ((S_analytic u t).pow 2)).div (sinh_slope_analytic t) (sinh_slope_pos t).ne').contDiffAt)
  exact (HilbertBelowKernelDecay.w_contDiff 1).add H
theorem w_zero(u:ℝ):w u 0=w0 u:=by
  unfold w w0 HilbertBelowKernel.w HilbertBelowKernel.w0
  rw [if_pos rfl,S_zero,dslope_same,(Real.hasDerivAt_sinh 0).deriv,Real.cosh_zero]
  ring
theorem w_even (u t:ℝ):w u (-t)=w u t:=by
  by_cases ht:t=0
  · simp [ht]
  unfold w
  rw [HilbertBelowKernel.w_even,S_eq _ _ ht,S_eq _ _ (neg_ne_zero.mpr ht),mul_neg,neg_div,Real.sin_neg,neg_div_neg_eq,dslope_of_ne _ (neg_ne_zero.mpr ht),dslope_of_ne _ ht,slope_def_field,slope_def_field,Real.sinh_neg,Real.sinh_zero,sub_zero,sub_zero,sub_zero,sub_zero,neg_div_neg_eq]
theorem w_hyperbolic(u t:ℝ)(ht:0<t):
    t*w u t=1/(2*Real.sinh (t/2))-Real.cos (u*t)/Real.sinh t:=by
  have hs:=Real.sinh_pos_iff.mpr ht
  unfold w
  rw [mul_add,HilbertBelowKernel.w_hyperbolic 1 t ht,S_eq _ _ ht.ne',dslope_of_ne _ ht.ne',slope_def_field,Real.sinh_zero,sub_zero,sub_zero]
  have HC:Real.cos (u*t)=1-2*Real.sin (u*t/2)^2:=by
    conv_lhs => rw [show u*t=2*(u*t/2) by ring,Real.cos_two_mul]
    nlinarith [Real.sin_sq_add_cos_sq (u*t/2)]
  rw [HC]
  norm_num
  field_simp [ht.ne',hs.ne']
  <;> ring

theorem w_tail(u t:ℝ)(ht:1≤t):|w u t|≤3/(1-Real.exp (-1))*Real.exp (-t/2):=by
  have hp:0<t:=by linarith
  have hden:0<1-Real.exp (-1):=sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have H1:1-Real.exp (-1)≤1-Real.exp (-t):=by gcongr
  have H2:1-Real.exp (-1)≤1-Real.exp (-2*t):=by gcongr;linarith
  have Hs:Real.sinh t>0:=Real.sinh_pos_iff.mpr hp
  have Hs2:Real.sinh (t/2)>0:=Real.sinh_pos_iff.mpr (by linarith)
  have E1:1/(2*Real.sinh (t/2))=Real.exp (-t/2)/(1-Real.exp (-t)):=by
    rw [Real.sinh_eq,show -t/2= -(t/2) by ring,Real.exp_neg,show -t= -(t/2+t/2) by ring,Real.exp_neg,Real.exp_add]
    field_simp [Real.exp_ne_zero,(sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith : -(t/2+t/2)<0))).ne']
    <;> ring
  have E2:1/Real.sinh t=2*Real.exp (-t)/(1-Real.exp (-2*t)):=by
    rw [Real.sinh_eq,show -2*t= -(t+t) by ring,Real.exp_neg,Real.exp_neg,Real.exp_add]
    field_simp [Real.exp_ne_zero,Hs.ne']
    <;> ring
  have H:=w_hyperbolic u t hp
  have EQ:w u t=(1/(2*Real.sinh (t/2))-Real.cos (u*t)/Real.sinh t)/t:=(eq_div_iff hp.ne').mpr (by rw [mul_comm];exact H)
  rw [EQ]
  rw [show (1/(2*Real.sinh (t/2))-Real.cos (u*t)/Real.sinh t)/t=(1/(2*Real.sinh (t/2))-Real.cos (u*t)*(1/Real.sinh t))/t by ring,E1,E2,abs_div,abs_of_pos hp]
  have A:0≤Real.exp (-t/2)/(1-Real.exp (-t)):=div_nonneg (Real.exp_nonneg _) (hden.le.trans H1)
  have B:0≤2*Real.exp (-t)/(1-Real.exp (-2*t)):=div_nonneg (by positivity) (hden.le.trans H2)
  have HB:|Real.cos (u*t)*(2*Real.exp (-t)/(1-Real.exp (-2*t)))|≤2*Real.exp (-t)/(1-Real.exp (-2*t)):=by
    rw [abs_mul,abs_of_nonneg B]
    exact mul_le_of_le_one_left B (Real.abs_cos_le_one _)
  have Habs:|Real.exp (-t/2)/(1-Real.exp (-t))-Real.cos (u*t)*(2*Real.exp (-t)/(1-Real.exp (-2*t)))|≤Real.exp (-t/2)/(1-Real.exp (-t))+2*Real.exp (-t)/(1-Real.exp (-2*t)):=by
    refine (abs_sub_le _ 0 _).trans ?_
    rw [sub_zero,zero_sub,abs_neg,abs_of_nonneg A]
    exact add_le_add_left HB _
  calc
    _≤(Real.exp (-t/2)/(1-Real.exp (-t))+2*Real.exp (-t)/(1-Real.exp (-2*t)))/t:=div_le_div_of_nonneg_right Habs hp.le
    _≤Real.exp (-t/2)/(1-Real.exp (-t))+2*Real.exp (-t)/(1-Real.exp (-2*t)):=div_le_self (add_nonneg A B) ht
    _≤Real.exp (-t/2)/(1-Real.exp (-1))+2*Real.exp (-t/2)/(1-Real.exp (-1)):=by
      apply add_le_add
      · exact div_le_div_of_nonneg_left (Real.exp_nonneg _) hden H1
      · refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (show -t≤-t/2 by linarith)) (by norm_num)) (hden.le.trans H2)).trans ?_
        exact div_le_div_of_nonneg_left (by positivity) hden H2
    _=_:=by ring

#print axioms beta_lt_one
#print axioms S_zero
#print axioms S_eq
#print axioms S_analytic
#print axioms w_contDiff
#print axioms w_zero
#print axioms w_even
#print axioms w_hyperbolic
#print axioms w_tail
end Hilbert18MinusKernel
