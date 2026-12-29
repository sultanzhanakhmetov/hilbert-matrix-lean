import Mathlib
open Real Set Filter
namespace HilbertGapKernel
set_option maxHeartbeats 1000000

noncomputable def T (t:ℝ):ℝ:=Real.tanh t+Real.tanh (t/2)
noncomputable def q (t:ℝ):ℝ:=Real.exp (-t)
noncomputable def V (t:ℝ):ℝ:=T t^2/4

theorem tanh_exp (t:ℝ):Real.tanh t=(1-Real.exp (-2*t))/(1+Real.exp (-2*t)):=by
  have H:Real.exp t*Real.exp (-t)=1:=by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
  have H2:Real.exp (-t)*Real.exp (-t)=Real.exp (-2*t):=by rw [← Real.exp_add];congr 1;ring
  have hd:0<Real.exp t+Real.exp (-t):=by positivity
  have hd2:0<1+Real.exp (-2*t):=by positivity
  rw [Real.tanh_eq_sinh_div_cosh,Real.sinh_eq,Real.cosh_eq]
  field_simp [hd.ne',hd2.ne']
  have H3:Real.exp (-2*t)*Real.exp t=Real.exp (-t):=by rw [← Real.exp_add];congr 1;ring
  rw [show -(t*2)=-2*t by ring]
  nlinarith only [H3]

theorem T_q (t:ℝ):T t=(1-q t^2)/(1+q t^2)+(1-q t)/(1+q t):=by
  unfold T q
  rw [tanh_exp t,tanh_exp (t/2),show -2*(t/2)=-t by ring,← Real.exp_nat_mul]
  norm_num

theorem V_q (t:ℝ):V t=1-q t/(1+q t)^2-q t^2/(1+q t^2)^2-q t/(1+q t^2):=by
  unfold V
  rw [T_q]
  have hq:0<q t:=Real.exp_pos _
  field_simp [show 1+q t≠0 by positivity,show 1+q t^2≠0 by positivity]
  <;> ring

theorem q_deriv (t:ℝ):HasDerivAt q (-q t) t:=by
  unfold q
  simpa [id] using (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg

theorem V_deriv (t:ℝ):HasDerivAt V
    (q t*(1-q t)/(1+q t)^3+2*q t^2*(1-q t^2)/(1+q t^2)^3+q t*(1-q t^2)/(1+q t^2)^2) t:=by
  have H:=q_deriv t
  have Hq:0<q t:=Real.exp_pos _
  have H1:1+q t≠0:=by positivity
  have H2:1+q t^2≠0:=by positivity
  have H3:=H.div ((H.const_add 1).pow 2) (pow_ne_zero _ H1)
  have H4:=(H.pow 2).div (((H.pow 2).const_add 1).pow 2) (pow_ne_zero _ H2)
  have H5:=H.div ((H.pow 2).const_add 1) H2
  have HH:=((H3.const_sub 1).sub H4).sub H5
  convert HH using 1
  · funext y
    exact V_q y
  · simp only [Pi.pow_apply,Pi.add_apply,Pi.sub_apply,Pi.div_apply] 
    field_simp [H1,H2]
    <;> ring

#print axioms T_q
#print axioms V_q
#print axioms q_deriv
#print axioms V_deriv
end HilbertGapKernel
