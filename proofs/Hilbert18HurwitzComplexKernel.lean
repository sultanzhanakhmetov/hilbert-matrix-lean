import Hilbert18HurwitzSecondKernel
import HilbertContinuationKernel
open Complex Set Filter MeasureTheory
open scoped Topology
namespace Hilbert18HurwitzComplexKernel
set_option maxHeartbeats 1200000

noncomputable def den (t:ℝ):ℝ:=1-Real.exp (-t)
noncomputable def F (q:ℂ)(t:ℝ):ℂ:=(Complex.exp (-q*t)-((Real.exp (-t):ℝ):ℂ))/(den t:ℂ)
noncomputable def u0 (q:ℂ):ℂ:=1-q
noncomputable def u1 (q:ℂ):ℂ:=(q^2-q)/2
noncomputable def R1 (q:ℂ)(t:ℝ):ℂ:=F q t-(if t<1 then u0 q else 0)
noncomputable def R2 (q:ℂ)(t:ℝ):ℂ:=F q t-(if t<1 then u0 q+u1 q*t else 0)
noncomputable def FD (q:ℂ)(t:ℝ):ℂ:= -(t:ℂ)*Complex.exp (-q*t)/(den t:ℂ)
noncomputable def R1D (q:ℂ)(t:ℝ):ℂ:=FD q t+(if t<1 then 1 else 0)
noncomputable def R2D (q:ℂ)(t:ℝ):ℂ:=FD q t-(if t<1 then -1+(q-1/2)*t else 0)
noncomputable def E1 (z:ℂ):ℂ:=Complex.exp z-1-z
noncomputable def E2 (z:ℂ):ℂ:=Complex.exp z-1-z-z^2/2

theorem den_pos (t:ℝ)(ht:0<t):0<den t:=sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
theorem den_ne (t:ℝ)(ht:0<t):(den t:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (den_pos t ht).ne'
theorem den_lower(t:ℝ)(ht:0<t)(ht1:t≤1):t*Real.exp (-1)≤den t:=by
  unfold den
  have H:=mul_le_mul_of_nonneg_right (Real.add_one_le_exp t) (Real.exp_nonneg (-t))
  rw [add_mul,one_mul,← Real.exp_add,add_neg_cancel,Real.exp_zero] at H
  have H2:=mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (show -1≤-t by linarith)) ht.le
  linarith

theorem FD_deriv(q:ℂ)(t:ℝ):HasDerivAt (fun q=>F q t) (FD q t) q:=by
  have H:HasDerivAt (fun z:ℂ=>-z*t) (-(t:ℂ)) q:=by
    simpa [id] using ((hasDerivAt_id q).neg).mul_const (t:ℂ)
  unfold F FD
  have HE:=((Complex.hasDerivAt_exp (-q*t)).comp q H).sub_const ((Real.exp (-t):ℝ):ℂ)
  simpa [Function.comp_def,mul_comm] using HE.div_const (den t:ℂ)

theorem R1_deriv(q:ℂ)(t:ℝ):HasDerivAt (fun q=>R1 q t) (R1D q t) q:=by
  unfold R1 R1D
  by_cases h:t<1
  · simp only [if_pos h,u0]
    convert (FD_deriv q t).sub ((hasDerivAt_id q).const_sub 1) using 1 <;> simp
  · simp only [if_neg h,sub_zero,add_zero]
    exact FD_deriv q t

theorem R2_deriv(q:ℂ)(t:ℝ):HasDerivAt (fun q=>R2 q t) (R2D q t) q:=by
  unfold R2 R2D
  by_cases h:t<1
  · simp only [if_pos h,u0,u1]
    have H:=((hasDerivAt_id q).const_sub 1).add ((((hasDerivAt_id q).pow 2).sub (hasDerivAt_id q)).div_const 2 |>.mul_const (t:ℂ))
    convert (FD_deriv q t).sub H using 1 <;> simp [id] <;> ring <;> simp
  · simp only [if_neg h,sub_zero]
    exact FD_deriv q t

theorem R1_num(q:ℂ)(t:ℝ)(ht:0<t)(ht1:t<1):
    R1 q t*(den t:ℂ)=E1 (-q*t)-q*E1 (-(t:ℂ)):=by
  unfold R1 F u0 E1 den
  simp only [if_pos ht1,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_exp,Complex.ofReal_neg]
  have hn:(1:ℂ)-Complex.exp (-(t:ℂ))≠0:=by simpa only [den,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_exp,Complex.ofReal_neg] using den_ne t ht
  field_simp [hn]
  <;> ring

theorem R2_num(q:ℂ)(t:ℝ)(ht:0<t)(ht1:t<1):
    R2 q t*(den t:ℂ)=E2 (-q*t)-q*E2 (-(t:ℂ))+u1 q*t*E1 (-(t:ℂ)):=by
  unfold R2 F u0 u1 E1 E2 den
  simp only [if_pos ht1,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_exp,Complex.ofReal_neg]
  have hn:(1:ℂ)-Complex.exp (-(t:ℂ))≠0:=by simpa only [den,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_exp,Complex.ofReal_neg] using den_ne t ht
  field_simp [hn]
  <;> ring

theorem R1D_num(q:ℂ)(t:ℝ)(ht:0<t)(ht1:t<1):
    R1D q t*(den t:ℂ)= -(t:ℂ)*(Complex.exp (-q*t)-1)-E1 (-(t:ℂ)):=by
  unfold R1D FD E1 den
  simp only [if_pos ht1,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_exp,Complex.ofReal_neg]
  have hn:(1:ℂ)-Complex.exp (-(t:ℂ))≠0:=by simpa only [den,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_exp,Complex.ofReal_neg] using den_ne t ht
  field_simp [hn]
  <;> ring

theorem R2D_num(q:ℂ)(t:ℝ)(ht:0<t)(ht1:t<1):
    R2D q t*(den t:ℂ)= -(t:ℂ)*E1 (-q*t)-E2 (-(t:ℂ))+(q-1/2)*t*E1 (-(t:ℂ)):=by
  unfold R2D FD E1 E2 den
  simp only [if_pos ht1,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_exp,Complex.ofReal_neg]
  have hn:(1:ℂ)-Complex.exp (-(t:ℂ))≠0:=by simpa only [den,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_exp,Complex.ofReal_neg] using den_ne t ht
  field_simp [hn]
  <;> ring

theorem E1_bound(z:ℂ):‖E1 z‖≤‖z‖^2*Real.exp ‖z‖:=by
  have H:=Complex.norm_exp_sub_sum_le_norm_mul_exp z 2
  norm_num [Finset.sum_range_succ] at H
  unfold E1
  convert H using 1 <;> congr 1 <;> ring

theorem E2_bound(z:ℂ):‖E2 z‖≤‖z‖^3*Real.exp ‖z‖:=by
  have H:=Complex.norm_exp_sub_sum_le_norm_mul_exp z 3
  norm_num [Finset.sum_range_succ] at H
  unfold E2
  convert H using 1 <;> congr 1 <;> ring

#print axioms den_pos
#print axioms den_ne
#print axioms den_lower
#print axioms FD_deriv
#print axioms R1_deriv
#print axioms R2_deriv
#print axioms R1_num
#print axioms R2_num
#print axioms R1D_num
#print axioms R2D_num
#print axioms E1_bound
#print axioms E2_bound
end Hilbert18HurwitzComplexKernel
