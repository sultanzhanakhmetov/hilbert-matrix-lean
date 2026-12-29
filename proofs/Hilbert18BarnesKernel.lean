import HilbertBelowKernel
import HilbertBelowScalarIntegrals
open Set MeasureTheory
namespace Hilbert18BarnesKernel
open HilbertBelowKernel
set_option maxHeartbeats 1500000

noncomputable def X (t:ℝ):ℝ:=Real.exp (-t/2)*(1+Real.exp (-t))
noncomputable def Y (d t:ℝ):ℝ:=Real.exp (-d*t)+Real.exp (-(2-d)*t)
noncomputable def Z (b t:ℝ):ℝ:=(Real.exp (-b*t)-1)*(1+Real.exp (-t))
noncomputable def F (d b t:ℝ):ℝ:=(3*X t^2/2-2*X t*Y d t+(Y d t)^2/2+Z b t*(X t-Y d t))/(1-Real.exp (-2*t))^2

theorem w_factor (d t:ℝ) (ht:0<t):t*w d t=(X t-Y d t)/(1-Real.exp (-2*t)) := by
  unfold w X Y
  rw [if_neg ht.ne',abs_of_pos ht,mul_div_cancel₀ _ ht.ne']
  have h1:0<1-Real.exp (-t):=sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have h2:0<1-Real.exp (-2*t):=sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have HE:Real.exp (-2*t)=Real.exp (-t)^2:=by rw [pow_two,← Real.exp_add];congr 1;ring
  rw [HE] at h2 ⊢
  field_simp [h1.ne',h2.ne']
  <;> ring

theorem X_factor (t:ℝ) (ht:0<t):1/(2*Real.sinh (t/2))=X t/(1-Real.exp (-2*t)) := by
  have h1:0<1-Real.exp (-t):=sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have h2:0<1-Real.exp (-2*t):=sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have E:Real.exp (-t/2)/(1-Real.exp (-t))=1/(2*Real.sinh (t/2)):=by
    have H : Real.exp (-t) = (Real.exp (t/2))⁻¹*(Real.exp (t/2))⁻¹ := by
      simp_rw [← Real.exp_neg];rw [← Real.exp_add];congr 1;ring
    rw [H,show -t/2= -(t/2) by ring,Real.exp_neg,Real.sinh_eq,Real.exp_neg]
    let P:=Real.exp (t/2)
    have hp:1<P:=Real.one_lt_exp_iff.mpr (by linarith)
    change P⁻¹/(1-P⁻¹*P⁻¹)=1/(2*((P-P⁻¹)/2))
    have hQ:0<P^2-1:=by nlinarith
    field_simp [show P≠0 by linarith,hQ.ne']
    <;> ring
  rw [← E]
  unfold X
  have HE:Real.exp (-2*t)=Real.exp (-t)^2:=by rw [pow_two,← Real.exp_add];congr 1;ring
  rw [HE] at h2 ⊢
  field_simp [h1.ne',h2.ne']
  <;> ring

theorem F_identity (d b t:ℝ)(ht:0<t):
    F d b t=t*(w d t/(2*Real.sinh (t/2)))+t*(t*(w d t)^2/2)+t*(w d t*(Real.exp (-b*t)-1)/(1-Real.exp (-t))) := by
  have H:=w_factor d t ht
  have HX:=X_factor t ht
  have HZ:(Real.exp (-b*t)-1)/(1-Real.exp (-t))=Z b t/(1-Real.exp (-2*t)):=by
    unfold Z
    have h1:0<1-Real.exp (-t):=sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    have h2:0<1-Real.exp (-2*t):=sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    have HE:Real.exp (-2*t)=Real.exp (-t)^2:=by rw [pow_two,← Real.exp_add];congr 1;ring
    rw [HE] at h2 ⊢
    field_simp [h1.ne',h2.ne']
    <;> ring
  rw [show t*(w d t/(2*Real.sinh (t/2)))+t*(t*(w d t)^2/2)+t*(w d t*(Real.exp (-b*t)-1)/(1-Real.exp (-t)))=
    (t*w d t)*(1/(2*Real.sinh (t/2)))+(t*w d t)^2/2+(t*w d t)*((Real.exp (-b*t)-1)/(1-Real.exp (-t))) by ring,H,HX,HZ]
  unfold F
  have h2:0<1-Real.exp (-2*t):=sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  field_simp [h2.ne']
  <;> ring

#print axioms w_factor
#print axioms X_factor
#print axioms F_identity
end Hilbert18BarnesKernel
