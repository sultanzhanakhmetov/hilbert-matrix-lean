import HilbertBelowScalarIntegrals
import HilbertBelowKernel
open Set Filter MeasureTheory
open scoped Topology
namespace HilbertBelowKernelSplit
open HilbertBelowScalarIntegrals HilbertBelowKernel TraceGammaIntegral
set_option maxHeartbeats 1500000

noncomputable def vD (d t:ℝ):ℝ:=if t=0 then 1/8-d^2/2 else
  (Real.exp (-3*|t|/2)/(1-Real.exp (-|t|))-2*Real.cosh (d*|t|)/(Real.exp (2*|t|)-1))/|t|

theorem split_w (d t:ℝ) (ht:0<t):w d t=vD d t+u d t:=by
  have h1:0<1-Real.exp (-t):=sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have h2:0<1-Real.exp (-2*t):=sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have h3:0<Real.exp (2*t)-1:=sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  have E1:Real.exp (-t/2)/(1-Real.exp (-t))-
      Real.exp (-3*t/2)/(1-Real.exp (-t))=Real.exp (-t/2):=by
    rw [show -3*t/2=(-t/2)+(-t) by ring,Real.exp_add]
    field_simp [h1.ne'] <;> ring
  have E2:(Real.exp (-d*t)+Real.exp (-(2-d)*t))/(1-Real.exp (-2*t))-
      2*Real.cosh (d*t)/(Real.exp (2*t)-1)=Real.exp (-d*t):=by
    rw [Real.cosh_eq,show -(d*t)= -d*t by ring,show -(2-d)*t=(-2*t)+(d*t) by ring,Real.exp_add,
      show -2*t= -(2*t) by ring,Real.exp_neg]
    have H:Real.exp (2*t)-1≠0:=h3.ne'
    have hp:Real.exp (2*t)≠0:=(Real.exp_pos _).ne'
    field_simp [hp,H] <;> ring_nf <;> field_simp [show -1+Real.exp (t*2)≠0 by rw [show t*2=2*t by ring,add_comm];exact H] <;> ring
  unfold w vD u frullani
  simp only [if_neg ht.ne',abs_of_pos ht,show -(1/2:ℝ)*t= -t/2 by ring]
  rw [← add_div]
  congr 1
  linarith [E1,E2]

theorem v0_split (d:ℝ):w0 d=(1/8-d^2/2)+(d-1/2):=by unfold w0;ring

theorem vD_even (d t:ℝ):vD d (-t)=vD d t:=by simp [vD]

#print axioms split_w
#print axioms v0_split
#print axioms vD_even
end HilbertBelowKernelSplit
