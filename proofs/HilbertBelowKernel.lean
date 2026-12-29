import HilbertBelowGram
import FourierPositiveFactor
import HilbertGeometricSineGeneral
open Set MeasureTheory
open scoped Topology
namespace HilbertBelowKernel
open FourierPositiveFactor
set_option maxHeartbeats 1500000

noncomputable def w0 (d:ℝ):ℝ:=1/8-d^2/2+d-1/2
noncomputable def w (d t:ℝ):ℝ:=if t=0 then w0 d else
  (Real.exp (-|t|/2)/(1-Real.exp (-|t|)) -
   (Real.exp (-d*|t|)+Real.exp (-(2-d)*|t|))/(1-Real.exp (-2*|t|)))/|t|

theorem w_even (d t:ℝ):w d (-t)=w d t:=by simp [w]

theorem w_hyperbolic (d t:ℝ) (ht:0<t):
    t*w d t=1/(2*Real.sinh (t/2))-Real.cosh ((1-d)*t)/Real.sinh t:=by
  have hm:0<1-Real.exp (-t):=sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hn:0<1-Real.exp (-2*t):=sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hs:0<Real.sinh (t/2):=Real.sinh_pos_iff.mpr (by linarith)
  have ht':0<Real.sinh t:=Real.sinh_pos_iff.mpr ht
  unfold w
  simp only [if_neg ht.ne',abs_of_pos ht]
  rw [mul_div_cancel₀ _ ht.ne']
  have A:Real.exp (-t/2)/(1-Real.exp (-t))=1/(2*Real.sinh (t/2)):=by
    have H : Real.exp (-t) = (Real.exp (t/2))⁻¹*(Real.exp (t/2))⁻¹ := by
      simp_rw [← Real.exp_neg];rw [← Real.exp_add];congr 1;ring
    rw [H,show -t/2= -(t/2) by ring,Real.exp_neg,Real.sinh_eq,Real.exp_neg]
    let P:=Real.exp (t/2)
    have hp:1<P:=Real.one_lt_exp_iff.mpr (by linarith)
    change P⁻¹/(1-P⁻¹*P⁻¹)=1/(2*((P-P⁻¹)/2))
    have hQ:0<P^2-1:=by nlinarith
    field_simp [show P≠0 by linarith,hQ.ne']
    <;> ring
  have B:(Real.exp (-d*t)+Real.exp (-(2-d)*t))/(1-Real.exp (-2*t))=Real.cosh ((1-d)*t)/Real.sinh t:=by
    rw [Real.cosh_eq,Real.sinh_eq]
    rw [show (1-d)*t=(-d*t)+t by ring,show -((-d*t)+t)=(-(2-d)*t)+t by ring,Real.exp_add,Real.exp_add]
    have H : Real.exp (-2*t) = (Real.exp t)⁻¹*(Real.exp t)⁻¹ := by
      simp_rw [← Real.exp_neg];rw [← Real.exp_add];congr 1;ring
    rw [H,Real.exp_neg]
    let P:=Real.exp t
    have hp:1<P:=Real.one_lt_exp_iff.mpr ht
    change (Real.exp (-d*t)+Real.exp (-(2-d)*t))/(1-P⁻¹*P⁻¹)=
      (Real.exp (-d*t)*P+Real.exp (-(2-d)*t)*P)/2/((P-P⁻¹)/2)
    have hQ:0<P^2-1:=by nlinarith
    field_simp [show P≠0 by linarith,hQ.ne']
    <;> ring
  rw [A,B]

theorem sine_w_series (d x:ℝ) (hd:0<d) (hd1:d<1):
    (∫ t in Ioi (0:ℝ),t*w d t*Real.sin (x*t))=
      S (1/2) 1 x-(S d 2 x+S (2-d) 2 x):=by
  let K : ℝ → ℝ → ℝ → ℝ := fun r s t =>
    Real.exp (-r*t)/(1-Real.exp (-s*t))*Real.sin (x*t)
  have HE:(fun t=>t*w d t*Real.sin (x*t))=ᵐ[volume.restrict (Ioi (0:ℝ))]
    fun t=>K (1/2) 1 t-(K d 2 t+K (2-d) 2 t):=by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hp:0<t:=ht
    unfold w K
    simp only [if_neg hp.ne',abs_of_pos hp,one_mul]
    rw [mul_div_cancel₀ _ hp.ne',show -(1/2:ℝ)*t= -t/2 by ring]
    rw [add_div]
    ring
  have h1 : IntegrableOn (K (1/2) 1) (Ioi 0):=HilbertGeometricSineGeneral.geometric_sine_integrable_general (1/2) 1 x (by norm_num) (by norm_num)
  have h2 : IntegrableOn (K d 2) (Ioi 0):=HilbertGeometricSineGeneral.geometric_sine_integrable_general d 2 x (by norm_num) hd
  have h3 : IntegrableOn (K (2-d) 2) (Ioi 0):=HilbertGeometricSineGeneral.geometric_sine_integrable_general (2-d) 2 x (by norm_num) (by linarith)
  rw [integral_congr_ae HE]
  have H23 : IntegrableOn (fun t=>K d 2 t+K (2-d) 2 t) (Ioi 0):=h2.add h3
  rw [integral_sub h1 H23,integral_add h2 h3]
  unfold K S
  rw [HilbertGeometricSineGeneral.geometric_sine_general _ _ _ (by norm_num) (by norm_num),
    HilbertGeometricSineGeneral.geometric_sine_general _ _ _ (by norm_num) hd,
    HilbertGeometricSineGeneral.geometric_sine_general _ _ _ (by norm_num) (by linarith)]

#print axioms w_even
#print axioms w_hyperbolic
#print axioms sine_w_series
end HilbertBelowKernel
