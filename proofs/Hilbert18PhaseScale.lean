import Hilbert18PhaseKernel
import FourierPositiveFactor
open MeasureTheory Filter Set
open scoped Topology
namespace Hilbert18PhaseScale
open Hilbert18PhaseKernel HilbertStatement PositiveHilbertFactor
set_option maxHeartbeats 1500000

noncomputable def singular (a t:ℝ):ℝ:=Real.exp (-t)*Real.sin (a*t)/(t*(1-Real.exp (-t)))

theorem singular_limit (a:ℝ):Tendsto (fun t:ℝ=>t*singular a t) (𝓝[>] (0:ℝ)) (𝓝 a) := by
  have Hs:HasDerivAt (fun t:ℝ=>Real.sin (a*t)) a 0:=by
    convert (Real.hasDerivAt_sin (a*0)).comp 0 ((hasDerivAt_id (0:ℝ)).const_mul a) using 1 <;> simp
  have He:HasDerivAt (fun t:ℝ=>1-Real.exp (-t)) 1 0:=by
    convert ((Real.hasDerivAt_exp (-(0:ℝ))).comp 0 ((hasDerivAt_id (0:ℝ)).neg)).const_sub 1 using 1 <;> simp
  have Hs' := Hs.tendsto_slope_zero_right
  have He' := He.tendsto_slope_zero_right
  simp only [mul_zero,Real.sin_zero,sub_zero] at Hs'
  simp only [neg_zero,Real.exp_zero,sub_self,sub_zero] at He'
  have H := (Hs'.div He' one_ne_zero)
  simp only [div_one] at H
  have Hexp : Tendsto (fun t:ℝ=>Real.exp (-t)) (𝓝[>] (0:ℝ)) (𝓝 1):=by
    have H : ContinuousWithinAt (fun t:ℝ=>Real.exp (-t)) (Ioi 0) 0 := (Real.continuous_exp.comp continuous_neg).continuousAt.continuousWithinAt
    simpa [ContinuousWithinAt] using H
  have HT:=Hexp.mul H
  simp only [one_mul] at HT
  apply HT.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hp:0<t:=ht
  unfold singular
  simp only [Pi.div_apply,zero_add,smul_eq_mul]
  change Real.exp (-t)*(t⁻¹*Real.sin (a*t)/(t⁻¹*(1-Real.exp (-t))))=_
  field_simp [hp.ne',show 1-Real.exp (-t)≠0 from sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hp)).ne']
  <;> ring

theorem scale_pointwise (a t:ℝ) (ht:0<t):
    v a t*Real.sin (a*t)=kernel a t+singular a t-2*singular a (2*t) := by
  rw [kernel_eq a t ht]
  unfold v singular
  rw [if_neg ht.ne',abs_of_pos ht]
  have H:Real.exp (2*t)≠1:=by simpa using (Real.exp_lt_exp.mpr (show 0<2*t by linarith)).ne'
  have H1:1-Real.exp (-t)≠0:=sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)).ne'
  have H2:1-Real.exp (-(2*t))≠0:=sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr (by linarith)).ne'
  have E:Real.exp (-(2*t))=(Real.exp (2*t))⁻¹:=Real.exp_neg _
  rw [show a*(2*t)=2*(a*t) by ring,Real.sin_two_mul,E]
  field_simp [ht.ne',H,H1,H2,(Real.exp_pos (2*t)).ne']
  <;> ring

theorem singular_integrable_above (a ε:ℝ) (hε:0<ε):IntegrableOn (singular a) (Ioi ε) := by
  have hden:0<1-Real.exp (-ε):=sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hε))
  apply Integrable.mono' (((integrableOn_exp_neg_Ioi ε).const_mul (1/(ε*(1-Real.exp (-ε)))))) ((by unfold singular;fun_prop : Measurable (singular a)).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hp:0<t:=hε.trans ht
  have hdt : 0<1-Real.exp (-t):=sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hp))
  rw [Real.norm_eq_abs,singular,abs_div,abs_mul,abs_of_pos (Real.exp_pos _),abs_of_pos (mul_pos hp hdt)]
  have hεt:ε<t:=ht
  have H:ε*(1-Real.exp (-ε))≤t*(1-Real.exp (-t)):=mul_le_mul hεt.le (by gcongr <;> linarith) hden.le hp.le
  calc
    _ ≤ Real.exp (-t)/(t*(1-Real.exp (-t))):=div_le_div_of_nonneg_right (by simpa using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (a*t)) (Real.exp_pos _).le) (by positivity)
    _ ≤ Real.exp (-t)/(ε*(1-Real.exp (-ε))):=div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) H
    _ = _ := by ring

#print axioms singular_limit
#print axioms scale_pointwise
#print axioms singular_integrable_above
end Hilbert18PhaseScale
