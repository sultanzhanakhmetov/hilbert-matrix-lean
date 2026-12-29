import Hilbert18BelowComplexAnalytic
import Hilbert18MinusCentered
import Hilbert18BarnesImaginary
import HilbertBelowConstantSplit
open Complex Set Filter MeasureTheory
open scoped Topology
namespace Hilbert18BelowComplexMatch
open Hilbert18BelowComplexKernel Hilbert18BelowComplexAnalytic Hilbert18BelowComplexF
set_option maxHeartbeats 1500000

noncomputable def reg (k:ℝ→ℝ)(a t:ℝ):ℝ:=k t/(2*Real.sinh (t/2))-(if t<1 then a/t else 0)
noncomputable def shift (k:ℝ→ℝ)(b t:ℝ):ℝ:=k t*(Real.exp (-b*t)-1)/(1-Real.exp (-t))

theorem W_match_real (d t:ℝ)(ht:0<t):W (1-(d:ℂ)) t=(HilbertBelowKernel.w d t:ℂ):=by
  have H:=W_hyperbolic (1-(d:ℂ)) t ht
  rw [← Complex.ofReal_one,← Complex.ofReal_sub,← Complex.ofReal_mul,← Complex.ofReal_cosh,← Complex.ofReal_div,← Complex.ofReal_sub,← HilbertBelowKernel.w_hyperbolic d t ht,Complex.ofReal_mul] at H
  exact mul_left_cancel₀ (ofReal_ne_zero.mpr ht.ne') (by simpa only [Complex.ofReal_sub,Complex.ofReal_one] using H)

theorem W0_match_real(d:ℝ):W0 (1-(d:ℂ))=(HilbertBelowKernel.w0 d:ℂ):=by unfold W0 HilbertBelowKernel.w0;push_cast;ring

theorem W_match_minus(u t:ℝ)(ht:0<t):W (-(u:ℂ)*I) t=(Hilbert18MinusKernel.w u t:ℂ):=by
  have H:=W_hyperbolic (-(u:ℂ)*I) t ht
  rw [show -(u:ℂ)*I*(t:ℂ)= -(((u*t:ℝ):ℂ)*I) by push_cast;ring,Complex.cosh_neg,Complex.cosh_mul_I,← Complex.ofReal_cos,← Complex.ofReal_div,← Complex.ofReal_sub,← Hilbert18MinusKernel.w_hyperbolic u t ht,Complex.ofReal_mul] at H
  exact mul_left_cancel₀ (ofReal_ne_zero.mpr ht.ne') H

theorem W0_match_minus(u:ℝ):W0 (-(u:ℂ)*I)=(Hilbert18MinusKernel.w0 u:ℂ):=by
  unfold W0 Hilbert18MinusKernel.w0
  push_cast
  rw [mul_pow,Complex.I_sq]
  ring

theorem J_match(b a:ℝ)(z:ℂ)(k:ℝ→ℝ)
    (HW:∀ t>0,W z t=(k t:ℂ))(H0:W0 z=(a:ℂ))
    (HL:IntegrableOn (reg k a) (Ioi 0))(HS:IntegrableOn (shift k b) (Ioi 0))
    (HQ:IntegrableOn (fun t=>t*(k t)^2) (Ioi 0)):
    J b z=((∫ t in Ioi (0:ℝ),reg k a t)+(∫ t in Ioi (0:ℝ),shift k b t)+1/2*(∫ t in Ioi (0:ℝ),t*(k t)^2):ℝ):=by
  have H:∀ᵐ t∂volume.restrict (Ioi (0:ℝ)),F b z t=((reg k a t+shift k b t+1/2*(t*(k t)^2):ℝ):ℂ):=by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    unfold F Hilbert18BelowComplexLinear.L reg shift HilbertContinuationIntegralDefinitions.jmul HilbertContinuationIntegralDefinitions.cut HilbertContinuationLinearBounds.G
    rw [HW t ht,H0]
    split_ifs <;> push_cast <;> ring
  unfold J
  rw [integral_congr_ae H,integral_complex_ofReal]
  congr 1
  change (∫ t in Ioi (0:ℝ),(reg k a+shift k b) t+1/2*(t*(k t)^2))=_
  rw [integral_add (HL.add HS) (HQ.const_mul _)]
  simp only [Pi.add_apply]
  rw [integral_add HL HS,integral_const_mul]

theorem J_real (d b:ℝ)(hd:0<d)(hd1:d<1)(hb:0≤b):
    J b (1-(d:ℂ))=((∫ t in Ioi (0:ℝ),HilbertBelowAbelLimit.LIntegrand d t)+HilbertBelowLinearTrace.J d b+HilbertBelowOffDiagonalMoment.Qw d:ℝ):=by
  exact J_match b _ _ _ (W_match_real d) (W0_match_real d) (HilbertBelowSplitIntegrability.Lw_integrable d hd hd1)
    (HilbertBelowConstantSplit.shift_integrable _ (HilbertBelowIntegrable.w_measurable d) (HilbertBelowIntegrable.w_integrable_half d hd hd1) b hb)
    (HilbertBelowOffDiagonalMoment.Qw_integrable d hd hd1)

theorem minus_L_integrable(u:ℝ)(hu:0≤u):IntegrableOn (Hilbert18MinusAbelLimit.LIntegrand u) (Ioi 0):=by
  obtain ⟨M,hM,HL⟩:=Hilbert18MinusAbelLimit.w_lipschitz u
  apply (Hilbert18MinusAbelLimit.dom_integrable u M hu trivial).mono'
  · have H:Measurable (fun t:ℝ=>if t<1 then Hilbert18MinusKernel.w0 u/t else 0):=Measurable.ite measurableSet_Iio (by fun_prop) measurable_const
    exact (((Hilbert18MinusIntegrable.w_measurable u).div (by fun_prop)).sub H).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs]
    have H:=((Hilbert18MinusAbelLimit.rem_limit u t ht).abs)
    apply le_of_tendsto H
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num:(1/2:ℝ)<1)),self_mem_nhdsWithin] with r hr0 hr
    exact Hilbert18MinusAbelLimit.rem_bound u M r t hM HL hr0.le hr ht

theorem J_minus(u b:ℝ)(hu:0≤u)(hb:0≤b):
    J b (-(u:ℂ)*I)=((∫ t in Ioi (0:ℝ),Hilbert18MinusAbelLimit.LIntegrand u t)+Hilbert18MinusLinearTrace.J u b+Hilbert18MinusOffDiagonalMoment.Qw u:ℝ):=by
  exact J_match b _ _ _ (W_match_minus u) (W0_match_minus u) (minus_L_integrable u hu)
    (HilbertBelowConstantSplit.shift_integrable _ (Hilbert18MinusIntegrable.w_measurable u) (Hilbert18MinusIntegrable.w_integrable_half u hu trivial) b hb)
    (Hilbert18MinusOffDiagonalMoment.Qw_integrable u hu trivial)

#print axioms W_match_real
#print axioms W0_match_real
#print axioms W_match_minus
#print axioms W0_match_minus
#print axioms J_match
#print axioms J_real
#print axioms minus_L_integrable
#print axioms J_minus
end Hilbert18BelowComplexMatch
