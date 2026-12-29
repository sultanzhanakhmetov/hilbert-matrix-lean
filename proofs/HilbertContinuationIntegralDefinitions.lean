import HilbertContinuationKernel
open Set Filter Complex MeasureTheory
namespace HilbertContinuationIntegralDefinitions
open HilbertContinuationKernel
set_option maxHeartbeats 1500000

noncomputable def jmul (b t:ℝ):ℝ:=(Real.exp (-b*t)-1)/(1-Real.exp (-t))
noncomputable def K (b:ℝ) (w:ℂ) (t:ℝ):ℂ:=
  ((2*Real.sinh (t/2))⁻¹:ℝ)+jmul b t+Real.exp (-t/2)-Complex.exp (-w*t)
noncomputable def cut (t:ℝ):ℝ:=if t<1 then 1/t else 0
noncomputable def F (b:ℝ) (w:ℂ) (t:ℝ):ℂ:=
  V w t*K b w t-V0 w*cut t+(t:ℂ)/2*(V w t)^2
noncomputable def Fd (b:ℝ) (w:ℂ) (t:ℝ):ℂ:=
  Vd w t*K b w t+V w t*(t*Complex.exp (-w*t))+w*cut t+(t:ℂ)*V w t*Vd w t

theorem V0_deriv (w:ℂ):HasDerivAt V0 (-w) w:=by
  unfold V0
  convert (((hasDerivAt_id w).pow 2).div_const (2:ℂ)).const_sub (1/8:ℂ) using 1 <;> simp [id] <;> ring

theorem K_deriv (b:ℝ) (w:ℂ) (t:ℝ):HasDerivAt (fun z=>K b z t) ((t:ℂ)*Complex.exp (-w*t)) w:=by
  unfold K
  have H:HasDerivAt (fun z:ℂ=>Complex.exp (-z*t)) (Complex.exp (-w*t)*(-(t:ℂ))) w:=by
    simpa [Function.comp_def,id] using (Complex.hasDerivAt_exp (-w*t)).comp w (((hasDerivAt_id w).neg).mul_const (t:ℂ))
  convert H.const_sub (((2*Real.sinh (t/2))⁻¹:ℝ)+jmul b t+Real.exp (-t/2):ℂ) using 1 <;> ring

theorem F_deriv (b:ℝ) (w:ℂ) (t:ℝ) (ht:0<t):HasDerivAt (fun z=>F b z t) (Fd b w t) w:=by
  have H:=V_deriv w t ht
  have H2:=K_deriv b w t
  have H3:=V0_deriv w
  unfold F Fd
  convert (((H.mul H2).sub (H3.mul_const (cut t:ℂ))).add (((H.pow 2).const_mul ((t:ℂ)/2)))) using 1 <;> ring

theorem V_meas (w:ℂ):Measurable (V w):=by
  unfold V
  exact (Complex.continuous_ofReal.measurable.comp (HilbertStatement.v_measurable 0)).add (by fun_prop)

theorem F_meas (b:ℝ) (w:ℂ):Measurable (F b w):=by
  have Hcut:Measurable cut:=by unfold cut;exact Measurable.ite measurableSet_Iio (by fun_prop) measurable_const
  have HK:Measurable (K b w):=by unfold K jmul;fun_prop
  unfold F
  exact (((V_meas w).mul HK).sub (measurable_const.mul (Complex.continuous_ofReal.measurable.comp Hcut))).add ((by fun_prop : Measurable (fun t:ℝ=>(t:ℂ)/2)).mul ((V_meas w).pow_const 2))

theorem Fd_meas (b:ℝ) (w:ℂ):Measurable (Fd b w):=by
  have Hcut:Measurable cut:=by unfold cut;exact Measurable.ite measurableSet_Iio (by fun_prop) measurable_const
  have HK:Measurable (K b w):=by unfold K jmul;fun_prop
  have Hd:Measurable (Vd w):=by unfold Vd;fun_prop
  unfold Fd
  exact (((Hd.mul HK).add ((V_meas w).mul (by fun_prop))).add (measurable_const.mul (Complex.continuous_ofReal.measurable.comp Hcut))).add (((by fun_prop : Measurable (fun t:ℝ=>(t:ℂ))).mul (V_meas w)).mul Hd)

#print axioms V0_deriv
#print axioms K_deriv
#print axioms F_deriv
#print axioms V_meas
#print axioms F_meas
#print axioms Fd_meas
end HilbertContinuationIntegralDefinitions
