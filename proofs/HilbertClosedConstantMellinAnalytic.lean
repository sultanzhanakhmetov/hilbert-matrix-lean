import HilbertClosedConstantMellinBounds
import HilbertMellinRegularizedDerivative
open Set Filter MeasureTheory Complex Asymptotics
open scoped Topology
namespace HilbertClosedConstantMellinAnalytic
open HilbertClosedConstantIntegral HilbertClosedConstantMellinBounds HilbertMellinRegularizedDerivative
set_option maxHeartbeats 1500000

theorem R_meas : Measurable R0:=by
  have Hpp:Measurable pp:= measurable_id.mul (HilbertStatement.v_measurable 0)
  have Ha:Measurable aa:=by unfold aa;fun_prop
  have Hz:Measurable zz:=by unfold zz;fun_prop
  unfold R0 ff
  exact (((Ha.add Hz).mul Hpp).add (measurable_const.mul (Hpp.pow_const 2))).sub (Measurable.ite measurableSet_Iio measurable_const measurable_const)

theorem R_integrable :IntegrableOn R0 (Ioi 0):=by
  rw [← Ioc_union_Ioi_eq_Ioi (show (0:ℝ)≤1 by norm_num),integrableOn_union]
  constructor
  · have HI:IntegrableOn (fun _:ℝ=>(6:ℝ)) (Ioc (0:ℝ) 1):=integrableOn_const (by simp)
    have HM:AEStronglyMeasurable R0 (volume.restrict (Ioc (0:ℝ) 1)):=R_meas.aestronglyMeasurable
    apply HI.mono' HM
    have Hne:∀ᵐ t∂volume.restrict (Ioc (0:ℝ) 1),t≠1:=by
      rw [ae_iff];simp
    filter_upwards [ae_restrict_mem measurableSet_Ioc,Hne] with t ht hne
    rw [Real.norm_eq_abs]
    exact (near t ht.1 (lt_of_le_of_ne ht.2 hne)).trans (by linarith [ht.2])
  · have HI:IntegrableOn (fun t:ℝ=>96*Real.exp (-t/2)) (Ioi 1):=by
      have H:IntegrableOn (fun t:ℝ=>Real.exp (-(1/2:ℝ)*t)) (Ioi 1):=integrableOn_exp_mul_Ioi (by norm_num) 1
      have E:(fun t:ℝ=>96*Real.exp (-t/2))=(fun t:ℝ=>96*Real.exp (-(1/2:ℝ)*t)):=by
        funext t;congr 2 <;> ring
      rw [E]
      exact H.const_mul (96:ℝ)
    apply HI.mono' R_meas.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs]
    exact tail t ht.le

theorem R_bigO_zero : (fun t:ℝ=>(R0 t:ℂ)) =O[𝓝[>] 0] (fun t:ℝ=>t^(-(-1:ℝ))) :=by
  apply IsBigO.of_bound 6
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ)),mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num: (0:ℝ)<1))] with t ht ht'
  rw [neg_neg,Real.rpow_one,Complex.norm_real,Real.norm_eq_abs,show ‖t‖=t from Real.norm_of_nonneg (le_of_lt ht)]
  exact near t ht ht'

theorem R_bigO_top :(fun t:ℝ=>(R0 t:ℂ)) =O[atTop] (fun t:ℝ=>Real.exp (-(1/2:ℝ)*t)):=by
  apply IsBigO.of_bound 96
  filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
  rw [Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  convert tail t ht using 1 <;> ring

theorem R_mellin_diff (s:ℂ) (hs:-1<s.re):
    DifferentiableAt ℂ (mellin (fun t=>(R0 t:ℂ))) s:=by
  apply mellin_differentiableAt_of_isBigO_rpow_exp (by norm_num : 0<(1/2:ℝ)) _ R_bigO_top R_bigO_zero hs
  exact IntegrableOn.locallyIntegrableOn (R_integrable.ofReal)

theorem normalized_deriv :
    HasDerivAt (normalized (fun t=>(R0 t:ℂ)) (1/8))
      ((Real.log (HilbertCriticalConstants.Tcrit 0/Real.sqrt Real.pi)+Real.log Real.pi:ℝ):ℂ) 0:=by
  have H:=derivative_real R0 (1/8) (R_mellin_diff 0 (by norm_num))
  have E : (fun t=>R0 t/t)=reg:=rfl
  rw [E] at H
  rw [C0_log]
  convert H using 1
  · norm_num
  · push_cast
    ring

#print axioms R_meas
#print axioms R_integrable
#print axioms R_bigO_zero
#print axioms R_bigO_top
#print axioms R_mellin_diff
#print axioms normalized_deriv
end HilbertClosedConstantMellinAnalytic
