import HilbertHurwitzKernel
import HilbertMellinRegularizedDerivative
open Set Filter MeasureTheory Complex Asymptotics
open scoped Topology
namespace HilbertHurwitzMellinAnalytic
open HilbertHurwitzKernel HilbertMellinRegularizedDerivative
set_option maxHeartbeats 1500000

theorem R_meas (q:ℝ):Measurable (R q):=by
  unfold R F
  exact (by fun_prop : Measurable _).sub (Measurable.ite measurableSet_Iio measurable_const measurable_const)

theorem R_integrable (q:ℝ) (hq:0<q):IntegrableOn (R q) (Ioi 0):=by
  obtain ⟨C,hC,HC⟩:=near q
  rw [← Ioc_union_Ioi_eq_Ioi (show (0:ℝ)≤1 by norm_num),integrableOn_union]
  constructor
  · have HI:IntegrableOn (fun _:ℝ=>C) (Ioc (0:ℝ) 1):=integrableOn_const (by simp)
    have HM:AEStronglyMeasurable (R q) (volume.restrict (Ioc (0:ℝ) 1)):=(R_meas q).aestronglyMeasurable
    apply HI.mono' HM
    have Hne:∀ᵐ t∂volume.restrict (Ioc (0:ℝ) 1),t≠1:=by
      rw [ae_iff];simp
    filter_upwards [ae_restrict_mem measurableSet_Ioc,Hne] with t ht hne
    rw [Real.norm_eq_abs]
    exact (HC t ⟨ht.1,lt_of_le_of_ne ht.2 hne⟩).trans (by nlinarith [mul_le_mul_of_nonneg_left ht.2 hC])
  · have hmin:0 < min q 1:=lt_min hq (by norm_num)
    have HI:IntegrableOn (fun t:ℝ=>(2/(1-Real.exp (-1)))*Real.exp (-(min q 1)*t)) (Ioi 1):=
      (integrableOn_exp_mul_Ioi (neg_neg_of_pos hmin) 1).const_mul _
    apply HI.mono' (R_meas q).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs]
    exact tail q hq t ht.le

theorem R_bigO_zero (q:ℝ): (fun t:ℝ=>(R q t:ℂ)) =O[𝓝[>] 0] (fun t:ℝ=>t^(-(-1:ℝ))) :=by
  obtain ⟨C,hC,H⟩:=near q
  apply IsBigO.of_bound C
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ)),mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num: (0:ℝ)<1))] with t ht ht'
  rw [neg_neg,Real.rpow_one,Complex.norm_real,Real.norm_eq_abs,show ‖t‖=t from Real.norm_of_nonneg (le_of_lt ht)]
  exact H t ⟨ht,ht'⟩

theorem R_bigO_top (q:ℝ) (hq:0<q):(fun t:ℝ=>(R q t:ℂ)) =O[atTop] (fun t:ℝ=>Real.exp (-(min q 1)*t)):=by
  apply IsBigO.of_bound (2/(1-Real.exp (-1)))
  filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
  rw [Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  exact tail q hq t ht

theorem R_mellin_diff (q:ℝ) (hq:0<q) (s:ℂ) (hs:-1<s.re):
    DifferentiableAt ℂ (mellin (fun t=>(R q t:ℂ))) s:=by
  apply mellin_differentiableAt_of_isBigO_rpow_exp (lt_min hq (by norm_num)) _ (R_bigO_top q hq) (R_bigO_zero q) hs
  exact IntegrableOn.locallyIntegrableOn ((R_integrable q hq).ofReal)

theorem normalized_deriv (q:ℝ) (hq:0<q):
    HasDerivAt (normalized (fun t=>(R q t:ℂ)) (1-(q:ℂ)))
      (Real.log (Real.Gamma q):ℂ) 0:=by
  have H:=derivative_real (R q) (1-q) (R_mellin_diff q hq 0 (by norm_num))
  rw [reg_integral q hq] at H
  convert H using 1
  · push_cast
    rfl
  · push_cast
    ring

#print axioms R_meas
#print axioms R_integrable
#print axioms R_bigO_zero
#print axioms R_bigO_top
#print axioms R_mellin_diff
#print axioms normalized_deriv
end HilbertHurwitzMellinAnalytic
