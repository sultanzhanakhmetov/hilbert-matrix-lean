import Hilbert18HurwitzComplexAnalytic
import Hilbert18HurwitzSecondIdentity
import HilbertHurwitzMellinAnalytic
open Complex Set Filter MeasureTheory
open scoped Topology
namespace Hilbert18HurwitzComplexIntegrals
open Hilbert18HurwitzComplexKernel Hilbert18HurwitzComplexAnalytic
set_option maxHeartbeats 1000000

theorem integrals_diff(q:ℂ)(hq:0<q.re):DifferentiableAt ℂ I1 q ∧ DifferentiableAt ℂ I2 q:=by
  obtain ⟨c,R,C,hc,hc1,hR,hC,H⟩:=locally_dominated q hq
  let bd:=fun t:ℝ=>if t<1 then C else 2/den 1*Real.exp (-c*t)
  have Hbd:IntegrableOn bd (Ioi 0):=by
    rw [← Ioc_union_Ioi_eq_Ioi (show (0:ℝ)≤1 by norm_num),integrableOn_union]
    constructor
    · apply (integrableOn_const (C:=C) (s:=Ioc (0:ℝ) 1) (μ:=volume) (by simp)).congr
      have Hne:∀ᵐ t∂volume.restrict (Ioc (0:ℝ) 1),t≠1:=by rw [ae_iff];simp
      filter_upwards [ae_restrict_mem measurableSet_Ioc,Hne] with t ht hne
      simp [bd,lt_of_le_of_ne ht.2 hne]
    · apply ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hc) 1).const_mul (2/den 1)).congr
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      simp [bd,not_lt_of_ge (le_of_lt (show 1<t from ht))]
  obtain ⟨ε,hε,Hball⟩:=Metric.mem_nhds_iff.mp H
  have HQ:=Hball (Metric.mem_ball_self hε)
  have M1(p:ℂ):AEStronglyMeasurable (fun t:ℝ=>R1 p t/(t:ℂ)) (volume.restrict (Ioi 0)):=by
    unfold R1 F den u0
    apply Measurable.aestronglyMeasurable
    apply Measurable.div
    · exact (by fun_prop : Measurable (fun t:ℝ=>(Complex.exp (-p*t)-((Real.exp (-t):ℝ):ℂ))/((1-Real.exp (-t):ℝ):ℂ))).sub (Measurable.ite measurableSet_Iio measurable_const measurable_const)
    · fun_prop
  have M2(p:ℂ):AEStronglyMeasurable (fun t:ℝ=>R2 p t/(t:ℂ)^2) (volume.restrict (Ioi 0)):=by
    unfold R2 F den u0 u1
    apply Measurable.aestronglyMeasurable
    apply Measurable.div
    · exact (by fun_prop : Measurable (fun t:ℝ=>(Complex.exp (-p*t)-((Real.exp (-t):ℝ):ℂ))/((1-Real.exp (-t):ℝ):ℂ))).sub (Measurable.ite measurableSet_Iio (by fun_prop) measurable_const)
    · fun_prop
  have MD1:AEStronglyMeasurable (fun t:ℝ=>R1D q t/(t:ℂ)) (volume.restrict (Ioi 0)):=by
    unfold R1D FD den
    exact ((by fun_prop : Measurable (fun t:ℝ=> -(t:ℂ)*Complex.exp (-q*t)/((1-Real.exp (-t):ℝ):ℂ))).add (Measurable.ite measurableSet_Iio measurable_const measurable_const) |>.div (by fun_prop)).aestronglyMeasurable
  have MD2:AEStronglyMeasurable (fun t:ℝ=>R2D q t/(t:ℂ)^2) (volume.restrict (Ioi 0)):=by
    unfold R2D FD den
    exact ((by fun_prop : Measurable (fun t:ℝ=> -(t:ℂ)*Complex.exp (-q*t)/((1-Real.exp (-t):ℝ):ℂ))).sub (Measurable.ite measurableSet_Iio (by fun_prop) measurable_const) |>.div (by fun_prop)).aestronglyMeasurable
  have HI1:IntegrableOn (fun t:ℝ=>R1 q t/(t:ℂ)) (Ioi 0):=by
    apply Hbd.mono' (M1 q)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (HQ t ht).1
  have HI2:IntegrableOn (fun t:ℝ=>R2 q t/(t:ℂ)^2) (Ioi 0):=by
    apply Hbd.mono' (M2 q)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (HQ t ht).2.1
  constructor
  · have HD := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=fun p t=>R1 p t/(t:ℂ)) (F':=fun p t=>R1D p t/(t:ℂ)) (bound:=bd) (μ:=volume.restrict (Ioi (0:ℝ))) (ε:=ε) hε ?_ HI1 MD1 ?_ Hbd ?_).2
    · exact HD.differentiableAt
    · filter_upwards with p;exact M1 p
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht p hp
      exact (Hball hp t ht).2.2.1
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht p hp
      exact (R1_deriv p t).div_const _
  · have HD := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=fun p t=>R2 p t/(t:ℂ)^2) (F':=fun p t=>R2D p t/(t:ℂ)^2) (bound:=bd) (μ:=volume.restrict (Ioi (0:ℝ))) (ε:=ε) hε ?_ HI2 MD2 ?_ Hbd ?_).2
    · exact HD.differentiableAt
    · filter_upwards with p;exact M2 p
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht p hp
      exact (Hball hp t ht).2.2.2
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht p hp
      exact (R2_deriv p t).div_const _

theorem LB_analytic(q:ℂ)(hq:0<q.re):AnalyticAt ℂ LB q:=by
  have H: DifferentiableOn ℂ LB {z:ℂ|0<z.re}:=by
    intro z hz
    unfold LB LG u0 u1
    obtain ⟨H1,H2⟩:=integrals_diff z hz
    apply DifferentiableAt.differentiableWithinAt
    have Hu:DifferentiableAt ℂ (fun q:ℂ=>1-q) z:=by fun_prop
    have Hv:DifferentiableAt ℂ (fun q:ℂ=>(q^2-q)/2) z:=by fun_prop
    exact ((((differentiableAt_id.sub_const 1).mul (H1.add (Hu.const_mul (Real.eulerMascheroniConstant:ℂ)))).add H2).sub Hu).sub (Hv.const_mul (1-(Real.eulerMascheroniConstant:ℂ)))
  exact H.analyticAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hq)

#print axioms integrals_diff
#print axioms LB_analytic
end Hilbert18HurwitzComplexIntegrals
