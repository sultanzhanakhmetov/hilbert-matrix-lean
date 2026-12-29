import Hilbert18BarnesTerms
import Hilbert18BarnesRegular
import HilbertMellinRegularizedDerivative
open Complex Set Filter MeasureTheory Asymptotics Finset
open scoped Topology
namespace Hilbert18BarnesBounds
open Hilbert18BarnesTerms Hilbert18BarnesRegular Hilbert18BarnesKernel HilbertBelowKernel
set_option maxHeartbeats 1600000

noncomputable def R (d b t:ℝ):ℝ:=F d b t-(if t<1 then w0 d else 0)

theorem F_near (d b:ℝ):
    (fun t:ℝ=> (R d b t:ℂ)) =O[𝓝[>] 0] (fun t:ℝ=>t^(-(-1:ℝ))):=by
  have Hc:Continuous (deriv (Fr d b)):=(contDiff_iff_contDiffAt.mpr (fun t=>(Fr_analytic d b t).contDiffAt) : ContDiff ℝ 1 (Fr d b)).continuous_deriv (by norm_num)
  obtain ⟨M,hM,HM⟩:=GreenSmoothSymbol.compact_bound _ Hc.continuousOn
  apply IsBigO.of_bound M
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ)),mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num: (0:ℝ)<1))] with t ht ht'
  have H:‖Fr d b t-Fr d b 0‖≤M*‖t-0‖:=(convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_deriv_le
      (fun x _=>(Fr_analytic d b x).differentiableAt)
      (fun x hx=>by simpa [Real.norm_eq_abs] using HM x ⟨hx.1,by linarith [hx.2]⟩)
      (by norm_num) ⟨ht.le,ht'.le⟩
  change 0<t at ht
  change t<1 at ht'
  rw [R,if_pos ht',← Fr_eq d b t ht,← Fr_zero d b,Complex.norm_real,neg_neg,Real.rpow_one]
  simpa using H

theorem R_meas (d b:ℝ):Measurable (R d b):=by
  unfold R F X Y Z
  apply Measurable.sub
  · fun_prop
  · exact Measurable.ite measurableSet_Iio measurable_const measurable_const

#print axioms F_near
#print axioms R_meas
end Hilbert18BarnesBounds
