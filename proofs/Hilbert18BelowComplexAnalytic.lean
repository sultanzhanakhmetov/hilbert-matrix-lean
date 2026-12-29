import Hilbert18BelowComplexF
import HilbertHurwitzMellinSeries
open Set Filter MeasureTheory Complex
open scoped Topology
namespace Hilbert18BelowComplexAnalytic
open Hilbert18BelowComplexKernel Hilbert18BelowComplexNear Hilbert18BelowComplexF
set_option maxHeartbeats 1800000

noncomputable def ex (r t:ℝ):ℝ:=Real.exp (-(min (1/2) (1-r))*t)

theorem W_meas(z:ℂ):Measurable (W z):=by
  unfold W
  exact (Complex.continuous_ofReal.measurable.comp (HilbertBelowKernelDecay.w_contDiff 1).continuous.measurable).add ((by fun_prop : Measurable (fun t:ℝ=>(Real.exp t:ℂ))).mul ((HilbertContinuationIntegralDefinitions.V_meas z).sub (HilbertContinuationIntegralDefinitions.V_meas 0)))
theorem Wd_meas(z:ℂ):Measurable (Wd z):=by unfold Wd HilbertContinuationKernel.Vd;fun_prop
theorem F_meas(b:ℝ)(z:ℂ):Measurable (F b z):=by
  have Hcut:Measurable HilbertContinuationIntegralDefinitions.cut:=by unfold HilbertContinuationIntegralDefinitions.cut;exact Measurable.ite measurableSet_Iio (by fun_prop) measurable_const
  have HG:Measurable (fun t:ℝ=>(HilbertContinuationLinearBounds.G t:ℂ)):=by unfold HilbertContinuationLinearBounds.G;fun_prop
  have HJ:Measurable (fun t:ℝ=>(HilbertContinuationIntegralDefinitions.jmul b t:ℂ)):=by unfold HilbertContinuationIntegralDefinitions.jmul;fun_prop
  unfold F Hilbert18BelowComplexLinear.L
  exact ((((W_meas z).div HG).sub (measurable_const.mul (Complex.continuous_ofReal.measurable.comp Hcut))).add ((W_meas z).mul HJ)).add ((by fun_prop : Measurable (fun t:ℝ=>(t:ℂ)/2)).mul ((W_meas z).pow_const 2))
theorem Fd_meas(b:ℝ)(z:ℂ):Measurable (Fd b z):=by
  have Hcut:Measurable HilbertContinuationIntegralDefinitions.cut:=by unfold HilbertContinuationIntegralDefinitions.cut;exact Measurable.ite measurableSet_Iio (by fun_prop) measurable_const
  have HG:Measurable (fun t:ℝ=>(HilbertContinuationLinearBounds.G t:ℂ)):=by unfold HilbertContinuationLinearBounds.G;fun_prop
  have HJ:Measurable (fun t:ℝ=>(HilbertContinuationIntegralDefinitions.jmul b t:ℂ)):=by unfold HilbertContinuationIntegralDefinitions.jmul;fun_prop
  unfold Fd Hilbert18BelowComplexLinear.Ld
  exact ((((Wd_meas z).div HG).add (measurable_const.mul (Complex.continuous_ofReal.measurable.comp Hcut))).add ((Wd_meas z).mul HJ)).add (((by fun_prop : Measurable (fun t:ℝ=>(t:ℂ))).mul (W_meas z)).mul (Wd_meas z))
noncomputable def bd (b r R M t:ℝ):ℝ:=
  if t<1 then max (NC b R M) (NDC b R M) else TC b*(1+t)*ex r t

theorem bd_integrable (b r R M:ℝ) (hr:r<1):IntegrableOn (bd b r R M) (Ioi 0):=by
  rw [← Ioc_union_Ioi_eq_Ioi (show (0:ℝ)≤1 by norm_num),integrableOn_union]
  constructor
  · have HI:IntegrableOn (fun _:ℝ=>max (NC b R M) (NDC b R M)) (Ioc (0:ℝ) 1):=integrableOn_const (by simp)
    apply HI.congr
    have Hne:∀ᵐ t∂volume.restrict (Ioc (0:ℝ) 1),t≠1:=by rw [ae_iff];simp
    filter_upwards [ae_restrict_mem measurableSet_Ioc,Hne] with t ht hne
    simp [bd,lt_of_le_of_ne ht.2 hne]
  · have H1:IntegrableOn (fun t:ℝ=>ex r t) (Ioi 1):=by
      unfold ex
      exact integrableOn_exp_mul_Ioi (neg_neg_of_pos (lt_min (by norm_num) (by linarith))) 1
    have H2:IntegrableOn (fun t:ℝ=>t*ex r t) (Ioi 1):=by
      have H:= (HilbertHurwitzMellinSeries.term_integrable (min (1/2) (1-r)) 2 (lt_min (by norm_num) (by linarith)) (by norm_num) 0).mono_set (Ioi_subset_Ioi (by norm_num:(0:ℝ)≤1))
      have E:(fun t:ℝ=>t*ex r t)=HilbertHurwitzMellinSeries.term (min (1/2) (1-r)) 2 0:=by
        funext t;unfold HilbertHurwitzMellinSeries.term ex;norm_num
      rw [E];exact H
    have H3:IntegrableOn (fun t:ℝ=>TC b*(ex r t+t*ex r t)) (Ioi 1):=(H1.add H2).const_mul _
    apply H3.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [bd,if_neg (not_lt_of_ge ht.le)]
    ring

theorem bounds (b r R M:ℝ) (hb:0≤b) (hr:0≤r) (hr1:r<1) (w:ℂ) (hw:|w.re|≤r)(hR:0≤R)(hN:‖w‖≤R)(hM:0≤M)(HM:∀ t∈Icc (0:ℝ) 1,|HilbertBelowKernel.w 1 t-1/8|≤M*t) (t:ℝ) (ht:0<t):
    ‖F b w t‖≤bd b r R M t ∧ ‖Fd b w t‖≤bd b r R M t:=by
  by_cases ht1:t<1
  · rw [bd,if_pos ht1]
    obtain ⟨HF,HD⟩:=F_near b R M w t hb hR hM hN ht ht1 HM
    exact ⟨HF.trans (le_max_left _ _),HD.trans (le_max_right _ _)⟩
  · rw [bd,if_neg ht1]
    exact F_tail b r w t hb hr hr1 hw (le_of_not_gt ht1)

noncomputable def J (b:ℝ)(z:ℂ):ℂ:=∫ t in Ioi (0:ℝ),F b z t

theorem I_diff (b:ℝ) (hb:0≤b) (w:ℂ) (hw:|w.re|<1):DifferentiableAt ℂ (J b) w:=by
  obtain ⟨M,hM,HMbase⟩:=base_lipschitz
  let r:ℝ:=(|w.re|+1)/2
  let R:ℝ:=‖w‖+1
  let ε:ℝ:=(1-|w.re|)/2
  have hr:0≤r:=by dsimp [r];positivity
  have hr1:r<1:=by dsimp [r];linarith
  have hε:0<ε:=by dsimp [ε];linarith
  have hR:0≤R:=by dsimp [R];positivity
  have Hwr:|w.re|≤r:=by dsimp [r];linarith
  have HwR:‖w‖≤R:=by dsimp [R];linarith
  have Hball (z:ℂ) (hz:z∈Metric.ball w ε):|z.re|≤r ∧ ‖z‖≤R:=by
    have H:=Metric.mem_ball.mp hz
    rw [dist_eq_norm] at H
    have H2:‖z‖≤‖z-w‖+‖w‖:=by simpa [sub_add_cancel] using norm_add_le (z-w) w
    have H3:|z.re|≤‖z-w‖+|w.re|:=by
      calc
        _=|(z-w).re+w.re|:=by rw [Complex.sub_re,sub_add_cancel]
        _≤|(z-w).re|+|w.re|:=abs_add_le _ _
        _≤_:=add_le_add_right (Complex.abs_re_le_norm _) _
    dsimp [r,R,ε] at *
    constructor <;> linarith [abs_nonneg w.re]
  have HM (z:ℂ):AEStronglyMeasurable (F b z) (volume.restrict (Ioi (0:ℝ))):=(F_meas b z).aestronglyMeasurable
  have HI:IntegrableOn (F b w) (Ioi 0):=by
    apply (bd_integrable b r R M hr1).mono' (HM w)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (bounds b r R M hb hr hr1 w Hwr hR HwR hM HMbase t ht).1
  have Hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=F b) (F':=Fd b)
    (bound:=bd b r R M) (μ:=volume.restrict (Ioi (0:ℝ))) (ε:=ε) hε ?_ HI (Fd_meas b w).aestronglyMeasurable ?_ (bd_integrable b r R M hr1) ?_).2
  · exact Hderiv.differentiableAt
  · filter_upwards with z
    exact HM z
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    intro z hz
    exact (bounds b r R M hb hr hr1 z (Hball z hz).1 hR (Hball z hz).2 hM HMbase t ht).2
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    intro z hz
    exact F_deriv b z t ht

#print axioms bd_integrable
#print axioms bounds
#print axioms I_diff
end Hilbert18BelowComplexAnalytic
