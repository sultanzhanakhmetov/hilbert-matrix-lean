import HilbertContinuationFTail
import HilbertHurwitzMellinSeries
open Set Filter MeasureTheory Complex
open scoped Topology
namespace HilbertContinuationAnalytic
open HilbertContinuationKernel HilbertContinuationIntegralDefinitions HilbertContinuationFBounds HilbertContinuationFTail
set_option maxHeartbeats 1800000

noncomputable def bd (b r t:ℝ):ℝ:=
  if t<1 then max (FnearC b) (FdnearC b) else max (FC b) (FdC b)*(1+t)*ex r t

theorem bd_integrable (b r:ℝ) (hr:r<1):IntegrableOn (bd b r) (Ioi 0):=by
  rw [← Ioc_union_Ioi_eq_Ioi (show (0:ℝ)≤1 by norm_num),integrableOn_union]
  constructor
  · have HI:IntegrableOn (fun _:ℝ=>max (FnearC b) (FdnearC b)) (Ioc (0:ℝ) 1):=integrableOn_const (by simp)
    apply HI.congr
    have Hne:∀ᵐ t∂volume.restrict (Ioc (0:ℝ) 1),t≠1:=by rw [ae_iff];simp
    filter_upwards [ae_restrict_mem measurableSet_Ioc,Hne] with t ht hne
    simp [bd,lt_of_le_of_ne ht.2 hne]
  · have H1:IntegrableOn (fun t:ℝ=>ex r t) (Ioi 1):=by
      unfold ex
      exact integrableOn_exp_mul_Ioi (by linarith: -(1-r)<0) 1
    have H2:IntegrableOn (fun t:ℝ=>t*ex r t) (Ioi 1):=by
      have H:= (HilbertHurwitzMellinSeries.term_integrable (1-r) 2 (by linarith) (by norm_num) 0).mono_set (Ioi_subset_Ioi (by norm_num:(0:ℝ)≤1))
      have E:(fun t:ℝ=>t*ex r t)=HilbertHurwitzMellinSeries.term (1-r) 2 0:=by
        funext t;unfold HilbertHurwitzMellinSeries.term ex;norm_num
      rw [E];exact H
    have H3:IntegrableOn (fun t:ℝ=>max (FC b) (FdC b)*(ex r t+t*ex r t)) (Ioi 1):=(H1.add H2).const_mul _
    apply H3.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [bd,if_neg (not_lt_of_ge ht.le)]
    ring

theorem bounds (b r:ℝ) (hb:0≤b) (hr:0≤r) (hr1:r<1) (w:ℂ) (hw:‖w‖≤r) (t:ℝ) (ht:0<t):
    ‖F b w t‖≤bd b r t ∧ ‖Fd b w t‖≤bd b r t:=by
  by_cases ht1:t<1
  · rw [bd,if_pos ht1]
    exact ⟨(F_near b w t hb (hw.trans hr1.le) ht ht1).trans (le_max_left _ _),(Fd_near b w t hb (hw.trans hr1.le) ht ht1).trans (le_max_right _ _)⟩
  · have htt:1≤t:=le_of_not_gt ht1
    rw [bd,if_neg ht1]
    refine ⟨(F_tail b r w t hb hr hr1.le hw htt).trans ?_,(Fd_tail b r w t hb hr hr1.le hw htt).trans ?_⟩
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)) (Real.exp_nonneg _)
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)) (Real.exp_nonneg _)

noncomputable def I (b:ℝ) (w:ℂ):ℂ:=∫ t in Ioi (0:ℝ),F b w t

theorem I_diff (b:ℝ) (hb:0≤b) (w:ℂ) (hw:‖w‖<1):DifferentiableAt ℂ (I b) w:=by
  let r:ℝ:=(‖w‖+1)/2
  let ε:ℝ:=(1-‖w‖)/2
  have hr:0≤r:=by dsimp [r];positivity
  have hr1:r<1:=by dsimp [r];linarith
  have hε:0<ε:=by dsimp [ε];linarith
  have Hwr:‖w‖≤r:=by dsimp [r];linarith
  have Hball (z:ℂ) (hz:z∈Metric.ball w ε):‖z‖≤r:=by
    have H:=Metric.mem_ball.mp hz
    rw [dist_eq_norm] at H
    have H2:‖z‖≤‖z-w‖+‖w‖:=by simpa [sub_add_cancel] using norm_add_le (z-w) w
    dsimp [r,ε] at *
    linarith
  have HM (z:ℂ):AEStronglyMeasurable (F b z) (volume.restrict (Ioi (0:ℝ))):=(F_meas b z).aestronglyMeasurable
  have HI:IntegrableOn (F b w) (Ioi 0):=by
    apply (bd_integrable b r hr1).mono' (HM w)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (bounds b r hb hr hr1 w Hwr t ht).1
  have Hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=F b) (F':=Fd b)
    (bound:=bd b r) (μ:=volume.restrict (Ioi (0:ℝ))) (ε:=ε) hε ?_ HI (Fd_meas b w).aestronglyMeasurable ?_ (bd_integrable b r hr1) ?_).2
  · exact Hderiv.differentiableAt
  · filter_upwards with z
    exact HM z
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    intro z hz
    exact (bounds b r hb hr hr1 z (Hball z hz) t ht).2
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    intro z hz
    exact F_deriv b z t ht

#print axioms bd_integrable
#print axioms bounds
#print axioms I_diff
end HilbertContinuationAnalytic
