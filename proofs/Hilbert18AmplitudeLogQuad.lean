import Hilbert18AmplitudeElementary
import Hilbert18LogConstantQuad
open Set Filter MeasureTheory
namespace Hilbert18AmplitudeLogQuad
open Hilbert18AmplitudeElementary Hilbert18LogConstantQuad Hilbert18AmplitudeScalarQuad Hilbert18AmplitudeContinuous Hilbert18UniformPositiveRate Hilbert18AmplitudeIntegralBounds HilbertStatement HilbertNegativeEigen HilbertAmplitudeMoments PositiveHilbertFactor
set_option maxHeartbeats 800000

theorem moment_quad (a:ℝ):
    |moment a-moment 0|≤2*Real.exp 1*a^2:=by
  simp_rw [negative_moment]
  have Ha:IntegrableOn (fun t:ℝ=>v a t*Real.exp (-t/2)) (Ioi 0):=by
    apply (v_integrable a).mono'
    · exact ((v_measurable a).mul (by fun_prop)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      change 0<t at ht
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (v_nonneg a t ht),abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (v_nonneg a t ht) (Real.exp_le_one_iff.mpr (by linarith))
  have H0:IntegrableOn (fun t:ℝ=>v 0 t*Real.exp (-t/2)) (Ioi 0):=by
    apply (v_integrable 0).mono'
    · exact ((v_measurable 0).mul (by fun_prop)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      change 0<t at ht
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (v_nonneg 0 t ht),abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (v_nonneg 0 t ht) (Real.exp_le_one_iff.mpr (by linarith))
  rw [← integral_sub Ha H0]
  have Hc:IntegrableOn (fun t:ℝ=>2*Real.exp 1*a^2*Real.exp (-t)) (Ioi 0):=(integrableOn_exp_neg_Ioi 0).const_mul _
  have Hle:∀ᵐ t∂volume.restrict (Ioi (0:ℝ)),‖v a t*Real.exp (-t/2)-v 0 t*Real.exp (-t/2)‖≤2*Real.exp 1*a^2*Real.exp (-t):=by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change 0<t at ht
    rw [show v a t*Real.exp (-t/2)-v 0 t*Real.exp (-t/2)=(v a t-v 0 t)*Real.exp (-t/2) by ring,Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.mpr (by linarith))).trans (diff_bound_all a t ht)
  have H:=norm_integral_le_of_norm_le Hc Hle
  rw [Real.norm_eq_abs,integral_const_mul,integral_exp_neg_Ioi] at H
  simpa using H

noncomputable def eLog (α a:ℝ):ℝ:=
    Real.log 2+Real.log (a^2+1/4)/2+Real.log (regularB α a)-Real.log (hX a a)/2

theorem eLog_even (α a:ℝ):eLog α (-a)=eLog α a:=by
  unfold eLog
  rw [neg_sq,regularB_even,hxdiag_even]

theorem eLog_analytic (α a:ℝ)(hα:1/2≤α):AnalyticAt ℝ (eLog α) a:=by
  have H1:AnalyticAt ℝ (fun x:ℝ=>x^2+1/4) a:=by fun_prop
  have H2:=regularB_analytic α a hα
  have H3:=hxdiag_analytic a
  have HH1:AnalyticAt ℝ (fun x:ℝ=>Real.log (x^2+1/4)/2) a:=(H1.log (by positivity)).div analyticAt_const (by norm_num : (2:ℝ)≠0)
  have HH2:=H2.log (regularB_pos α a hα)
  have HH3:AnalyticAt ℝ (fun x:ℝ=>Real.log (hX x x)/2) a:=(H3.log (hX_pos a a)).div analyticAt_const (by norm_num : (2:ℝ)≠0)
  exact ((analyticAt_const.add HH1).add HH2).sub HH3

theorem amplitude_log_identity (α a:ℝ)(ha:0≤a)(hα:1/2≤α):
    Real.log (regularAmplitude α a)=eLog α a+logConstant a α+moment a:=by
  have HE:hY a (a^2)=hX a a:=by unfold hY;rw [Real.sqrt_sq ha]
  unfold regularAmplitude eLog
  rw [HE]
  have hB:=regularB_pos α a hα
  have hXp:=hX_pos a a
  have ha':0<a^2+1/4:=by positivity
  have hS:0<Real.sqrt (a^2+1/4):=by positivity
  have hXr:0<Real.sqrt (hX a a):=Real.sqrt_pos.mpr hXp
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) hB.ne',
      Real.log_div (by positivity) hXp.ne',Real.log_mul (by positivity) (Real.exp_ne_zero _),
      Real.log_mul (by norm_num) ha'.ne',Real.log_exp,
      Real.log_mul (by positivity) (inv_ne_zero hS.ne'),Real.log_inv,
      Real.log_mul (Real.exp_ne_zero _) hXr.ne',Real.log_exp,
      Real.log_sqrt hXp.le,Real.log_sqrt ha'.le]
  ring

theorem amplitude_log_quad (α:ℝ)(hα:1/2≤α):
    ∃ C≥0,∀ a∈Icc (0:ℝ) 1,|Real.log (regularAmplitude α a)-Real.log (regularAmplitude α 0)|≤C*a^2:=by
  obtain ⟨C,hC,HC⟩:=even_analytic_quad (eLog α) (fun a=>eLog_analytic α a hα) (eLog_even α)
  obtain ⟨D,hD,HD⟩:=logConstant_quad α hα
  refine ⟨C+D+2*Real.exp 1,by positivity,?_⟩
  intro a ha
  rw [amplitude_log_identity α a ha.1 hα,amplitude_log_identity α 0 (by norm_num) hα]
  rw [show eLog α a+logConstant a α+moment a-(eLog α 0+logConstant 0 α+moment 0)=
      (eLog α a-eLog α 0)+(logConstant a α-logConstant 0 α)+(moment a-moment 0) by ring]
  exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (HC a ha) (HD a ha))) (moment_quad a))).trans_eq (by ring)

theorem amplitude_quad (α:ℝ)(hα:1/2≤α):
    ∃ C≥0,∀ a∈Icc (0:ℝ) 1,|regularAmplitude α a-regularAmplitude α 0|≤C*a^2:=by
  obtain ⟨C,hC,HC⟩:=amplitude_log_quad α hα
  let K:=Real.log (regularAmplitude α 0)
  refine ⟨Real.exp (K+C)*C,by positivity,?_⟩
  intro a ha
  let X:=Real.log (regularAmplitude α a)
  have Hx:|X-K|≤C*a^2:=HC a ha
  have ha2:a^2≤1:=by nlinarith [ha.1,ha.2,mul_le_mul_of_nonneg_right ha.2 ha.1]
  have Hx2:|X-K|≤C:=Hx.trans (by simpa using mul_le_mul_of_nonneg_left ha2 hC)
  have Hx3:K-C≤X ∧ X≤K+C:=by have HH:=abs_le.mp Hx2;constructor <;> linarith [HH.1,HH.2]
  have Hk:K∈Icc (K-C) (K+C):=⟨by linarith,by linarith⟩
  have Hbound:‖Real.exp X-Real.exp K‖≤Real.exp (K+C)*‖X-K‖:=
    (convex_Icc (K-C) (K+C)).norm_image_sub_le_of_norm_deriv_le
      (fun x _=>(Real.hasDerivAt_exp x).differentiableAt)
      (fun x hx=>by rw [(Real.hasDerivAt_exp x).deriv,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)];exact Real.exp_le_exp.mpr hx.2) Hk Hx3
  rw [Real.norm_eq_abs,Real.norm_eq_abs] at Hbound
  unfold X K at *
  rw [Real.exp_log (regularAmplitude_pos α a hα),Real.exp_log (regularAmplitude_pos α 0 hα)] at Hbound
  exact (Hbound.trans (mul_le_mul_of_nonneg_left (HC a ha) (Real.exp_nonneg _))).trans_eq (by ring)

#print axioms moment_quad
#print axioms eLog_even
#print axioms eLog_analytic
#print axioms amplitude_log_identity
#print axioms amplitude_log_quad
#print axioms amplitude_quad
end Hilbert18AmplitudeLogQuad
