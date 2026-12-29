import Hilbert18DeterminantUniform
import HilbertAmplitudeSimplify
import HilbertCriticalLocalHalf
import HilbertCriticalRegularAmplitude
open Filter Set Complex MeasureTheory
open scoped Topology
namespace Hilbert18AmplitudeContinuous
open HilbertExplicitEvaluation Hilbert18ConstantContinuous Hilbert18UniformSymbol Hilbert18UniformPositiveRate HilbertStatement PositiveHilbertFactor HilbertNegativeEigen HilbertAmplitudeMoments HilbertCriticalRegularAmplitude HilbertCriticalHalfWave HilbertCriticalLocalHalf HilbertWaveDensity HilbertRawAmplitude
set_option maxHeartbeats 1500000

theorem moment_continuous (R:ℝ) (hR:0<R):ContinuousOn moment (Icc 0 R) := by
  change ContinuousOn (fun a=>moment a) (Icc 0 R)
  simp_rw [negative_moment]
  let bound:ℝ→ℝ:=fun t=>if t≤1 then 2+R^2 else 6*Real.exp (-t)
  have Hb:IntegrableOn bound (Ioi 0):=by
    rw [← Ioc_union_Ioi_eq_Ioi (show (0:ℝ)≤1 by norm_num),integrableOn_union]
    refine ⟨?_,?_⟩
    · apply (integrableOn_const (μ:=volume) (C:=2+R^2) (by simp [Real.volume_Ioc]) (by finiteness)).congr
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      simp [bound,ht.2]
    · apply ((integrableOn_exp_neg_Ioi 1).const_mul 6).congr
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      simp [bound,not_le.mpr (mem_Ioi.mp ht)]
  apply continuousOn_of_dominated (bound:=bound)
  · intro a ha
    exact ((v_measurable a).mul (by fun_prop)).aestronglyMeasurable
  · intro a ha
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hp:0<t:=ht
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (v_nonneg a t hp),abs_of_pos (Real.exp_pos _)]
    refine (mul_le_of_le_one_right (v_nonneg a t hp) (Real.exp_le_one_iff.mpr (by linarith))).trans ?_
    unfold bound
    split_ifs with h
    · exact (v_small_bound a t hp h).trans (by nlinarith [ha.1,ha.2,mul_nonneg (sub_nonneg.mpr ha.2) (add_nonneg hR.le ha.1)])
    · exact v_tail_bound a t (le_of_lt (lt_of_not_ge h))
  · exact Hb
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hp:0<t:=ht
    unfold v
    simp only [if_neg hp.ne',abs_of_pos hp]
    exact (by fun_prop : Continuous (fun a:ℝ=>((Real.exp (-3*t/2)/(1-Real.exp (-t))-2*Real.cos (a*t)/(Real.exp (2*t)-1))/t)*Real.exp (-t/2))).continuousOn

noncomputable def regularB (α a:ℝ):ℝ:=if α=1/2 then ‖Bh a‖ else ‖HilbertCriticalRegularAmplitude.A α a‖/2

theorem regularB_cont (α:ℝ) (hα:1/2≤α):Continuous (regularB α) := by
  rcases eq_or_lt_of_le hα with h|h
  · subst α
    change Continuous (fun a=>if (1/2:ℝ)=1/2 then ‖Bh a‖ else ‖HilbertCriticalRegularAmplitude.A (1/2) a‖/2)
    simp only [if_true]
    exact Bh_cont.norm
  · change Continuous (fun a=>if α=1/2 then ‖Bh a‖ else ‖HilbertCriticalRegularAmplitude.A α a‖/2)
    simp only [if_neg h.ne']
    exact (A_diff α h).continuous.norm.div_const 2

theorem regularB_pos (α a:ℝ) (hα:1/2≤α):0<regularB α a := by
  rcases eq_or_lt_of_le hα with h|h
  · subst α
    simp only [regularB,if_true]
    unfold Bh
    exact norm_pos_iff.mpr (div_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero (by norm_num) (Gamma_ne_zero_of_re_pos (by norm_num))))
  · rw [regularB,if_neg h.ne']
    apply div_pos _ (by norm_num)
    apply norm_pos_iff.mpr
    unfold HilbertCriticalRegularAmplitude.A
    exact div_ne_zero (mul_ne_zero (Gamma_ne_zero_of_re_pos (by simp;linarith)) (Gamma_ne_zero_of_re_pos (by norm_num)))
      (mul_ne_zero (pow_ne_zero _ (Gamma_ne_zero_of_re_pos (by norm_num))) (Gamma_ne_zero_of_re_pos (by simp;linarith)))

theorem regularB_eq (α a:ℝ) (hα:1/2≤α) (ha:0<a):
    regularB α a=(if α=1/2 then 1 else a)*‖B α a‖ := by
  rcases eq_or_lt_of_le hα with h|h
  · subst α
    rw [regularB,if_pos rfl,if_pos rfl,B_half_eq a ha,one_mul]
  · rw [regularB,if_neg h.ne',if_neg h.ne',A_eq α a ha.ne',norm_mul,norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : 0<2*a)]
    ring

noncomputable def regularAmplitude (α a:ℝ):ℝ:=
  2*(a^2+1/4)*Real.exp (logConstant a α)/hY a (a^2)*regularB α a*
    (Real.exp (moment a)*Real.sqrt (hX a a)*(Real.sqrt (a^2+1/4))⁻¹)

theorem regularAmplitude_cont (α R:ℝ) (hα:1/2≤α) (hR:0<R):
    ContinuousOn (regularAmplitude α) (Icc 0 R) := by
  have Hx:Continuous (fun a:ℝ=>hX a a):=hX_joint_continuous.comp (continuous_id.prodMk continuous_id)
  have Hy:Continuous (fun a:ℝ=>hY a (a^2)):=hX_joint_continuous.comp (continuous_id.prodMk (Real.continuous_sqrt.comp (continuous_id.pow 2)))
  unfold regularAmplitude
  have H1:ContinuousOn (fun a=>Real.exp (logConstant a α)) (Icc 0 R):=Real.continuous_exp.comp_continuousOn (log_constant_continuous α R hα hR.le)
  have H2:ContinuousOn (fun a=>Real.exp (moment a)) (Icc 0 R):=Real.continuous_exp.comp_continuousOn (moment_continuous R hR)
  have Hz:∀ a∈Icc (0:ℝ) R,hY a (a^2)≠0:=fun a _=>(hX_pos a _).ne'
  have H3:ContinuousOn (fun a:ℝ=>(Real.sqrt (a^2+1/4))⁻¹) (Icc 0 R):=(by fun_prop : Continuous (fun a:ℝ=>Real.sqrt (a^2+1/4))).continuousOn.inv₀ (fun a _=>(Real.sqrt_pos.2 (by positivity)).ne')
  exact ((((by fun_prop : Continuous (fun a:ℝ=>2*(a^2+1/4))).continuousOn.mul H1).div Hy.continuousOn Hz).mul (regularB_cont α hα).continuousOn).mul ((H2.mul (Real.continuous_sqrt.comp Hx).continuousOn).mul H3)

theorem regularAmplitude_pos (α a:ℝ) (hα:1/2≤α):0<regularAmplitude α a := by
  unfold regularAmplitude
  have Hb:=regularB_pos α a hα
  have Hy:0<hY a (a^2):=hX_pos a _
  have Hx:=hX_pos a a
  positivity

theorem regularAmplitude_eq (α a:ℝ) (hα:1/2≤α) (ha:0<a):
    regularAmplitude α a=(if α=1/2 then 1 else a)*‖rawAmplitude a α‖ := by
  have Hexp:=HilbertAmplitudeSimplify.exp_positive_fourier a ha
  have Hden:‖(1/2:ℂ)-(a:ℂ)*I‖=Real.sqrt (a^2+1/4):=by rw [Complex.norm_def,normSq_apply];simp [pow_two];ring_nf
  have hYp:0<hY a (a^2):=hX_pos a _
  unfold regularAmplitude rawAmplitude continuousAmplitude
  rw [regularB_eq α a hα ha,norm_mul,norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos (by unfold L;positivity : 0<2*(a^2+1/4)*L a α/hY a (a^2)),norm_mul,norm_mul,Hexp,norm_mul,norm_exp_ofReal_mul_I,mul_one]
  simp only [norm_real,Real.norm_eq_abs,abs_of_pos (Real.sqrt_pos.2 (hX_pos a a)),abs_of_pos (Real.exp_pos _),norm_inv,Hden]
  unfold L logConstant
  rw [if_neg ha.ne']
  ring

#print axioms moment_continuous
#print axioms regularB_cont
#print axioms regularB_pos
#print axioms regularB_eq
#print axioms regularAmplitude_cont
#print axioms regularAmplitude_pos
#print axioms regularAmplitude_eq
end Hilbert18AmplitudeContinuous
